import Lake
open Lake DSL

package «quantum_metrology» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «QuantumMetrology» where
