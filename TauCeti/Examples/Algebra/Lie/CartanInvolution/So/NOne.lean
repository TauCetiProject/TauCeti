/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Orthogonal.RankOne

/-!
# Check: the restricted roots of `𝔰𝔬(n, 1)`

For `n ≥ 2`, take `𝔰𝔬(1, n) = LieAlgebra.Orthogonal.so' Unit (Option (Fin (n - 1))) ℝ` (isomorphic
to `𝔰𝔬(n, 1)` by negating the form) with the Cartan involution `θ X = -Xᵀ`, and
`𝔞 = ℝ(E_(0, 0') + E_(0', 0))`. Then `𝔞` is maximal abelian in `𝔭`, `Σ = {±λ}`, `m_λ = n - 1`
and `𝔪 = 𝔰𝔬(n - 1)`.
-/

public section

open LieAlgebra Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Examples.RestrictedRootSoNOne

open LieAlgebra.Orthogonal

variable (n : ℕ) (hn : 2 ≤ n)

/-- `𝔞 = ℝ(E_(0, 0') + E_(0', 0))` is maximal abelian in `𝔭`. -/
example : ((so' Unit (Option (Fin (n - 1))) ℝ).restrictNegConjTranspose
      fun _ ↦ conjTranspose_mem_so').IsMaximalAbelianInP
      (splitCartanSubmodule (rankOneIndex (Fin (n - 1)))) :=
  isMaximalAbelianInP_splitCartanSubmodule (Function.injective_of_subsingleton _)

include hn in
/-- `Σ = {±λ}` for `𝔰𝔬(n, 1)`, `n ≥ 2`. -/
example : (splitCartanSubmodule (rankOneIndex (Fin (n - 1)))).restrictedRoots =
    {rankOneRestrictedRoot _, -rankOneRestrictedRoot _} :=
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  restrictedRoots_rankOne

/-- `m_λ = n - 1`. -/
example : finrank ℝ ((splitCartanSubmodule (rankOneIndex (Fin (n - 1)))).restrictedRootSpace
    (rankOneRestrictedRoot _)) = n - 1 := by
  rw [finrank_restrictedRootSpace_rankOne (by simp), Fintype.card_fin]

/-- `m_{-λ} = n - 1`. -/
example : finrank ℝ ((splitCartanSubmodule (rankOneIndex (Fin (n - 1)))).restrictedRootSpace
    (-rankOneRestrictedRoot _)) = n - 1 := by
  rw [finrank_restrictedRootSpace_rankOne (by simp), Fintype.card_fin]

/-- `𝔪 = 𝔤_0 ∩ 𝔨` is the image of `𝔰𝔬(n - 1)` on the indices `j : Fin (n - 1)`. -/
example : (splitCompactHom Unit (Function.Embedding.some (α := Fin (n - 1)))).range.toSubmodule =
    (splitCartanSubmodule (rankOneIndex (Fin (n - 1)))).restrictedRootSpace 0 ⊓
      ((so' Unit (Option (Fin (n - 1))) ℝ).restrictNegConjTranspose
        fun _ ↦ conjTranspose_mem_so').toLieHom.fixedSubalgebra.toSubmodule :=
  range_splitCompactHom isCompl_range_rankOneIndex

/-- `𝔰𝔬(n - 1)` is isomorphic, as a Lie algebra, to the image `𝔪`. -/
noncomputable example :
    so (Fin (n - 1)) ℝ ≃ₗ⁅ℝ⁆
      (splitCompactHom Unit (Function.Embedding.some (α := Fin (n - 1)))).range :=
  LieEquiv.ofInjective _ (splitCompactHom_injective _)

end TauCeti.Examples.RestrictedRootSoNOne
