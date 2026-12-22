/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Dynamics.HyperbolicSet.Linear.Basic

/-!
# The splitting of the hyperbolic fixed point of `diag(2, 1/2)`

For the linear map `f = diag(2, 1/2)` of `ℝ²`, the fixed point `0` is a hyperbolic set
(`TauCeti.Examples.isHyperbolicSet_diag_two_half`). Its splitting is determined by the dynamics:
for every hyperbolic splitting of `{0}`, `E^s` is exactly the second axis and `E^u` exactly the
first (`TauCeti.Examples.stable_diagTwoHalf`, `TauCeti.Examples.unstable_diagTwoHalf`). Along
the first axis `(1, 0)` grows like `2ⁿ`, along the second `(0, 1)` decays like `2⁻ⁿ`
(`TauCeti.Examples.norm_iterate_diagTwoHalf_single_zero`,
`TauCeti.Examples.norm_iterate_diagTwoHalf_single_one`), and the diagonal vector `(1, 1)` has
unbounded forward orbit and lies in neither subspace
(`TauCeti.Examples.not_bddAbove_norm_iterate_diagTwoHalf_oneOne`,
`TauCeti.Examples.oneOne_notMem_stable_diagTwoHalf`,
`TauCeti.Examples.oneOne_notMem_unstable_diagTwoHalf`).
-/

public section

noncomputable section

open Function Set
open scoped Manifold

namespace TauCeti.Examples

/-- The linear map `diag(2, 1/2)` of `ℝ²`. -/
abbrev diagTwoHalf : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  diagCLE ![2, 1 / 2] two_half_ne_zero

/-- Under `diag(2, 1/2)`, the first basis vector `(1, 0)` grows like `2ⁿ`. -/
theorem norm_iterate_diagTwoHalf_single_zero (n : ℕ) :
    ‖(⇑diagTwoHalf)^[n] (EuclideanSpace.single 0 1)‖ = 2 ^ n := by
  rw [iterate_diagCLE_eq_smul _ _ one_ne_zero (by simp)]
  simp [norm_smul]

/-- Under `diag(2, 1/2)`, the second basis vector `(0, 1)` decays like `2⁻ⁿ`. -/
theorem norm_iterate_diagTwoHalf_single_one (n : ℕ) :
    ‖(⇑diagTwoHalf)^[n] (EuclideanSpace.single 1 1)‖ = (1 / 2) ^ n := by
  rw [iterate_diagCLE_eq_smul _ _ zero_ne_one (by simp)]
  simp [norm_smul]

variable (S : HyperbolicSplitting 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
  (diagTwoHalf.toContDiffDiffeomorph 1) {0}) (x : ({0} : Set (EuclideanSpace ℝ (Fin 2))))

/-- **The stable subspace of `diag(2, 1/2)` is the second axis**, for every hyperbolic splitting
of the fixed point `0`. -/
theorem stable_diagTwoHalf : S.stable x = axisKer 0 := by
  ext v
  exact (diagTwoHalf.mem_stable_iff_exists_bound_norm_iterate S x v).trans <|
    (exists_bound_norm_iterate_diagCLE_iff _ _ zero_ne_one (by norm_num) (by norm_num) v).trans
      mem_axisKer.symm

/-- **The unstable subspace of `diag(2, 1/2)` is the first axis**, for every hyperbolic splitting
of the fixed point `0`. -/
theorem unstable_diagTwoHalf : S.unstable x = axisKer 1 := by
  ext v
  rw [diagTwoHalf.mem_unstable_iff_exists_bound_norm_iterate S (by simp [MapsTo]), diagCLE_symm]
  exact (exists_bound_norm_iterate_diagCLE_iff _ _ one_ne_zero (by norm_num) (by norm_num) v).trans
    mem_axisKer.symm

/-- The diagonal vector `(1, 1)` of `ℝ²`. -/
abbrev oneOne : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

/-- **The diagonal vector has unbounded forward orbit** under `diag(2, 1/2)`. -/
theorem not_bddAbove_norm_iterate_diagTwoHalf_oneOne :
    ¬ BddAbove (range fun n : ℕ ↦ ‖(⇑diagTwoHalf)^[n] oneOne‖) := by
  rintro ⟨B, hB⟩
  have := (exists_bound_norm_iterate_diagCLE_iff _ _ zero_ne_one (by norm_num) (by norm_num)
    oneOne).1 ⟨B, fun n ↦ hB (mem_range_self n)⟩
  simp at this

/-- **The diagonal vector is not stable** for a hyperbolic splitting of `diag(2, 1/2)` at `0`. -/
theorem oneOne_notMem_stable_diagTwoHalf : oneOne ∉ S.stable x := by
  rw [stable_diagTwoHalf]
  exact fun h ↦ by simpa using (mem_axisKer (x := oneOne)).1 h

/-- **The diagonal vector is not unstable** for a hyperbolic splitting of `diag(2, 1/2)` at `0`. -/
theorem oneOne_notMem_unstable_diagTwoHalf : oneOne ∉ S.unstable x := by
  rw [unstable_diagTwoHalf]
  exact fun h ↦ by simpa using (mem_axisKer (x := oneOne)).1 h

end TauCeti.Examples
