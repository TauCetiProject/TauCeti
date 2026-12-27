/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.Clarkson
import TauCeti.Analysis.InnerProductSpace.Positive.Superadditive
import TauCeti.Analysis.InnerProductSpace.SingularValues.SchurHorn
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Clarkson's inequality for singular values

`LinearMap.sum_singularValues_add_rpow_add_sum_singularValues_sub_rpow_le` bounds the power
sums for `A + B` and `A - B` in terms of those for `A` and `B` for every `0 < p ≤ 2`.

## Proof

Let `eᵢ` be an eigenbasis of `A† A + B† B` with eigenvalues `mᵢ`. By the
Schur–Horn inequality `‖A ± B‖_p ^ p ≤ ∑ᵢ ‖(A ± B) eᵢ‖ ^ p`. Since
`‖(A + B) eᵢ‖ ^ 2 + ‖(A - B) eᵢ‖ ^ 2 = 2 mᵢ` by the parallelogram law, concavity of `t ^ (p / 2)`
bounds the sum over both signs by `2 ∑ᵢ mᵢ ^ (p / 2)`, and McCarthy's inequality
`tr (A† A + B† B) ^ (p / 2) ≤ tr (A† A) ^ (p / 2) + tr (B† B) ^ (p / 2)` concludes.

## References

* C. A. McCarthy, *cₚ*, Israel J. Math. **5** (1967), 249–271.
-/

public section

open Module (finrank)

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Clarkson's inequality for singular values.** For `0 < p ≤ 2`,
`∑ᵢ σᵢ(A + B) ^ p + ∑ᵢ σᵢ(A - B) ^ p ≤ 2 (∑ᵢ σᵢ(A) ^ p + ∑ᵢ σᵢ(B) ^ p)`. -/
theorem LinearMap.sum_singularValues_add_rpow_add_sum_singularValues_sub_rpow_le
    (A B : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 2) :
    ∑ i : Fin n, (A + B).singularValues i ^ p + ∑ i : Fin n, (A - B).singularValues i ^ p ≤
      2 * (∑ i : Fin n, A.singularValues i ^ p + ∑ i : Fin n, B.singularValues i ^ p) := by
  have := InnerProductSpace.toInnerProductSpaceable 𝕜 (E := F)
  have hA := A.isPositive_adjoint_comp_self
  have hB := B.isPositive_adjoint_comp_self
  set e := (hA.add hB).isSymmetric.eigenvectorBasis hn
  set m := (hA.add hB).isSymmetric.eigenvalues hn
  have hm (i : Fin n) : ‖A (e i)‖ ^ 2 + ‖B (e i)‖ ^ 2 = m i := by
    have h := (hA.add hB).isSymmetric.re_inner_apply_eigenvectorBasis hn i
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_left, map_add,
      LinearMap.adjoint_inner_left, inner_self_eq_norm_sq] using h
  have hsub := hA.sum_map_eigenvalues_add_le_sum_map_eigenvalues_add_sum_map_eigenvalues hB hn
    (Real.concaveOn_rpow (p := p / 2) (by linarith) (by linarith))
    (Real.zero_rpow (by linarith)).ge
  simp only [← A.sq_singularValues_fin hn, ← B.sq_singularValues_fin hn,
    Real.sq_rpow_div_two (LinearMap.singularValues_nonneg _ _)] at hsub
  calc _ ≤ ∑ i, ‖(A + B) (e i)‖ ^ p + ∑ i, ‖(A - B) (e i)‖ ^ p :=
        add_le_add ((A + B).sum_singularValues_rpow_le_sum_norm_apply_rpow e hn hp0.le hp)
          ((A - B).sum_singularValues_rpow_le_sum_norm_apply_rpow e hn hp0.le hp)
    _ ≤ ∑ i, 2 * m i ^ (p / 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← hm, LinearMap.add_apply, LinearMap.sub_apply]
        exact TauCeti.norm_add_rpow_add_norm_sub_rpow_le_two_mul_sq_add_sq_rpow hp0.le hp _ _
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        gcongr
