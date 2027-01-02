/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

/-!
# Least upper bounds which are projections

Let `p` be a least upper bound, of norm at most `1`, of a sequence of nonnegative elements `e n` of
a C⋆-algebra. If `e (n + 1)` acts as a unit on `e n`, in the sense that
`e n * e (n + 1) * e n = e n * e n`, then `p` is a projection
(`IsLUB.isStarProjection_of_mul_mul_eq`). This applies to an increasing sequence of projections, and
to continuous functions of a selfadjoint element that increase to the indicator function of an open
set, each of them equal to `1` where the preceding one is not `0`.
-/

public section

open Set

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- If a least upper bound `p` of nonnegative elements `e n` has norm at most `1`, and
`e n * e (n + 1) * e n = e n * e n` for all `n`, then `p` is a projection. -/
theorem IsLUB.isStarProjection_of_mul_mul_eq {e : ℕ → A} {p : A} (hp : IsLUB (range e) p)
    (he0 : ∀ n, 0 ≤ e n) (hp1 : ‖p‖ ≤ 1)
    (he : ∀ n, e n * e (n + 1) * e n = e n * e n) : IsStarProjection p := by
  have hep (n) : e n ≤ p := hp.1 ⟨n, rfl⟩
  have hp0 : 0 ≤ p := (he0 0).trans (hep 0)
  have hesa (n) : star (e n) = e n := (he0 n).isSelfAdjoint.star_eq
  have hpsa : star p = p := hp0.isSelfAdjoint.star_eq
  have hpp : p * p ≤ p := CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one hp0 hp1
  -- `p` acts as a unit on every `e m`, because `e (m + 1) ≤ p` does.
  have hpe (m) : p * e m = e m := by
    have h : star (e m : Unitization ℂ A) * (1 - e (m + 1)) * e m = 0 := by
      rw [← Unitization.inr_star, hesa, mul_sub, sub_mul, mul_one, sub_eq_zero]
      exact_mod_cast congrArg (Unitization.inr (R := ℂ)) (he m).symm
    have h' := CStarAlgebra.norm_sub_mul_self_le_of_inr (e m) (he0 (m + 1)) (hep (m + 1)) hp1
      (c := 0) le_rfl (by simp [h])
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h')).symm
  refine ⟨le_antisymm hpp (hp.2 (forall_mem_range.2 fun m ↦ ?_)), hp0.isSelfAdjoint⟩
  have hep' : e m * p = e m := by simpa [hesa, hpsa] using congrArg star (hpe m)
  calc e m = star p * e m * p := by rw [hpsa, hpe, hep']
    _ ≤ ‖e m‖ • (star p * p) := CStarAlgebra.star_left_conjugate_le_norm_smul p (e m)
    _ ≤ star p * p := smul_le_of_le_one_left (star_mul_self_nonneg p)
      ((CStarAlgebra.norm_le_norm_of_le_of_nonneg (hep m) (he0 m)).trans hp1)
    _ = p * p := by rw [hpsa]
