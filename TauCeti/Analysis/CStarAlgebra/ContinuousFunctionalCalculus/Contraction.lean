/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Contractions in a C⋆-algebra

Compressing a self-adjoint contraction `p` by a positive contraction `e` of a possibly nonunital
C⋆-algebra stays below `e`: `e p e ≤ e` (`CStarAlgebra.mul_mul_le_of_nonneg_of_norm_le_one`).
Conversely, compressing a self-adjoint `p` by a projection `e` stays above a multiple of `e`:
`(1 - ‖p - e‖) e ≤ e p e` (`IsStarProjection.one_sub_norm_sub_smul_le_mul_mul`).

For an element `a` of a unital C⋆-algebra, `1 - a⋆a` and `1 - aa⋆` are positive exactly when
`a` is a contraction (`CStarAlgebra.one_sub_star_mul_self_nonneg_iff`,
`CStarAlgebra.one_sub_mul_star_self_nonneg_iff`); for a self-adjoint contraction this is `1 - a²`
(`IsSelfAdjoint.one_sub_mul_self_nonneg`), so `1 - a²` has the positive square root
`√(1 - a²)`.
These are the entries of the self-adjoint unitary `[[a, √(1 - a²)], [√(1 - a²), -a]]` dilating
`a`.

With `R = 1 + a`, the defect `1 - a²` equals `R (2 - R)`. More generally, for self-adjoint
`R`, any positive `T` satisfying `T² = R (c - R)` is the real continuous functional calculus
of `x ↦ √(x (c - x))` at `R` (`IsSelfAdjoint.eq_cfc_sqrt_of_sq_eq_mul_algebraMap_sub`).
When `R` is the sum of two orthogonal projections, taking `c = 2` gives the modulus of
their difference as a function of `R`. See Rieffel and van Daele,
*A bounded operator approach to Tomita–Takesaki theory*, §3.
-/

public section

section NonUnital

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Compressing a self-adjoint contraction `p` by a positive contraction `e` gives `e p e ≤ e`. -/
theorem CStarAlgebra.mul_mul_le_of_nonneg_of_norm_le_one {e p : A} (he0 : 0 ≤ e) (he1 : ‖e‖ ≤ 1)
    (hp : IsSelfAdjoint p) (hp1 : ‖p‖ ≤ 1) : e * p * e ≤ e := by
  have h := CStarAlgebra.star_left_conjugate_le_norm_smul e p hp
  rw [he0.star_eq] at h
  exact h.trans ((smul_le_of_le_one_left he0.isSelfAdjoint.mul_self_nonneg hp1).trans
    (CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one he0 he1))

/-- Compressing a self-adjoint `p` by a projection `e` gives at least `(1 - ‖p - e‖) e`:
`(1 - ‖p - e‖) e ≤ e p e`. -/
theorem IsStarProjection.one_sub_norm_sub_smul_le_mul_mul {e p : A} (he : IsStarProjection e)
    (hp : IsSelfAdjoint p) : (1 - ‖p - e‖) • e ≤ e * p * e := by
  have h := CStarAlgebra.star_left_conjugate_le_norm_smul e (-(p - e))
    (hp.sub he.isSelfAdjoint).neg
  have hee : e * e = e := he.isIdempotentElem.eq
  rw [he.isSelfAdjoint.star_eq, norm_neg, hee, mul_neg, neg_mul] at h
  -- `e p e = e + e (p - e) e` and `-e (p - e) e ≤ ‖p - e‖ e`.
  have hepe : e * p * e = e + e * (p - e) * e := by
    rw [mul_sub, sub_mul, hee, hee, add_sub_cancel]
  rw [hepe, sub_smul, one_smul, sub_eq_add_neg]
  exact add_le_add le_rfl (neg_le.1 h)

end NonUnital

variable {A : Type*} [CStarAlgebra A]

section Order

variable [PartialOrder A] [StarOrderedRing A]

/-- The element `1 - a⋆a` is positive if and only if `a` is a contraction. -/
theorem CStarAlgebra.one_sub_star_mul_self_nonneg_iff {a : A} : 0 ≤ 1 - star a * a ↔ ‖a‖ ≤ 1 := by
  rw [sub_nonneg, ← CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg a),
    CStarRing.norm_star_mul_self, ← sq, sq_le_one_iff₀ (norm_nonneg a)]

/-- The element `1 - aa⋆` is positive if and only if `a` is a contraction. -/
theorem CStarAlgebra.one_sub_mul_star_self_nonneg_iff {a : A} : 0 ≤ 1 - a * star a ↔ ‖a‖ ≤ 1 := by
  simpa only [star_star, norm_star] using one_sub_star_mul_self_nonneg_iff (a := star a)

/-- For a contraction `a`, the element `1 - a⋆a` is positive. -/
theorem CStarAlgebra.one_sub_star_mul_self_nonneg {a : A} (ha : ‖a‖ ≤ 1) :
    0 ≤ 1 - star a * a :=
  one_sub_star_mul_self_nonneg_iff.2 ha

/-- For a contraction `a`, the element `1 - aa⋆` is positive. -/
theorem CStarAlgebra.one_sub_mul_star_self_nonneg {a : A} (ha : ‖a‖ ≤ 1) :
    0 ≤ 1 - a * star a :=
  one_sub_mul_star_self_nonneg_iff.2 ha

/-- For a self-adjoint contraction `a`, the element `1 - a²` is positive. -/
theorem IsSelfAdjoint.one_sub_mul_self_nonneg {a : A} (ha : IsSelfAdjoint a) (ha₁ : ‖a‖ ≤ 1) :
    0 ≤ 1 - a * a := by
  simpa only [ha.star_eq] using CStarAlgebra.one_sub_star_mul_self_nonneg ha₁

end Order

/-- For self-adjoint `R`, a positive square root of `R (c - R)` is given by the real
continuous functional calculus of `x ↦ √(x (c - x))` on the spectrum of `R`. -/
theorem IsSelfAdjoint.eq_cfc_sqrt_of_sq_eq_mul_algebraMap_sub {A : Type*} [Ring A]
    [PartialOrder A] [StarRing A] [StarOrderedRing A] [TopologicalSpace A] [Algebra ℝ A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [IsSemitopologicalRing A] [T2Space A]
    {R T : A} {c : ℝ} (hR : IsSelfAdjoint R) (hT : 0 ≤ T)
    (hsq : T ^ 2 = R * (algebraMap ℝ A c - R)) :
    T = cfc (fun x : ℝ ↦ √(x * (c - x))) R := by
  have h : cfc (fun x : ℝ ↦ x * (c - x)) R = T ^ 2 := by
    rw [cfc_mul .., cfc_sub .., cfc_const c R hR, cfc_id' ℝ R hR, hsq]
  refine (CFC.sqrt_sq T hT).symm.trans ?_
  rw [CFC.sqrt_eq_real_sqrt _ hT.isSelfAdjoint.sq_nonneg, cfcₙ_eq_cfc, ← h]
  exact (cfc_comp Real.sqrt (fun x ↦ x * (c - x)) R hR).symm
