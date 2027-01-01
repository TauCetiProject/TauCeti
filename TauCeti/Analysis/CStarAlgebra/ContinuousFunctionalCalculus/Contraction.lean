/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.Analysis.Complex.Basic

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

Without a unit or an order, a contraction `a` still has a self-adjoint `c` with
`(1 + c) ^ 2 = 1 - a⋆a`, written as `c ^ 2 + 2 c + a⋆a = 0`
(`CStarAlgebra.exists_isSelfAdjoint_mul_self_add`). Conversely such a relation, exactly
(`CStarAlgebra.norm_sq_le_one_add_norm`) or approximately
(`CStarAlgebra.norm_sq_le_one_add_norm_defects`), bounds the norm.
-/

public section

open scoped CStarAlgebra

/-- For a contraction `a` there is a self-adjoint `c` with `(1 + c) ^ 2 = 1 - a⋆a`, written
without a unit. -/
theorem CStarAlgebra.exists_isSelfAdjoint_mul_self_add {A : Type*} [NonUnitalCStarAlgebra A] (a : A)
    (ha : ‖a‖ ≤ 1) : ∃ c : A, IsSelfAdjoint c ∧ c * c + c + c + star a * a = 0 := by
  have hsa : IsSelfAdjoint (star a * a) := .star_mul_self a
  have hle : ∀ x ∈ quasispectrum ℝ (star a * a), 0 ≤ 1 - x := fun x hx ↦ by
    have h := quasispectrum.norm_le_norm_of_mem hx
    rw [CStarRing.norm_star_mul_self] at h
    have h1 := mul_le_mul ha ha (norm_nonneg a) zero_le_one
    rw [one_mul] at h1
    have := (Real.le_norm_self x).trans (h.trans h1)
    linarith
  set f : ℝ → ℝ := fun x ↦ √(1 - x) - 1 with hf_def
  have _hf : Continuous f := by fun_prop
  have _hf0 : f 0 = 0 := by simp [hf_def]
  refine ⟨cfcₙ f (star a * a), cfcₙ_predicate f _, ?_⟩
  have h : cfcₙ (fun x ↦ f x * f x + f x + f x + x) (star a * a) = 0 := by
    refine (cfcₙ_congr fun x hx ↦ ?_).trans (cfcₙ_const_zero ℝ _)
    have := Real.mul_self_sqrt (hle x hx)
    simp only [hf_def]
    linear_combination this
  rwa [cfcₙ_add .., cfcₙ_add .., cfcₙ_add .., cfcₙ_mul .., cfcₙ_id' ℝ (star a * a)] at h

/-- If `x⋆x + (h ^ 2 + 2 h) = e` with `h` self-adjoint, that is `x⋆x + (1 + h) ^ 2 = 1 + e` in
the unitization, then `‖x‖ ^ 2 ≤ 1 + ‖e‖`. -/
theorem CStarAlgebra.norm_sq_le_one_add_norm {B : Type*} [NonUnitalCStarAlgebra B] {x h e : B}
    (hh : IsSelfAdjoint h) (he : star x * x + (h * h + h + h) = e) : ‖x‖ ^ 2 ≤ 1 + ‖e‖ := by
  let _ := CStarAlgebra.spectralOrder (Unitization ℂ B)
  have _ := CStarAlgebra.spectralOrderedRing (Unitization ℂ B)
  set y : Unitization ℂ B := 1 + (h : Unitization ℂ B) with hy
  have hys : star y = y := by
    rw [hy, star_add, star_one, ← Unitization.inr_star, hh.star_eq]
  have key : ((star x * x : B) : Unitization ℂ B) + y * y = 1 + (e : Unitization ℂ B) := by
    rw [← he, hy]
    simp only [Unitization.inr_add, Unitization.inr_mul]
    noncomm_ring
  have hy0 : 0 ≤ y * y := by simpa only [hys] using star_mul_self_nonneg y
  have hle : ((star x * x : B) : Unitization ℂ B) ≤ 1 + (e : Unitization ℂ B) :=
    key ▸ le_add_of_nonneg_right hy0
  have h0 : 0 ≤ ((star x * x : B) : Unitization ℂ B) := by
    rw [Unitization.inr_mul, Unitization.inr_star]
    exact star_mul_self_nonneg _
  calc ‖x‖ ^ 2 = ‖((star x * x : B) : Unitization ℂ B)‖ := by
        rw [Unitization.norm_inr, CStarRing.norm_star_mul_self, sq]
    _ ≤ ‖1 + (e : Unitization ℂ B)‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle h0
    _ ≤ 1 + ‖e‖ := (norm_add_le _ _).trans_eq (by rw [norm_one, Unitization.norm_inr])

/-- An approximate form of `norm_sq_le_one_add_norm`: `‖x‖ ^ 2` is at most `1` up to the defects
of `x'` from `x⋆`, of `u` from being self-adjoint, and of the relation
`u ^ 2 + 2 u + x' x = 0`. With `x = φ a`, `x' = φ a⋆` and `u = φ c` for an approximately
multiplicative `φ` and `(1 + c) ^ 2 = 1 - a⋆a`, this makes `φ` approximately contractive. -/
theorem CStarAlgebra.norm_sq_le_one_add_norm_defects {B : Type*} [NonUnitalCStarAlgebra B]
    (x x' u : B) :
    ‖x‖ ^ 2 ≤ 1 + ‖u * u + u + u + x' * x‖ + ‖x' - star x‖ * ‖x‖ +
      ‖(2⁻¹ : ℝ) • (u - star u)‖ ^ 2 := by
  set w := u * u + u + u + x' * x with hw
  set d := x' - star x with hd
  set k := (2⁻¹ : ℝ) • (u - star u) with hk
  set h := (2⁻¹ : ℝ) • (u + star u) with hh
  have hsa : IsSelfAdjoint h := (IsSelfAdjoint.all _).smul (IsSelfAdjoint.add_star_self u)
  have he : star x * x + (h * h + h + h) =
      (2⁻¹ : ℝ) • (w + star w - (d * x + star (d * x))) - k * k := by
    have hx' : x' = star x + d := by rw [hd]; abel
    rw [hw, hk, hh, hx']
    simp only [star_add, star_mul, star_star, smul_mul_assoc, mul_smul_comm,
      add_mul, mul_add, sub_mul, mul_sub]
    module
  have hkk : ‖k * k‖ ≤ ‖k‖ ^ 2 := (norm_mul_le k k).trans_eq (sq _).symm
  have hbound : ‖(2⁻¹ : ℝ) • (w + star w - (d * x + star (d * x)))‖ ≤ ‖w‖ + ‖d‖ * ‖x‖ := by
    have hre : (2⁻¹ : ℝ) • (w + star w - (d * x + star (d * x))) =
        (realPart (w - d * x) : B) := by
      rw [realPart_apply_coe, star_sub]
      congr 1
      abel
    have h1 : ‖(realPart (w - d * x) : B)‖ ≤ ‖w - d * x‖ := by
      simpa using! realPart.norm_le (w - d * x)
    have h2 := norm_sub_le w (d * x)
    have h3 := norm_mul_le d x
    rw [hre]
    linarith
  have := CStarAlgebra.norm_sq_le_one_add_norm hsa he
  have := norm_sub_le ((2⁻¹ : ℝ) • (w + star w - (d * x + star (d * x)))) (k * k)
  linarith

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
