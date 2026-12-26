/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Normed.Module.ModulusOfContinuity
public import TauCeti.Analysis.Approximation.PositiveOperators.Basic

/-!
# Quantitative Korovkin estimate

`PositiveLinearMap.abs_apply_sub_le` bounds the pointwise approximation error on an interval
using the modulus of continuity and the images of the constant and squared distance functions.
This is an estimate of the type of O. Shisha and B. Mond (1968).

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer, 1993, Chapter 1, §3, pp. 8–10.
-/

public section

open Set

/-- **The quantitative Korovkin estimate**: for a positive linear map `L` of `C([a, b], ℝ)`, every
`δ > 0` and every `x ∈ [a, b]`,
`|L f x - f x| ≤ |f x| |L 1 x - 1| + (L 1 x + δ⁻² L((· - x)²) x) ω(f, δ)`. -/
theorem PositiveLinearMap.abs_apply_sub_le {a b : ℝ} (L : C(Icc a b, ℝ) →ₚ[ℝ] C(Icc a b, ℝ))
    (f : C(Icc a b, ℝ)) {δ : ℝ} (hδ : 0 < δ) (x : Icc a b) :
    |L f x - f x| ≤ |f x| * |L 1 x - 1| +
      (L 1 x + δ⁻¹ ^ 2 * L ⟨fun t ↦ ((t : ℝ) - x) ^ 2, by fun_prop⟩ x) *
        TauCeti.modulusOfContinuity f δ := by
  set q : C(Icc a b, ℝ) := ⟨fun t ↦ ((t : ℝ) - x) ^ 2, by fun_prop⟩
  set ω : ℝ := TauCeti.modulusOfContinuity f δ
  have hle (t : Icc a b) : |(f - f x • 1) t| ≤ ω + (δ⁻¹ ^ 2 * ω) * q t := by
    have h := TauCeti.dist_le_one_add_sq_mul_modulusOfContinuity (convex_Icc a b) f hδ t x
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, div_pow, sq_abs] at h
    simpa [q, ω, add_mul, div_eq_mul_inv, inv_pow, mul_assoc, mul_comm, mul_left_comm] using h
  have h' : |L f x - f x * L 1 x| ≤ (L 1 x + δ⁻¹ ^ 2 * L q x) * ω := by
    simpa [map_sub, map_smul, add_mul, mul_add, mul_assoc, mul_comm, mul_left_comm] using
      L.abs_apply_le_add_mul hle x
  calc |L f x - f x| = |f x * (L 1 x - 1) + (L f x - f x * L 1 x)| := by ring_nf
    _ ≤ |f x * (L 1 x - 1)| + |L f x - f x * L 1 x| := abs_add_le _ _
    _ ≤ |f x| * |L 1 x - 1| + (L 1 x + δ⁻¹ ^ 2 * L q x) * ω := by
        rw [abs_mul]
        gcongr
