/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Basic
public import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Ring.Idempotent.Basic

/-!
# Determinants of operators built from an idempotent

For an idempotent `e`, the operator `1 + c e` acts by `1 + c` on its range and by `1` on
its kernel. Its determinant is therefore `(1 + c) ^ dim (range e)`.
When the powers of `1 + c` are pairwise distinct (for instance when `1 + c` is a positive real
number other than `1`), this determinant recovers the rank of the projection.

For `T` commuting with `e`, the operator `e * T + 1 - e` acts as `T` on the range of `e` and as the
identity on its kernel, so its determinant is the determinant of `T` restricted to the range of
`e`. It is multiplicative in `T` (`LinearMap.det_mul_mul_add_one_sub`), a unit for invertible `T`
(`LinearMap.isUnit_det_mul_add_one_sub`), and scales by `c ^ dim (range e)` when `T` is scaled by
`c` (`LinearMap.det_mul_smul_add_one_sub`). When `dim M + 1 = 2 dim (range e)`, its square
therefore scales by `c ^ (dim M + 1)` (`LinearMap.det_mul_smul_add_one_sub_sq`), one power more
than `det T`, so the only nonzero multiple `c • T` of an operator with `det (e * T + 1 - e) ≠ 0`
that can satisfy `det (c • T) = det (e * (c • T) + 1 - e) ^ 2` is the one with
`c = det T / det (e * T + 1 - e) ^ 2` (`LinearMap.eq_det_div_of_det_smul_eq_sq`).
This is the parity-determinant normalization of the finite Weil representation, with `e` the
projector onto the even functions; see Neuhauser, *An explicit construction of the metaplectic
representation over a finite field*, Theorem 4.3.
-/

public section

namespace LinearMap

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {e : Module.End R M}

/-- For an idempotent `e` commuting with `T`, the determinant of `e * T + 1 - e`, which is the
determinant of `T` on the range of `e`, is multiplicative. -/
theorem det_mul_mul_add_one_sub (he : IsIdempotentElem e) {T : Module.End R M}
    (hT : Commute e T) (S : Module.End R M) :
    (e * (T * S) + 1 - e).det = (e * T + 1 - e).det * (e * S + 1 - e).det := by
  rw [← map_mul, he.mul_add_one_sub_mul_mul_add_one_sub hT]

/-- For an idempotent `e` commuting with an invertible `T`, the determinant of `e * T + 1 - e` is
a unit. -/
theorem isUnit_det_mul_add_one_sub (he : IsIdempotentElem e) {T : Module.End R M}
    (hT : IsUnit T) (hc : Commute e T) : IsUnit (e * T + 1 - e).det :=
  (he.isUnit_mul_add_one_sub hT hc).map LinearMap.det

end CommRing

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- The determinant of a scalar perturbation of an idempotent depends only on its rank. -/
@[simp]
theorem det_one_add_smul_of_isIdempotentElem {e : Module.End K M}
    (he : IsIdempotentElem e) (c : K) :
    (1 + c • e).det = (1 + c) ^ Module.finrank K (range e) := by
  have hfactor : e = (range e).subtype ∘ₗ e.rangeRestrict :=
    e.subtype_comp_rangeRestrict.symm
  have hrestrict : e.rangeRestrict ∘ₗ (range e).subtype = 1 := by
    ext x
    -- The subtype and range-restriction coercions evaluate to `e x` and `x` after extensionality.
    exact (LinearMap.IsIdempotentElem.isProj_range e he).map_id x x.property
  calc
    (1 + c • e).det = (1 + e.rangeRestrict ∘ₗ (c • (range e).subtype)).det := by
      conv_lhs => rw [hfactor, ← LinearMap.smul_comp]
      exact det_one_add_comp_comm _ _
    _ = (1 + c) ^ Module.finrank K (range e) := by
      have hscalar : (1 : Module.End K (range e)) + c • 1 = (1 + c) • 1 := by
        rw [add_smul, one_smul]
      rw [LinearMap.comp_smul, hrestrict, hscalar, det_smul, map_one, mul_one]

variable {e : Module.End K M}

/-- Scaling `T` by `c` scales the determinant of `e * T + 1 - e` by `c` to the rank of the
idempotent `e`. -/
theorem det_mul_smul_add_one_sub (he : IsIdempotentElem e) (c : K) (T : Module.End K M) :
    (e * (c • T) + 1 - e).det = c ^ Module.finrank K (range e) * (e * T + 1 - e).det := by
  have hc : Commute e (c • 1 : Module.End K M) := (Commute.one_right e).smul_right c
  have hscalar : e * (c • 1) + 1 - e = 1 + (c - 1) • e := by
    rw [mul_smul_comm, mul_one, sub_smul, one_smul]
    abel
  rw [← smul_one_mul c T, det_mul_mul_add_one_sub he hc, hscalar,
    det_one_add_smul_of_isIdempotentElem he, add_sub_cancel]

omit [FiniteDimensional K M] in
/-- When `dim M + 1 = 2 dim (range e)`, scaling `T` by `c` scales the square of the determinant of
`e * T + 1 - e` by `c ^ dim M * c`, one more power of `c` than the determinant of `T` picks up. -/
theorem det_mul_smul_add_one_sub_sq (he : IsIdempotentElem e)
    (hdim : Module.finrank K M + 1 = 2 * Module.finrank K (range e)) (c : K)
    (T : Module.End K M) :
    (e * (c • T) + 1 - e).det ^ 2 = c ^ Module.finrank K M * c * (e * T + 1 - e).det ^ 2 := by
  have : FiniteDimensional K M := Module.finite_of_finrank_pos (by omega)
  rw [det_mul_smul_add_one_sub he, mul_pow, ← pow_mul, mul_comm _ 2, ← hdim, pow_succ]

omit [FiniteDimensional K M] in
/-- **The parity-determinant normalization scalar.** Let `e` be an idempotent whose rank `r`
satisfies `dim M + 1 = 2 r`, and suppose `det (e * T + 1 - e) ≠ 0`. If the nonzero multiple
`c • T` satisfies `det (c • T) = det (e * (c • T) + 1 - e) ^ 2`, then
`c = det T / det (e * T + 1 - e) ^ 2`: the two sides scale by `c ^ dim M` and
`c ^ (2 r) = c ^ (dim M + 1)`. -/
theorem eq_det_div_of_det_smul_eq_sq (he : IsIdempotentElem e)
    (hdim : Module.finrank K M + 1 = 2 * Module.finrank K (range e)) {T : Module.End K M}
    (hD : (e * T + 1 - e).det ≠ 0) {c : K} (hc : c ≠ 0)
    (hcT : (c • T).det = (e * (c • T) + 1 - e).det ^ 2) :
    c = T.det / (e * T + 1 - e).det ^ 2 := by
  rw [det_smul, det_mul_smul_add_one_sub_sq he hdim, mul_assoc] at hcT
  exact eq_div_of_mul_eq (pow_ne_zero 2 hD) (mul_left_cancel₀ (pow_ne_zero _ hc) hcT).symm

end LinearMap
