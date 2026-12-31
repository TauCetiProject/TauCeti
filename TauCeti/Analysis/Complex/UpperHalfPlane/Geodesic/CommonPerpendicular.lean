/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Semicircle.Between
import TauCeti.Analysis.Complex.Inner
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine.FixedPointVieta

/-!
# Common perpendicular to the imaginary axis and a semicircle

For `0 < a * b`, the imaginary axis and the geodesic with ideal endpoints `a`, `b` have a common
perpendicular whose foot on the imaginary axis has height `Real.sqrt (a * b)`.
The two feet have distinct real parts, so every common perpendicular is semicircular. The right
angle at the axis forces its center to be zero. At the second foot, the geodesic velocities are
perpendicular exactly when the Euclidean radii are perpendicular, which fixes the axis foot height.

If a real invertible matrix `A` fixes both finite ideal endpoints and its off-diagonal entries
have opposite signs, the realized foot height is `Real.sqrt (-A 0 1 / A 1 0)`.

## Main declarations

* `TauCeti.UpperHalfPlane.geodesicPerpendicularAt_one_iff_circleCenter_eq_zero` characterizes
  perpendicularity to the imaginary axis at a point on a semicircular geodesic.
* `TauCeti.UpperHalfPlane.exists_commonPerpendicular_imaginaryAxis` constructs the common
  perpendicular and its two feet.
* `TauCeti.UpperHalfPlane.im_eq_sqrt_mul_of_commonPerpendicular_imaginaryAxis` gives the height of
  any such foot on the imaginary axis.
* `TauCeti.UpperHalfPlane.exists_commonPerpendicular_imaginaryAxis_im_eq_matrix_iff`
  characterizes the realized heights in terms of matrix entries.

## References

* Imayoshi and Taniguchi, *An Introduction to Teichmüller Spaces*, Chapter 3, §3.2.
* The gpt-lean-low-dimensional-topology authors give the circle calculation for the foot height.
  [VerticalCommonPerpendicularFoot.lean][foot], [Apache License, Version 2.0][license].
* The gpt-lean-low-dimensional-topology authors give the common foot height in matrix entries.
  [HyperbolicCommonFootParameter.lean][matrix-foot], [Apache License, Version 2.0][license].

[foot]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Hyperbolic/Geodesic/VerticalCommonPerpendicularFoot.lean#L18-L64
[matrix-foot]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/HyperbolicCommonFootParameter.lean#L32-L91
[license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE
-/

public section

open UpperHalfPlane
open scoped MatrixGroups OnePoint

namespace TauCeti.UpperHalfPlane

/-- A geodesic through `p` on the imaginary axis is perpendicular to the axis there exactly
when its center is zero. The geodesic is semicircular because it also passes through `q`
with `p.re ≠ q.re`. -/
theorem geodesicPerpendicularAt_one_iff_circleCenter_eq_zero {g : PSL(2, ℝ)} {p q : ℍ}
    (hpre : p.re = 0) (hp : p ∈ Set.range (geodesicLine g))
    (hq : q ∈ Set.range (geodesicLine g)) (hpq : p.re ≠ q.re) :
    GeodesicPerpendicularAt 1 g p ↔ circleCenter p q = 0 := by
  obtain ⟨s, hs⟩ : p ∈ Set.range (geodesicLine 1) := by rwa [range_geodesicLine_one]
  obtain ⟨t, ht⟩ := hp
  obtain ⟨μ, hμ, hv⟩ := exists_velocity_eq_smul_I_mul_sub_circleCenter ht hq hpq
  rw [geodesicPerpendicularAt_iff_inner_eq_zero hs ht, velocity_one,
    mul_comm Complex.I (Real.exp s : ℂ), ← Complex.real_smul, hv, real_inner_smul_left,
    real_inner_smul_right, Complex.inner_mul_left_of_norm_eq_one Complex.norm_I]
  simp [Complex.sub_re, UpperHalfPlane.coe_re, hpre, hμ, Real.exp_ne_zero]

/-- For a semicircle centered at zero, the right angle with the `a`, `b` semicircle is equivalent
to the radius vectors having real inner product zero. -/
private theorem geodesicPerpendicularAt_iff_normSq_eq {n g : PSL(2, ℝ)}
    {a b : ℝ} (ha : g • ((0 : ℝ) : OnePoint ℝ) = a) (hb : g • (∞ : OnePoint ℝ) = b)
    {p q : ℍ} (hp : p ∈ Set.range (geodesicLine n)) (hqn : q ∈ Set.range (geodesicLine n))
    (hqg : q ∈ Set.range (geodesicLine g)) (hpq : p.re ≠ q.re) (hc : circleCenter p q = 0) :
    GeodesicPerpendicularAt n g q ↔ Complex.normSq (q : ℂ) = (a + b) / 2 * q.re := by
  obtain ⟨s, hs⟩ := hqn
  obtain ⟨t, ht⟩ := hqg
  obtain ⟨μ, hμ, hv⟩ := exists_velocity_eq_smul_I_mul_sub_circleCenter hs hp hpq.symm
  obtain ⟨ν, hν, hw⟩ := exists_velocity_eq_smul_I_mul_sub_add_div_two ha hb ht
  rw [geodesicPerpendicularAt_iff_inner_eq_zero hs ht, hv, hw, circleCenter_comm p q, hc,
    Complex.ofReal_zero, sub_zero, real_inner_smul_left, real_inner_smul_right,
    Complex.inner_mul_mul_of_norm_eq_one Complex.norm_I]
  simp only [mul_eq_zero, or_iff_right hμ, or_iff_right hν]
  have hinner (z : ℂ) (c : ℝ) : inner ℝ z (z - c) = Complex.normSq z - c * z.re := by
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, Complex.normSq_apply]
    ring
  rw [hinner, UpperHalfPlane.coe_re, sub_eq_zero]

/-- The real coordinate `x` of the second foot is nonzero and gives positive height on the
radius-`r` semicircle. Its product with the center `c` of the given semicircle is `r ^ 2`. -/
private theorem commonPerpendicular_imaginaryAxis_foot_re {a b r : ℝ}
    (hab : a ≠ b) (hr : 0 < r) (hr_sq : r ^ 2 = a * b) :
    r ^ 2 / ((a + b) / 2) ≠ 0 ∧
      0 < r ^ 2 - (r ^ 2 / ((a + b) / 2)) ^ 2 ∧
      (a + b) / 2 * (r ^ 2 / ((a + b) / 2)) = r ^ 2 := by
  let c := (a + b) / 2
  let x := r ^ 2 / c
  have hrc : r < |c| := (sq_lt_sq₀ hr.le (abs_nonneg c)).1 (by
    rw [hr_sq, sq_abs]
    dsimp only [c]
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.2 hab)])
  have hc : c ≠ 0 := abs_pos.1 (hr.trans hrc)
  have hx : x ≠ 0 := div_ne_zero (pow_ne_zero _ hr.ne') hc
  have hxr : |x| < r := by
    dsimp only [x]
    rw [abs_div, abs_of_nonneg (sq_nonneg r), div_lt_iff₀ (hr.trans hrc), pow_two]
    exact mul_lt_mul_of_pos_left hrc hr
  have hy : 0 < r ^ 2 - x ^ 2 := by
    rw [← sq_abs x]
    exact sub_pos.2 ((sq_lt_sq₀ (abs_nonneg x) hr.le).2 hxr)
  exact ⟨hx, hy, mul_div_cancel₀ _ hc⟩

/-- The imaginary axis and the geodesic from `a` to `b`, for `0 < a * b`, admit a common
perpendicular whose axis foot has height `√(a * b)`. -/
theorem exists_commonPerpendicular_imaginaryAxis {a b : ℝ} {g : PSL(2, ℝ)}
    (hprod : 0 < a * b)
    (hg₀ : g • ((0 : ℝ) : OnePoint ℝ) = a) (hg₁ : g • (∞ : OnePoint ℝ) = b) :
    ∃ (n : PSL(2, ℝ)) (p q : ℍ), GeodesicPerpendicularAt 1 n p ∧
      GeodesicPerpendicularAt n g q ∧ p.im = Real.sqrt (a * b) := by
  have hab : a ≠ b := by
    rintro rfl
    exact OnePoint.coe_ne_infty 0 (smul_left_cancel g (hg₀.trans hg₁.symm))
  let r := Real.sqrt (a * b)
  let c := (a + b) / 2
  let x := r ^ 2 / c
  have hr : 0 < r := Real.sqrt_pos.2 hprod
  have hr_sq : r ^ 2 = a * b := Real.sq_sqrt hprod.le
  obtain ⟨hx, hy, hcx⟩ : x ≠ 0 ∧ 0 < r ^ 2 - x ^ 2 ∧ c * x = r ^ 2 :=
    commonPerpendicular_imaginaryAxis_foot_re hab hr hr_sq
  -- Build the axis foot at height r and the second foot at real coordinate x.
  let p : ℍ := UpperHalfPlane.mk ⟨0, r⟩ hr
  let q : ℍ := UpperHalfPlane.mk ⟨x, Real.sqrt (r ^ 2 - x ^ 2)⟩ (Real.sqrt_pos.2 hy)
  have hpre : p.re = 0 := UpperHalfPlane.mk_re _ _
  have hqre : q.re = x := UpperHalfPlane.mk_re _ _
  have hpq : p.re ≠ q.re := by
    rw [hpre, hqre]
    exact hx.symm
  -- Both feet lie on the semicircle of radius r centered at zero.
  have hp_norm : Complex.normSq (p : ℂ) = r ^ 2 := by
    rw [UpperHalfPlane.coe_mk, Complex.normSq_mk, zero_mul, zero_add, pow_two]
  have hq_norm : Complex.normSq (q : ℂ) = r ^ 2 := by
    rw [UpperHalfPlane.coe_mk, Complex.normSq_mk, Real.mul_self_sqrt hy.le]
    ring
  obtain ⟨n, hn₀, hn₁⟩ := OnePoint.exists_psl_smul_zero_infty_eq
    (OnePoint.coe_injective.ne (show -r ≠ r by linarith only [hr]))
  have hpn : p ∈ Set.range (geodesicLine n) :=
    (mem_range_geodesicLine_iff_normSq_eq hn₀ hn₁ p).2 (by rw [hp_norm]; ring)
  have hqn : q ∈ Set.range (geodesicLine n) :=
    (mem_range_geodesicLine_iff_normSq_eq hn₀ hn₁ q).2 (by rw [hq_norm]; ring)
  -- The second foot also lies on the geodesic from a to b.
  have hqg : q ∈ Set.range (geodesicLine g) := by
    apply (mem_range_geodesicLine_iff_normSq_eq hg₀ hg₁ q).2
    rw [hqre, hq_norm, ← hr_sq]
    dsimp only [c] at hcx
    linear_combination -2 * hcx
  -- Apply the right-angle criteria at the two feet.
  have hcenter : circleCenter p q = 0 := by
    apply circleCenter_eq_of_normSq_eq hpq
    simp only [Complex.ofReal_zero, sub_zero, hp_norm, hq_norm]
  refine ⟨n, p, q,
    (geodesicPerpendicularAt_one_iff_circleCenter_eq_zero hpre hpn hqn hpq).2 hcenter,
    (geodesicPerpendicularAt_iff_normSq_eq hg₀ hg₁ hpn hqn hqg hpq hcenter).2 ?_,
    UpperHalfPlane.mk_im _ _⟩
  rw [hq_norm, hqre]
  exact hcx.symm

/-- Every common perpendicular to the imaginary axis and the geodesic from `a` to `b`, for
`0 < a * b`, meets the axis at height `√(a * b)`. -/
theorem im_eq_sqrt_mul_of_commonPerpendicular_imaginaryAxis {a b : ℝ} {g n : PSL(2, ℝ)} {p q : ℍ}
    (hprod : 0 < a * b)
    (hg₀ : g • ((0 : ℝ) : OnePoint ℝ) = a) (hg₁ : g • (∞ : OnePoint ℝ) = b)
    (hp : GeodesicPerpendicularAt 1 n p) (hq : GeodesicPerpendicularAt n g q) :
    p.im = Real.sqrt (a * b) := by
  obtain ⟨hpaxis, hpn⟩ := hp.mem_ranges
  obtain ⟨hqn, hqg⟩ := hq.mem_ranges
  have hpre : p.re = 0 := by simpa only [range_geodesicLine_one, Set.mem_ofPred_eq] using hpaxis
  have hqcircle := (mem_range_geodesicLine_iff_normSq_eq hg₀ hg₁ q).1 hqg
  have hpq : p.re ≠ q.re := by
    intro heq
    rw [← heq, hpre, mul_zero, zero_sub] at hqcircle
    linarith only [hqcircle, Complex.normSq_nonneg (q : ℂ), hprod]
  have hc := (geodesicPerpendicularAt_one_iff_circleCenter_eq_zero hpre hpn hqn hpq).1 hp
  have hqr := (geodesicPerpendicularAt_iff_normSq_eq hg₀ hg₁ hpn hqn hqg hpq hc).1 hq
  have hq_norm : Complex.normSq (q : ℂ) = a * b := by linear_combination 2 * hqr - hqcircle
  have hp_norm : Complex.normSq (p : ℂ) = a * b := by
    simpa only [hc, Complex.ofReal_zero, sub_zero, hq_norm] using (normSq_sub_circleCenter hpq).symm
  have hp_sq : a * b = p.im ^ 2 := by
    rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hpre,
      zero_mul, zero_add] at hp_norm
    rw [pow_two, hp_norm]
  rw [hp_sq, Real.sqrt_sq_eq_abs, abs_of_pos p.im_pos]

/-- If `A` fixes the two finite ideal endpoints of `geodesicLine g` and has off-diagonal
entries of opposite signs, a common perpendicular with imaginary-axis foot height `h`
exists exactly when `h = Real.sqrt (-A 0 1 / A 1 0)`. -/
theorem exists_commonPerpendicular_imaginaryAxis_im_eq_matrix_iff {g : PSL(2, ℝ)}
    {A : GL (Fin 2) ℝ} {a b h : ℝ} (hA : A 0 1 * A 1 0 < 0)
    (hg₀ : g • ((0 : ℝ) : OnePoint ℝ) = a) (hg₁ : g • (∞ : OnePoint ℝ) = b)
    (ha : A • (a : OnePoint ℝ) = a) (hb : A • (b : OnePoint ℝ) = b) :
    (∃ (n : PSL(2, ℝ)) (p q : ℍ), GeodesicPerpendicularAt 1 n p ∧
      GeodesicPerpendicularAt n g q ∧ p.im = h) ↔ h = Real.sqrt (-A 0 1 / A 1 0) := by
  have hab : a ≠ b := by
    rintro rfl
    exact OnePoint.coe_ne_infty 0 (smul_left_cancel g (hg₀.trans hg₁.symm))
  have hratio := (A.add_mul_eq_of_smul_eq_self (right_ne_zero_of_mul hA.ne) hab ha hb).2
  have hprod : 0 < a * b := by
    rwa [hratio, neg_div, neg_pos, div_neg_iff, ← mul_neg_iff]
  rw [← hratio]
  constructor
  · rintro ⟨n, p, q, hp, hq, rfl⟩
    exact im_eq_sqrt_mul_of_commonPerpendicular_imaginaryAxis hprod hg₀ hg₁ hp hq
  · rintro rfl
    exact exists_commonPerpendicular_imaginaryAxis hprod hg₀ hg₁

end TauCeti.UpperHalfPlane
