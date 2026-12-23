/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Angle
import TauCeti.Analysis.Complex.Inner
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Semicircle.Tangent

/-!
# Common perpendicular to the imaginary axis and a semicircle

For `0 < a * b`, the imaginary axis and the geodesic with ideal endpoints `a`, `b` have a common
perpendicular given by the semicircle with center `0` and radius `Real.sqrt (a * b)`.
The two feet have distinct real parts, so every common perpendicular is semicircular. The right
angle at the axis forces its center to be zero. At the second foot, the geodesic velocities are
perpendicular exactly when the Euclidean radii are perpendicular, which fixes the axis foot height.

## Main declarations

* `TauCeti.UpperHalfPlane.GeodesicPerpendicularAt` expresses a right angle at a common point of
  two complete geodesics. It is symmetric and invariant under the action of `PSL(2, ℝ)`, and either
  geodesic can be reversed or shifted along its line.
* `TauCeti.UpperHalfPlane.exists_commonPerpendicular_imaginaryAxis` constructs the common
  perpendicular and its two feet.
* `TauCeti.UpperHalfPlane.im_eq_sqrt_mul_of_commonPerpendicular_imaginaryAxis` gives the height of
  any such foot on the imaginary axis.

## References

* Imayoshi and Taniguchi, *An Introduction to Teichmüller Spaces*, Chapter 3, §3.2.
* The gpt-lean-low-dimensional-topology authors give the circle calculation for the foot height.
  [VerticalCommonPerpendicularFoot.lean][foot], [Apache License, Version 2.0][license].

[foot]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Hyperbolic/Geodesic/VerticalCommonPerpendicularFoot.lean#L18-L64
[license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE
-/

public section

open UpperHalfPlane
open scoped MatrixGroups OnePoint

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation)

/-- Two complete geodesics meet perpendicularly at `p` if their angle is `π / 2` after each
geodesic is reparametrized to start at `p`. -/
def GeodesicPerpendicularAt (g h : PSL(2, ℝ)) (p : ℍ) : Prop :=
  ∃ s t : ℝ, geodesicLine g s = p ∧ geodesicLine h t = p ∧
    geodesicAngle (g * ↑(dilation s)) (h * ↑(dilation t)) = Real.pi / 2

/-- At a common point of the two geodesics, perpendicularity is equivalent to the vanishing of
the real inner product of their velocities. -/
theorem geodesicPerpendicularAt_iff_inner_eq_zero {g h : PSL(2, ℝ)} {p : ℍ} {s t : ℝ}
    (hs : geodesicLine g s = p) (ht : geodesicLine h t = p) :
    GeodesicPerpendicularAt g h p ↔ inner ℝ (velocity g s) (velocity h t) = 0 := by
  simp only [GeodesicPerpendicularAt, geodesicAngle_def, velocity_mul_dilation, add_zero,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  constructor
  · rintro ⟨s', t', hs', ht', huv⟩
    rwa [geodesicLine_injective g (hs'.trans hs.symm),
      geodesicLine_injective h (ht'.trans ht.symm)] at huv
  · exact fun huv ↦ ⟨s, t, hs, ht, huv⟩

/-- A point where two geodesics meet perpendicularly lies on both complete lines. -/
theorem GeodesicPerpendicularAt.mem_ranges {g h : PSL(2, ℝ)} {p : ℍ}
    (hp : GeodesicPerpendicularAt g h p) :
    p ∈ Set.range (geodesicLine g) ∧ p ∈ Set.range (geodesicLine h) := by
  obtain ⟨s, t, hs, ht, -⟩ := hp
  exact ⟨⟨s, hs⟩, ⟨t, ht⟩⟩

/-- Perpendicularity at a point is symmetric in the two geodesics. -/
theorem GeodesicPerpendicularAt.symm {g h : PSL(2, ℝ)} {p : ℍ}
    (hp : GeodesicPerpendicularAt g h p) : GeodesicPerpendicularAt h g p := by
  obtain ⟨s, t, hs, ht, hangle⟩ := hp
  rw [geodesicAngle_comm] at hangle
  exact ⟨t, s, ht, hs, hangle⟩

/-- Applying the same Möbius transformation to both geodesics and their intersection preserves
perpendicularity. -/
theorem geodesicPerpendicularAt_mul_iff (k g h : PSL(2, ℝ)) (p : ℍ) :
    GeodesicPerpendicularAt (k * g) (k * h) (k • p) ↔ GeodesicPerpendicularAt g h p := by
  have translate (k : PSL(2, ℝ)) {g h : PSL(2, ℝ)} {p : ℍ}
      (hp : GeodesicPerpendicularAt g h p) :
      GeodesicPerpendicularAt (k * g) (k * h) (k • p) := by
    obtain ⟨s, t, hs, ht, hangle⟩ := hp
    have hzero : geodesicLine (g * ↑(dilation s)) 0 = geodesicLine (h * ↑(dilation t)) 0 := by
      simp only [geodesicLine_mul_dilation, add_zero, hs, ht]
    refine ⟨s, t, ?_, ?_, ?_⟩
    · rw [← smul_geodesicLine, hs]
    · rw [← smul_geodesicLine, ht]
    · rw [mul_assoc, mul_assoc, geodesicAngle_mul _ _ _ hzero, hangle]
  exact ⟨fun hp ↦ by simpa only [inv_mul_cancel_left, inv_smul_smul] using translate k⁻¹ hp,
    translate k⟩

/-- Reversing the first geodesic preserves perpendicularity at the same point. -/
theorem geodesicPerpendicularAt_mul_pslS_left_iff (g h : PSL(2, ℝ)) (p : ℍ) :
    GeodesicPerpendicularAt (g * pslS) h p ↔ GeodesicPerpendicularAt g h p := by
  have hperp (hg : p ∈ Set.range (geodesicLine (g * pslS)))
      (hh : p ∈ Set.range (geodesicLine h)) :
      GeodesicPerpendicularAt (g * pslS) h p ↔ GeodesicPerpendicularAt g h p := by
    obtain ⟨s, hs⟩ := hg
    obtain ⟨t, ht⟩ := hh
    have hs' : geodesicLine g (-s) = p := by simpa only [geodesicLine_mul_pslS] using hs
    rw [geodesicPerpendicularAt_iff_inner_eq_zero hs ht,
      geodesicPerpendicularAt_iff_inner_eq_zero hs' ht, velocity_mul_pslS, inner_neg_left,
      neg_eq_zero]
  refine ⟨fun hp ↦ (hperp hp.mem_ranges.1 hp.mem_ranges.2).1 hp, ?_⟩
  intro hp
  have hg : p ∈ Set.range (geodesicLine (g * pslS)) := by
    simpa only [range_geodesicLine_mul_pslS] using hp.mem_ranges.1
  exact (hperp hg hp.mem_ranges.2).2 hp

/-- Reversing the second geodesic preserves perpendicularity at the same point. -/
theorem geodesicPerpendicularAt_mul_pslS_right_iff (g h : PSL(2, ℝ)) (p : ℍ) :
    GeodesicPerpendicularAt g (h * pslS) p ↔ GeodesicPerpendicularAt g h p :=
  ⟨fun hp ↦ ((geodesicPerpendicularAt_mul_pslS_left_iff h g p).1 hp.symm).symm,
    fun hp ↦ ((geodesicPerpendicularAt_mul_pslS_left_iff h g p).2 hp.symm).symm⟩

/-- Shifting the parameter of the first geodesic preserves perpendicularity at the same point. -/
theorem geodesicPerpendicularAt_mul_dilation_left_iff (g h : PSL(2, ℝ)) (p : ℍ) (u : ℝ) :
    GeodesicPerpendicularAt (g * ↑(dilation u)) h p ↔ GeodesicPerpendicularAt g h p := by
  have hperp (hg : p ∈ Set.range (geodesicLine (g * ↑(dilation u))))
      (hh : p ∈ Set.range (geodesicLine h)) :
      GeodesicPerpendicularAt (g * ↑(dilation u)) h p ↔ GeodesicPerpendicularAt g h p := by
    obtain ⟨s, hs⟩ := hg
    obtain ⟨t, ht⟩ := hh
    have hs' : geodesicLine g (u + s) = p := by simpa only [geodesicLine_mul_dilation] using hs
    rw [geodesicPerpendicularAt_iff_inner_eq_zero hs ht,
      geodesicPerpendicularAt_iff_inner_eq_zero hs' ht, velocity_mul_dilation]
  refine ⟨fun hp ↦ (hperp hp.mem_ranges.1 hp.mem_ranges.2).1 hp, ?_⟩
  intro hp
  have hg : p ∈ Set.range (geodesicLine (g * ↑(dilation u))) := by
    simpa only [range_geodesicLine_mul_dilation] using hp.mem_ranges.1
  exact (hperp hg hp.mem_ranges.2).2 hp

/-- Shifting the parameter of the second geodesic preserves perpendicularity at the same point. -/
theorem geodesicPerpendicularAt_mul_dilation_right_iff (g h : PSL(2, ℝ)) (p : ℍ) (u : ℝ) :
    GeodesicPerpendicularAt g (h * ↑(dilation u)) p ↔ GeodesicPerpendicularAt g h p :=
  ⟨fun hp ↦ ((geodesicPerpendicularAt_mul_dilation_left_iff h g p u).1 hp.symm).symm,
    fun hp ↦ ((geodesicPerpendicularAt_mul_dilation_left_iff h g p u).2 hp.symm).symm⟩

/-- The imaginary axis meets a semicircular geodesic at right angles exactly when the circle
has center zero. -/
private theorem geodesicPerpendicularAt_one_iff_circleCenter_eq_zero {g : PSL(2, ℝ)} {p q : ℍ}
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
  obtain ⟨ν, hν, hw⟩ := exists_velocity_eq_smul_I_mul_sub_midpoint ha hb ht
  rw [geodesicPerpendicularAt_iff_inner_eq_zero hs ht, hv, hw, circleCenter_comm p q, hc,
    Complex.ofReal_zero, sub_zero, real_inner_smul_left, real_inner_smul_right,
    Complex.inner_mul_mul_of_norm_eq_one Complex.norm_I]
  simp only [mul_eq_zero, or_iff_right hμ, or_iff_right hν]
  have hinner : inner ℝ (q : ℂ) ((q : ℂ) - ((a + b) / 2 : ℝ)) =
      Complex.normSq (q : ℂ) - (a + b) / 2 * q.re := by
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, Complex.normSq_apply,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    ring
  rw [hinner, sub_eq_zero]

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
  have hr : 0 < r := Real.sqrt_pos.2 hprod
  have hr_sq : r ^ 2 = a * b := Real.sq_sqrt hprod.le
  let c := (a + b) / 2
  have hrc : r < |c| := (sq_lt_sq₀ hr.le (abs_nonneg c)).1 (by
    rw [hr_sq, sq_abs]
    dsimp [c]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hab)])
  have hc : c ≠ 0 := abs_pos.1 (hr.trans hrc)
  let x := r ^ 2 / c
  have hx : x ≠ 0 := div_ne_zero (pow_ne_zero _ hr.ne') hc
  have hxr : |x| < r := by
    dsimp [x]
    rw [abs_div, abs_of_nonneg (sq_nonneg r), div_lt_iff₀ (hr.trans hrc), pow_two]
    exact mul_lt_mul_of_pos_left hrc hr
  have hy : 0 < r ^ 2 - x ^ 2 := by
    rw [← sq_abs x]
    exact sub_pos.2 ((sq_lt_sq₀ (abs_nonneg x) hr.le).2 hxr)
  let p : ℍ := UpperHalfPlane.mk ⟨0, r⟩ hr
  let q : ℍ := UpperHalfPlane.mk ⟨x, Real.sqrt (r ^ 2 - x ^ 2)⟩ (Real.sqrt_pos.2 hy)
  have hpre : p.re = 0 := UpperHalfPlane.mk_re _ _
  have hqre : q.re = x := UpperHalfPlane.mk_re _ _
  have hpq : p.re ≠ q.re := by
    rw [hpre, hqre]
    exact hx.symm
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
  have hcx : c * x = r ^ 2 := mul_div_cancel₀ _ hc
  have hqg : q ∈ Set.range (geodesicLine g) := by
    apply (mem_range_geodesicLine_iff_normSq_eq hg₀ hg₁ q).2
    rw [hqre, hq_norm, ← hr_sq]
    dsimp [c] at hcx
    linear_combination -2 * hcx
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
    simpa [Complex.sq_norm, hp_norm, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hpre] using
      Complex.sq_norm_sub_sq_re (p : ℂ)
  rw [hp_sq, Real.sqrt_sq_eq_abs, abs_of_pos p.im_pos]

end TauCeti.UpperHalfPlane
