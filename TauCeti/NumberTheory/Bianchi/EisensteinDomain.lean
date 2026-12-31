/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Volume
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.LogSine
public import TauCeti.Analysis.SpecialFunctions.Integrals.MulInvOneSubSq
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The fundamental domain of the Eisenstein Bianchi group

Let `K = ℚ(ω)` be a cubic cyclotomic field and `ι : K →+* ℂ` a complex embedding, so that
`PSL₂(O_K)` is the Eisenstein (Bianchi) group acting on hyperbolic three-space
`ℍ³ = UpperHalfSpace ℂ`.  This file constructs the **Eisenstein floor**, the rhombus
`0 ≤ x ≤ 1/2`, `0 ≤ x + √3 y ≤ 1` in `ℂ`, and the **Eisenstein domain** above it on or outside
the unit hemisphere, `|w|² + t² ≥ 1`, and proves that the domain has hyperbolic volume
`√3 · L(2, χ₋₃) / 8`.

It is the analogue of `TauCeti.NumberTheory.Bianchi.GaussianDomain` for the Gaussian field.

## Main declarations

* `TauCeti.UpperHalfSpace.eisensteinFloor`, `eisensteinDomain`: the floor and the domain.
* `TauCeti.UpperHalfSpace.volume_eisensteinDomain`: the volume is `√3 · lchi3 / 8`.

## References

* J. Elstrodt, F. Grunewald and J. Mennicke, *Groups acting on hyperbolic space*, Springer
  Monographs in Mathematics, 1998, Chapter 7.
* J. Milnor, *Hyperbolic geometry: the first 150 years*, Bull. Amer. Math. Soc. (N.S.) 6 (1982),
  9–24.
-/

public section

open Complex MeasureTheory NumberField Set
open scoped Pointwise Real

namespace TauCeti.UpperHalfSpace

/-! ### The floor and the domain -/

/-- The *Eisenstein floor*: the rhombus `0 ≤ x ≤ 1/2`, `0 ≤ x + √3 y ≤ 1` in `ℂ`, of area
`1 / (2 √3)`. -/
def eisensteinFloor : Set ℂ :=
  {w | 0 ≤ w.re ∧ w.re ≤ 1 / 2 ∧ 0 ≤ w.re + Real.sqrt 3 * w.im ∧
    w.re + Real.sqrt 3 * w.im ≤ 1}

@[simp]
theorem mem_eisensteinFloor {w : ℂ} :
    w ∈ eisensteinFloor ↔ 0 ≤ w.re ∧ w.re ≤ 1 / 2 ∧
      0 ≤ w.re + Real.sqrt 3 * w.im ∧ w.re + Real.sqrt 3 * w.im ≤ 1 :=
  Iff.rfl

/-- The Eisenstein floor is closed. -/
theorem isClosed_eisensteinFloor : IsClosed eisensteinFloor := by
  have h1 : Continuous fun w : ℂ ↦ w.re := continuous_re
  have h2 : Continuous fun w : ℂ ↦ w.im := continuous_im
  have h3 : Continuous fun w : ℂ ↦ w.re + Real.sqrt 3 * w.im :=
    h1.add (continuous_const.mul h2)
  exact (isClosed_le continuous_const h1).inter
    ((isClosed_le h1 continuous_const).inter
      ((isClosed_le continuous_const h3).inter (isClosed_le h3 continuous_const)))

/-- The Eisenstein floor is measurable. -/
theorem measurableSet_eisensteinFloor : MeasurableSet eisensteinFloor :=
  isClosed_eisensteinFloor.measurableSet

/-- The Eisenstein floor lies in the closed disc of radius `1 / √3` about `0`. -/
theorem sq_norm_le_of_mem_eisensteinFloor {w : ℂ} (hw : w ∈ eisensteinFloor) :
    ‖w‖ ^ 2 ≤ 1 / 3 := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := mem_eisensteinFloor.mp hw
  set x := w.re with hxdef
  set y := w.im with hydef
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hyu : y ≤ (1 - x) / Real.sqrt 3 := by
    rw [le_div_iff₀ h3]
    nlinarith
  have hyl : -x / Real.sqrt 3 ≤ y := by
    rw [div_le_iff₀ h3]
    nlinarith
  have hxle : x / Real.sqrt 3 ≤ (1 - x) / Real.sqrt 3 := by
    exact div_le_div_of_nonneg_right (by linarith) h3.le
  have hxle' : -((1 - x) / Real.sqrt 3) ≤ -x / Real.sqrt 3 := by
    have h := neg_le_neg hxle
    simpa [neg_div] using h
  have hyl' : -((1 - x) / Real.sqrt 3) ≤ y := le_trans hxle' hyl
  have hyabs : |y| ≤ (1 - x) / Real.sqrt 3 := by
    exact abs_le.mpr ⟨hyl', hyu⟩
  have hy2 : y ^ 2 ≤ ((1 - x) / Real.sqrt 3) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hyabs 2
  have hsquare : ((1 - x) / Real.sqrt 3) ^ 2 = (1 - x) ^ 2 / 3 := by
    field_simp [ne_of_gt h3]
    rw [h3sq]
  have hprod : 0 ≤ x * (1 / 2 - x) := mul_nonneg hx0 (by linarith)
  rw [Complex.sq_norm, normSq_apply]
  rw [← hxdef, ← hydef]
  nlinarith [hy2, hsquare, hprod, h3sq]

/-- The *Eisenstein domain*: the points `(w, t)` of `ℍ³` over the Eisenstein floor on or outside
the unit hemisphere, `|w|² + t² ≥ 1`. -/
def eisensteinDomain : Set (UpperHalfSpace ℂ) :=
  {p | (p : WithLp 2 (ℂ × ℝ)).fst ∈ eisensteinFloor ∧
    1 ≤ ‖(p : WithLp 2 (ℂ × ℝ)).fst‖ ^ 2 + height p ^ 2}

@[simp]
theorem mem_eisensteinDomain {p : UpperHalfSpace ℂ} :
    p ∈ eisensteinDomain ↔ (p : WithLp 2 (ℂ × ℝ)).fst ∈ eisensteinFloor ∧
      1 ≤ ‖(p : WithLp 2 (ℂ × ℝ)).fst‖ ^ 2 + height p ^ 2 :=
  Iff.rfl

/-- The Eisenstein domain is closed. -/
theorem isClosed_eisensteinDomain : IsClosed eisensteinDomain := by
  have hw : Continuous fun p : UpperHalfSpace ℂ ↦ (p : WithLp 2 (ℂ × ℝ)).fst :=
    (WithLp.continuous_fst 2 ℂ ℝ).comp UpperHalfSpace.continuous_coe
  exact (isClosed_eisensteinFloor.preimage hw).inter
    (isClosed_le continuous_const (((continuous_norm.comp hw).pow 2).add
      (continuous_height.pow 2)))

/-- The Eisenstein domain is measurable. -/
theorem measurableSet_eisensteinDomain : MeasurableSet eisensteinDomain :=
  isClosed_eisensteinDomain.measurableSet

/-- Every point of the Eisenstein domain has height squared at least `2/3`. -/
theorem two_thirds_le_height_sq_of_mem_eisensteinDomain {p : UpperHalfSpace ℂ}
    (hp : p ∈ eisensteinDomain) : 2 / 3 ≤ height p ^ 2 := by
  obtain ⟨hw, h⟩ := mem_eisensteinDomain.mp hp
  linarith [sq_norm_le_of_mem_eisensteinFloor hw]

/-- The Eisenstein domain has finite hyperbolic volume. -/
theorem volume_eisensteinDomain_lt_top : volume eisensteinDomain < ⊤ := by
  have hsub : eisensteinDomain ⊆ {p : UpperHalfSpace ℂ |
      (p : WithLp 2 (ℂ × ℝ)).fst ∈ Icc 0 (1 / 2) ×ℂ
        Icc (-(1 / (2 * Real.sqrt 3))) (1 / Real.sqrt 3) ∧ 1 / 2 ≤ height p} := by
    intro p hp
    set w : ℂ := (p : WithLp 2 (ℂ × ℝ)).fst with _hwdef
    have hwmem : w ∈ eisensteinFloor := by simpa [w] using (mem_eisensteinDomain.mp hp).1
    obtain ⟨hx0, hx1, hy0, hy1⟩ := mem_eisensteinFloor.mp hwmem
    have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hylow : -(1 / (2 * Real.sqrt 3)) ≤ w.im := by
      have _hge : 0 ≤ w.re + Real.sqrt 3 * w.im := hy0
      have _hxle : w.re ≤ 1 / 2 := hx1
      have h1 : -w.re / Real.sqrt 3 ≤ w.im := by
        rw [div_le_iff₀ h3]
        nlinarith
      have h2 : -(1 / 2) / Real.sqrt 3 ≤ -w.re / Real.sqrt 3 := by
        exact div_le_div_of_nonneg_right (by linarith) h3.le
      have h3' : -(1 / (2 * Real.sqrt 3)) = -(1 / 2) / Real.sqrt 3 := by
        field_simp [ne_of_gt h3]
      linarith
    have hyhigh : w.im ≤ 1 / Real.sqrt 3 := by
      have _hx0' : 0 ≤ w.re := hx0
      have : Real.sqrt 3 * w.im ≤ 1 := by linarith
      rw [le_div_iff₀ h3]
      simpa [mul_comm] using this
    refine ⟨?_, by
      nlinarith [height_pos p, two_thirds_le_height_sq_of_mem_eisensteinDomain hp]⟩
    have hmem : w ∈ Icc 0 (1 / 2) ×ℂ Icc (-(1 / (2 * Real.sqrt 3))) (1 / Real.sqrt 3) :=
      mem_reProdIm.mpr ⟨⟨hx0, hx1⟩, ⟨hylow, hyhigh⟩⟩
    simpa [w] using hmem
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [volume_setOf_fst_mem_reProdIm_and_le_height (by norm_num)]
  finiteness

/-! ### The volume of the Eisenstein domain -/

section Volume

/-- `max (cos θ) (cos (π/3 - θ))`.  Over the Eisenstein floor the ray from `0` in direction `θ`
leaves the floor at radius `1 / (2 * eisensteinFloorGauge θ)`. -/
private noncomputable def eisensteinFloorGauge (θ : ℝ) : ℝ :=
  max (Real.cos θ) (Real.cos (π / 3 - θ))

private theorem continuous_eisensteinFloorGauge : Continuous eisensteinFloorGauge := by
  unfold eisensteinFloorGauge
  fun_prop

private theorem trig_eisenstein (θ : ℝ) :
    Real.cos θ + Real.sqrt 3 * Real.sin θ = 2 * Real.cos (π / 3 - θ) := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  nlinarith [h3]

private theorem sqrt3_le_two_mul_eisensteinFloorGauge {θ : ℝ} (hθ : θ ∈ Icc (-π / 6) (π / 2)) :
    Real.sqrt 3 ≤ 2 * eisensteinFloorGauge θ := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcos6 : Real.cos (π / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hg : Real.sqrt 3 / 2 ≤ eisensteinFloorGauge θ := by
    unfold eisensteinFloorGauge
    rw [← hcos6]
    by_cases hθ6 : θ ≤ π / 6
    · have hθabs : |θ| ≤ π / 6 := abs_le.mpr ⟨by linarith [hθ.1], hθ6⟩
      have hcos : Real.cos (π / 6) ≤ Real.cos |θ| := by
        have h0 : (0 : ℝ) ≤ |θ| := abs_nonneg _
        have h1 : π / 6 ≤ π := by linarith [Real.pi_pos]
        simpa using (Real.cos_le_cos_of_nonneg_of_le_pi (x := |θ|) (y := π / 6) h0 h1
          (by simpa using hθabs))
      have : Real.cos θ = Real.cos |θ| := by
        rcases le_total 0 θ with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, Real.cos_neg]
      rw [← this] at hcos
      exact hcos.trans (le_max_left _ _)
    · have hphi : |π / 3 - θ| ≤ π / 6 := by
        rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
      have hcos : Real.cos (π / 6) ≤ Real.cos |π / 3 - θ| := by
        have h0 : (0 : ℝ) ≤ |π / 3 - θ| := abs_nonneg _
        have h1 : π / 6 ≤ π := by linarith [Real.pi_pos]
        simpa using (Real.cos_le_cos_of_nonneg_of_le_pi (x := |π / 3 - θ|) (y := π / 6) h0 h1
          (by simpa using hphi))
      have : Real.cos (π / 3 - θ) = Real.cos |π / 3 - θ| := by
        rcases le_total 0 (π / 3 - θ) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, Real.cos_neg]
      rw [← this] at hcos
      exact hcos.trans (le_max_right _ _)
  linarith [h3, hg, hcos6]

private theorem eisensteinFloorGauge_pos {θ : ℝ} (hθ : θ ∈ Icc (-π / 6) (π / 2)) :
    0 < eisensteinFloorGauge θ := by
  have h := sqrt3_le_two_mul_eisensteinFloorGauge hθ
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- The Eisenstein floor in polar coordinates: for `-π/6 ≤ θ ≤ π/2`, the point `r e^{iθ}`
lies on the floor exactly when `r ≤ 1 / (2 max (cos θ) (cos (π/3 - θ)))`. -/
private theorem polarCoord_symm_mem_eisensteinFloor_iff {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Icc (-π / 6) (π / 2)) :
    Complex.polarCoord.symm (r, θ) ∈ eisensteinFloor ↔
      r ≤ (2 * eisensteinFloorGauge θ)⁻¹ := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hx_eq : (Complex.polarCoord.symm (r, θ)).re = r * Real.cos θ := by
    simp only [Complex.polarCoord_symm_apply, mul_re, ofReal_re, add_re, ofReal_im, add_im,
      mul_im, I_re, I_im, mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_add]
  have hy_eq : (Complex.polarCoord.symm (r, θ)).im = r * Real.sin θ := by
    simp only [Complex.polarCoord_symm_apply, mul_im, ofReal_re, add_re, ofReal_im, add_im,
      I_re, I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]
  have htrig : r * Real.cos θ + Real.sqrt 3 * (r * Real.sin θ) =
      r * (2 * Real.cos (π / 3 - θ)) := by
    rw [← trig_eisenstein]; ring
  have hcos6 : Real.cos (π / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hsin6 : Real.sin (π / 6) = 1 / 2 := Real.sin_pi_div_six
  rcases eq_or_lt_of_le hθ.1 with hleft | hleft
  · -- left boundary `θ = -π/6`
    subst θ
    have hcos_neg : Real.cos (-π / 6) = Real.sqrt 3 / 2 := by
      rw [show -π / 6 = -(π / 6) by ring, Real.cos_neg, hcos6]
    have hg : eisensteinFloorGauge (-π / 6) = Real.sqrt 3 / 2 := by
      unfold eisensteinFloorGauge
      rw [show π / 3 - (-π / 6) = π / 2 by ring, Real.cos_pi_div_two,
        max_eq_left (by rw [hcos_neg]; positivity), hcos_neg]
    rw [mem_eisensteinFloor, hx_eq, hy_eq, hg]
    simp only [show -π / 6 = -(π / 6) by ring, Real.cos_neg, Real.sin_neg, hcos6, hsin6]
    have hR : (2 * (Real.sqrt 3 / 2))⁻¹ = 1 / Real.sqrt 3 := by
      field_simp [ne_of_gt h3]
    rw [hR]
    constructor
    · rintro ⟨_, hxle, _, _⟩
      rw [le_div_iff₀ h3]
      nlinarith
    · intro hRle
      have hR' : r * Real.sqrt 3 ≤ 1 := by
        rw [le_div_iff₀ h3] at hRle
        exact hRle
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  rcases eq_or_lt_of_le hθ.2 with hright | hright
  · -- right boundary `θ = π/2`
    subst θ
    have hcos_neg : Real.cos (-(π / 6)) = Real.sqrt 3 / 2 := by
      rw [Real.cos_neg, hcos6]
    have hg : eisensteinFloorGauge (π / 2) = Real.sqrt 3 / 2 := by
      unfold eisensteinFloorGauge
      rw [Real.cos_pi_div_two, show π / 3 - π / 2 = -(π / 6) by ring, hcos_neg,
        max_eq_right (by positivity)]
    rw [mem_eisensteinFloor, hx_eq, hy_eq, hg]
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, zero_add]
    have hR : (2 * (Real.sqrt 3 / 2))⁻¹ = 1 / Real.sqrt 3 := by
      field_simp [ne_of_gt h3]
    rw [hR]
    constructor
    · rintro ⟨_, _, _, hxy⟩
      rw [le_div_iff₀ h3]
      nlinarith
    · intro hRle
      have hR' : r * Real.sqrt 3 ≤ 1 := by
        rw [le_div_iff₀ h3] at hRle
        exact hRle
      refine ⟨le_rfl, by norm_num, by positivity, ?_⟩
      nlinarith
  -- interior: `-π/6 < θ < π/2`
  have hcos1 : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hleft, Real.pi_pos], by linarith [hright, Real.pi_pos]⟩
  have hcos2 : 0 < Real.cos (π / 3 - θ) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [hleft, hright, Real.pi_pos]
  have hx0 : 0 ≤ r * Real.cos θ := mul_nonneg hr.le hcos1.le
  have hxy0 : 0 ≤ r * Real.cos θ + Real.sqrt 3 * (r * Real.sin θ) := by
    rw [htrig]
    exact mul_nonneg hr.le (mul_nonneg (by norm_num) hcos2.le)
  have hxle_iff : r * Real.cos θ ≤ 1 / 2 ↔ r ≤ (2 * Real.cos θ)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.cos θ)]
    constructor <;> intro h <;> nlinarith
  have hxy_iff : r * Real.cos θ + Real.sqrt 3 * (r * Real.sin θ) ≤ 1 ↔
      r ≤ (2 * Real.cos (π / 3 - θ))⁻¹ := by
    rw [htrig, inv_eq_one_div,
      le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.cos (π / 3 - θ))]
  have hle_both : r ≤ (2 * eisensteinFloorGauge θ)⁻¹ ↔
      r ≤ (2 * Real.cos θ)⁻¹ ∧ r ≤ (2 * Real.cos (π / 3 - θ))⁻¹ := by
    unfold eisensteinFloorGauge
    rcases le_total (Real.cos θ) (Real.cos (π / 3 - θ)) with hle | hle
    · rw [max_eq_right hle]
      constructor
      · intro hr'
        have h' : (2 * Real.cos (π / 3 - θ))⁻¹ ≤ (2 * Real.cos θ)⁻¹ := by
          rw [inv_eq_one_div, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        exact ⟨le_trans hr' h', hr'⟩
      · rintro ⟨_, h2⟩; exact h2
    · rw [max_eq_left hle]
      constructor
      · intro hr'
        have h' : (2 * Real.cos θ)⁻¹ ≤ (2 * Real.cos (π / 3 - θ))⁻¹ := by
          rw [inv_eq_one_div, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        exact ⟨hr', le_trans hr' h'⟩
      · rintro ⟨h1, _⟩; exact h1
  rw [mem_eisensteinFloor, hx_eq, hy_eq]
  constructor
  · rintro ⟨_, hxle, _, hxy⟩
    exact hle_both.mpr ⟨hxle_iff.mp hxle, hxy_iff.mp hxy⟩
  · intro hR
    exact ⟨hx0, hxle_iff.mpr (hle_both.mp hR).1, hxy0, hxy_iff.mpr (hle_both.mp hR).2⟩

/-- For angles outside `[-π/6, π/2]` the ray meets no point of the Eisenstein floor. -/
private theorem not_mem_eisensteinFloor_of_angle {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-π) π)
    (hθout : θ ∉ Icc (-π / 6) (π / 2)) :
    Complex.polarCoord.symm (r, θ) ∉ eisensteinFloor := by
  intro hmem
  obtain ⟨hx0, hx1, hxy0, hxy1⟩ := mem_eisensteinFloor.mp hmem
  have hx_eq : (Complex.polarCoord.symm (r, θ)).re = r * Real.cos θ := by
    simp only [Complex.polarCoord_symm_apply, mul_re, ofReal_re, add_re, ofReal_im, add_im,
      mul_im, I_re, I_im, mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_add]
  have hy_eq : (Complex.polarCoord.symm (r, θ)).im = r * Real.sin θ := by
    simp only [Complex.polarCoord_symm_apply, mul_im, ofReal_re, add_re, ofReal_im, add_im,
      I_re, I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]
  rw [hx_eq] at hx0
  rw [hx_eq, hy_eq] at hxy0
  have hsum : r * Real.cos θ + Real.sqrt 3 * (r * Real.sin θ) =
      r * (2 * Real.cos (π / 3 - θ)) := by
    rw [← trig_eisenstein]; ring
  rw [hsum] at hxy0
  have _h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : θ < -π / 6 ∨ π / 2 < θ := by
    by_contra h
    push Not at h
    exact hθout ⟨by linarith [h.1], by linarith [h.2]⟩
  rcases hlt with hleft | hright
  · by_cases hmid : θ < -π / 2
    · have hcos : Real.cos θ < 0 := by
        have h1 : π / 2 < -θ := by linarith
        have h2 : -θ < π + π / 2 := by linarith [hθ.1, Real.pi_pos]
        have := Real.cos_neg_of_pi_div_two_lt_of_lt h1 h2
        have heq : Real.cos (-θ) = Real.cos θ := Real.cos_neg θ
        rw [heq] at this
        exact this
      have : r * Real.cos θ < 0 := mul_neg_of_pos_of_neg hr hcos
      linarith
    · have hphi : π / 2 < π / 3 - θ := by linarith
      have hphi2 : π / 3 - θ < π + π / 2 := by linarith [hθ.1, Real.pi_pos]
      have hcos : Real.cos (π / 3 - θ) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hphi hphi2
      have : r * (2 * Real.cos (π / 3 - θ)) < 0 :=
        mul_neg_of_pos_of_neg hr (mul_neg_of_pos_of_neg (by norm_num) hcos)
      linarith
  · have hcos : Real.cos θ < 0 := by
      have h2 : θ < π + π / 2 := by linarith [hθ.2, Real.pi_pos]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt hright h2
    have : r * Real.cos θ < 0 := mul_neg_of_pos_of_neg hr hcos
    linarith

/-- The integral of `1 / (2 (1 - |w|²))` over the Eisenstein floor, in polar coordinates. -/
private theorem lintegral_eisensteinFloor :
    ∫⁻ w in eisensteinFloor, ENNReal.ofReal ((1 - ‖w‖ ^ 2)⁻¹ / 2) =
      ∫⁻ θ in Icc (-π / 6) (π / 2),
        ENNReal.ofReal (-Real.log (1 - (4 * eisensteinFloorGauge θ ^ 2)⁻¹) / 4) := by
  have hmeas : Measurable fun w : ℂ ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2)⁻¹ / 2) := by fun_prop
  have hsymm : Continuous fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p := by
    simp only [Complex.polarCoord_symm_apply]; fun_prop
  rw [← lintegral_indicator measurableSet_eisensteinFloor, ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
      eisensteinFloor.indicator (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2)⁻¹ / 2))
        (Complex.polarCoord.symm p)) ((measurable_fst.ennreal_ofReal.smul
      ((hmeas.indicator measurableSet_eisensteinFloor).comp hsymm.measurable)).aemeasurable)]
  -- Rewrite the outer integral over `(-π, π)` as an integral over `[-π/6, π/2]`.
  have hIcc_sub : Icc (-π / 6) (π / 2) ⊆ Ioo (-π) π := by
    intro θ hθ
    exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  let g : ℝ → ENNReal := fun θ ↦
    ENNReal.ofReal (-Real.log (1 - (4 * eisensteinFloorGauge θ ^ 2)⁻¹) / 4)
  have hcongr : (∫⁻ θ in Ioo (-π) π,
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r •
        eisensteinFloor.indicator (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2)⁻¹ / 2))
          (Complex.polarCoord.symm (r, θ))) = ∫⁻ θ in Icc (-π / 6) (π / 2), g θ := by
    have hpoint : ∀ θ ∈ Ioo (-π) π,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r •
          eisensteinFloor.indicator (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2)⁻¹ / 2))
            (Complex.polarCoord.symm (r, θ))) =
          (Icc (-π / 6) (π / 2)).indicator g θ := by
      intro θ hθ
      by_cases hin : θ ∈ Icc (-π / 6) (π / 2)
      · rw [indicator_of_mem hin]
        have hgpos := eisensteinFloorGauge_pos hin
        have hgap := sqrt3_le_two_mul_eisensteinFloorGauge hin
        set R := (2 * eisensteinFloorGauge θ)⁻¹ with hRdef
        have hR₀ : 0 ≤ R := by positivity
        have hR₁ : R < 1 := by
          rw [hRdef, inv_lt_one₀ (by positivity)]
          nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),
            Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3), hgap]
        -- On this ray the floor is `(0, R]`.
        have hfloor : ∀ r ∈ Ioi (0 : ℝ),
            Complex.polarCoord.symm (r, θ) ∈ eisensteinFloor ↔ r ≤ R := by
          intro r hr
          exact polarCoord_symm_mem_eisensteinFloor_iff hr hin
        have hcongr_int : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r •
            eisensteinFloor.indicator (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2)⁻¹ / 2))
              (Complex.polarCoord.symm (r, θ))) =
            ∫⁻ r in Ioi (0 : ℝ), (Iic R).indicator
              (fun r ↦ ENNReal.ofReal (r * ((1 - r ^ 2)⁻¹ / 2))) r := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          by_cases hrR : r ≤ R
          · have hf : Complex.polarCoord.symm (r, θ) ∈ eisensteinFloor := (hfloor r hr).mpr hrR
            rw [indicator_of_mem hf, indicator_of_mem (mem_Iic.mpr hrR),
              Complex.norm_polarCoord_symm, abs_of_pos hr, smul_eq_mul,
              ← ENNReal.ofReal_mul hr.le]
          · have hnot : Complex.polarCoord.symm (r, θ) ∉ eisensteinFloor :=
              fun hmem ↦ hrR ((hfloor r hr).mp hmem)
            rw [indicator_of_notMem hnot, indicator_of_notMem (by simpa using hrR), smul_zero]
        rw [hcongr_int, setLIntegral_indicator measurableSet_Iic, Iic_inter_Ioi,
          lintegral_Ioc_ofReal_mul_inv_one_sub_sq_div_two hR₀ hR₁, hRdef, inv_pow, mul_pow]
        norm_num
        congr 1
        ring_nf
      · rw [indicator_of_notMem hin]
        refine (setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_).trans lintegral_zero
        have hnot : Complex.polarCoord.symm (r, θ) ∉ eisensteinFloor :=
          not_mem_eisensteinFloor_of_angle hr (by simpa using hθ) (by simpa using hin)
        rw [indicator_of_notMem hnot, smul_zero]
    calc (∫⁻ θ in Ioo (-π) π, _) = ∫⁻ θ in Ioo (-π) π, (Icc (-π / 6) (π / 2)).indicator g θ :=
          setLIntegral_congr_fun measurableSet_Ioo hpoint
      _ = ∫⁻ θ in (Icc (-π / 6) (π / 2)) ∩ Ioo (-π) π, g θ :=
          setLIntegral_indicator measurableSet_Icc g
      _ = ∫⁻ θ in Icc (-π / 6) (π / 2), g θ := by
          rw [inter_eq_left.mpr hIcc_sub]
  rw [hcongr]

private theorem continuousOn_log_one_sub_inv_four_mul_eisensteinFloorGauge :
    ContinuousOn (fun θ ↦ Real.log (1 - (4 * eisensteinFloorGauge θ ^ 2)⁻¹))
      (Icc (-π / 6) (π / 2)) := by
  refine ContinuousOn.log (continuousOn_const.sub (ContinuousOn.inv₀
    (continuous_const.mul (continuous_eisensteinFloorGauge.pow 2)).continuousOn
      fun θ hθ ↦ ?_)) fun θ hθ ↦ ?_
  · have hgap := sqrt3_le_two_mul_eisensteinFloorGauge hθ
    have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hgpos : 0 < eisensteinFloorGauge θ := by nlinarith
    exact (mul_pos (show (0 : ℝ) < 4 by norm_num) (pow_pos hgpos 2)).ne'
  · have hgap := sqrt3_le_two_mul_eisensteinFloorGauge hθ
    have h3sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hg2 : (Real.sqrt 3) ^ 2 ≤ (2 * eisensteinFloorGauge θ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgap 2
    have : 1 ≤ 4 * eisensteinFloorGauge θ ^ 2 := by nlinarith
    have hlt : (4 * eisensteinFloorGauge θ ^ 2)⁻¹ < 1 :=
      (inv_lt_one₀ (by positivity : (0:ℝ) < 4 * eisensteinFloorGauge θ ^ 2)).mpr (by nlinarith)
    linarith

/-- On `[-π/6, π/6]` the gauge is `cos θ`. -/
private theorem eisensteinFloorGauge_eq_cos {θ : ℝ} (hθ : θ ∈ Icc (-π / 6) (π / 6)) :
    eisensteinFloorGauge θ = Real.cos θ := by
  unfold eisensteinFloorGauge
  rw [max_eq_left]
  have _hx : |θ| ≤ π / 6 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
  have hy0 : 0 ≤ π / 3 - θ := by linarith [hθ.2, Real.pi_pos]
  have hy1 : π / 3 - θ ≤ π := by linarith [hθ.1, Real.pi_pos]
  have hxy : |θ| ≤ π / 3 - θ := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h]; linarith [hθ.2]
    · rw [abs_of_nonpos h]; linarith
  have hcos : Real.cos (π / 3 - θ) ≤ Real.cos |θ| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos, hy1]) hxy
  have hcosθ : Real.cos |θ| = Real.cos θ := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  linarith [hcos, hcosθ]

/-- The angular integral over the Eisenstein floor is four copies of the integral over
`[0, π/6]`, where the gauge is `cos θ`. -/
private theorem integral_log_one_sub_inv_four_mul_eisensteinFloorGauge :
    ∫ θ in (-π / 6)..(π / 2), Real.log (1 - (4 * eisensteinFloorGauge θ ^ 2)⁻¹) =
      4 * ∫ θ in (0 : ℝ)..(π / 6), Real.log (1 - (4 * Real.cos θ ^ 2)⁻¹) := by
  set L := fun θ ↦ Real.log (1 - (4 * eisensteinFloorGauge θ ^ 2)⁻¹)
  have hπ := Real.pi_pos
  have hint : ∀ a b, a ∈ Icc (-π / 6) (π / 2) → b ∈ Icc (-π / 6) (π / 2) →
      IntervalIntegrable L volume a b := fun a b ha hb =>
    (continuousOn_log_one_sub_inv_four_mul_eisensteinFloorGauge.mono
      (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hsym : ∀ θ, L (π / 3 - θ) = L θ := fun θ => by
    simp only [L, eisensteinFloorGauge, show π / 3 - (π / 3 - θ) = θ by ring, max_comm]
  have hsplit : ∫ θ in (-π / 6)..(π / 2), L θ =
      (∫ θ in (-π / 6)..(π / 6), L θ) + (∫ θ in (π / 6)..(π / 2), L θ) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hint (-π / 6) (π / 6) ⟨le_rfl, by linarith [hπ]⟩ ⟨by linarith [hπ], by linarith [hπ]⟩)
      (hint (π / 6) (π / 2) ⟨by linarith [hπ], by linarith [hπ]⟩ ⟨by linarith [hπ], le_rfl⟩)).symm
  have hright : ∫ θ in (π / 6)..(π / 2), L θ = ∫ θ in (-π / 6)..(π / 6), L θ := by
    have h := intervalIntegral.integral_comp_sub_left L (a := π / 6) (b := π / 2) (π / 3)
    simp only [show π / 3 - π / 2 = -(π / 6) by ring, show π / 3 - π / 6 = π / 6 by ring,
      show -(π / 6) = -π / 6 by ring] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun θ _ => (hsym θ).symm
  have hleft : ∫ θ in (-π / 6)..(π / 6), L θ = 2 * ∫ θ in (0 : ℝ)..(π / 6), L θ := by
    rw [← (intervalIntegral.integral_add_adjacent_intervals
      (hint (-π / 6) 0 ⟨by linarith [hπ], by linarith [hπ]⟩ ⟨by linarith [hπ], by linarith [hπ]⟩)
      (hint 0 (π / 6) ⟨by linarith [hπ], by linarith [hπ]⟩ ⟨by linarith [hπ], by linarith [hπ]⟩))]
    have h := intervalIntegral.integral_comp_sub_left L (a := 0) (b := π / 6) (0 : ℝ)
    simp only [sub_zero, zero_sub, show (0 : ℝ) - π / 6 = -π / 6 by ring] at h
    rw [← h]
    have heven : ∫ θ in (0 : ℝ)..(π / 6), L (-θ) = ∫ θ in (0 : ℝ)..(π / 6), L θ := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 6)] at hθ
      have hθ' : θ ∈ Icc (-π / 6) (π / 6) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hneg : -θ ∈ Icc (-π / 6) (π / 6) := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      simp only [L, eisensteinFloorGauge_eq_cos hneg, eisensteinFloorGauge_eq_cos hθ',
        Real.cos_neg]
    rw [heven, ← add_halves (∫ θ in (0 : ℝ)..(π / 6), L θ)]
    ring
  have hcosint : ∫ θ in (0 : ℝ)..(π / 6), L θ =
      ∫ θ in (0 : ℝ)..(π / 6), Real.log (1 - (4 * Real.cos θ ^ 2)⁻¹) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 6)] at hθ
    have hθ' : θ ∈ Icc (-π / 6) (π / 6) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    simp only [L, eisensteinFloorGauge_eq_cos hθ']
  rw [hsplit, hright, hleft, hcosint]
  ring

/-- **The volume of the Eisenstein domain** is `√3 · L(2, χ₋₃) / 8`. -/
theorem volume_eisensteinDomain :
    volume eisensteinDomain = ENNReal.ofReal (Real.sqrt 3 * lchi3 / 8) := by
  rw [eisensteinDomain, volume_setOf_fst_mem_and_one_le_sq_norm_add_height_sq
    measurableSet_eisensteinFloor fun w hw => (sq_lt_one_iff₀ (norm_nonneg w)).1
      (by linarith [sq_norm_le_of_mem_eisensteinFloor hw]), lintegral_eisensteinFloor]
  have hnonneg : ∀ θ ∈ Icc (-π / 6) (π / 2),
      0 ≤ -Real.log (1 - (4 * eisensteinFloorGauge θ ^ 2)⁻¹) / 4 := fun θ hθ => by
    have hgap := sqrt3_le_two_mul_eisensteinFloorGauge hθ
    have h3sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hg2 : (Real.sqrt 3) ^ 2 ≤ (2 * eisensteinFloorGauge θ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgap 2
    have hle : (4 * eisensteinFloorGauge θ ^ 2)⁻¹ ≤ 1 := by
      have : 1 ≤ 4 * eisensteinFloorGauge θ ^ 2 := by nlinarith
      exact (inv_le_one₀ (by positivity : (0:ℝ) < 4 * eisensteinFloorGauge θ ^ 2)).mpr this
    have hinvnonneg : 0 ≤ (4 * eisensteinFloorGauge θ ^ 2)⁻¹ := by positivity
    have hlog : Real.log (1 - (4 * eisensteinFloorGauge θ ^ 2)⁻¹) ≤ 0 :=
      Real.log_nonpos (by linarith) (by linarith)
    linarith
  have hint : IntegrableOn
      (fun θ ↦ -Real.log (1 - (4 * eisensteinFloorGauge θ ^ 2)⁻¹) / 4) (Icc (-π / 6) (π / 2)) :=
    (continuousOn_log_one_sub_inv_four_mul_eisensteinFloorGauge.neg.div_const 4).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall hnonneg)),
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π / 6 ≤ π / 2),
    intervalIntegral.integral_div, intervalIntegral.integral_neg,
    integral_log_one_sub_inv_four_mul_eisensteinFloorGauge,
    Polylog.integral_log_one_sub_inv_four_mul_cos_sq_zero_pi_div_six]
  congr 1
  ring

end Volume

end TauCeti.UpperHalfSpace
