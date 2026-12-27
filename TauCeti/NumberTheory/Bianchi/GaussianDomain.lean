/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.Volume
public import TauCeti.MeasureTheory.Group.FundamentalDomain
public import TauCeti.NumberTheory.Bianchi.Basic
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.CatalanConstant
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.LogSine
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.NumberTheory.Bianchi.Height
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic

/-!
# The fundamental domain of the Picard group

Let `K = ℚ(i)`, given as a field with `IsCyclotomicExtension {4} ℚ K`, and let `ι : K →+* ℂ` be
either complex embedding, so that `bianchi K ι` is the Picard group `PSL(2, ℤ[i])` acting on
hyperbolic three-space `ℍ³ = UpperHalfSpace ℂ`. Writing points as `(w, t)` with `w = x + y i`,
the *Gaussian floor* is the half-square `|x| ≤ 1/2`, `0 ≤ y ≤ 1/2` of area `1/2`, and the
*Gaussian domain* is the region above it on or outside the unit hemisphere,
`|w|² + t² ≥ 1`. This file proves that the Gaussian domain is a fundamental domain for the
Picard group (`TauCeti.UpperHalfSpace.isFundamentalDomain_gaussianDomain`), so that the
covolume of `PSL(2, ℤ[i])` is its hyperbolic volume, and that this volume is `G / 3`, where `G` is
Catalan's constant (`TauCeti.UpperHalfSpace.volume_gaussianDomain`).

## Main declarations

* `TauCeti.UpperHalfSpace.gaussianFloor`, `TauCeti.UpperHalfSpace.gaussianDomain`: the floor in
  `ℂ` and the domain in `ℍ³`.
* `TauCeti.UpperHalfSpace.volume_gaussianDomain_lt_top`: the domain has finite volume.
* `TauCeti.UpperHalfSpace.volume_gaussianDomain`: the domain has volume `G / 3`.
* `TauCeti.UpperHalfSpace.exists_bianchi_height_smul_eq_and_fst_smul_mem_gaussianFloor`: some
  element of the Picard group moves any given point over the floor without changing its height.
* `TauCeti.UpperHalfSpace.exists_bianchi_smul_mem_gaussianDomain`: every orbit of the Picard
  group meets the Gaussian domain.
* `TauCeti.UpperHalfSpace.isFundamentalDomain_gaussianDomain`: the Gaussian domain is a
  fundamental domain for the Picard group.

## Implementation notes

The stabilizer of `∞` acts on `w` by the translations `w ↦ w + b`, `b ∈ ℤ[i]`, and by
`w ↦ -w`, the action of `diag(i, -i)`; the squares `u²` of the units `u ∈ {±1, ±i}` are `±1`.
The proof has three parts, assembled by
`MeasureTheory.IsFundamentalDomain.of_disjoint_smul_sdiff`.

* *Covering.* Each orbit has a point of maximal height
  (`TauCeti.UpperHalfSpace.exists_bianchi_smul_mem_of_horizontal`); an upper triangular element
  moves it over the floor without changing its height, and maximality puts it on or outside
  the unit hemisphere.
* *Disjointness.* If `p` and `g • p` both satisfy the defining inequalities strictly and
  `g = (a b; c d)` has `c ≠ 0`, then `g` lowers the height of `p`
  (`TauCeti.UpperHalfSpace.height_bianchiMap_smul_lt`), since the floor lies in the Voronoi cell
  of `0` for `ℤ[i]` and `|w|² ≤ 1/2` on it. Applied to `g` and to `g⁻¹` this is impossible, so
  `c = 0`, and then `g = 1`.
* *Null boundary.* The points where some inequality is an equality lie in four vertical planes
  and the unit sphere.

The volume is an integral over the floor in polar coordinates. Over a point `w` of the floor the
domain is the ray `t ≥ √(1 - |w|²)`, against which the density `t⁻³` integrates to
`1 / (2 (1 - |w|²))`. In polar coordinates `w = r e^{iθ}`, `0 ≤ θ < π`, the floor is
`r ≤ 1 / (2 max(|cos θ|, sin θ))`, and the radial integral is
`-log (1 - 1 / (4 max(|cos θ|, sin θ)²)) / 4`. The reflections `θ ↦ π - θ` and `θ ↦ π / 2 - θ`
fold `[0, π]` onto four copies of `[0, π / 4]`, where the maximum is `cos θ`, and
`∫₀^{π/4} log (1 - 1 / (4 cos² θ)) dθ = -G / 3` is
`TauCeti.Polylog.integral_log_one_sub_inv_four_mul_cos_sq_zero_pi_div_four`.

## References

* J. Elstrodt, F. Grunewald and J. Mennicke, *Groups acting on hyperbolic space*, Springer
  Monographs in Mathematics, 1998, Chapter 7.
* J. Milnor, *Hyperbolic geometry: the first 150 years*, Bull. Amer. Math. Soc. (N.S.) 6 (1982),
  9–24, for log-sine integrals as hyperbolic volumes.
-/

public section

open Complex MeasureTheory NumberField Set
open scoped MatrixGroups Pointwise Real

namespace TauCeti.UpperHalfSpace

/-! ### The floor and the domain -/

/-- The *Gaussian floor*: the half-square `|x| ≤ 1/2`, `0 ≤ y ≤ 1/2` in `ℂ`, of area `1/2`. Some
element of the Picard group moves any given point of `ℍ³` over it without changing its height
(`exists_bianchi_height_smul_eq_and_fst_smul_mem_gaussianFloor`). -/
def gaussianFloor : Set ℂ :=
  {w | |w.re| ≤ 1 / 2 ∧ 0 ≤ w.im ∧ w.im ≤ 1 / 2}

@[simp]
theorem mem_gaussianFloor {w : ℂ} :
    w ∈ gaussianFloor ↔ |w.re| ≤ 1 / 2 ∧ 0 ≤ w.im ∧ w.im ≤ 1 / 2 :=
  Iff.rfl

/-- The Gaussian floor is closed. -/
theorem isClosed_gaussianFloor : IsClosed gaussianFloor :=
  (isClosed_le (continuous_abs.comp continuous_re) continuous_const).inter
    ((isClosed_le continuous_const continuous_im).inter
      (isClosed_le continuous_im continuous_const))

/-- The Gaussian floor is measurable. -/
theorem measurableSet_gaussianFloor : MeasurableSet gaussianFloor :=
  isClosed_gaussianFloor.measurableSet

/-- The Gaussian floor lies in the closed disc of radius `1 / √2` about `0`. -/
theorem sq_norm_le_of_mem_gaussianFloor {w : ℂ} (hw : w ∈ gaussianFloor) : ‖w‖ ^ 2 ≤ 1 / 2 := by
  obtain ⟨hx, hy, hy'⟩ := mem_gaussianFloor.mp hw
  rw [Complex.sq_norm, normSq_apply]
  nlinarith [abs_le.mp hx]

/-- The *Gaussian domain*: the points `(w, t)` of `ℍ³` over the Gaussian floor on or outside the
unit hemisphere, `|w|² + t² ≥ 1`. It is a fundamental domain for the Picard group
`PSL(2, ℤ[i])` (`isFundamentalDomain_gaussianDomain`). -/
def gaussianDomain : Set (UpperHalfSpace ℂ) :=
  {p | (p : WithLp 2 (ℂ × ℝ)).fst ∈ gaussianFloor ∧
    1 ≤ ‖(p : WithLp 2 (ℂ × ℝ)).fst‖ ^ 2 + height p ^ 2}

@[simp]
theorem mem_gaussianDomain {p : UpperHalfSpace ℂ} :
    p ∈ gaussianDomain ↔ (p : WithLp 2 (ℂ × ℝ)).fst ∈ gaussianFloor ∧
      1 ≤ ‖(p : WithLp 2 (ℂ × ℝ)).fst‖ ^ 2 + height p ^ 2 :=
  Iff.rfl

/-- The Gaussian domain is closed. -/
theorem isClosed_gaussianDomain : IsClosed gaussianDomain := by
  have hw : Continuous fun p : UpperHalfSpace ℂ ↦ (p : WithLp 2 (ℂ × ℝ)).fst :=
    (WithLp.continuous_fst 2 ℂ ℝ).comp UpperHalfSpace.continuous_coe
  exact (isClosed_gaussianFloor.preimage hw).inter
    (isClosed_le continuous_const (((continuous_norm.comp hw).pow 2).add
      (continuous_height.pow 2)))

/-- The Gaussian domain is measurable. -/
theorem measurableSet_gaussianDomain : MeasurableSet gaussianDomain :=
  isClosed_gaussianDomain.measurableSet

/-- Every point of the Gaussian domain has height squared at least `1/2`. -/
theorem one_half_le_height_sq_of_mem_gaussianDomain {p : UpperHalfSpace ℂ}
    (hp : p ∈ gaussianDomain) : 1 / 2 ≤ height p ^ 2 := by
  obtain ⟨hw, h⟩ := mem_gaussianDomain.mp hp
  linarith [sq_norm_le_of_mem_gaussianFloor hw]

/-- The Gaussian domain has finite hyperbolic volume. -/
theorem volume_gaussianDomain_lt_top : volume gaussianDomain < ⊤ := by
  have hsub : gaussianDomain ⊆ {p : UpperHalfSpace ℂ |
      (p : WithLp 2 (ℂ × ℝ)).fst ∈ Icc (-(1 / 2)) (1 / 2) ×ℂ Icc 0 (1 / 2) ∧
        1 / 2 ≤ height p} := by
    intro p hp
    obtain ⟨hx, hy⟩ := mem_gaussianFloor.mp (mem_gaussianDomain.mp hp).1
    exact ⟨mem_reProdIm.mpr ⟨abs_le.mp hx, hy⟩, by
      nlinarith [height_pos p, one_half_le_height_sq_of_mem_gaussianDomain hp]⟩
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [volume_setOf_fst_mem_reProdIm_and_le_height (by norm_num)]
  finiteness

/-! ### The volume of the Gaussian domain -/

section Volume

/-- `max (|cos θ|, sin θ)`. For `0 ≤ θ < π` the ray from `0` in direction `θ` leaves the Gaussian
floor at radius `1 / (2 gaussianFloorGauge θ)`. -/
private noncomputable def gaussianFloorGauge (θ : ℝ) : ℝ :=
  max |Real.cos θ| (Real.sin θ)

private theorem continuous_gaussianFloorGauge : Continuous gaussianFloorGauge := by
  unfold gaussianFloorGauge
  fun_prop

private theorem one_le_two_mul_gaussianFloorGauge_sq {θ : ℝ} (h : 0 ≤ Real.sin θ) :
    1 ≤ 2 * gaussianFloorGauge θ ^ 2 := by
  have h₁ : |Real.cos θ| ≤ gaussianFloorGauge θ := le_max_left _ _
  have h₂ : Real.sin θ ≤ gaussianFloorGauge θ := le_max_right _ _
  have h₃ : Real.cos θ ^ 2 ≤ gaussianFloorGauge θ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem gaussianFloorGauge_pos {θ : ℝ} (h : 0 ≤ Real.sin θ) :
    0 < gaussianFloorGauge θ := by
  have h₁ := one_le_two_mul_gaussianFloorGauge_sq h
  have h₂ : Real.sin θ ≤ gaussianFloorGauge θ := le_max_right _ _
  nlinarith

/-- The Gaussian floor in polar coordinates: the point `r e^{iθ}`, `r > 0`, `-π < θ < π`, lies on
the floor exactly when `0 ≤ θ` and `r ≤ 1 / (2 max (|cos θ|, sin θ))`. -/
private theorem polarCoord_symm_mem_gaussianFloor_iff {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioo (-π) π) :
    Complex.polarCoord.symm (r, θ) ∈ gaussianFloor ↔
      0 ≤ θ ∧ r ≤ (2 * gaussianFloorGauge θ)⁻¹ := by
  have hsin : 0 ≤ Real.sin θ ↔ 0 ≤ θ :=
    ⟨fun h ↦ not_lt.mp fun h' ↦ (Real.sin_neg_of_neg_of_neg_pi_lt h' hθ.1).not_ge h,
      fun h ↦ Real.sin_nonneg_of_nonneg_of_le_pi h hθ.2.le⟩
  simp only [Complex.polarCoord_symm_apply, mem_gaussianFloor, mul_re, ofReal_re, add_re,
    ofReal_im, add_im, mul_im, I_re, I_im, mul_zero, sub_zero, mul_one, zero_mul, add_zero,
    zero_add]
  rw [← hsin]
  have hmax : r * gaussianFloorGauge θ = max |r * Real.cos θ| (r * Real.sin θ) := by
    rw [gaussianFloorGauge, mul_max_of_nonneg _ _ hr.le, abs_mul, abs_of_pos hr]
  constructor
  · rintro ⟨hc, hs, hs'⟩
    have hs₀ : 0 ≤ Real.sin θ := nonneg_of_mul_nonneg_right (by linarith) hr
    refine ⟨hs₀, ?_⟩
    rw [← one_div, le_div_iff₀ (by have := gaussianFloorGauge_pos hs₀; positivity)]
    linarith [max_le hc hs']
  · rintro ⟨hs₀, hle⟩
    rw [← one_div, le_div_iff₀ (by have := gaussianFloorGauge_pos hs₀; positivity)] at hle
    have h₁ := le_max_left |r * Real.cos θ| (r * Real.sin θ)
    have h₂ := le_max_right |r * Real.cos θ| (r * Real.sin θ)
    exact ⟨by linarith, by positivity, by linarith⟩

/-- The radial integral `∫₀^R r / (2 (1 - r²)) dr = -log (1 - R²) / 4`, for `0 ≤ R < 1`. -/
private theorem lintegral_Ioc_ofReal_mul_inv_one_sub_sq_div_two {R : ℝ} (hR : 0 ≤ R)
    (hR₁ : R < 1) :
    ∫⁻ r in Ioc 0 R, ENNReal.ofReal (r * ((1 - r ^ 2)⁻¹ / 2)) =
      ENNReal.ofReal (-Real.log (1 - R ^ 2) / 4) := by
  have hpos : ∀ r ∈ Icc 0 R, 0 < 1 - r ^ 2 := fun r hr ↦ by nlinarith [hr.1, hr.2]
  have hderiv : ∀ r ∈ uIcc 0 R,
      HasDerivAt (fun r : ℝ ↦ -Real.log (1 - r ^ 2) / 4) (r * ((1 - r ^ 2)⁻¹ / 2)) r := by
    intro r hr
    rw [uIcc_of_le hR] at hr
    convert (((hasDerivAt_pow 2 r).const_sub 1).log (hpos r hr).ne').neg.div_const 4 using 1
    field_simp
    push_cast
    ring
  have hcont : ContinuousOn (fun r : ℝ ↦ r * ((1 - r ^ 2)⁻¹ / 2)) (Icc 0 R) :=
    continuousOn_id.mul (((continuousOn_const.sub (continuousOn_pow 2)).inv₀
      fun r hr ↦ (hpos r hr).ne').div_const 2)
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦
      mul_nonneg hr.1.le (div_nonneg (inv_nonneg.2 (hpos r (Ioc_subset_Icc_self hr)).le)
        zero_le_two))),
    ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc hR)]
  simp

/-- The integral of `1 / (2 (1 - |w|²))` over the Gaussian floor, in polar coordinates. -/
private theorem lintegral_gaussianFloor :
    ∫⁻ w in gaussianFloor, ENNReal.ofReal ((1 - ‖w‖ ^ 2)⁻¹ / 2) =
      ∫⁻ θ in Ico 0 π,
        ENNReal.ofReal (-Real.log (1 - (4 * gaussianFloorGauge θ ^ 2)⁻¹) / 4) := by
  have hmeas : Measurable fun w : ℂ ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2)⁻¹ / 2) := by fun_prop
  have hsymm : Continuous fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  rw [← lintegral_indicator measurableSet_gaussianFloor, ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
      gaussianFloor.indicator (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2)⁻¹ / 2))
        (Complex.polarCoord.symm p)) ((measurable_fst.ennreal_ofReal.smul
      ((hmeas.indicator measurableSet_gaussianFloor).comp hsymm.measurable)).aemeasurable),
    show Ico 0 π = Ici 0 ∩ Ioo (-π) π by
      ext θ
      simp only [mem_Ico, mem_Ioo, mem_inter_iff, mem_Ici]
      exact ⟨fun h ↦ ⟨h.1, by linarith [Real.pi_pos, h.1], h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩,
    ← setLIntegral_indicator measurableSet_Ici]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  by_cases h₀ : 0 ≤ θ
  · -- The ray in direction `θ` meets the floor in `(0, R]`.
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h₀ hθ.2.le
    have hM := one_le_two_mul_gaussianFloorGauge_sq hsin
    have hMpos := gaussianFloorGauge_pos hsin
    set R := (2 * gaussianFloorGauge θ)⁻¹ with hR
    have hR₀ : 0 ≤ R := by positivity
    have hR₁ : R < 1 := by
      rw [hR, inv_lt_one₀ (by positivity)]
      nlinarith
    rw [indicator_of_mem (mem_Ici.2 h₀), setLIntegral_congr_fun measurableSet_Ioi
      (g := (Iic R).indicator fun r ↦ ENNReal.ofReal (r * ((1 - r ^ 2)⁻¹ / 2))) fun r hr ↦ ?_,
      setLIntegral_indicator measurableSet_Iic, Iic_inter_Ioi,
      lintegral_Ioc_ofReal_mul_inv_one_sub_sq_div_two hR₀ hR₁, hR, inv_pow, mul_pow]
    · norm_num
    by_cases hrR : r ≤ R
    · rw [indicator_of_mem ((polarCoord_symm_mem_gaussianFloor_iff hr hθ).2 ⟨h₀, hrR⟩),
        indicator_of_mem (mem_Iic.2 hrR), Complex.norm_polarCoord_symm, abs_of_pos hr,
        smul_eq_mul, ← ENNReal.ofReal_mul hr.le]
    · rw [indicator_of_notMem fun h ↦ hrR ((polarCoord_symm_mem_gaussianFloor_iff hr hθ).1 h).2,
        indicator_of_notMem (by simpa using hrR), smul_zero]
  · -- For `θ < 0` the ray misses the floor.
    rw [indicator_of_notMem (by simpa using h₀)]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_).trans lintegral_zero
    rw [indicator_of_notMem fun h ↦ h₀ ((polarCoord_symm_mem_gaussianFloor_iff hr hθ).1 h).1,
      smul_zero]

private theorem continuousOn_log_one_sub_inv_four_mul_gaussianFloorGauge_sq :
    ContinuousOn (fun θ ↦ Real.log (1 - (4 * gaussianFloorGauge θ ^ 2)⁻¹)) (Icc 0 π) := by
  have h₂ : ∀ θ ∈ Icc 0 π, 2 ≤ 4 * gaussianFloorGauge θ ^ 2 := fun θ hθ ↦ by
    linarith [one_le_two_mul_gaussianFloorGauge_sq (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
  refine ContinuousOn.log (continuousOn_const.sub (ContinuousOn.inv₀
    (continuous_const.mul (continuous_gaussianFloorGauge.pow 2)).continuousOn
      fun θ hθ ↦ (show (0 : ℝ) < 4 * gaussianFloorGauge θ ^ 2 by linarith [h₂ θ hθ]).ne'))
    fun θ hθ ↦ ?_
  have h := h₂ θ hθ
  have : (4 * gaussianFloorGauge θ ^ 2)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- The reflections `θ ↦ π - θ` and `θ ↦ π / 2 - θ` fold the angular integral over `[0, π]` onto
four copies of the integral over `[0, π / 4]`, where `max (|cos θ|, sin θ) = cos θ`. -/
private theorem integral_log_one_sub_inv_four_mul_gaussianFloorGauge_sq :
    ∫ θ in 0..π, Real.log (1 - (4 * gaussianFloorGauge θ ^ 2)⁻¹) =
      4 * ∫ θ in 0..π / 4, Real.log (1 - (4 * Real.cos θ ^ 2)⁻¹) := by
  set L := fun θ ↦ Real.log (1 - (4 * gaussianFloorGauge θ ^ 2)⁻¹)
  have hπ := Real.pi_pos
  have hint : ∀ a b, a ∈ Icc 0 π → b ∈ Icc 0 π → IntervalIntegrable L volume a b :=
    fun a b ha hb ↦ (continuousOn_log_one_sub_inv_four_mul_gaussianFloorGauge_sq.mono
      (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hrefl : ∀ θ, L (π - θ) = L θ := fun θ ↦ by
    simp only [L, gaussianFloorGauge, Real.cos_pi_sub, Real.sin_pi_sub, abs_neg]
  have hcos : ∀ θ ∈ uIcc 0 (π / 4), gaussianFloorGauge θ = Real.cos θ ∧
      gaussianFloorGauge (π / 2 - θ) = Real.cos θ := fun θ hθ ↦ by
    rw [uIcc_of_le (by positivity)] at hθ
    have hc : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2])
    have hsc : Real.sin θ ≤ Real.cos θ := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1]) (by linarith [hθ.1])
        (by linarith [hθ.2])
    simp only [gaussianFloorGauge, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      abs_of_nonneg hc, abs_of_nonneg hs]
    exact ⟨max_eq_left hsc, max_eq_right hsc⟩
  have hhalf : ∫ θ in 0..π, L θ = 2 * ∫ θ in 0..π / 2, L θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
      (hint _ _ ⟨le_rfl, hπ.le⟩ ⟨by positivity, by linarith⟩)
      (hint _ _ ⟨by positivity, by linarith⟩ ⟨hπ.le, le_rfl⟩)]
    have h := intervalIntegral.integral_comp_sub_left L (a := 0) (b := π / 2) π
    simp only [hrefl, sub_zero, show π - π / 2 = π / 2 by ring] at h
    rw [← h]
    ring
  have hquarter : ∫ θ in 0..π / 2, L θ =
      2 * ∫ θ in 0..π / 4, Real.log (1 - (4 * Real.cos θ ^ 2)⁻¹) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 4)
      (hint _ _ ⟨le_rfl, hπ.le⟩ ⟨by positivity, by linarith⟩)
      (hint _ _ ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩)]
    have h := intervalIntegral.integral_comp_sub_left L (a := 0) (b := π / 4) (π / 2)
    simp only [sub_zero, show π / 2 - π / 4 = π / 4 by ring] at h
    rw [← h, intervalIntegral.integral_congr (g := fun θ ↦ Real.log (1 - (4 * Real.cos θ ^ 2)⁻¹))
        fun θ hθ ↦ by simp only [L, (hcos θ hθ).1],
      intervalIntegral.integral_congr (f := fun θ ↦ L (π / 2 - θ))
        (g := fun θ ↦ Real.log (1 - (4 * Real.cos θ ^ 2)⁻¹))
        fun θ hθ ↦ by simp only [L, (hcos θ hθ).2]]
    ring
  rw [hhalf, hquarter]
  ring

/-- **The volume of the Gaussian domain** is `G / 3`, where `G` is Catalan's constant. Since the
Gaussian domain is a fundamental domain for the Picard group `PSL(2, ℤ[i])`
(`isFundamentalDomain_gaussianDomain`), this is the covolume of the Picard group. -/
theorem volume_gaussianDomain : volume gaussianDomain = ENNReal.ofReal (catalanConstant / 3) := by
  have hset : gaussianDomain = {p : UpperHalfSpace ℂ |
      (p : WithLp 2 (ℂ × ℝ)).fst ∈ gaussianFloor ∧
        √(1 - ‖(p : WithLp 2 (ℂ × ℝ)).fst‖ ^ 2) ≤ height p} := by
    ext p
    simp only [mem_gaussianDomain, mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ?_
    rw [Real.sqrt_le_left (height_pos p).le]
    constructor <;> intro h <;> linarith
  -- Integrate out the height, then pass to polar coordinates on the floor.
  rw [hset, volume_eq_riemannianVolume, riemannianVolume_setOf_fst_mem_and_apply_le_height
    (f := fun w : ℂ ↦ √(1 - ‖w‖ ^ 2)) (by simp) measurableSet_gaussianFloor (by fun_prop)
    fun w hw ↦ Real.sqrt_pos.2 (by linarith [sq_norm_le_of_mem_gaussianFloor hw]),
    Complex.finrank_real_complex,
    setLIntegral_congr_fun measurableSet_gaussianFloor
      (g := fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2)⁻¹ / 2)) fun w hw ↦ by
        rw [Real.sq_sqrt (by linarith [sq_norm_le_of_mem_gaussianFloor hw])]
        norm_num,
    lintegral_gaussianFloor]
  -- The angular integral.
  have hnonneg : ∀ θ ∈ Ico 0 π, 0 ≤ -Real.log (1 - (4 * gaussianFloorGauge θ ^ 2)⁻¹) / 4 :=
    fun θ hθ ↦ by
      have := one_le_two_mul_gaussianFloorGauge_sq
        (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2.le)
      have h₁ : 0 ≤ (4 * gaussianFloorGauge θ ^ 2)⁻¹ := by positivity
      have h₂ : (4 * gaussianFloorGauge θ ^ 2)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      linarith [Real.log_nonpos (by linarith : (0 : ℝ) ≤ 1 - (4 * gaussianFloorGauge θ ^ 2)⁻¹)
        (by linarith)]
  have hint : IntegrableOn
      (fun θ ↦ -Real.log (1 - (4 * gaussianFloorGauge θ ^ 2)⁻¹) / 4) (Ico 0 π) :=
    (continuousOn_log_one_sub_inv_four_mul_gaussianFloorGauge_sq.neg.div_const 4
      ).integrableOn_Icc.mono_set Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ico).2 (.of_forall hnonneg)),
    integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_div,
    intervalIntegral.integral_neg, integral_log_one_sub_inv_four_mul_gaussianFloorGauge_sq,
    Polylog.integral_log_one_sub_inv_four_mul_cos_sq_zero_pi_div_four]
  ring_nf

end Volume

/-! ### The stabilizer of `∞` -/

section Stabilizer

variable {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {4} ℚ K] (ι : K →+* ℂ)

/-- **Reduction at infinity**: some element of the Picard group moves a given point of `ℍ³` over
the Gaussian floor without changing its height. -/
theorem exists_bianchi_height_smul_eq_and_fst_smul_mem_gaussianFloor (q : UpperHalfSpace ℂ) :
    ∃ h ∈ bianchi K ι, height (h • q) = height q ∧
      (↑(h • q) : WithLp 2 (ℂ × ℝ)).fst ∈ gaussianFloor := by
  set w := (q : WithLp 2 (ℂ × ℝ)).fst
  -- translate `w` into the square `|x|, |y| ≤ 1/2`
  obtain ⟨b, hb⟩ := exists_apply_eq_intCast_add_intCast_mul_I_of_four ι
    (-round w.re) (-round w.im)
  let T : SL(2, 𝓞 K) := ⟨!![1, b; 0, 1], by simp [Matrix.det_fin_two]⟩
  have hT : bianchiMap K ι T ∈ bianchi K ι := (mem_bianchi_iff K ι).mpr ⟨T, rfl⟩
  have hTw : (↑(bianchiMap K ι T • q) : WithLp 2 (ℂ × ℝ)).fst =
      w + ((-round w.re : ℤ) + (-round w.im : ℤ) * I) := by
    rw [fst_bianchiMap_smul_of_apply_one_zero_eq_zero ι (by simp [T]) q]
    simp [T, hb, w]
  have hTt : height (bianchiMap K ι T • q) = height q := by
    rw [height_bianchiMap_smul_of_apply_one_zero_eq_zero ι (by simp [T]) q]
    simp [T]
  have hre : |(↑(bianchiMap K ι T • q) : WithLp 2 (ℂ × ℝ)).fst.re| ≤ 1 / 2 := by
    rw [hTw]
    simpa [sub_eq_add_neg] using abs_sub_round w.re
  have him : |(↑(bianchiMap K ι T • q) : WithLp 2 (ℂ × ℝ)).fst.im| ≤ 1 / 2 := by
    rw [hTw]
    simpa [sub_eq_add_neg] using abs_sub_round w.im
  rcases le_or_gt 0 (↑(bianchiMap K ι T • q) : WithLp 2 (ℂ × ℝ)).fst.im with h0 | h0
  · exact ⟨_, hT, hTt, hre, h0, (abs_le.mp him).2⟩
  -- otherwise apply `diag(i, -i)`, which acts by `w ↦ -w`
  have hζ₄ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  set ζ := hζ₄.toInteger
  have hζ : ζ ^ 2 = -1 := hζ₄.toInteger_isPrimitiveRoot.sq_eq_neg_one
  have hιζ : ι ζ ^ 2 = -1 := by
    rcases hζ₄.apply_eq_I_or_eq_neg_I_of_four ι with h | h <;> simp [ζ, hζ₄.coe_toInteger, h]
  let R : SL(2, 𝓞 K) := ⟨!![ζ, 0; 0, -ζ], by simp [Matrix.det_fin_two, ← sq, hζ]⟩
  have hR : bianchiMap K ι R ∈ bianchi K ι := (mem_bianchi_iff K ι).mpr ⟨R, rfl⟩
  refine ⟨bianchiMap K ι R * bianchiMap K ι T, mul_mem hR hT, ?_, ?_⟩
  · rw [mul_smul, height_bianchiMap_smul_of_apply_one_zero_eq_zero ι (by simp [R]), hTt]
    have : ‖ι ζ‖ ^ 2 = 1 := by
      rw [← norm_pow, hιζ, norm_neg, norm_one]
    simpa [R] using congrArg (· * height q) this
  · rw [mul_smul, fst_bianchiMap_smul_of_apply_one_zero_eq_zero ι (by simp [R])]
    have hneg : ι (R 0 0) * (ι (R 0 0) * (↑(bianchiMap K ι T • q) : WithLp 2 (ℂ × ℝ)).fst +
        ι (R 0 1)) = -(↑(bianchiMap K ι T • q) : WithLp 2 (ℂ × ℝ)).fst := by
      simp only [R]
      simp [← mul_assoc, ← sq, hιζ]
    rw [hneg]
    simp only [mem_gaussianFloor, neg_re, abs_neg, neg_im]
    exact ⟨hre, by linarith, by linarith [(abs_le.mp him).1]⟩

end Stabilizer

section Picard

variable {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {4} ℚ K] (ι : K →+* ℂ)

/-- **Covering**: every orbit of the Picard group meets the Gaussian domain. -/
theorem exists_bianchi_smul_mem_gaussianDomain (p : UpperHalfSpace ℂ) :
    ∃ g ∈ bianchi K ι, g • p ∈ gaussianDomain := by
  have : NumberField K := IsCyclotomicExtension.numberField {4} ℚ K
  obtain ⟨g, hg, hmem, hle⟩ := exists_bianchi_smul_mem_of_horizontal ι
    card_infinitePlace_eq_one_of_four
    (exists_bianchi_height_smul_eq_and_fst_smul_mem_gaussianFloor ι) p
  exact ⟨g, hg, hmem, hle⟩

/-- Off the vertical planes and the sphere bounding it, the Gaussian domain is cut out by strict
inequalities. These points form the open set whose translates by the Picard group are pairwise
disjoint. -/
private def IsStrictlyInGaussianDomain (p : UpperHalfSpace ℂ) : Prop :=
  |(p : WithLp 2 (ℂ × ℝ)).fst.re| < 1 / 2 ∧ 0 < (p : WithLp 2 (ℂ × ℝ)).fst.im ∧
    (p : WithLp 2 (ℂ × ℝ)).fst.im < 1 / 2 ∧
    1 < ‖(p : WithLp 2 (ℂ × ℝ)).fst‖ ^ 2 + height p ^ 2

/-- **Height drop.** A Picard element `(a b; c d)` with `c ≠ 0` strictly lowers the height of a
point strictly inside the Gaussian domain, by `height_bianchiMap_smul_lt`. -/
private theorem height_bianchiMap_smul_lt_of_isStrictlyInGaussianDomain {A : SL(2, 𝓞 K)}
    (hc : A 1 0 ≠ 0) {p : UpperHalfSpace ℂ} (hp : IsStrictlyInGaussianDomain p) :
    height (bianchiMap K ι A • p) < height p := by
  have : NumberField K := IsCyclotomicExtension.numberField {4} ℚ K
  obtain ⟨hx, hy₀, hy₁, h1⟩ := hp
  have him : |(p : WithLp 2 (ℂ × ℝ)).fst.im| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hy₁.le⟩
  refine height_bianchiMap_smul_lt ι card_infinitePlace_eq_one_of_four hc
    (norm_le_norm_add_apply_of_four ι hx.le him) ?_ h1
  rw [Complex.sq_norm, normSq_apply]
  nlinarith [abs_le.mp hx.le, abs_le.mp him]

/-- The diagonal entry `a` of an upper triangular Picard matrix `(a b; 0 d)` is a unit of `ℤ[i]`,
so `a² = ±1`. -/
private theorem sq_apply_zero_zero_eq_one_or_eq_neg_one {A : SL(2, 𝓞 K)} (hc : A 1 0 = 0) :
    ι (A 0 0) ^ 2 = 1 ∨ ι (A 0 0) ^ 2 = -1 := by
  have : NumberField K := IsCyclotomicExtension.numberField {4} ℚ K
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  obtain ⟨a, b, hab⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) (A 0 0)
  -- `a d = 1` makes `a` a unit, so `a² + b² = 1`
  have hN : a ^ 2 + b ^ 2 = 1 := hζ.isUnit_intCast_add_intCast_mul_toInteger_iff_of_four.mp <|
    hab ▸ IsUnit.of_mul_eq_one _
      (Matrix.SpecialLinearGroup.apply_zero_zero_mul_apply_one_one_of_apply_one_zero_eq_zero hc)
  have hιζ : ι (hζ.toInteger : K) ^ 2 = -1 := by
    rcases hζ.apply_eq_I_or_eq_neg_I_of_four ι with h | h <;> simp [hζ.coe_toInteger, h]
  rw [← hab]
  push_cast [map_add, map_mul, map_intCast]
  rcases eq_or_ne a 0 with rfl | ha
  · -- `a = ±i`
    have hb : ((b : ℂ)) ^ 2 = 1 := by exact_mod_cast (by simpa using hN : b ^ 2 = 1)
    right
    linear_combination (b : ℂ) ^ 2 * hιζ - hb
  · -- `a = ±1`
    have hb : b = 0 := by nlinarith [Int.one_le_abs ha, sq_abs a, sq_nonneg b]
    have ha2 : ((a : ℂ)) ^ 2 = 1 := by exact_mod_cast (by simpa [hb] using hN : a ^ 2 = 1)
    left
    simpa [hb] using ha2

/-- **The upper triangular case.** A Picard element `(a b; 0 d)` sending a point strictly inside
the Gaussian domain to another such point is the identity: it acts by `w ↦ a² w + a b` with
`a² = ±1`, and both the translation part and the sign are forced. -/
private theorem bianchiMap_eq_one_of_apply_one_zero_eq_zero {A : SL(2, 𝓞 K)} (hc : A 1 0 = 0)
    {p : UpperHalfSpace ℂ} (hp : IsStrictlyInGaussianDomain p)
    (hAp : IsStrictlyInGaussianDomain (bianchiMap K ι A • p)) : bianchiMap K ι A = 1 := by
  obtain ⟨e₁, e₂, he⟩ := exists_intCast_add_intCast_mul_I_eq_of_four ι (A 0 0 * A 0 1)
  -- the action on the horizontal coordinate is `w ↦ a² w + a b`
  have hfst (q : UpperHalfSpace ℂ) :
      ((bianchiMap K ι A • q : UpperHalfSpace ℂ) : WithLp 2 (ℂ × ℝ)).fst =
        ι (A 0 0) ^ 2 * (q : WithLp 2 (ℂ × ℝ)).fst + (e₁ + e₂ * I) := by
    rw [fst_bianchiMap_smul_of_apply_one_zero_eq_zero ι hc, he]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]
    ring
  obtain ⟨hx, hy₀, hy₁, -⟩ := hp
  obtain ⟨hx', hy₀', hy₁', -⟩ := hAp
  rw [hfst p] at hx' hy₀' hy₁'
  rcases sq_apply_zero_zero_eq_one_or_eq_neg_one ι hc with hsq | hsq
  · -- `w ↦ w + e`, `e ∈ ℤ[i]`, keeps the open half-square only if `e = 0`
    simp only [hsq, one_mul, add_re, add_im, intCast_re, intCast_im, mul_re, mul_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, zero_add, add_zero] at hx' hy₀' hy₁'
    obtain ⟨hx₀, hx₁⟩ := abs_lt.mp hx
    obtain ⟨hx₀', hx₁'⟩ := abs_lt.mp hx'
    have h₁ : ((-1 : ℤ) : ℝ) < e₁ ∧ (e₁ : ℝ) < (1 : ℤ) := by push_cast; constructor <;> linarith
    have h₂ : ((-1 : ℤ) : ℝ) < e₂ ∧ (e₂ : ℝ) < (1 : ℤ) := by push_cast; constructor <;> linarith
    simp only [Int.cast_lt] at h₁ h₂
    have he₁ : e₁ = 0 := by omega
    have he₂ : e₂ = 0 := by omega
    have hnorm : ‖ι (A 0 0)‖ ^ 2 = 1 := by rw [← norm_pow, hsq, norm_one]
    refine eq_of_smul_eq_smul (α := UpperHalfSpace ℂ) fun q ↦ ext_fst_height ?_ ?_
    · rw [hfst, hsq, he₁, he₂, one_smul]
      simp
    · rw [height_bianchiMap_smul_of_apply_one_zero_eq_zero ι hc, hnorm, one_mul, one_smul]
  · -- `w ↦ -w + e` cannot keep `0 < y < 1/2`, since `e ∈ ℤ[i]`
    simp only [hsq, add_im, neg_mul, one_mul, neg_im, intCast_im, mul_im, intCast_re, I_re,
      mul_zero, I_im, mul_one, zero_add] at hy₀' hy₁'
    have h : ((0 : ℤ) : ℝ) < e₂ ∧ (e₂ : ℝ) < (1 : ℤ) := by push_cast; constructor <;> linarith
    simp only [Int.cast_lt] at h
    omega

/-- **Disjointness.** An element of the Picard group sending a point strictly inside the Gaussian
domain to another such point is the identity. -/
private theorem eq_one_of_isStrictlyInGaussianDomain {g : PSL(2, ℂ)} (hg : g ∈ bianchi K ι)
    {p : UpperHalfSpace ℂ} (hp : IsStrictlyInGaussianDomain p)
    (hgp : IsStrictlyInGaussianDomain (g • p)) : g = 1 := by
  obtain ⟨A, rfl⟩ := (mem_bianchi_iff K ι).mp hg
  by_cases hc : A 1 0 = 0
  · exact bianchiMap_eq_one_of_apply_one_zero_eq_zero ι hc hp hgp
  -- otherwise both `g` and `g⁻¹` would lower the height
  exfalso
  have hlt₁ := height_bianchiMap_smul_lt_of_isStrictlyInGaussianDomain ι hc hp
  have hc' : A⁻¹ 1 0 ≠ 0 := by
    simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using hc
  have hlt₂ := height_bianchiMap_smul_lt_of_isStrictlyInGaussianDomain ι hc' hgp
  rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hlt₂
  exact lt_asymm hlt₁ hlt₂

/-- The four lines `x = ±1/2`, `y = 0` and `y = 1/2` in `ℂ` bounding the Gaussian floor. -/
private def gaussianWalls : Set ℂ :=
  {w | w.re = 1 / 2} ∪ {w | w.re = -(1 / 2)} ∪ {w | w.im = 0} ∪ {w | w.im = 1 / 2}

/-- The points of `ℍ³` on one of the vertical planes `x = ±1/2`, `y = 0`, `y = 1/2` or on the unit
sphere: off this set, the Gaussian domain is cut out by strict inequalities. -/
private def gaussianBoundary : Set (UpperHalfSpace ℂ) :=
  {p | (p : WithLp 2 (ℂ × ℝ)).fst ∈ gaussianWalls} ∪
    {p | ‖(p : WithLp 2 (ℂ × ℝ)).fst‖ ^ 2 + height p ^ 2 = 1}

private theorem isStrictlyInGaussianDomain_of_mem_sdiff {p : UpperHalfSpace ℂ}
    (hp : p ∈ gaussianDomain \ gaussianBoundary) : IsStrictlyInGaussianDomain p := by
  obtain ⟨⟨⟨hx, hy₀, hy₁⟩, h1⟩, hb⟩ := hp
  simp only [gaussianBoundary, gaussianWalls, mem_union, mem_ofPred_eq, not_or] at hb
  obtain ⟨⟨⟨⟨hx₁, hx₂⟩, hy₀'⟩, hy₁'⟩, h1'⟩ := hb
  refine ⟨lt_of_le_of_ne hx fun h ↦ ?_, lt_of_le_of_ne hy₀ (Ne.symm hy₀'),
    lt_of_le_of_ne hy₁ hy₁', lt_of_le_of_ne h1 (Ne.symm h1')⟩
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp h with h | h
  · exact hx₁ h
  · exact hx₂ h

private theorem volume_gaussianBoundary : volume gaussianBoundary = 0 := by
  refine measure_union_null ?_ ?_
  · -- the four vertical planes
    have hL : MeasurableSet gaussianWalls :=
      (((measurableSet_singleton _).preimage measurable_re).union
        ((measurableSet_singleton _).preimage measurable_re)).union
        ((measurableSet_singleton _).preimage measurable_im) |>.union
        ((measurableSet_singleton _).preimage measurable_im)
    have hL0 : volume gaussianWalls = 0 :=
      measure_union_null (measure_union_null (measure_union_null
        (volume_setOf_re_eq _) (volume_setOf_re_eq _)) (volume_setOf_im_eq _))
        (volume_setOf_im_eq _)
    refine measure_mono_null (t := {p : UpperHalfSpace ℂ |
      (p : WithLp 2 (ℂ × ℝ)).fst ∈ gaussianWalls ∧ height p ∈ univ})
      (fun p hp ↦ ⟨hp, mem_univ (height p)⟩) ?_
    rw [volume_eq_riemannianVolume, riemannianVolume_setOf_fst_mem_and_height_mem hL
      MeasurableSet.univ, hL0, zero_mul]
  · -- the unit sphere
    refine measure_mono_null (fun p hp ↦ ?_)
      (volume_preimage_coe_null (Measure.addHaar_sphere volume (0 : WithLp 2 (ℂ × ℝ)) 1))
    rw [mem_ofPred_eq] at hp
    rw [mem_preimage, mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2, snd_coe, Real.norm_eq_abs, sq_abs, hp, one_pow]

/-- **The Gaussian domain is a fundamental domain for the Picard group** `PSL(2, ℤ[i])`, for
either complex embedding of `ℚ(i)`. Consequently the covolume of the Picard group is the
hyperbolic volume of the Gaussian domain, by
`MeasureTheory.IsFundamentalDomain.covolume_eq_volume`. -/
theorem isFundamentalDomain_gaussianDomain :
    IsFundamentalDomain (bianchi K ι) gaussianDomain volume := by
  refine .of_disjoint_smul_sdiff (t := gaussianBoundary)
    measurableSet_gaussianDomain.nullMeasurableSet (ae_of_all _ fun p ↦ ?_)
    (fun g ↦ by rw [measure_smul, volume_gaussianBoundary])
    fun g hg ↦ disjoint_left.mpr fun p hp hp' ↦ hg ?_
  · obtain ⟨g, hg, hgp⟩ := exists_bianchi_smul_mem_gaussianDomain ι p
    exact ⟨⟨g, hg⟩, hgp⟩
  · rw [mem_smul_set_iff_inv_smul_mem] at hp
    refine Subtype.ext (eq_one_of_isStrictlyInGaussianDomain ι g.property
      (isStrictlyInGaussianDomain_of_mem_sdiff hp) ?_)
    rw [← Subgroup.smul_def, smul_inv_smul]
    exact isStrictlyInGaussianDomain_of_mem_sdiff hp'

end Picard

end TauCeti.UpperHalfSpace
