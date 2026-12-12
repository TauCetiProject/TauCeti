/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Geometry.Toric.WeightedCircle.CommonFactor
public import TauCeti.Geometry.Toric.WeightedCircle.Slice.Basic
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.Circle.LIntegral
import TauCeti.MeasureTheory.Function.Jacobian.OneDim
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The weighted area of the weighted ellipsoid quotient

Let `a, b` be positive integers and `ε : ℝ`. The circle acts on `ℂ²` by the weighted rotations
`u • (z₁, z₂) = (u ^ a z₁, u ^ b z₂)` (`TauCeti.Toric.weightedRotation`), with moment map
`(a |z₁|² + b |z₂|²) / 2` for the symplectic form `dx₁ ∧ dy₁ + dx₂ ∧ dy₂`, and the reduced space at
the level `ε` is the orbit space `E / S¹` of the ellipsoid `E : a |z₁|² + b |z₂|² = 2 ε`
(`TauCeti.Toric.weightedEllipsoid`), for `ε > 0` and coprime weights a sphere with at most two cone
points, of orders `a` (at `z₂ = 0`) and `b` (at `z₁ = 0`). When `g = gcd(a, b) > 1` the action is
not effective, and every orbit off the axes has a stabilizer of order `g`. It has two slice charts
(`TauCeti.Geometry.Toric.WeightedCircle.Slice.Basic`): the disc `b |w|² < 2 ε`, sent to the orbit of
`(√((2 ε - b |w|²) / a), w)`, which covers every orbit with `z₁ ≠ 0` through the residual group
`ℤ / a`, and the disc `a |u|² < 2 ε`, sent to the orbit of `(u, √((2 ε - a |u|²) / b))`, which
covers every orbit with `z₂ ≠ 0` through `ℤ / b`. Each slice pulls the symplectic form back to the
area form of its disc (`TauCeti.Toric.stdComplexSymplecticForm_prod_fderiv_weightedSliceFst`), so
Lebesgue measure on a disc is the symplectic area measure in that chart.

Orbifold integration weights a chart `U / G` by the inverse order `1 / |G|` of its group. This file
defines the **weighted area measure** of `E / S¹` (`TauCeti.Toric.weightedReducedMeasure`) as the
area measure of the first slice chart, pushed forward to `E / S¹` and divided by `a`, and proves:

* **A common weight factor.** For `k ≠ 0`, the ellipsoids `E(k a, k b, k ε)` and `E(a, b, ε)`
  are the same subset of `ℂ²` with the same orbits, and their orbit spaces are identified by the
  identity on points (`TauCeti.Toric.commonFactorOrbitHomeomorph`). The measure of the weights
  `(k a, k b)` weights each orbit by the inverse order of its full stabilizer, ineffective part
  included, and this identification carries it to `1 / k` times the measure of the weights
  `(a, b)` (`TauCeti.Toric.map_commonFactorOrbitHomeomorph_weightedReducedMeasure`). So
  `∫_effective = k ∫_full`
  (`lintegral_weightedReducedMeasure_eq_mul_lintegral_commonFactorOrbitHomeomorph`, in the
  namespace `TauCeti.Toric`). For the weights `(k, k)` at the level `c`, the full-isotropy area is
  `2 π c / k²` and the area of the effective quotient, with weights `(1, 1)` at the level `c / k`,
  is `2 π c / k`; for `k = 2` these are `π c / 2` and `π c`.
* **Chart independence.** The second slice chart, divided by `b`, gives the same measure
  (`TauCeti.Toric.weightedReducedMeasure_eq_smul_map_weightedSliceChartSnd`). Equivalently, for
  every measurable `g` on `E / S¹`,
  `(1 / a) ∫ g (chart₁ w) dw = (1 / b) ∫ g (chart₂ u) du`
  (`inv_mul_lintegral_weightedSliceChartFst_eq_inv_mul_lintegral_weightedSliceChartSnd`, in the
  namespace `TauCeti.Toric`). This holds for all positive weights: the common factor reduces it to
  coprime weights.
* **The poles are null.** The orbit `z₁ = 0`, omitted by the first chart, and the orbit `z₂ = 0`,
  omitted by the second, have measure zero
  (`TauCeti.Toric.weightedReducedMeasure_image_mk_setOf_fst_eq_zero`,
  `TauCeti.Toric.weightedReducedMeasure_image_mk_setOf_snd_eq_zero`).
* **The area.** The total mass is
  `area(E / S¹) = (1 / a) π (2 ε / b) = 2 π ε / (a b)`
  (`TauCeti.Toric.weightedReducedMeasure_univ`). For `a = b = 1` this is the area `2 π ε` of the
  reduced space `S²` of Hopf reduction
  (`liouvilleMeasure_univ_of_mpullback_hopfMap_comp_weightedEllipsoidSphereDiffeomorph_eq`
  in `TauCeti.Geometry.Toric.WeightedCircle.Hopf`); for
  `(a, b) = (2, 3)` it is `π ε / 3`, a sixth of the area `2 π ε` of the round sphere: the finite
  stabilizers of the cone points are not erased.

For coprime weights, the chart independence is computed in invariant coordinates. A
rotation-invariant function on the ellipsoid is a function of the orbit, which is determined by
`s = |z₂|²` and the phase `θ` of `z₂ ^ a conj z₁ ^ b`; write `K(s, θ)` for its value at the point
`(√((2 ε - b s) / a), √s e^{iθ/a})` of the first slice. In polar coordinates `w = ρ e^{iφ}` on the
first disc the function is `K(ρ², a φ)`, and on the second disc, `u = σ e^{iψ}`, it is
`K((2 ε - a σ²) / b, -b ψ)`, after rotating by `e^{-iψ/a}`. Since `a` and `b` are coprime, the
residual group `ℤ / a` shifts `θ` by `2π`, so `K` is `2π`-periodic in `θ`, and the integer dilations
`θ = a φ` and `θ = -b ψ` preserve integrals over a period
(`Function.Periodic.setLIntegral_Ioc_comp_int_mul`). The radial substitutions `s = ρ²` and
`s = (2 ε - a σ²) / b` then turn both chart integrals into
`(1 / (2 a)) ∫₀^{2ε/b} ∫₀^{2π} K(s, θ) dθ ds`.

## Main definitions

* `TauCeti.Toric.weightedReducedMeasure a b ε`: the weighted area measure of `E / S¹`.

## Main results

* `inv_mul_setLIntegral_weightedSliceFst_eq_inv_mul_setLIntegral_weightedSliceSnd`, in the
  namespace `TauCeti.Toric`: for a measurable function `F` on `ℂ²` invariant under the weighted
  rotations along the ellipsoid, the two slices give the same weighted integral of `F`.
* `TauCeti.Toric.weightedReducedMeasure_eq_smul_map_weightedSliceChartSnd`: chart independence.
* `TauCeti.Toric.weightedReducedMeasure_univ`: the weighted area is `2 π ε / (a b)`.
* `TauCeti.Toric.map_commonFactorOrbitHomeomorph_weightedReducedMeasure`: a common factor `k` of
  the weights divides the weighted area measure by `k`.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. **349** (1997), 4201–4230 (weighted projective spaces as
  symplectic orbifold quotients).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Chapter 2 (integration on orbifolds, with
  each chart weighted by the inverse order of its group).
-/

public section

noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

namespace TauCeti.Toric

variable {a b : ℕ} {ε : ℝ}

variable (a b ε) in
/-- The value of `F` at the slice point over `√s exp(i θ / a)`. For a function `F` invariant under
the weighted rotations, it depends only on the orbit, whose invariants are `|z₂|² = s` and the
phase `θ` of `z₂ ^ a conj z₁ ^ b`. -/
private def orbitIntegrand (F : ℂ × ℂ → ℝ≥0∞) (s θ : ℝ) : ℝ≥0∞ :=
  F (weightedSliceFst a b ε (circleMap 0 √s (θ / a)))

private theorem measurable_orbitIntegrand {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun p : ℝ × ℝ ↦ orbitIntegrand a b ε F p.1 p.2 := by
  unfold orbitIntegrand
  refine hF.comp (continuous_weightedSliceFst.comp ?_).measurable
  exact (Real.circleMap.continuous (c := 0)).comp
    ((Real.continuous_sqrt.comp continuous_fst).prodMk (continuous_snd.div_const _))

/-- For an invariant `F`, the orbit integrand is `2π`-periodic in the phase. -/
private theorem periodic_orbitIntegrand [NeZero a] (hab : a.Coprime b) {F : ℂ × ℂ → ℝ≥0∞}
    (hF : ∀ u, ∀ z ∈ weightedEllipsoid a b ε, F (weightedRotation a b u z) = F z) {s : ℝ}
    (hs : 0 ≤ s) (hsb : b * s ≤ 2 * ε) :
    Function.Periodic (orbitIntegrand a b ε F s) (2 * π) := fun θ ↦ by
  obtain ⟨k, hk⟩ := ZMod.exists_toCircle_pow_eq_toCircle hab 1
  have hub : ZMod.toCircle k ^ b = Circle.exp (2 * π / a) := by
    rw [hk, ← Int.cast_one, ZMod.toCircle_intCast_eq_circleExp, Int.cast_one, mul_one]
  have hua := ZMod.toCircle_pow_eq_one k
  set u := ZMod.toCircle k
  have hw : b * ‖circleMap 0 √s (θ / a)‖ ^ 2 ≤ 2 * ε := by
    rwa [norm_circleMap_zero, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs]
  have hmap : circleMap 0 √s ((θ + 2 * π) / a) = (u : ℂ) ^ b * circleMap 0 √s (θ / a) := by
    rw [← Circle.coe_pow, hub]
    simp only [Circle.coe_exp, circleMap_zero]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  unfold orbitIntegrand
  rw [hmap, ← weightedRotation_weightedSliceFst hua,
    hF u _ (weightedSliceFst_mem_weightedEllipsoid (NeZero.pos a) hw)]

/-- On the slice over `z₁ ≠ 0`, in polar coordinates `w = ρ exp(i φ)`, the invariant `F` is the
orbit integrand at `s = ρ²` and phase `a φ`. -/
private theorem apply_weightedSliceFst_circleMap [NeZero a] {F : ℂ × ℂ → ℝ≥0∞} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (φ : ℝ) :
    F (weightedSliceFst a b ε (circleMap 0 ρ φ)) = orbitIntegrand a b ε F (ρ ^ 2) (a * φ) := by
  have ha : (a : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne a
  rw [orbitIntegrand, Real.sqrt_sq hρ, mul_div_cancel_left₀ _ ha]

/-- On the slice over `z₂ ≠ 0`, in polar coordinates `u = σ exp(i ψ)`, the invariant `F` is the
orbit integrand at `s = (2 ε - a σ²) / b` and phase `-b ψ`: the circle element `exp(-i ψ / a)`
rotates the slice point over `u` onto the slice over `z₁ ≠ 0`. -/
private theorem apply_weightedSliceSnd_circleMap [NeZero a] [NeZero b] {F : ℂ × ℂ → ℝ≥0∞}
    (hF : ∀ u, ∀ z ∈ weightedEllipsoid a b ε, F (weightedRotation a b u z) = F z) {σ : ℝ}
    (hσ : 0 ≤ σ) (hσa : a * σ ^ 2 ≤ 2 * ε) (ψ : ℝ) :
    F (weightedSliceSnd a b ε (circleMap 0 σ ψ)) =
      orbitIntegrand a b ε F ((2 * ε - a * σ ^ 2) / b) (-b * ψ) := by
  have ha : (a : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne a
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  have hmem : weightedSliceSnd a b ε (circleMap 0 σ ψ) ∈ weightedEllipsoid a b ε :=
    weightedSliceSnd_mem_weightedEllipsoid (NeZero.pos b)
      (by rwa [norm_circleMap_zero, abs_of_nonneg hσ])
  rw [← hF (Circle.exp (-(ψ / a))) _ hmem, orbitIntegrand]
  congr 1
  have hs₀ : 0 ≤ (2 * ε - a * σ ^ 2) / b := div_nonneg (by linarith) (by positivity)
  have hs : (2 * ε - b * ((2 * ε - a * σ ^ 2) / b)) / a = σ ^ 2 := by
    field_simp
    ring
  have hpow : ∀ n : ℕ, ((Circle.exp (-(ψ / a)) : ℂ)) ^ n =
      Complex.exp (((-n * ψ / a : ℝ) : ℂ) * Complex.I) := fun n ↦ by
    rw [Circle.coe_exp, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  ext <;> simp only [weightedRotation_fst, weightedRotation_snd, weightedSliceSnd_fst,
    weightedSliceSnd_snd, weightedSliceFst_fst, weightedSliceFst_snd, hpow, circleMap_zero,
    norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hσ, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs₀, hs,
    Real.sqrt_sq hσ, neg_mul, neg_div, mul_div_cancel_left₀ _ ha]
  · rw [mul_left_comm, ← Complex.exp_add]
    simp
  · exact mul_comm _ _

/-- The integral of the orbit integrand over a period of the phase. -/
private def orbitPhaseIntegral (F : ℂ × ℂ → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioc 0 (2 * π), orbitIntegrand a b ε F s θ

/-- **A slice disc in polar coordinates.** Let `G` be a measurable function on the disc
`c |w|² < 2 ε` that, in polar coordinates `w = ρ exp(i φ)`, is the orbit integrand of an invariant
`F` at a radius-dependent level `s ρ` and phase `n φ` for a nonzero integer `n`. Then the integral
of `G` over the disc is the integral against `ρ dρ` of the phase integrals of the orbit integrand
at `s ρ`. -/
private theorem setLIntegral_weightedSliceDisc_eq [NeZero a] (hab : a.Coprime b)
    {F : ℂ × ℂ → ℝ≥0∞} (hFm : Measurable F)
    (hF : ∀ u, ∀ z ∈ weightedEllipsoid a b ε, F (weightedRotation a b u z) = F z)
    {c : ℕ} [NeZero c] {G : ℂ → ℝ≥0∞} (hG : Measurable G) {s : ℝ → ℝ} {n : ℤ} (hn : n ≠ 0)
    (hs : ∀ ρ, 0 < ρ → c * ρ ^ 2 < 2 * ε → 0 ≤ s ρ ∧ b * s ρ ≤ 2 * ε)
    (hGs : ∀ ρ, 0 < ρ → c * ρ ^ 2 < 2 * ε → ∀ φ,
      G (circleMap 0 ρ φ) = orbitIntegrand a b ε F (s ρ) (n * φ)) :
    ∫⁻ w in weightedSliceDisc c ε, G w =
      ∫⁻ ρ in Ioo 0 √(2 * ε / c), ENNReal.ofReal ρ * orbitPhaseIntegral (a := a) (b := b)
        (ε := ε) F (s ρ) := by
  have hc : (0 : ℝ) < c := by exact_mod_cast NeZero.pos c
  set g := (weightedSliceDisc c ε : Set ℂ).indicator G
  have hg : Measurable g := hG.indicator (weightedSliceDisc c ε).isOpen.measurableSet
  rw [← lintegral_indicator (weightedSliceDisc c ε).isOpen.measurableSet,
    ← TauCeti.lintegral_circleLIntegral_eq_lintegral hg 0, ← Ioi_inter_Iio, inter_comm,
    ← setLIntegral_indicator measurableSet_Iio]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
  have hmem : ∀ θ, circleMap 0 ρ θ ∈ weightedSliceDisc c ε ↔ ρ < √(2 * ε / c) := fun θ ↦ by
    rw [mem_weightedSliceDisc, norm_circleMap_zero, abs_of_pos hρ,
      Real.lt_sqrt hρ.le, lt_div_iff₀ hc, mul_comm]
  rw [TauCeti.circleLIntegral_eq_lintegral_Ioc g 0 ρ 0, zero_add]
  by_cases hρR : ρ < √(2 * ε / c)
  · rw [indicator_of_mem (show ρ ∈ Iio _ from hρR)]
    congr 1
    have hρc : c * ρ ^ 2 < 2 * ε := by
      rw [Real.lt_sqrt hρ.le, lt_div_iff₀ hc] at hρR
      linarith
    obtain ⟨hs₀, hsb⟩ := hs ρ hρ hρc
    simp_rw [g, indicator_of_mem ((hmem _).2 hρR), hGs ρ hρ hρc]
    have h := (periodic_orbitIntegrand hab hF hs₀ hsb).setLIntegral_Ioc_comp_int_mul
      Real.two_pi_pos ((measurable_orbitIntegrand hFm).comp measurable_prodMk_left) hn 0
    rw [zero_add] at h
    rw [orbitPhaseIntegral, ← h]
  · rw [indicator_of_notMem (show ρ ∉ Iio _ from hρR)]
    simp_rw [g, indicator_of_notMem (mt (hmem _).1 hρR), lintegral_zero, mul_zero]

/-- **The slice over `z₁ ≠ 0` in polar coordinates.** For an invariant `F`, the integral of `F`
over the slice is the integral against `ρ dρ` of the phase integrals of the orbit integrand at
`s = ρ²`. -/
private theorem setLIntegral_weightedSliceFst_eq [NeZero a] [NeZero b] (hab : a.Coprime b)
    {F : ℂ × ℂ → ℝ≥0∞} (hFm : Measurable F)
    (hF : ∀ u, ∀ z ∈ weightedEllipsoid a b ε, F (weightedRotation a b u z) = F z) :
    ∫⁻ w in weightedSliceDisc b ε, F (weightedSliceFst a b ε w) =
      ∫⁻ ρ in Ioo 0 √(2 * ε / b), ENNReal.ofReal ρ * orbitPhaseIntegral (a := a) (b := b)
        (ε := ε) F (ρ ^ 2) :=
  setLIntegral_weightedSliceDisc_eq hab hFm hF (hFm.comp continuous_weightedSliceFst.measurable)
    (Int.natCast_ne_zero.2 (NeZero.ne a)) (fun ρ _ hρb ↦ ⟨sq_nonneg ρ, hρb.le⟩)
    fun ρ hρ _ φ ↦ by rw [Int.cast_natCast]; exact apply_weightedSliceFst_circleMap hρ.le φ

/-- **The slice over `z₂ ≠ 0` in polar coordinates.** For an invariant `F`, the integral of `F`
over the slice is the integral against `σ dσ` of the phase integrals of the orbit integrand at
`s = (2 ε - a σ²) / b`. -/
private theorem setLIntegral_weightedSliceSnd_eq [NeZero a] [NeZero b] (hab : a.Coprime b)
    {F : ℂ × ℂ → ℝ≥0∞} (hFm : Measurable F)
    (hF : ∀ u, ∀ z ∈ weightedEllipsoid a b ε, F (weightedRotation a b u z) = F z) :
    ∫⁻ u in weightedSliceDisc a ε, F (weightedSliceSnd a b ε u) =
      ∫⁻ σ in Ioo 0 √(2 * ε / a), ENNReal.ofReal σ * orbitPhaseIntegral (a := a) (b := b)
        (ε := ε) F ((2 * ε - a * σ ^ 2) / b) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  refine setLIntegral_weightedSliceDisc_eq hab hFm hF
    (hFm.comp continuous_weightedSliceSnd.measurable)
    (neg_ne_zero.2 (Int.natCast_ne_zero.2 (NeZero.ne b)))
    (fun σ _ hσa ↦ ⟨div_nonneg (by linarith) hb.le, by rw [mul_div_cancel₀ _ hb.ne']; nlinarith⟩)
    fun σ hσ hσa ψ ↦ ?_
  rw [Int.cast_neg, Int.cast_natCast]
  exact apply_weightedSliceSnd_circleMap hF hσ.le hσa.le ψ

/-- The two slices give the same weighted integral of an invariant function, for coprime weights,
computed in the invariant coordinates `(s, θ)`;
`inv_mul_setLIntegral_weightedSliceFst_eq_inv_mul_setLIntegral_weightedSliceSnd` holds for all
positive weights. -/
private theorem inv_mul_setLIntegral_weightedSliceFst_eq_of_coprime [NeZero a]
    [NeZero b] (hab : a.Coprime b) {F : ℂ × ℂ → ℝ≥0∞} (hFm : Measurable F)
    (hF : ∀ u, ∀ z ∈ weightedEllipsoid a b ε, F (weightedRotation a b u z) = F z) :
    (a : ℝ≥0∞)⁻¹ * ∫⁻ w in weightedSliceDisc b ε, F (weightedSliceFst a b ε w) =
      (b : ℝ≥0∞)⁻¹ * ∫⁻ u in weightedSliceDisc a ε, F (weightedSliceSnd a b ε u) := by
  have ha : (0 : ℝ) < a := by exact_mod_cast NeZero.pos a
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  -- Both sides become `(2 a)⁻¹ ∫₀^{2ε/b} I(s) ds` for the phase integral `I` of the orbit
  -- integrand: substitute `s = ρ²` in the first, and `t = σ²`, `s = (2 ε - a t) / b` in the second.
  rw [setLIntegral_weightedSliceFst_eq hab hFm hF, setLIntegral_weightedSliceSnd_eq hab hFm hF,
    setLIntegral_Ioo_ofReal_mul_comp_sq, setLIntegral_Ioo_ofReal_mul_comp_sq _ fun t ↦
      orbitPhaseIntegral (a := a) (b := b) (ε := ε) F ((2 * ε - a * t) / b),
    setLIntegral_Ioo_comp_sub_mul_div ha hb, ENNReal.ofReal_div_of_pos ha,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  -- The weight `1 / b` cancels the Jacobian `b / a` of the affine substitution.
  have key : (b : ℝ≥0∞)⁻¹ * (2⁻¹ * (b / a)) = (a : ℝ≥0∞)⁻¹ * 2⁻¹ := by
    rw [div_eq_mul_inv, mul_left_comm, ENNReal.inv_mul_cancel_left
      (by exact_mod_cast NeZero.ne b) (ENNReal.natCast_ne_top b), mul_comm]
  simp only [← mul_assoc] at key ⊢
  rw [key]

/-! ### The weighted area measure of the orbit space -/

/-- The slice chart over `z₁ ≠ 0` is measurable for the quotient σ-algebra of the orbit space. -/
theorem measurable_weightedSliceChartFst [NeZero a] :
    Measurable (weightedSliceChartFst a b ε) := by
  rw [show weightedSliceChartFst a b ε = _ from funext weightedSliceChartFst_apply]
  exact measurable_quotient_mk''.comp
    ((continuous_weightedSliceFst.measurable.comp measurable_subtypeVal).subtype_mk)

/-- The slice chart over `z₂ ≠ 0` is measurable for the quotient σ-algebra of the orbit space. -/
theorem measurable_weightedSliceChartSnd [NeZero b] :
    Measurable (weightedSliceChartSnd a b ε) := by
  rw [show weightedSliceChartSnd a b ε = _ from funext weightedSliceChartSnd_apply]
  exact measurable_quotient_mk''.comp
    ((continuous_weightedSliceSnd.measurable.comp measurable_subtypeVal).subtype_mk)

open scoped Classical in
variable (a b ε) in
/-- A function on the orbit space, read as a rotation-invariant function on `ℂ²` vanishing off the
ellipsoid. -/
private def orbitExtend (g : MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε) → ℝ≥0∞)
    (z : ℂ × ℂ) : ℝ≥0∞ :=
  if h : z ∈ weightedEllipsoid a b ε then g (Quotient.mk _ ⟨z, h⟩) else 0

private theorem measurable_orbitExtend
    {g : MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε) → ℝ≥0∞} (hg : Measurable g) :
    Measurable (orbitExtend a b ε g) := by
  classical
  exact Measurable.dite (hg.comp measurable_quotient_mk'') measurable_const
    isClosed_weightedEllipsoid.measurableSet

private theorem orbitExtend_weightedRotation
    (g : MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε) → ℝ≥0∞) (u : Circle)
    {z : ℂ × ℂ} (hz : z ∈ weightedEllipsoid a b ε) :
    orbitExtend a b ε g (weightedRotation a b u z) = orbitExtend a b ε g z := by
  have hz' := weightedRotation_mem_weightedEllipsoid_iff (u := u).2 hz
  have hsmul : (⟨weightedRotation a b u z, hz'⟩ : weightedEllipsoid a b ε) = u • ⟨z, hz⟩ :=
    Subtype.ext (coe_smul_weightedEllipsoid u ⟨z, hz⟩).symm
  simp only [orbitExtend, hz, hz', dite_true, hsmul]
  exact congrArg g (Quotient.sound (MulAction.mem_orbit _ u))

private theorem orbitExtend_weightedSliceFst [NeZero a]
    (g : MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε) → ℝ≥0∞)
    (w : weightedSliceDisc b ε) :
    orbitExtend a b ε g (weightedSliceFst a b ε w) = g (weightedSliceChartFst a b ε w) := by
  have hw := weightedSliceFst_mem_weightedEllipsoid (ε := ε) (NeZero.pos a)
    (mem_weightedSliceDisc.1 w.property).le
  simp only [orbitExtend, hw, dite_true, weightedSliceChartFst_apply]

private theorem orbitExtend_weightedSliceSnd [NeZero b]
    (g : MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε) → ℝ≥0∞)
    (u : weightedSliceDisc a ε) :
    orbitExtend a b ε g (weightedSliceSnd a b ε u) = g (weightedSliceChartSnd a b ε u) := by
  have hu := weightedSliceSnd_mem_weightedEllipsoid (ε := ε) (NeZero.pos b)
    (mem_weightedSliceDisc.1 u.property).le
  simp only [orbitExtend, hu, dite_true, weightedSliceChartSnd_apply]

/-- The change of slice charts for coprime weights, computed in the invariant coordinates `(s, θ)`;
`inv_mul_lintegral_weightedSliceChartFst_eq_inv_mul_lintegral_weightedSliceChartSnd` drops the
coprimality through a common weight factor. -/
private theorem inv_mul_lintegral_weightedSliceChartFst_eq_of_coprime
    [NeZero a] [NeZero b] (hab : a.Coprime b)
    {g : MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε) → ℝ≥0∞} (hg : Measurable g) :
    (a : ℝ≥0∞)⁻¹ * ∫⁻ w, g (weightedSliceChartFst a b ε w) ∂(volume.comap Subtype.val) =
      (b : ℝ≥0∞)⁻¹ * ∫⁻ u, g (weightedSliceChartSnd a b ε u) ∂(volume.comap Subtype.val) := by
  simp_rw [← orbitExtend_weightedSliceFst, ← orbitExtend_weightedSliceSnd]
  have h₁ : ∫⁻ w : weightedSliceDisc b ε, orbitExtend a b ε g (weightedSliceFst a b ε w)
      ∂(volume.comap Subtype.val) =
      ∫⁻ w in weightedSliceDisc b ε, orbitExtend a b ε g (weightedSliceFst a b ε w) :=
    lintegral_subtype_comap (weightedSliceDisc b ε).isOpen.measurableSet
      fun w ↦ orbitExtend a b ε g (weightedSliceFst a b ε w)
  have h₂ : ∫⁻ u : weightedSliceDisc a ε, orbitExtend a b ε g (weightedSliceSnd a b ε u)
      ∂(volume.comap Subtype.val) =
      ∫⁻ u in weightedSliceDisc a ε, orbitExtend a b ε g (weightedSliceSnd a b ε u) :=
    lintegral_subtype_comap (weightedSliceDisc a ε).isOpen.measurableSet
      fun u ↦ orbitExtend a b ε g (weightedSliceSnd a b ε u)
  rw [h₁, h₂]
  exact inv_mul_setLIntegral_weightedSliceFst_eq_of_coprime hab
    (measurable_orbitExtend hg) fun u _ hz ↦ orbitExtend_weightedRotation g u hz

variable (a b ε) in
/-- The **weighted area measure** of the orbit space `E / S¹` of the ellipsoid
`E : a |z₁|² + b |z₂|² = 2 ε`: the area measure of the slice chart over `z₁ ≠ 0`, the Lebesgue
measure of the disc `b |w|² < 2 ε` on which the standard symplectic form of `ℂ²` restricts to the
area form, pushed forward to `E / S¹` and divided by the order `a` of the residual group `ℤ / a`
of the chart. This is the inverse-stabilizer weighting of orbifold integration in this chart,
which covers `E / S¹` up to the single orbit `z₁ = 0`. When the weights have a common factor, the
residual group contains the ineffective generic stabilizer, and the measure keeps its order: it is
the full-isotropy measure. For all positive weights the slice chart over `z₂ ≠ 0`, divided by `b`,
gives the same measure (`TauCeti.Toric.weightedReducedMeasure_eq_smul_map_weightedSliceChartSnd`),
and its total mass is `2 π ε / (a b)` (`TauCeti.Toric.weightedReducedMeasure_univ`). -/
def weightedReducedMeasure [NeZero a] :
    Measure (MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε)) :=
  (a : ℝ≥0∞)⁻¹ • (volume.comap ((↑) : weightedSliceDisc b ε → ℂ)).map (weightedSliceChartFst a b ε)

/-- The defining formula of the weighted area measure, through the slice chart over `z₁ ≠ 0`. -/
theorem weightedReducedMeasure_def [NeZero a] :
    weightedReducedMeasure a b ε =
      (a : ℝ≥0∞)⁻¹ • (volume.comap Subtype.val).map (weightedSliceChartFst a b ε) := by
  rw [weightedReducedMeasure]

/-- Integration against the weighted area measure, in the slice chart over `z₁ ≠ 0`. -/
theorem lintegral_weightedReducedMeasure [NeZero a]
    {g : MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂weightedReducedMeasure a b ε =
      (a : ℝ≥0∞)⁻¹ * ∫⁻ w, g (weightedSliceChartFst a b ε w) ∂(volume.comap Subtype.val) := by
  rw [weightedReducedMeasure_def, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hg measurable_weightedSliceChartFst]

/-- The weighted area of a measurable set of orbits, in the slice chart over `z₁ ≠ 0`. -/
theorem weightedReducedMeasure_apply [NeZero a]
    {S : Set (MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε))}
    (hS : MeasurableSet S) :
    weightedReducedMeasure a b ε S =
      (a : ℝ≥0∞)⁻¹ * volume.comap Subtype.val (weightedSliceChartFst a b ε ⁻¹' S) := by
  rw [weightedReducedMeasure_def, smul_apply, Measure.map_apply measurable_weightedSliceChartFst hS,
    smul_eq_mul]

/-- Chart independence for coprime weights;
`TauCeti.Toric.weightedReducedMeasure_eq_smul_map_weightedSliceChartSnd` holds for all positive
weights. -/
private theorem weightedReducedMeasure_eq_smul_map_weightedSliceChartSnd_of_coprime [NeZero a]
    [NeZero b] (hab : a.Coprime b) :
    weightedReducedMeasure a b ε =
      (b : ℝ≥0∞)⁻¹ • (volume.comap Subtype.val).map (weightedSliceChartSnd a b ε) := by
  ext S hS
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS,
    lintegral_weightedReducedMeasure (measurable_one.indicator hS),
    inv_mul_lintegral_weightedSliceChartFst_eq_of_coprime hab (measurable_one.indicator hS),
    lintegral_smul_measure, smul_eq_mul,
    lintegral_map (measurable_one.indicator hS) measurable_weightedSliceChartSnd]

/-- **The weighted area of the orbit space** `E / S¹` of the ellipsoid
`E : a |z₁|² + b |z₂|² = 2 ε` is `2 π ε / (a b)`: the area `π (2 ε / b)` of the slice disc over
`z₁ ≠ 0`, divided by the order `a` of its residual group. For `ε ≤ 0` both sides vanish. -/
theorem weightedReducedMeasure_univ [NeZero a] [NeZero b] :
    weightedReducedMeasure a b ε univ = ENNReal.ofReal (2 * π * ε / (a * b)) := by
  have ha : (0 : ℝ) < a := by exact_mod_cast NeZero.pos a
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have hdisc : (weightedSliceDisc b ε : Set ℂ) = Metric.ball 0 √(2 * ε / b) := by
    ext w
    rw [SetLike.mem_coe, mem_weightedSliceDisc, mem_ball_zero_iff,
      Real.lt_sqrt (norm_nonneg w), lt_div_iff₀ hb, mul_comm]
  have hvol : volume.comap (Subtype.val : weightedSliceDisc b ε → ℂ) univ =
      volume (weightedSliceDisc b ε : Set ℂ) := by
    refine (comap_subtypeVal_apply (weightedSliceDisc b ε).isOpen.measurableSet _ _).trans ?_
    rw [image_univ, Subtype.range_coe]
  rw [weightedReducedMeasure_apply MeasurableSet.univ, preimage_univ, hvol, hdisc,
    Complex.volume_ball]
  rcases le_or_gt ε 0 with hε | hε
  · rw [Real.sqrt_eq_zero'.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)]
    simp [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos])
      (by positivity) : 2 * π * ε / (a * b) ≤ 0)]
  · have harea : 2 * π * ε / (a * b) = (a : ℝ)⁻¹ * (√(2 * ε / b) ^ 2 * NNReal.pi) := by
      rw [Real.sq_sqrt (by positivity), NNReal.coe_real_pi]
      field_simp
    rw [harea, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos ha,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]

/-- The weighted area measure is finite: its total mass is `2 π ε / (a b)`
(`TauCeti.Toric.weightedReducedMeasure_univ`). -/
instance isFiniteMeasure_weightedReducedMeasure [NeZero a] [NeZero b] :
    IsFiniteMeasure (weightedReducedMeasure a b ε) :=
  ⟨by rw [weightedReducedMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-! ### A common factor of the weights -/

section CommonFactor

variable {k a' b' : ℕ} {ε' : ℝ}

/-- The homeomorphism `TauCeti.Toric.commonFactorOrbitHomeomorph` of orbit spaces, the identity on
points, is measurable for the quotient σ-algebras. -/
theorem measurable_commonFactorOrbitHomeomorph (hk : k ≠ 0) (ha : a = k * a') (hb : b = k * b')
    (hε : ε = k * ε') : Measurable (commonFactorOrbitHomeomorph hk ha hb hε) := by
  have hE := weightedEllipsoid_eq_of_eq_mul hk ha hb hε
  refine measurable_from_quotient.2 ?_
  rw [show commonFactorOrbitHomeomorph hk ha hb hε ∘ Quotient.mk'' =
      Quotient.mk'' ∘ fun z : weightedEllipsoid a b ε ↦
        (⟨z, by rw [← hE]; exact z.property⟩ : weightedEllipsoid a' b' ε') from
    funext fun z ↦ commonFactorOrbitHomeomorph_mk hk ha hb hε z _]
  exact measurable_quotient_mk''.comp measurable_subtypeVal.subtype_mk

/-- The inverse of `TauCeti.Toric.commonFactorOrbitHomeomorph` is measurable for the quotient
σ-algebras. -/
theorem measurable_commonFactorOrbitHomeomorph_symm (hk : k ≠ 0) (ha : a = k * a')
    (hb : b = k * b') (hε : ε = k * ε') :
    Measurable (commonFactorOrbitHomeomorph hk ha hb hε).symm := by
  have hE := weightedEllipsoid_eq_of_eq_mul hk ha hb hε
  refine measurable_from_quotient.2 ?_
  rw [show (commonFactorOrbitHomeomorph hk ha hb hε).symm ∘ Quotient.mk'' =
      Quotient.mk'' ∘ fun z : weightedEllipsoid a' b' ε' ↦
        (⟨z, by rw [hE]; exact z.property⟩ : weightedEllipsoid a b ε) from
    funext fun z ↦ (Homeomorph.symm_apply_eq _).2
      (commonFactorOrbitHomeomorph_mk hk ha hb hε ⟨z, by rw [hE]; exact z.property⟩
        z.property).symm]
  exact measurable_quotient_mk''.comp measurable_subtypeVal.subtype_mk

/-- The homeomorphism `TauCeti.Toric.commonFactorOrbitHomeomorph` of orbit spaces, as a measurable
equivalence for the quotient σ-algebras. -/
private def commonFactorOrbitMeasurableEquiv (hk : k ≠ 0) (ha : a = k * a') (hb : b = k * b')
    (hε : ε = k * ε') :
    MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε) ≃ᵐ
      MulAction.orbitRel.Quotient Circle (weightedEllipsoid a' b' ε') where
  toEquiv := (commonFactorOrbitHomeomorph hk ha hb hε).toEquiv
  measurable_toFun := measurable_commonFactorOrbitHomeomorph hk ha hb hε
  measurable_invFun := measurable_commonFactorOrbitHomeomorph_symm hk ha hb hε

private theorem coe_commonFactorOrbitMeasurableEquiv (hk : k ≠ 0) (ha : a = k * a')
    (hb : b = k * b') (hε : ε = k * ε') :
    ⇑(commonFactorOrbitMeasurableEquiv hk ha hb hε) = commonFactorOrbitHomeomorph hk ha hb hε :=
  rfl

/-- Two maps on equal subsets of a measure space that agree pointwise pull a set back to sets of
the same measure for the restricted measure. -/
private theorem comap_val_preimage_eq_of_eq {α X : Type*} [MeasureSpace α] {U V : Set α}
    (hUV : U = V) {f : U → X} {f' : V → X} (hf : ∀ (w : U) (hw : (w : α) ∈ V), f w = f' ⟨w, hw⟩)
    (S : Set X) :
    volume.comap Subtype.val (f ⁻¹' S) = volume.comap Subtype.val (f' ⁻¹' S) := by
  subst hUV
  rw [show f = f' from funext fun w ↦ hf w w.property]

/-- The homeomorphism of orbit spaces carries the slice chart over `z₁ ≠ 0` for the weights
`(k a, k b)` at the level `k ε` to the slice chart for `(a, b)` at the level `ε`, on the same
disc. -/
private theorem commonFactorOrbitHomeomorph_weightedSliceChartFst [NeZero a] [NeZero (k * a)]
    (hk : k ≠ 0) (w : weightedSliceDisc (k * b) (k * ε)) (hw : (w : ℂ) ∈ weightedSliceDisc b ε) :
    commonFactorOrbitHomeomorph hk rfl rfl rfl (weightedSliceChartFst (k * a) (k * b) (k * ε) w) =
      weightedSliceChartFst a b ε ⟨w, hw⟩ := by
  have hmem : weightedSliceFst (k * a) (k * b) (k * ε) w ∈ weightedEllipsoid a b ε := by
    rw [weightedSliceFst_mul_mul_mul hk]
    exact weightedSliceFst_mem_weightedEllipsoid (NeZero.pos a) (mem_weightedSliceDisc.1 hw).le
  rw [weightedSliceChartFst_apply, weightedSliceChartFst_apply,
    commonFactorOrbitHomeomorph_mk hk rfl rfl rfl _ hmem]
  exact congrArg (Quotient.mk _) (Subtype.ext (congrFun (weightedSliceFst_mul_mul_mul hk) w))

/-- The homeomorphism of orbit spaces carries the slice chart over `z₂ ≠ 0` for the weights
`(k a, k b)` at the level `k ε` to the slice chart for `(a, b)` at the level `ε`, on the same
disc. -/
private theorem commonFactorOrbitHomeomorph_weightedSliceChartSnd [NeZero b] [NeZero (k * b)]
    (hk : k ≠ 0) (u : weightedSliceDisc (k * a) (k * ε)) (hu : (u : ℂ) ∈ weightedSliceDisc a ε) :
    commonFactorOrbitHomeomorph hk rfl rfl rfl (weightedSliceChartSnd (k * a) (k * b) (k * ε) u) =
      weightedSliceChartSnd a b ε ⟨u, hu⟩ := by
  have hmem : weightedSliceSnd (k * a) (k * b) (k * ε) u ∈ weightedEllipsoid a b ε := by
    rw [weightedSliceSnd_mul_mul_mul hk]
    exact weightedSliceSnd_mem_weightedEllipsoid (NeZero.pos b) (mem_weightedSliceDisc.1 hu).le
  rw [weightedSliceChartSnd_apply, weightedSliceChartSnd_apply,
    commonFactorOrbitHomeomorph_mk hk rfl rfl rfl _ hmem]
  exact congrArg (Quotient.mk _) (Subtype.ext (congrFun (weightedSliceSnd_mul_mul_mul hk) u))

/-- The area of the set of points of the slice disc whose slice chart over `z₁ ≠ 0` for
`(k a, k b, k ε)` lands in the preimage of `S` is the area of the set of points whose slice
chart for `(a, b, ε)` lands in `S`: the two charts agree on the common disc. -/
private theorem comap_val_preimage_weightedSliceChartFst_commonFactorOrbitHomeomorph [NeZero a]
    [NeZero (k * a)] (hk : k ≠ 0)
    (S : Set (MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε))) :
    volume.comap Subtype.val (weightedSliceChartFst (k * a) (k * b) (k * ε) ⁻¹'
        (commonFactorOrbitHomeomorph hk rfl rfl rfl ⁻¹' S)) =
      volume.comap Subtype.val (weightedSliceChartFst a b ε ⁻¹' S) :=
  comap_val_preimage_eq_of_eq (congrArg SetLike.coe (weightedSliceDisc_mul_mul hk))
    (commonFactorOrbitHomeomorph_weightedSliceChartFst hk) S

/-- The area of the set of points of the slice disc whose slice chart over `z₂ ≠ 0` for
`(k a, k b, k ε)` lands in the preimage of `S` is the area of the set of points whose slice
chart for `(a, b, ε)` lands in `S`: the two charts agree on the common disc. -/
private theorem comap_val_preimage_weightedSliceChartSnd_commonFactorOrbitHomeomorph [NeZero b]
    [NeZero (k * b)] (hk : k ≠ 0)
    (S : Set (MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε))) :
    volume.comap Subtype.val (weightedSliceChartSnd (k * a) (k * b) (k * ε) ⁻¹'
        (commonFactorOrbitHomeomorph hk rfl rfl rfl ⁻¹' S)) =
      volume.comap Subtype.val (weightedSliceChartSnd a b ε ⁻¹' S) :=
  comap_val_preimage_eq_of_eq (congrArg SetLike.coe (weightedSliceDisc_mul_mul hk))
    (commonFactorOrbitHomeomorph_weightedSliceChartSnd hk) S

/-- **The full-isotropy area of an ineffective weighted quotient.** Let `k ≠ 0`, `a = k a'`,
`b = k b'` and `ε = k ε'`. The ellipsoids `E(a, b, ε)` and `E(a', b', ε')` are the same subset of
`ℂ²`, with the same circle orbits, and `TauCeti.Toric.commonFactorOrbitHomeomorph` identifies their
orbit spaces by the identity on points. It carries the weighted area measure of the weights
`(a, b)`, which weights every orbit by the inverse order of its full stabilizer, including the
ineffective `k`-th roots of unity, to `1 / k` times the weighted area measure of the weights
`(a', b')`. For `(a', b') = (1, 1)` at the level `ε' = c / k` this compares the area `2 π c / k` of
the effective quotient with the full-isotropy area `2 π c / k²` of the action with weights `(k, k)`
at the level `c` (`TauCeti.Toric.weightedReducedMeasure_univ`). -/
theorem map_commonFactorOrbitHomeomorph_weightedReducedMeasure [NeZero a] [NeZero a'] (hk : k ≠ 0)
    (ha : a = k * a') (hb : b = k * b') (hε : ε = k * ε') :
    (weightedReducedMeasure a b ε).map (commonFactorOrbitHomeomorph hk ha hb hε) =
      (k : ℝ≥0∞)⁻¹ • weightedReducedMeasure a' b' ε' := by
  subst ha hb hε
  ext S hS
  rw [Measure.map_apply (measurable_commonFactorOrbitHomeomorph hk rfl rfl rfl) hS,
    weightedReducedMeasure_apply (measurable_commonFactorOrbitHomeomorph hk rfl rfl rfl hS),
    smul_apply, weightedReducedMeasure_apply hS, smul_eq_mul,
    comap_val_preimage_weightedSliceChartFst_commonFactorOrbitHomeomorph hk, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  ring

/-- **`∫_effective = k ∫_full`.** With `k ≠ 0`, `a = k a'`, `b = k b'` and `ε = k ε'`, the integral
of a function over the orbit space of `E(a', b', ε')` against the weighted area measure
of the weights `(a', b')` is `k` times the integral of the same function, read through the identity
on points `TauCeti.Toric.commonFactorOrbitHomeomorph`, against the full-isotropy weighted area
measure of the weights `(a, b)`. When `a'` and `b'` are coprime, the first measure is the area of
the effective quotient. -/
theorem lintegral_weightedReducedMeasure_eq_mul_lintegral_commonFactorOrbitHomeomorph [NeZero a]
    [NeZero a'] (hk : k ≠ 0) (ha : a = k * a') (hb : b = k * b') (hε : ε = k * ε')
    (g : MulAction.orbitRel.Quotient Circle (weightedEllipsoid a' b' ε') → ℝ≥0∞) :
    ∫⁻ y, g y ∂weightedReducedMeasure a' b' ε' =
      k * ∫⁻ x, g (commonFactorOrbitHomeomorph hk ha hb hε x) ∂weightedReducedMeasure a b ε := by
  -- The identity on points is measurable in both directions, so `g` need not be measurable.
  rw [← coe_commonFactorOrbitMeasurableEquiv hk ha hb hε, ← lintegral_map_equiv,
    coe_commonFactorOrbitMeasurableEquiv, map_commonFactorOrbitHomeomorph_weightedReducedMeasure,
    lintegral_smul_measure,
    smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hk)
      (ENNReal.natCast_ne_top k), one_mul]

/-- The area measure of the slice chart over `z₂ ≠ 0`, divided by `b`, behaves like the weighted
area measure under a common factor of the weights. -/
private theorem map_commonFactorOrbitHomeomorph_smul_map_weightedSliceChartSnd [NeZero b]
    [NeZero b'] (hk : k ≠ 0) (ha : a = k * a') (hb : b = k * b') (hε : ε = k * ε') :
    ((b : ℝ≥0∞)⁻¹ • (volume.comap Subtype.val).map (weightedSliceChartSnd a b ε)).map
        (commonFactorOrbitHomeomorph hk ha hb hε) =
      (k : ℝ≥0∞)⁻¹ • ((b' : ℝ≥0∞)⁻¹ •
        (volume.comap Subtype.val).map (weightedSliceChartSnd a' b' ε')) := by
  subst ha hb hε
  ext S hS
  rw [Measure.map_apply (measurable_commonFactorOrbitHomeomorph hk rfl rfl rfl) hS, smul_apply,
    smul_apply, smul_apply,
    Measure.map_apply measurable_weightedSliceChartSnd
      (measurable_commonFactorOrbitHomeomorph hk rfl rfl rfl hS),
    Measure.map_apply measurable_weightedSliceChartSnd hS, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    comap_val_preimage_weightedSliceChartSnd_commonFactorOrbitHomeomorph hk, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  ring

end CommonFactor

/-! ### Chart independence -/

/-- **The weighted area measure does not depend on the slice chart.** For all positive weights,
it is also the area measure of the slice chart over `z₂ ≠ 0`, divided by the order `b` of its
residual group `ℤ / b`. For weights with greatest common divisor `g`, both measures are carried by
`TauCeti.Toric.commonFactorOrbitHomeomorph` to `1 / g` times the corresponding measures of the
coprime weights `(a / g, b / g)`, where they agree. -/
theorem weightedReducedMeasure_eq_smul_map_weightedSliceChartSnd [NeZero a] [NeZero b] :
    weightedReducedMeasure a b ε =
      (b : ℝ≥0∞)⁻¹ • (volume.comap Subtype.val).map (weightedSliceChartSnd a b ε) := by
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b (NeZero.pos a)
  have : NeZero (a / a.gcd b) := ⟨(Nat.div_gcd_pos_of_pos_left b (NeZero.pos a)).ne'⟩
  have : NeZero (b / a.gcd b) := ⟨(Nat.div_gcd_pos_of_pos_right a (NeZero.pos b)).ne'⟩
  have ha := (Nat.mul_div_cancel' (a.gcd_dvd_left b)).symm
  have hb := (Nat.mul_div_cancel' (a.gcd_dvd_right b)).symm
  have hε := (mul_div_cancel₀ ε (Nat.cast_ne_zero.2 hg.ne')).symm
  set e := commonFactorOrbitMeasurableEquiv hg.ne' ha hb hε
  rw [← e.map_symm_map (μ := weightedReducedMeasure a b ε),
    ← e.map_symm_map (μ := (b : ℝ≥0∞)⁻¹ • _), coe_commonFactorOrbitMeasurableEquiv,
    map_commonFactorOrbitHomeomorph_weightedReducedMeasure,
    map_commonFactorOrbitHomeomorph_smul_map_weightedSliceChartSnd,
    weightedReducedMeasure_eq_smul_map_weightedSliceChartSnd_of_coprime
      (Nat.coprime_div_gcd_div_gcd hg)]

/-- **The change of slice charts preserves the weighted integral.** For a measurable function `g`
on the orbit space `E / S¹` of the ellipsoid `E : a |z₁|² + b |z₂|² = 2 ε`, with positive weights,
the integral of `g` over the slice chart over `z₁ ≠ 0`, weighted by the inverse order `1 / a` of its
residual group `ℤ / a`, equals the integral of `g` over the slice chart over `z₂ ≠ 0`, weighted by
`1 / b`. Both discs carry Lebesgue measure, the area measure of the restriction of
`dx₁ ∧ dy₁ + dx₂ ∧ dy₂` to each slice. -/
theorem inv_mul_lintegral_weightedSliceChartFst_eq_inv_mul_lintegral_weightedSliceChartSnd
    [NeZero a] [NeZero b]
    {g : MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε) → ℝ≥0∞} (hg : Measurable g) :
    (a : ℝ≥0∞)⁻¹ * ∫⁻ w, g (weightedSliceChartFst a b ε w) ∂(volume.comap Subtype.val) =
      (b : ℝ≥0∞)⁻¹ * ∫⁻ u, g (weightedSliceChartSnd a b ε u) ∂(volume.comap Subtype.val) := by
  rw [← lintegral_weightedReducedMeasure hg,
    weightedReducedMeasure_eq_smul_map_weightedSliceChartSnd, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hg measurable_weightedSliceChartSnd]

/-- **The two slices give the same weighted integral.** Let `F` be a measurable function on `ℂ²`
invariant under the weighted rotations along the ellipsoid `a |z₁|² + b |z₂|² = 2 ε`, with positive
weights. Its integral over the slice over `z₁ ≠ 0`, weighted by the inverse order `1 / a` of the
residual group of that slice, equals its integral over the slice over `z₂ ≠ 0`, weighted by
`1 / b`. The function `F` descends to the orbit space, where the charts agree. -/
theorem inv_mul_setLIntegral_weightedSliceFst_eq_inv_mul_setLIntegral_weightedSliceSnd [NeZero a]
    [NeZero b] {F : ℂ × ℂ → ℝ≥0∞} (hFm : Measurable F)
    (hF : ∀ u, ∀ z ∈ weightedEllipsoid a b ε, F (weightedRotation a b u z) = F z) :
    (a : ℝ≥0∞)⁻¹ * ∫⁻ w in weightedSliceDisc b ε, F (weightedSliceFst a b ε w) =
      (b : ℝ≥0∞)⁻¹ * ∫⁻ u in weightedSliceDisc a ε, F (weightedSliceSnd a b ε u) := by
  let g : MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε) → ℝ≥0∞ :=
    Quotient.lift (fun z ↦ F z) fun z w h ↦ by
      obtain ⟨u, rfl⟩ := h
      exact (congrArg F (coe_smul_weightedEllipsoid u w)).trans (hF u _ w.property)
  have hg : Measurable g := measurable_from_quotient.2 (hFm.comp measurable_subtypeVal)
  rw [← lintegral_subtype_comap (weightedSliceDisc b ε).isOpen.measurableSet,
    ← lintegral_subtype_comap (weightedSliceDisc a ε).isOpen.measurableSet]
  have h := inv_mul_lintegral_weightedSliceChartFst_eq_inv_mul_lintegral_weightedSliceChartSnd hg
  simp only [weightedSliceChartFst_apply, weightedSliceChartSnd_apply] at h
  exact h

/-- Integration against the weighted area measure, in the slice chart over `z₂ ≠ 0`. -/
theorem lintegral_weightedReducedMeasure_eq_weightedSliceChartSnd [NeZero a] [NeZero b]
    {g : MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂weightedReducedMeasure a b ε =
      (b : ℝ≥0∞)⁻¹ * ∫⁻ u, g (weightedSliceChartSnd a b ε u) ∂(volume.comap Subtype.val) := by
  rw [lintegral_weightedReducedMeasure hg,
    inv_mul_lintegral_weightedSliceChartFst_eq_inv_mul_lintegral_weightedSliceChartSnd hg]

/-- The weighted area of a measurable set of orbits, in the slice chart over `z₂ ≠ 0`. -/
theorem weightedReducedMeasure_apply_eq_weightedSliceChartSnd [NeZero a] [NeZero b]
    {S : Set (MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε))}
    (hS : MeasurableSet S) :
    weightedReducedMeasure a b ε S =
      (b : ℝ≥0∞)⁻¹ * volume.comap Subtype.val (weightedSliceChartSnd a b ε ⁻¹' S) := by
  rw [weightedReducedMeasure_eq_smul_map_weightedSliceChartSnd, smul_apply,
    Measure.map_apply measurable_weightedSliceChartSnd hS, smul_eq_mul]

/-! ### The poles -/

/-- A set of orbits cut out by a closed condition invariant under the weighted rotations is
measurable, since its preimage in the ellipsoid is the set of points satisfying the condition. -/
private theorem measurableSet_image_mk_setOf {p : ℂ × ℂ → Prop}
    (hp : ∀ u z, p (weightedRotation a b u z) ↔ p z) (hpc : IsClosed {z | p z}) :
    MeasurableSet (Quotient.mk (MulAction.orbitRel Circle (weightedEllipsoid a b ε)) ''
      {z : weightedEllipsoid a b ε | p z}) := by
  have hpre : Quotient.mk _ ⁻¹' (Quotient.mk (MulAction.orbitRel Circle
      (weightedEllipsoid a b ε)) '' {z : weightedEllipsoid a b ε | p z}) =
        {z : weightedEllipsoid a b ε | p z} := by
    refine Subset.antisymm (fun z ⟨y, hy, hyz⟩ ↦ ?_) (subset_preimage_image _ _)
    obtain ⟨u, rfl⟩ := Quotient.exact hyz
    exact (hp u z).1 hy
  refine measurableSet_quotient.2 ?_
  rw [Quotient.mk''_eq_mk, hpre]
  exact (hpc.preimage continuous_subtypeVal).measurableSet

/-- **The pole `z₁ = 0` is null.** The orbit of the points of the ellipsoid with `z₁ = 0`, the only
orbit the slice chart over `z₁ ≠ 0` omits, has weighted area zero. -/
theorem weightedReducedMeasure_image_mk_setOf_fst_eq_zero [NeZero a] :
    weightedReducedMeasure a b ε
      (Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).1 = 0}) = 0 := by
  have hpre : weightedSliceChartFst a b ε ⁻¹'
      (Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).1 = 0}) = ∅ := by
    refine eq_empty_of_forall_notMem fun w ⟨y, hy, hyw⟩ ↦ ?_
    rw [weightedSliceChartFst_apply] at hyw
    obtain ⟨u, rfl⟩ := Quotient.exact hyw
    refine weightedSliceFst_fst_ne_zero (NeZero.pos a) (mem_weightedSliceDisc.1 w.property) ?_
    simpa using hy
  rw [weightedReducedMeasure_apply (measurableSet_image_mk_setOf (fun u z ↦ by simp)
    (isClosed_eq continuous_fst continuous_const)), hpre, measure_empty, mul_zero]

/-- **The pole `z₂ = 0` is null.** For positive weights, the orbit of the points of the ellipsoid
with `z₂ = 0`, the only orbit the slice chart over `z₂ ≠ 0` omits, has weighted area zero. -/
theorem weightedReducedMeasure_image_mk_setOf_snd_eq_zero [NeZero a] [NeZero b] :
    weightedReducedMeasure a b ε
      (Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).2 = 0}) = 0 := by
  have hpre : weightedSliceChartSnd a b ε ⁻¹'
      (Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).2 = 0}) = ∅ := by
    refine eq_empty_of_forall_notMem fun u ⟨y, hy, hyu⟩ ↦ ?_
    rw [weightedSliceChartSnd_apply] at hyu
    obtain ⟨v, rfl⟩ := Quotient.exact hyu
    refine weightedSliceFst_fst_ne_zero (a := b) (b := a) (NeZero.pos b)
      (mem_weightedSliceDisc.1 u.property) ?_
    simpa [weightedSliceSnd_eq_swap] using hy
  rw [weightedReducedMeasure_apply_eq_weightedSliceChartSnd
    (measurableSet_image_mk_setOf (fun u z ↦ by simp) (isClosed_eq continuous_snd
      continuous_const)), hpre, measure_empty, mul_zero]

end TauCeti.Toric
