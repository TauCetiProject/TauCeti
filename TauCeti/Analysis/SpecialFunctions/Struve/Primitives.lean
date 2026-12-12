/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
public import TauCeti.Analysis.SpecialFunctions.Struve.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.DerivDense
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# Primitives of Struve functions

Indefinite integrals of the Struve functions `𝐇_ν` and `𝐋_ν` of `Complex.struveH` and
`Complex.struveL`, and the integral of `t^ν 𝐇_ν(t)` along the segment from the origin, with its
recurrence in the order. For `Re ν > −1` that segment integral converges for every `z` and is a
complex primitive of `z^ν 𝐇_ν(z)` on the slit plane. The derivative formulas use the slit plane
except for the products `z^{−ν} 𝐇_ν(z)` and `z^{−ν} 𝐋_ν(z)`, whose branch powers cancel on the
whole complex plane.

## Main definitions

* `Complex.struveHPrimitive`: the segment integral `f_ν(z) = ∫₀^z t^ν 𝐇_ν(t) dt` along
  `[0, z]`, with the principal power (DLMF 11.7.5).

## Main results

* `Complex.hasDerivAt_cpow_mul_struveH`, `Complex.hasDerivAt_cpow_mul_struveL`:
  `(z^ν 𝐇_ν)′ = z^ν 𝐇_{ν−1}` and `(z^ν 𝐋_ν)′ = z^ν 𝐋_{ν−1}` (DLMF 11.7.1, 11.7.3).
* `Complex.hasDerivAt_cpow_neg_mul_struveH`, `Complex.hasDerivAt_cpow_neg_mul_struveL`:
  `(z^{−ν} 𝐇_ν)′ = 2^{−ν}/(√π Γ(ν + 3/2)) − z^{−ν} 𝐇_{ν+1}` and
  `(z^{−ν} 𝐋_ν)′ = 2^{−ν}/(√π Γ(ν + 3/2)) + z^{−ν} 𝐋_{ν+1}` (DLMF 11.7.2, 11.7.4). With
  `C = 2^{−ν}/(√π Γ(ν + 3/2))`, the functions `C z − z^{−ν} 𝐇_ν(z)` and `z^{−ν} 𝐋_ν(z) − C z` are
  therefore primitives of `z^{−ν} 𝐇_{ν+1}` and `z^{−ν} 𝐋_{ν+1}`.
* `Complex.hasDerivAt_struveHPrimitive`: the derivative is `z^ν 𝐇_ν(z)` on the slit plane for
  `Re ν > −1`; `Complex.struveHPrimitive_zero` gives the normalization at the origin.
* `Complex.struveHPrimitive_add_one`: the recurrence
  `f_{ν+1}(z) = (2ν + 1) f_ν(z) − z^{ν+1} 𝐇_ν(z) + z^{2ν+2}/(2^{ν+1} (ν + 1) √π Γ(ν + 3/2))` for
  `Re ν > −1` and every complex `z` (DLMF 11.7.6).
* `Complex.hasDerivAt_mul_struveH_sub_mul_struveH`: for `ν + ½ ∉ {0, −1, −2, …}` and every pair
  `f`, `g` with the derivatives of a cylinder function of orders `ν` and `ν − 1`, the function
  `√π 2^{ν−1} Γ(ν + ½) z (f 𝐇_{ν−1} − g 𝐇_ν)` is a primitive of `z^ν f` (DLMF 10.22.2);
  `Complex.hasDerivAt_besselJ_struveH` is the case of the Bessel function `J_ν`.
* `Complex.hasDerivAt_mul_struveL_sub_mul_struveL` and `Complex.hasDerivAt_besselI_struveL`: the
  same for modified cylinder functions, `𝐋_ν` and `I_ν` (DLMF 10.43.2).

## Implementation notes

DLMF 11.7.6 prints the last numerator as `(z²/2)^{ν+1}`. With principal powers that agrees with
`z^{2ν+2}/2^{ν+1}` for every order `ν` when `z ≠ 0` and `−π/2 < ph z ≤ π/2`; outside that sector
the two can still agree for particular orders (for instance integer `ν`), but not in general. The
recurrence holds for every complex `z` in the second form, which is the one used here.

The cylinder functions of DLMF 10.22.2 and 10.43.2 enter only through their two first-order
derivative formulas, so those are the hypotheses of the general statements.

## References

* Prior formalization: [lean-DLMF](https://github.com/bjbraams/lean-DLMF), by B. Braams,
  `lean-DLMF`, `DLMF/Struve/Properties.lean` and
  `DLMF/Struve/Representations/BarnesAndSonine.lean`. The recurrence for the segment integral
  follows the argument formalized there, with AI assistance (Claude).
* *NIST Digital Library of Mathematical Functions*, §11.7(i), <https://dlmf.nist.gov/11.7>,
  and 10.22.2, 10.43.2.
* I. S. Gradshteyn and I. M. Ryzhik, *Table of Integrals, Series, and Products*, 7th ed.,
  8.553.2–8.553.3.
-/

public section

noncomputable section

open scoped Real Topology
open MeasureTheory Set

namespace Complex

/-! ### Derivatives of `z^{±ν} 𝐇_ν` and `z^{±ν} 𝐋_ν` -/

/-- If `S′(z) = a − (ν/z) S(z)` at `z` in the slit plane, then `(w^ν S(w))′ = z^ν a` at `z`. -/
private theorem hasDerivAt_cpow_mul_of_hasDerivAt {ν a z : ℂ} {S : ℂ → ℂ} (hz : z ∈ slitPlane)
    (hS : HasDerivAt S (a - ν / z * S z) z) : HasDerivAt (fun w => w ^ ν * S w) (z ^ ν * a) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (((hasDerivAt_id' z).cpow_const (c := ν) hz).mul hS).congr_deriv ?_
  rw [cpow_sub _ _ hz0, cpow_one]
  field_simp
  ring

/-- **DLMF 11.7.1**: the derivative of `z^ν 𝐇_ν(z)` on the slit plane is `z^ν 𝐇_{ν−1}(z)`. -/
theorem hasDerivAt_cpow_mul_struveH (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ ν * struveH ν w) (z ^ ν * struveH (ν - 1) z) z :=
  hasDerivAt_cpow_mul_of_hasDerivAt hz (hasDerivAt_struveH' ν hz)

/-- **DLMF 11.7.3**: the derivative of `z^ν 𝐋_ν(z)` on the slit plane is `z^ν 𝐋_{ν−1}(z)`. -/
theorem hasDerivAt_cpow_mul_struveL (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ ν * struveL ν w) (z ^ ν * struveL (ν - 1) z) z :=
  hasDerivAt_cpow_mul_of_hasDerivAt hz (hasDerivAt_struveL' ν hz)

/-- The common form of DLMF 11.7.2 and 11.7.4. Let `w^{−ν} S(w)` and `w^{−ν} T(w)` be the entire
functions `w 2^{−ν−1} 𝐅₁₂(3/2, ν + 3/2; σ (w/2)²)` and `w² 2^{−ν−2} 𝐅₁₂(3/2, ν + 5/2; σ (w/2)²)`,
and let `S′(w) = (ν/w) S(w) + σ T(w) + (w/2)^ν c` on the slit plane. Then
`(w^{−ν} S(w))′ = 2^{−ν} c + σ z^{−ν} T(z)` at every `z`. -/
private theorem hasDerivAt_cpow_neg_mul_of_hasDerivAt {ν σ c : ℂ} {S T : ℂ → ℂ}
    (hS0 : ∀ w, w ^ (-ν) * S w =
      w / 2 ^ (ν + 1) * regularizedHGFun {1} {3 / 2, ν + 3 / 2} (σ * (w / 2) ^ 2))
    (hT0 : ∀ w, w ^ (-ν) * T w =
      w ^ 2 / 2 ^ (ν + 2) * regularizedHGFun {1} {3 / 2, ν + 5 / 2} (σ * (w / 2) ^ 2))
    (hS : ∀ w ∈ slitPlane, HasDerivAt S (ν / w * S w + σ * T w + (w / 2) ^ ν * c) w) (z : ℂ) :
    HasDerivAt (fun w => w ^ (-ν) * S w) (2 ^ (-ν) * c + σ * (z ^ (-ν) * T z)) z := by
  have heq : (fun w => w ^ (-ν) * S w) = fun w => w / 2 ^ (ν + 1) *
      regularizedHGFun {1} {3 / 2, ν + 3 / 2} (σ * (w / 2) ^ 2) := funext hS0
  -- Both sides are entire, so the slit-plane computation extends by density.
  have hF : DifferentiableOn ℂ (fun w : ℂ => w / 2 ^ (ν + 1) *
      regularizedHGFun {1} {3 / 2, ν + 3 / 2} (σ * (w / 2) ^ 2)) univ := fun w _ =>
    ((differentiableAt_id.div_const _).mul
      ((differentiable_regularizedHGFun_of_card_le (by simp) _).comp w
        (by fun_prop))).differentiableWithinAt
  have hD : ContinuousOn (fun w : ℂ => 2 ^ (-ν) * c + σ * (w ^ 2 / 2 ^ (ν + 2) *
      regularizedHGFun {1} {3 / 2, ν + 5 / 2} (σ * (w / 2) ^ 2))) univ :=
    (continuous_const.add (continuous_const.mul (((continuous_id.pow 2).div_const _).mul
      ((differentiable_regularizedHGFun_of_card_le (by simp)).continuous.comp
        (by fun_prop))))).continuousOn
  rw [heq, hT0]
  refine hF.hasDerivAt_of_mem_closure isOpen_univ hD (fun w hw => ?_)
    (mem_univ z) (dense_slitPlane z)
  have hw0 := slitPlane_ne_zero hw
  have key : HasDerivAt (fun w => w ^ (-ν) * S w) (2 ^ (-ν) * c + σ * (w ^ (-ν) * T w)) w := by
    refine (((hasDerivAt_id' w).cpow_const (c := -ν) hw).mul (hS w hw)).congr_deriv ?_
    have hp : (w / 2) ^ ν = w ^ ν / 2 ^ ν := by
      simpa using TauCeti.div_ofReal_cpow zero_le_two w ν
    rw [hp, cpow_sub _ _ hw0, cpow_one, cpow_neg, cpow_neg]
    have hwν : w ^ ν ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hw0)
    field_simp
    ring
  rwa [heq, hT0] at key

/-- **DLMF 11.7.2**: the derivative of `z^{−ν} 𝐇_ν(z)` is
`2^{−ν}/(√π Γ(ν + 3/2)) - z^{−ν} 𝐇_{ν+1}(z)`, including on the cut and at zero. -/
theorem hasDerivAt_cpow_neg_mul_struveH (ν z : ℂ) :
    HasDerivAt (fun w => w ^ (-ν) * struveH ν w)
      (2 ^ (-ν) / (√π * Gamma (ν + 3 / 2)) - z ^ (-ν) * struveH (ν + 1) z) z :=
  (hasDerivAt_cpow_neg_mul_of_hasDerivAt (σ := -1) (c := (√π * Gamma (ν + 3 / 2))⁻¹)
    (fun w => by rw [cpow_neg_mul_struveH, neg_one_mul])
    (fun w => by rw [cpow_neg_mul_struveH_add_one, neg_one_mul])
    (fun w hw => (hasDerivAt_struveH ν hw).congr_deriv (by ring)) z).congr_deriv (by ring)

/-- **DLMF 11.7.4**: the derivative of `z^{−ν} 𝐋_ν(z)` is
`2^{−ν}/(√π Γ(ν + 3/2)) + z^{−ν} 𝐋_{ν+1}(z)`, including on the cut and at zero. -/
theorem hasDerivAt_cpow_neg_mul_struveL (ν z : ℂ) :
    HasDerivAt (fun w => w ^ (-ν) * struveL ν w)
      (2 ^ (-ν) / (√π * Gamma (ν + 3 / 2)) + z ^ (-ν) * struveL (ν + 1) z) z :=
  (hasDerivAt_cpow_neg_mul_of_hasDerivAt (σ := 1) (c := (√π * Gamma (ν + 3 / 2))⁻¹)
    (fun w => by rw [cpow_neg_mul_struveL, one_mul])
    (fun w => by rw [cpow_neg_mul_struveL_add_one, one_mul])
    (fun w hw => (hasDerivAt_struveL ν hw).congr_deriv (by ring)) z).congr_deriv (by ring)

/-- The derivative of `z^{ν+1} 𝐇_ν(z)` on the slit plane is
`(2ν + 1) z^ν 𝐇_ν(z) − z^{ν+1} 𝐇_{ν+1}(z) + z^{2ν+1}/(2^ν √π Γ(ν + 3/2))`. -/
theorem hasDerivAt_cpow_add_one_mul_struveH (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ (ν + 1) * struveH ν w)
      ((2 * ν + 1) * (z ^ ν * struveH ν z) - z ^ (ν + 1) * struveH (ν + 1) z +
        z ^ (2 * ν + 1) / (2 ^ ν * (√π * Gamma (ν + 3 / 2)))) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (((hasDerivAt_id' z).cpow_const (c := ν + 1) hz).mul
    (hasDerivAt_struveH ν hz)).congr_deriv ?_
  have h2 : (z / 2) ^ ν = z ^ ν / 2 ^ ν := by
    simpa using TauCeti.div_ofReal_cpow zero_le_two z ν
  have h3 : z ^ (2 * ν + 1) = z ^ ν * z ^ ν * z := by
    have hexp : 2 * ν + 1 = ν + ν + 1 := by ring
    rw [hexp, cpow_add _ _ hz0, cpow_add _ _ hz0, cpow_one]
  rw [h2, h3, add_sub_cancel_right, cpow_add _ _ hz0, cpow_one, div_div]
  field_simp
  ring

/-! ### The integral along a segment from the origin -/

/-- The segment integral `f_ν(z) = ∫₀^z t^ν 𝐇_ν(t) dt` along `[0, z]`, parametrized as `t = s z`
with `0 ≤ s ≤ 1` and with the principal power (DLMF 11.7.5). For `Re ν > −1` the integral
converges for every `z` (`Complex.intervalIntegrable_cpow_mul_struveH_ofReal_mul`) and is a
complex primitive of `z^ν 𝐇_ν(z)` on the slit plane (`Complex.hasDerivAt_struveHPrimitive`);
otherwise it may diverge, and then takes the value `0`. -/
def struveHPrimitive (ν z : ℂ) : ℂ :=
  z * ∫ s : ℝ in 0..1, (s * z) ^ ν * struveH ν (s * z)

/-- The segment integral vanishes at the origin. -/
@[simp]
theorem struveHPrimitive_zero (ν : ℂ) : struveHPrimitive ν 0 = 0 := by
  simp [struveHPrimitive]

/-- The defining formula of `Complex.struveHPrimitive`. -/
theorem struveHPrimitive_def (ν z : ℂ) :
    struveHPrimitive ν z = z * ∫ s : ℝ in 0..1, (s * z) ^ ν * struveH ν (s * z) := (rfl)

/-- Along a ray from the origin, `(s z)^κ 𝐇_μ(s z)` is the power `s^{κ+μ+1}` times a function
that is continuous in `s`. -/
private theorem cpow_mul_struveH_ofReal_mul (κ μ z : ℂ) {s : ℝ} (hs : 0 < s) :
    (s * z) ^ κ * struveH μ (s * z) = (s : ℂ) ^ (κ + μ + 1) *
      (z ^ κ * (z / 2) ^ (μ + 1) * regularizedHGFun {1} {3 / 2, μ + 3 / 2} (-(s * z / 2) ^ 2)) := by
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have h : (s : ℂ) ^ (κ + μ + 1) = (s : ℂ) ^ κ * (s : ℂ) ^ (μ + 1) := by
    rw [add_assoc, cpow_add _ _ hs0]
  have hscale : (s : ℂ) * z / 2 = s * (z / 2) := by ring
  rw [struveH_def, hscale, ofReal_mul_cpow hs.le,
    ofReal_mul_cpow hs.le, h]
  ring

/-- The series factor of the Struve function is continuous along a ray. -/
private theorem continuous_struveSeries_ofReal_mul (μ z : ℂ) :
    Continuous fun s : ℝ => regularizedHGFun {1} {3 / 2, μ + 3 / 2} (-(s * z / 2) ^ 2) :=
  (differentiable_regularizedHGFun_of_card_le (by simp)).continuous.comp (by fun_prop)

/-- The function `s ↦ (s z)^κ 𝐇_μ(s z)` is integrable on `[0, 1]` when `Re (κ + μ + 1) > −1`. In
particular the integral defining `Complex.struveHPrimitive` converges for `Re ν > −1`. -/
theorem intervalIntegrable_cpow_mul_struveH_ofReal_mul {κ μ : ℂ} (h : -1 < (κ + μ + 1).re)
    (z : ℂ) :
    IntervalIntegrable (fun s : ℝ => ((s : ℂ) * z) ^ κ * struveH μ (s * z)) volume 0 1 := by
  have h1 : IntervalIntegrable (fun s : ℝ => (s : ℂ) ^ (κ + μ + 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_cpow' h
  have hc : Continuous fun s : ℝ => z ^ κ * (z / 2) ^ (μ + 1) *
      regularizedHGFun {1} {3 / 2, μ + 3 / 2} (-(s * z / 2) ^ 2) :=
    continuous_const.mul (continuous_struveSeries_ofReal_mul μ z)
  refine (h1.mul_continuousOn hc.continuousOn).congr fun s hs => ?_
  rw [uIoc_of_le zero_le_one] at hs
  exact (cpow_mul_struveH_ofReal_mul κ μ z hs.1).symm

/-- Factoring out the powers writes the segment integral as an explicit power of `z` times the
integral of the scalar weight `s^{2ν+1}` against an entire function of `s z`. The factorization
holds for every `ν`; the weight is integrable on `[0, 1]` when `Re ν > −1`. -/
private theorem struveHPrimitive_eq_mul_integral (ν z : ℂ) :
    struveHPrimitive ν z = z * (z ^ ν * (z / 2) ^ (ν + 1)) *
      ∫ s : ℝ in 0..1, (s : ℂ) ^ (ν + ν + 1) *
        regularizedHGFun {1} {3 / 2, ν + 3 / 2} (-(s * z / 2) ^ 2) := by
  rw [struveHPrimitive_def, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro s hs
  dsimp only
  rw [cpow_mul_struveH_ofReal_mul ν ν z hs.1]
  ring

/-- For `Re ν > −1`, the integral factor of `Complex.struveHPrimitive` is an entire function. -/
private theorem differentiable_integral_struveSeries {ν : ℂ} (hν : -1 < ν.re) :
    Differentiable ℂ fun w : ℂ => ∫ s : ℝ in 0..1, (s : ℂ) ^ (ν + ν + 1) *
      regularizedHGFun {1} {3 / 2, ν + 3 / 2} (-(s * w / 2) ^ 2) := by
  intro z
  let G : ℂ → ℂ := fun w => regularizedHGFun {1} {3 / 2, ν + 3 / 2} (-(w / 2) ^ 2)
  have hG : Differentiable ℂ G := fun w =>
    (differentiable_regularizedHGFun_of_card_le (by simp) _).comp w (by fun_prop)
  have hGc : Continuous fun p : ℝ × ℂ => G (p.1 * p.2) := hG.continuous.comp (by fun_prop)
  have hw : IntegrableOn (fun s : ℝ => (s : ℂ) ^ (ν + ν + 1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith))
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall z 1)).exists_bound_of_continuousOn hGc.continuousOn
  -- The integrable power controls the endpoint; compactness bounds the entire series factor.
  have hd := TauCeti.hasDerivAt_integral_of_dominated_of_differentiableOn
    (μ := volume.restrict (Ioc (0 : ℝ) 1)) (U := Metric.ball z 1) (w₀ := z)
    (F := fun w s => (s : ℂ) ^ (ν + ν + 1) * G (s * w))
    (bound := fun s => ‖(s : ℂ) ^ (ν + ν + 1)‖ * C)
    Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one) ?_ ?_ (hw.norm.mul_const C) ?_
  · simpa only [intervalIntegral.integral_of_le zero_le_one] using hd.differentiableAt
  · intro w _
    exact hw.aestronglyMeasurable.mul ((hGc.comp (by fun_prop :
      Continuous fun s : ℝ => (s, w))).aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs w hwball
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC (s, w)
      ⟨Ioc_subset_Icc_self hs, Metric.ball_subset_closedBall hwball⟩) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun s w _ =>
      (differentiableAt_const _).mul ((hG (s * w)).comp w (by fun_prop)) |>.differentiableWithinAt

/-- For `Re ν > −1`, the segment integral is complex differentiable on the slit plane. -/
private theorem differentiableAt_struveHPrimitive {ν z : ℂ} (hν : -1 < ν.re)
    (hz : z ∈ slitPlane) : DifferentiableAt ℂ (struveHPrimitive ν) z := by
  have heq : struveHPrimitive ν = fun w => _ := funext (struveHPrimitive_eq_mul_integral ν)
  rw [heq]
  exact (differentiableAt_id.mul (((hasDerivAt_id' z).cpow_const hz).differentiableAt.mul
    (((hasDerivAt_id' z).div_const 2).cpow_const
      (TauCeti.div_ofReal_mem_slitPlane hz two_pos)).differentiableAt)).mul
    (differentiable_integral_struveSeries hν z)

/-- **DLMF 11.7.5**: for `Re ν > −1`, the segment integral has derivative `z^ν 𝐇_ν(z)`
on the slit plane. -/
theorem hasDerivAt_struveHPrimitive {ν z : ℂ} (hν : -1 < ν.re) (hz : z ∈ slitPlane) :
    HasDerivAt (struveHPrimitive ν) (z ^ ν * struveH ν z) z := by
  let f : ℝ → ℂ := fun s => (s * z) ^ ν * struveH ν (s * z)
  have hi : IntervalIntegrable f volume 0 1 :=
    intervalIntegrable_cpow_mul_struveH_ofReal_mul (by simp; linarith) z
  have hfc (s : ℝ) (hs : 0 < s) : ContinuousAt f s := by
    have hsz := TauCeti.ofReal_mul_mem_slitPlane hs hz
    have hp : ContinuousAt (fun t : ℝ => (t : ℂ) * z) s := by fun_prop
    exact ((((hasDerivAt_id' (s * z)).cpow_const (c := ν) hsz).continuousAt.mul
      (analyticAt_struveH ν hsz).continuousAt).comp
        (f := fun t : ℝ => (t : ℂ) * z) hp)
  have hc : ContinuousAt f 1 := hfc 1 zero_lt_one
  have hm : StronglyMeasurableAtFilter f (nhds (1 : ℝ)) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      (fun s hs => (hfc s hs).continuousWithinAt) 1 zero_lt_one
  -- Once complex differentiability is known, the real radial derivative determines it.
  have hrad : (fun r : ℝ => struveHPrimitive ν (r * z)) =
      fun r => z * ∫ s : ℝ in 0..r, f s := by
    funext r
    rw [struveHPrimitive_def, mul_comm (r : ℂ) z, mul_assoc]
    congr 1
    have hscale := intervalIntegral.smul_integral_comp_mul_right f r (a := 0) (b := 1)
    simpa only [f, Complex.real_smul, smul_eq_mul, zero_mul, one_mul, mul_zero, mul_one, ofReal_mul,
      mul_assoc, mul_left_comm, mul_comm] using hscale
  have hreal := (intervalIntegral.integral_hasDerivAt_right hi hm hc).const_mul z
  rw [← hrad] at hreal
  have hd := (differentiableAt_struveHPrimitive hν hz).hasDerivAt
  have hdr : HasDerivAt (struveHPrimitive ν) (deriv (struveHPrimitive ν) z)
      ((1 : ℝ) * z) := by simpa only [ofReal_one, one_mul] using hd
  have hcomp := hdr.scomp (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).ofReal_comp.mul_const z)
  have heq := hcomp.unique hreal
  simp only [ofReal_one, one_mul, smul_eq_mul, f] at heq
  exact hd.congr_deriv (mul_left_cancel₀ (slitPlane_ne_zero hz) heq)

/-- On the slit plane and for `ν ≠ −1`, the function
`−z^{ν+1} 𝐇_ν(z) + z^{2ν+2}/(2^{ν+1} (ν + 1) √π Γ(ν + 3/2))` has the derivative
`z^{ν+1} 𝐇_{ν+1}(z) − (2ν + 1) z^ν 𝐇_ν(z)`. -/
theorem hasDerivAt_neg_cpow_add_one_mul_struveH_add {ν : ℂ} (hν : ν + 1 ≠ 0) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => -(w ^ (ν + 1) * struveH ν w) +
        w ^ (2 * ν + 2) / (2 ^ (ν + 1) * (ν + 1) * (√π * Gamma (ν + 3 / 2))))
      (z ^ (ν + 1) * struveH (ν + 1) z - (2 * ν + 1) * (z ^ ν * struveH ν z)) z := by
  have h2 : (2 : ℂ) ^ ν ≠ 0 := cpow_ne_zero_iff.2 (Or.inl two_ne_zero)
  have hp := ((hasDerivAt_id' z).cpow_const (c := 2 * ν + 2) hz).div_const
    (2 ^ (ν + 1) * (ν + 1) * (√π * Gamma (ν + 3 / 2)))
  refine ((hasDerivAt_cpow_add_one_mul_struveH ν hz).neg.add hp).congr_deriv ?_
  have e : (2 * ν + 2) * z ^ (2 * ν + 2 - 1) * 1 /
      (2 ^ (ν + 1) * (ν + 1) * (√π * Gamma (ν + 3 / 2))) =
      z ^ (2 * ν + 1) / (2 ^ ν * (√π * Gamma (ν + 3 / 2))) := by
    have hexp : 2 * ν + 2 - 1 = 2 * ν + 1 := by ring
    rw [hexp, cpow_add _ _ two_ne_zero, cpow_one,
      ← div_div (z ^ (2 * ν + 1)), ← div_div _ ((2 : ℂ) ^ ν * 2 * (ν + 1))]
    congr 1
    field_simp
  rw [e]
  ring

/-- The recurrence `Complex.struveHPrimitive_add_one` on the slit plane, where the segment
integrals are differentiable along the ray from the origin. -/
private theorem struveHPrimitive_add_one_of_mem_slitPlane {ν : ℂ} (hν : -1 < ν.re) {z : ℂ}
    (hz : z ∈ slitPlane) :
    struveHPrimitive (ν + 1) z = (2 * ν + 1) * struveHPrimitive ν z - z ^ (ν + 1) * struveH ν z +
      z ^ (2 * ν + 2) / (2 ^ (ν + 1) * (ν + 1) * (√π * Gamma (ν + 3 / 2))) := by
  have hν1 : ν + 1 ≠ 0 := fun h => by
    have := congrArg re h
    simp at this
    linarith
  have hν2 : 2 * ν + 2 ≠ 0 := fun h => hν1 (by linear_combination h / 2)
  set D : ℂ := 2 ^ (ν + 1) * (ν + 1) * (√π * Gamma (ν + 3 / 2))
  set G : ℂ → ℂ := fun w => -(w ^ (ν + 1) * struveH ν w) + w ^ (2 * ν + 2) / D with hG
  -- along the ray, `G (s z) = s^{2ν+2} ψ(s)` with `ψ` continuous
  set ψ : ℝ → ℂ := fun s => -(z ^ (ν + 1) * (z / 2) ^ (ν + 1) *
    regularizedHGFun {1} {3 / 2, ν + 3 / 2} (-(s * z / 2) ^ 2)) + z ^ (2 * ν + 2) / D with hψ
  have hφ : ∀ s : ℝ, 0 ≤ s → G (s * z) = (s : ℂ) ^ (2 * ν + 2) * ψ s := by
    intro s hs
    rcases hs.eq_or_lt with rfl | hpos
    · simp [hG, zero_cpow hν1, zero_cpow hν2]
    · simp only [hG, hψ]
      have hexp : ν + 1 + ν + 1 = 2 * ν + 2 := by ring
      rw [cpow_mul_struveH_ofReal_mul (ν + 1) ν z hpos, ofReal_mul_cpow hpos.le, hexp]
      ring
  have hcont : ContinuousOn (fun s : ℝ => G (s * z)) (Icc 0 1) := by
    have hψc : Continuous ψ :=
      (continuous_const.mul (continuous_struveSeries_ofReal_mul ν z)).neg.add continuous_const
    have h : ContinuousOn (fun s : ℝ => (s : ℂ) ^ (2 * ν + 2) * ψ s) (Icc 0 1) := fun s _ =>
      ((continuousAt_ofReal_cpow_const s _ (Or.inl (by simp; linarith))).mul
        hψc.continuousAt).continuousWithinAt
    exact h.congr fun s hs => hφ s hs.1
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s : ℝ => G (s * z))
      (z * (((s : ℂ) * z) ^ (ν + 1) * struveH (ν + 1) (s * z) -
        (2 * ν + 1) * (((s : ℂ) * z) ^ ν * struveH ν (s * z)))) s := by
    intro s hs
    have h1 := hasDerivAt_neg_cpow_add_one_mul_struveH_add hν1
      (TauCeti.ofReal_mul_mem_slitPlane hs.1 hz)
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z s :=
      ((hasDerivAt_id s).ofReal_comp.mul_const z).congr_deriv (by simp)
    refine (h1.comp s h2).congr_deriv ?_
    ring
  have hi1 := intervalIntegrable_cpow_mul_struveH_ofReal_mul (κ := ν + 1) (μ := ν + 1)
    (by simp; linarith) z
  have hi0 := intervalIntegrable_cpow_mul_struveH_ofReal_mul (κ := ν) (μ := ν)
    (by simp; linarith) z
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
    ((hi1.sub (hi0.const_mul (2 * ν + 1))).const_mul z)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1
    (hi0.const_mul (2 * ν + 1)), intervalIntegral.integral_const_mul, hφ 0 le_rfl, ofReal_zero,
    zero_cpow hν2, zero_mul, ofReal_one, one_mul] at hFTC
  rw [struveHPrimitive_def, struveHPrimitive_def]
  simp only [hG] at hFTC
  linear_combination hFTC

/-- **DLMF 11.7.6**: for `Re ν > −1` and every complex `z`, the segment integrals
`f_ν(z) = ∫₀^z t^ν 𝐇_ν(t) dt` satisfy
`f_{ν+1}(z) = (2ν + 1) f_ν(z) − z^{ν+1} 𝐇_ν(z) + z^{2ν+2}/(2^{ν+1} (ν + 1) √π Γ(ν + 3/2))`. -/
theorem struveHPrimitive_add_one {ν : ℂ} (hν : -1 < ν.re) (z : ℂ) :
    struveHPrimitive (ν + 1) z = (2 * ν + 1) * struveHPrimitive ν z - z ^ (ν + 1) * struveH ν z +
      z ^ (2 * ν + 2) / (2 ^ (ν + 1) * (ν + 1) * (√π * Gamma (ν + 3 / 2))) := by
  have hν1 : ν + 1 ≠ 0 := fun h => by
    have := congrArg re h
    simp at this
    linarith
  have hν2 : 2 * ν + 2 ≠ 0 := fun h => hν1 (by linear_combination h / 2)
  set D : ℂ := 2 ^ (ν + 1) * (ν + 1) * (√π * Gamma (ν + 3 / 2)) with hD
  -- Every term is `z^{2ν+2}` times an entire function `E`; the slit-plane case forces `E = 0`.
  set I : ℂ → ℂ → ℂ := fun κ w => ∫ s : ℝ in 0..1, (s : ℂ) ^ (κ + κ + 1) *
    regularizedHGFun {1} {3 / 2, κ + 3 / 2} (-(s * w / 2) ^ 2) with hI
  set E : ℂ → ℂ := fun w => w ^ 2 / 2 ^ (ν + 2) * I (ν + 1) w - ((2 * ν + 1) *
    (I ν w / 2 ^ (ν + 1)) - regularizedHGFun {1} {3 / 2, ν + 3 / 2} (-(w / 2) ^ 2) / 2 ^ (ν + 1) +
      D⁻¹) with hE
  have hfac (w : ℂ) : struveHPrimitive (ν + 1) w - ((2 * ν + 1) * struveHPrimitive ν w -
      w ^ (ν + 1) * struveH ν w + w ^ (2 * ν + 2) / D) = w ^ (2 * ν + 2) * E w := by
    rcases eq_or_ne w 0 with rfl | hw
    · simp [zero_cpow hν1, zero_cpow hν2]
    have h2 (κ : ℂ) : (w / 2) ^ κ = w ^ κ / 2 ^ κ := by
      simpa using TauCeti.div_ofReal_cpow zero_le_two w κ
    have e1 : ν + 1 + 1 = ν + 2 := by ring
    have e2 : 2 * ν + 2 = ν + ν + 2 := by ring
    rw [struveHPrimitive_eq_mul_integral, struveHPrimitive_eq_mul_integral, struveH_def, e1, e2]
    simp only [hE, hI, h2, cpow_add _ _ hw, cpow_one, cpow_two]
    ring
  have hEc : Continuous E := by
    have hR : Continuous fun w : ℂ => regularizedHGFun {1} {3 / 2, ν + 3 / 2} (-(w / 2) ^ 2) :=
      (differentiable_regularizedHGFun_of_card_le (by simp)).continuous.comp (by fun_prop)
    exact (((continuous_id.pow 2).div_const _).mul
      (differentiable_integral_struveSeries (ν := ν + 1) (by simp; linarith)).continuous).sub
        (((continuous_const.mul ((differentiable_integral_struveSeries hν).continuous.div_const
          _)).sub (hR.div_const _)).add continuous_const)
  have hE0 (w : ℂ) : E w = 0 := dense_slitPlane.induction (P := fun w => E w = 0)
    (fun w hw => by
      have h := hfac w
      rw [struveHPrimitive_add_one_of_mem_slitPlane hν hw, ← hD, sub_self] at h
      exact (mul_eq_zero.1 h.symm).resolve_left
        (cpow_ne_zero_iff.2 (Or.inl (slitPlane_ne_zero hw))))
    (isClosed_eq hEc continuous_const) w
  linear_combination hfac z + z ^ (2 * ν + 2) * hE0 z

/-! ### Products with cylinder functions -/

/-- The common form of DLMF 10.22.2 and 10.43.2. Let `S₀`, `S₁` have at `z` in the slit plane
the derivatives `S₀′ = ((ν − 1)/z) S₀ + σ S₁ + (z/2)^{ν−1}/(√π Γ(ν + ½))` and
`S₁′ = S₀ − (ν/z) S₁`, and let `f′ = g − (ν/z) f` and `g′ = ((ν − 1)/z) g + σ f`. Then
`√π 2^{ν−1} Γ(ν + ½) z (f S₀ − g S₁)` has the derivative `z^ν f(z)` at `z`. -/
private theorem hasDerivAt_mul_sub_mul_of_hasDerivAt {ν σ : ℂ} (hν : ∀ n : ℕ, ν + 1 / 2 ≠ -n)
    {f g S₀ S₁ : ℂ → ℂ} {z : ℂ} (hz : z ∈ slitPlane) (hf : HasDerivAt f (g z - ν / z * f z) z)
    (hg : HasDerivAt g ((ν - 1) / z * g z + σ * f z) z)
    (hS₀ : HasDerivAt S₀ ((ν - 1) / z * S₀ z + σ * S₁ z +
      (z / 2) ^ (ν - 1) / (√π * Gamma (ν + 1 / 2))) z)
    (hS₁ : HasDerivAt S₁ (S₀ z - ν / z * S₁ z) z) :
    HasDerivAt (fun w => (√π : ℂ) * 2 ^ (ν - 1) * Gamma (ν + 1 / 2) * w *
        (f w * S₀ w - g w * S₁ w)) (z ^ ν * f z) z := by
  have hz0 := slitPlane_ne_zero hz
  have hΓ := Gamma_ne_zero hν
  have hπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h2 : (2 : ℂ) ^ (ν - 1) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl two_ne_zero)
  have hp : (z / 2) ^ (ν - 1) = z ^ ν / z / 2 ^ (ν - 1) := by
    have h : z ^ ν / z = z ^ (ν - 1) := by rw [cpow_sub _ _ hz0, cpow_one]
    rw [h]
    simpa using TauCeti.div_ofReal_cpow zero_le_two z (ν - 1)
  refine (((hasDerivAt_id' z).const_mul ((√π : ℂ) * 2 ^ (ν - 1) * Gamma (ν + 1 / 2))).mul
    ((hf.mul hS₀).sub (hg.mul hS₁))).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [hp]
  generalize Gamma (ν + 1 / 2) = c at hΓ ⊢
  field_simp
  ring

/-- **DLMF 10.22.2**: let `ν + ½ ∉ {0, −1, −2, …}` and let `f`, `g` have at `z` in the slit plane
the derivatives `f′ = g − (ν/z) f` and `g′ = ((ν − 1)/z) g − f` of a cylinder function of order
`ν` and of order `ν − 1`. Then `√π 2^{ν−1} Γ(ν + ½) z (f 𝐇_{ν−1} − g 𝐇_ν)` has the derivative
`z^ν f(z)` at `z`. -/
theorem hasDerivAt_mul_struveH_sub_mul_struveH {ν : ℂ} (hν : ∀ n : ℕ, ν + 1 / 2 ≠ -n)
    {f g : ℂ → ℂ} {z : ℂ} (hz : z ∈ slitPlane) (hf : HasDerivAt f (g z - ν / z * f z) z)
    (hg : HasDerivAt g ((ν - 1) / z * g z - f z) z) :
    HasDerivAt (fun w => (√π : ℂ) * 2 ^ (ν - 1) * Gamma (ν + 1 / 2) * w *
        (f w * struveH (ν - 1) w - g w * struveH ν w)) (z ^ ν * f z) z :=
  hasDerivAt_mul_sub_mul_of_hasDerivAt (σ := -1) hν hz hf (hg.congr_deriv (by ring))
    ((hasDerivAt_struveH (ν - 1) hz).congr_deriv
      (by rw [sub_add_cancel, (by ring : ν - 1 + 3 / 2 = ν + 1 / 2)]; ring))
    (hasDerivAt_struveH' ν hz)

/-- **DLMF 10.22.2** for the Bessel function of the first kind: for `ν + ½ ∉ {0, −1, −2, …}`,
`√π 2^{ν−1} Γ(ν + ½) z (J_ν(z) 𝐇_{ν−1}(z) − J_{ν−1}(z) 𝐇_ν(z))` is a primitive of `z^ν J_ν(z)`
on the slit plane. -/
theorem hasDerivAt_besselJ_struveH {ν : ℂ} (hν : ∀ n : ℕ, ν + 1 / 2 ≠ -n) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasDerivAt (fun z => (Real.sqrt π : ℂ) * 2 ^ (ν - 1) * Gamma (ν + 1 / 2) * z *
        (besselJ ν z * struveH (ν - 1) z - besselJ (ν - 1) z * struveH ν z))
      (z ^ ν * besselJ ν z) z :=
  hasDerivAt_mul_struveH_sub_mul_struveH hν hz (hasDerivAt_besselJ' ν hz)
    (by simpa using hasDerivAt_besselJ (ν - 1) hz)

/-- **DLMF 10.43.2**: let `ν + ½ ∉ {0, −1, −2, …}` and let `f`, `g` have at `z` in the slit plane
the derivatives `f′ = g − (ν/z) f` and `g′ = ((ν − 1)/z) g + f` of a modified cylinder function
of order `ν` and of order `ν − 1`. Then `√π 2^{ν−1} Γ(ν + ½) z (f 𝐋_{ν−1} − g 𝐋_ν)` has the
derivative `z^ν f(z)` at `z`. -/
theorem hasDerivAt_mul_struveL_sub_mul_struveL {ν : ℂ} (hν : ∀ n : ℕ, ν + 1 / 2 ≠ -n)
    {f g : ℂ → ℂ} {z : ℂ} (hz : z ∈ slitPlane) (hf : HasDerivAt f (g z - ν / z * f z) z)
    (hg : HasDerivAt g ((ν - 1) / z * g z + f z) z) :
    HasDerivAt (fun w => (√π : ℂ) * 2 ^ (ν - 1) * Gamma (ν + 1 / 2) * w *
        (f w * struveL (ν - 1) w - g w * struveL ν w)) (z ^ ν * f z) z :=
  hasDerivAt_mul_sub_mul_of_hasDerivAt (σ := 1) hν hz hf (hg.congr_deriv (by ring))
    ((hasDerivAt_struveL (ν - 1) hz).congr_deriv
      (by rw [sub_add_cancel, (by ring : ν - 1 + 3 / 2 = ν + 1 / 2)]; ring))
    (hasDerivAt_struveL' ν hz)

/-- **DLMF 10.43.2** for the modified Bessel function of the first kind: for
`ν + ½ ∉ {0, −1, −2, …}`, `√π 2^{ν−1} Γ(ν + ½) z (I_ν(z) 𝐋_{ν−1}(z) − I_{ν−1}(z) 𝐋_ν(z))` is a
primitive of `z^ν I_ν(z)` on the slit plane. -/
theorem hasDerivAt_besselI_struveL {ν : ℂ} (hν : ∀ n : ℕ, ν + 1 / 2 ≠ -n) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasDerivAt (fun z => (√π : ℂ) * 2 ^ (ν - 1) * Gamma (ν + 1 / 2) * z *
        (besselI ν z * struveL (ν - 1) z - besselI (ν - 1) z * struveL ν z))
      (z ^ ν * besselI ν z) z :=
  hasDerivAt_mul_struveL_sub_mul_struveL hν hz (hasDerivAt_besselI' ν hz)
    (by simpa using hasDerivAt_besselI (ν - 1) hz)

end Complex
