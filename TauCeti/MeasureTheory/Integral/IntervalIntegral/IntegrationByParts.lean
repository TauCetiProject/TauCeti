/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Substitutions and integration by parts in interval integrals

On an interval of nonnegative reals the map `x ↦ x²` is monotone with derivative `2 x ≥ 0`, so
Mathlib's change of variables `intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg` applies
to any integrand `g` with values in a real normed space, with no continuity or integrability
hypothesis on `g`: `∫ x in a..b, (2 x) • g (x²) = ∫ u in a²..b², g u`.

For a positive real `p`, the substitution `u = t^p` works between any nonnegative endpoints.
With the inverse power weight and `R ≥ 0`, it gives
`∫ u in 0..R^p, u^(1/p - 1) • g u = p • ∫ t in 0..R, g (t^p)`.
If the weighted integral tends to `L` as its upper endpoint tends to infinity, then
`∫ t in 0..R, g (t^p)` tends to `p⁻¹ • L` as `R → ∞`.

In an iterated interval integral whose outer variable `s` enters the integrand only through a
monotone `C¹` change of variables `β s` and its derivative, exchanging the two integrals (Fubini)
and substituting `σ = β s` in the new inner integral moves the substitution inside:
`∫ s in a..b, ∫ r in c..d, β' s • K r (β s) = ∫ r in c..d, ∫ σ in β a..β b, K r σ`.

Under a monotone substitution `u = f x` a pointwise bound `g ≤ B ∘ f` integrates to
`∫ x in a..b, g x * f' x ≤ ∫ u in f a..f b, B u`, since the weight `f' ≥ 0` keeps the inequality
and Mathlib's change of variables needs no regularity of `B` beyond integrability.

Integrating by parts against the primitive `x ↦ ∫ y in a..x, f y` turns a uniform bound `B` on
the initial integrals of `f` into a bound for the integral of `f` against a `C¹` weight `ψ`:
`‖∫ x in a..b, ψ x • f x‖ ≤ B * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖)`. This is how oscillatory-integral
estimates such as van der Corput's lemma pass from the bare oscillatory factor to an amplitude.

Integrating by parts against a nondecreasing weight `W`, which need not be differentiable, bounds
`∫ x in a..b, W x * F' x` by the boundary term `W b * F b - W a * F a` when `F ≥ 0`: in the
Stieltjes form the omitted term `-∫ F dW` is nonpositive. The proof uses Mathlib's second mean
value theorem in place of the Stieltjes integral.

Integrating by parts against `κ log t + c` on an interval that avoids `0` moves the derivative off a
weight `w` and leaves the integral of `w` against `dt / t`:
`∫ t in a..b, (κ log t + c) • w' t
  = κ • (log b • w b - log a • w a - ∫ t in a..b, t⁻¹ • w t) + c • (w b - w a)`.

The substitution for arbitrary positive real powers adapts B. Braams's `integral_comp_pow`
from `lean-DLMF`, `DLMF/Gamma/IntegralRepresentations/PrymAndOscillatory.lean`.

## Main declarations

* `TauCeti.intervalIntegral.integral_mul_rpow_smul_comp_rpow`
* `TauCeti.intervalIntegral.integral_rpow_smul_eq_integral_comp_rpow`
* `TauCeti.intervalIntegral.tendsto_integral_comp_rpow`
* `TauCeti.intervalIntegral.integral_two_mul_smul_comp_sq`
* `TauCeti.intervalIntegral.integral_integral_deriv_smul_comp_of_deriv_nonneg`
* `TauCeti.intervalIntegral.integral_mul_deriv_le_integral_of_le_comp`
* `TauCeti.intervalIntegral.norm_integral_smul_le_of_forall_norm_integral_le`
* `TauCeti.intervalIntegral.integral_mul_deriv_le_of_monotoneOn`
* `TauCeti.intervalIntegral.integral_mul_log_add_smul_deriv`
-/

public section

open MeasureTheory Set
open scoped Interval

namespace TauCeti

namespace intervalIntegral

/-- Substitute `u = t^p` between nonnegative endpoints for any positive real exponent.
No integrability assumption on `g` is needed. -/
theorem integral_mul_rpow_smul_comp_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) (g : ℝ → E) :
    ∫ t in a..b, (p * t ^ (p - 1)) • g (t ^ p) = ∫ u in a ^ p..b ^ p, g u :=
  _root_.intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (f := fun t ↦ t ^ p) (f' := fun t ↦ p * t ^ (p - 1))
    (Real.continuous_rpow_const hp.le).continuousOn
    (fun _ ht ↦ Real.hasDerivAt_rpow_const (.inl ((le_min ha hb).trans_lt ht.1).ne'))
    fun _ ht ↦ mul_nonneg hp.le (Real.rpow_nonneg ((le_min ha hb).trans ht.1.le) _)

/-- **Substituting `u = x²`.** For `0 ≤ a` and `0 ≤ b`,
`∫ x in a..b, (2 x) • g (x²) = ∫ u in a²..b², g u` for every `g` with values in a real normed
space. -/
theorem integral_two_mul_smul_comp_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (g : ℝ → E) :
    ∫ x in a..b, (2 * x) • g (x ^ 2) = ∫ u in a ^ 2..b ^ 2, g u :=
  by simpa [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num] using
    integral_mul_rpow_smul_comp_rpow zero_lt_two ha hb g

/-- **Substituting in an iterated interval integral.** If `β` has a derivative `β'` at every point
of `[a, b]`, with `β'` continuous on `[a, b]` and nonnegative on `(a, b)`, then for every `K`
continuous on `[c, d] × [β a, β b]`, exchanging the two integrals and substituting `σ = β s` gives
`∫ s in a..b, ∫ r in c..d, β' s • K r (β s) = ∫ r in c..d, ∫ σ in β a..β b, K r σ`. -/
theorem integral_integral_deriv_smul_comp_of_deriv_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {β β' : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hβ : ∀ x ∈ Icc a b, HasDerivAt β (β' x) x) (hβ' : ContinuousOn β' (Icc a b))
    (hβ'₀ : ∀ x ∈ Ioo a b, 0 ≤ β' x) {K : ℝ → ℝ → E}
    (hK : ContinuousOn (Function.uncurry K) ([[c, d]] ×ˢ Icc (β a) (β b))) :
    ∫ s in a..b, ∫ r in c..d, β' s • K r (β s) = ∫ r in c..d, ∫ σ in β a..β b, K r σ := by
  have hcβ : ContinuousOn β (Icc a b) := fun x hx ↦ (hβ x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn β (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hcβ
      (fun x hx ↦ (hβ x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hβ x (Ioo_subset_Icc_self hx)).deriv]
    exact hβ'₀ x hx
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.2, β p.1)) (Icc a b ×ˢ [[c, d]])
      ([[c, d]] ×ˢ Icc (β a) (β b)) := fun p hp ↦
    ⟨hp.2, hmono ⟨le_rfl, hab⟩ hp.1 hp.1.1, hmono hp.1 ⟨hab, le_rfl⟩ hp.1.2⟩
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ β' p.1 • K p.2 (β p.1)) (Icc a b ×ˢ [[c, d]]) :=
    (hβ'.comp continuousOn_fst mapsTo_fst_prod).smul (hK.comp
      (continuousOn_snd.prodMk (hcβ.comp continuousOn_fst mapsTo_fst_prod)) hmaps)
  rw [intervalIntegral_intervalIntegral_swap (F := fun s r ↦ β' s • K r (β s))
    ((hc.integrableOn_compact (isCompact_Icc.prod isCompact_uIcc)).mono_set
      (prod_mono (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self) uIoc_subset_uIcc))]
  -- Substitute `σ = β s` in the new inner integral.
  have hd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt β (β' x) x := by
    rw [min_eq_left hab, max_eq_right hab]
    exact fun x hx ↦ hβ x (Ioo_subset_Icc_self hx)
  have hd₀ : ∀ x ∈ Ioo (min a b) (max a b), 0 ≤ β' x := by
    rw [min_eq_left hab, max_eq_right hab]
    exact hβ'₀
  exact _root_.intervalIntegral.integral_congr fun r _ ↦
    _root_.intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := K r)
      (by rwa [uIcc_of_le hab]) hd hd₀

/-- **Bounding an integral through a monotone substitution.** Let `f` be continuous on `[a, b]`
with a nonnegative derivative `f'` on `(a, b)`. If `g ≤ B ∘ f` on `(a, b)`, where `g f'` is
integrable on `[a, b]` and `B` is integrable between `f a` and `f b`, then
`∫ x in a..b, g x * f' x ≤ ∫ u in f a..f b, B u`. -/
theorem integral_mul_deriv_le_integral_of_le_comp {f f' g B : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, 0 ≤ f' x) (hg : IntervalIntegrable (fun x ↦ g x * f' x) volume a b)
    (hB : IntervalIntegrable B volume (f a) (f b)) (hgB : ∀ x ∈ Ioo a b, g x ≤ B (f x)) :
    ∫ x in a..b, g x * f' x ≤ ∫ u in f a..f b, B u := by
  have hI : Ioo (min a b) (max a b) = Ioo a b := by rw [min_eq_left hab, max_eq_right hab]
  have hf₁ : ContinuousOn f [[a, b]] := by rwa [uIcc_of_le hab]
  have hff'₁ : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x := by rwa [hI]
  have hf'₁ : ∀ x ∈ Ioo (min a b) (max a b), 0 ≤ f' x := by rwa [hI]
  -- Bound `g` by `B ∘ f` under the integral, then substitute `u = f x`.
  rw [← _root_.intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hf₁ hff'₁ hf'₁]
  exact _root_.intervalIntegral.integral_mono_on_of_le_Ioo hab hg
    ((_root_.intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hf₁ hff'₁ hf'₁).2 hB)
    fun x hx ↦ mul_le_mul_of_nonneg_right (hgB x hx) (hf' x hx)

/-- **Integration by parts against the primitive.** If every initial integral
`∫ y in a..x, f y`, `x ∈ [a, b]`, has norm at most `B`, then for a weight `ψ` continuous on
`[a, b]` with an integrable derivative `ψ'` on `(a, b)`,
`‖∫ x in a..b, ψ x • f x‖ ≤ B * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖)`. -/
theorem norm_integral_smul_le_of_forall_norm_integral_le {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b B : ℝ} {f : ℝ → E} {ψ ψ' : ℝ → 𝕜} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hψ : ContinuousOn ψ (Icc a b))
    (hψ' : ∀ x ∈ Ioo a b, HasDerivAt ψ (ψ' x) x) (hψ'i : IntervalIntegrable ψ' volume a b)
    (hB : ∀ x ∈ Icc a b, ‖∫ y in a..x, f y‖ ≤ B) :
    ‖∫ x in a..b, ψ x • f x‖ ≤ B * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖) := by
  have hfi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have hV : ContinuousOn (fun x ↦ ∫ y in a..x, f y) (Icc a b) := by
    simpa [uIcc_of_le hab] using
      _root_.intervalIntegral.continuousOn_primitive_interval' hfi left_mem_uIcc
  have hVd : ∀ x ∈ Ioo a b, HasDerivAt (fun x ↦ ∫ y in a..x, f y) (f x) x := fun x hx ↦
    _root_.intervalIntegral.integral_hasDerivAt_right
      (hfi.mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le hx.1.le]; exact Icc_subset_Icc le_rfl hx.2.le))
      ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))
  rw [_root_.intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab])
    (by rwa [min_eq_left hab, max_eq_right hab]) (by rwa [min_eq_left hab, max_eq_right hab])
    hψ'i hfi, _root_.intervalIntegral.integral_same, smul_zero, sub_zero]
  have hint : ‖∫ x in a..b, ψ' x • ∫ y in a..x, f y‖ ≤ (∫ x in a..b, ‖ψ' x‖) * B := by
    rw [← _root_.intervalIntegral.integral_mul_const]
    refine (_root_.intervalIntegral.norm_integral_le_integral_norm hab).trans
      (_root_.intervalIntegral.integral_mono_on hab
        (hψ'i.smul_continuousOn (by rwa [uIcc_of_le hab])).norm (hψ'i.norm.mul_const B)
        fun x hx ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hB x hx) (norm_nonneg _)
  calc
    _ ≤ ‖ψ b • ∫ y in a..b, f y‖ + ‖∫ x in a..b, ψ' x • ∫ y in a..x, f y‖ := norm_sub_le _ _
    _ ≤ ‖ψ b‖ * B + (∫ x in a..b, ‖ψ' x‖) * B := by
      rw [norm_smul]
      gcongr
      exact hB b (right_mem_Icc.2 hab)
    _ = B * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖) := by ring

/-- **Integration by parts against a nondecreasing weight.** On `[a, b]`, let `W` be nondecreasing
and `F ≥ 0` absolutely continuous with derivative `F'` almost everywhere. Then
`∫ x in a..b, W x * F' x ≤ W b * F b - W a * F a`. -/
theorem integral_mul_deriv_le_of_monotoneOn {W F F' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hW : MonotoneOn W (Icc a b)) (hF : AbsolutelyContinuousOnInterval F a b)
    (hFF' : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt F (F' x) x)
    (hF0 : ∀ x ∈ Icc a b, 0 ≤ F x) :
    ∫ x in a..b, W x * F' x ≤ W b * F b - W a * F a := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  -- the fundamental theorem of calculus on every subinterval `[ξ, b]`
  have hFTC {ξ : ℝ} (hξ : ξ ∈ Icc a b) : ∫ x in ξ..b, F' x = F b - F ξ := by
    have hsub := uIcc_subset_uIcc_right (Icc_subset_uIcc hξ)
    apply (hF.mono hsub).integral_eq_sub_of_ae_hasDerivAt
    filter_upwards [hFF'] with x hx h
    exact hx (uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub h)
  have hF'i := hF.intervalIntegrable_of_ae_hasDerivAt hFF'
  -- the shifted weight `V = W - W a` vanishes at `a`
  have hV : MonotoneOn (fun x => W x - W a) (Icc a b) := fun x hx y hy hxy =>
    sub_le_sub_right (hW hx hy hxy) _
  obtain ⟨ξ, hξ, hξeq⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn hab
    (by simp) hV hF'i
  have hVi : IntervalIntegrable (fun x => (W x - W a) * F' x) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hF'i ⊢
    exact hF'i.integrable.mul_of_top_right (hV.memLp_isCompact isCompact_Icc)
  have hsplit : ∫ x in a..b, W x * F' x =
      (∫ x in a..b, (W x - W a) * F' x) + W a * ∫ x in a..b, F' x := by
    rw [← _root_.intervalIntegral.integral_const_mul,
      ← _root_.intervalIntegral.integral_add hVi (hF'i.const_mul _)]
    exact _root_.intervalIntegral.integral_congr fun x _ => by ring
  rw [hsplit, hξeq, hFTC hξ, hFTC ha]
  nlinarith [hF0 ξ hξ, sub_nonneg.2 (hW ha hb hab)]

/-- **Integration by parts against `κ log t + c`.** Let `[[a, b]]` avoid `0`, and let `w` be
continuous on `[[a, b]]` with an integrable derivative `w'` on its interior. Then
`∫ t in a..b, (κ log t + c) • w' t
  = κ • (log b • w b - log a • w a - ∫ t in a..b, t⁻¹ • w t) + c • (w b - w a)`. -/
theorem integral_mul_log_add_smul_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {w w' : ℝ → E} {a b : ℝ} (κ c : ℝ) (h0 : (0 : ℝ) ∉ [[a, b]])
    (hwc : ContinuousOn w [[a, b]])
    (hw : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt w (w' t) t)
    (hw' : IntervalIntegrable w' volume a b) :
    ∫ t in a..b, (κ * Real.log t + c) • w' t =
      κ • (Real.log b • w b - Real.log a • w a - ∫ t in a..b, t⁻¹ • w t) + c • (w b - w a) := by
  have hne (t : ℝ) (ht : t ∈ [[a, b]]) : t ≠ 0 := ne_of_mem_of_not_mem ht h0
  have hlog : ContinuousOn Real.log [[a, b]] := Real.continuousOn_log.mono hne
  have hparts : ∫ t in a..b, Real.log t • w' t =
      Real.log b • w b - Real.log a • w a - ∫ t in a..b, t⁻¹ • w t :=
    _root_.intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt hlog hwc
      (fun t ht ↦ Real.hasDerivAt_log (hne t (Ioo_subset_Icc_self ht))) hw
      (continuousOn_inv₀.mono hne).intervalIntegrable hw'
  have hFTC : ∫ t in a..b, w' t = w b - w a :=
    _root_.intervalIntegral.integral_eq_sub_of_hasDeriv_right hwc
      (fun t ht ↦ (hw t ht).hasDerivWithinAt) hw'
  have hlogi : IntervalIntegrable (fun t ↦ κ • Real.log t • w' t) volume a b :=
    (hw'.continuousOn_smul hlog).smul κ
  have hci : IntervalIntegrable (fun t ↦ c • w' t) volume a b := hw'.smul c
  simp only [add_smul, mul_smul]
  rw [_root_.intervalIntegral.integral_add hlogi hci,
    _root_.intervalIntegral.integral_smul, _root_.intervalIntegral.integral_smul, hparts, hFTC]

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The substitution `u = t^p` between nonnegative endpoints, with the weight
`u^(1/p - 1)` cancelling the power in the derivative. -/
theorem integral_rpow_smul_eq_integral_comp_rpow {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (g : ℝ → E) :
    ∫ u in a ^ p..b ^ p, u ^ (1 / p - 1) • g u =
      p • ∫ t in a..b, g (t ^ p) := by
  rw [← integral_mul_rpow_smul_comp_rpow hp ha hb, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr_ae (.of_forall fun t ht ↦ ?_)
  have ht0 : 0 < t := (le_min ha hb).trans_lt ht.1
  have h1 : (t ^ p) ^ (1 / p - 1) * t ^ (p - 1) = 1 := by
    rw [← Real.rpow_mul ht0.le, ← Real.rpow_add ht0,
      show p * (1 / p - 1) + (p - 1) = 0 by field_simp; ring, Real.rpow_zero]
  rw [smul_smul, mul_assoc, mul_comm _ ((t ^ p) ^ _), h1, mul_one]

/-- For `p > 0`, if `∫₀^R t^(1/p - 1) • g t dt → L`, then `∫₀^R g(t^p) dt → (1/p) • L`. -/
theorem tendsto_integral_comp_rpow {p : ℝ} (hp : 0 < p) {g : ℝ → E} {L : E}
    (hg : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, t ^ (1 / p - 1) • g t) atTop (𝓝 L)) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, g (t ^ p)) atTop (𝓝 (p⁻¹ • L)) := by
  refine ((hg.comp (tendsto_rpow_atTop hp)).const_smul p⁻¹).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  have h := integral_rpow_smul_eq_integral_comp_rpow hp le_rfl hR g
  rw [Real.zero_rpow hp.ne'] at h
  rw [Function.comp_apply, h,
    inv_smul_smul₀ (by positivity)]

end intervalIntegral

end TauCeti
