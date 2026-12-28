/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz
public import TauCeti.Probability.Martingale.ConditionalMaximal
public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.Probability.Martingale.Transform.OperatorField.Basic
import TauCeti.Probability.Martingale.Transform.Cotlar
import TauCeti.Probability.Martingale.Transform.StartedDistribution
import TauCeti.Probability.Martingale.Transform.WeakOne.TwoSided

/-!
# Cotlar's inequality for operator-valued martingale transforms on windows of `ℤ`

Let `ℱ` be a filtration indexed by `ℤ` with conditional expectations `Eⱼ`, on which the measure is
σ-finite at time `a` and hence at all later times. Let `z : Ω → E →L[𝕜] Y` be the coefficient field
of the initial value and let `v k : Ω → E →L[𝕜] Y` be adapted coefficient fields. For a martingale
on a cover `f` (`TauCeti.MartingaleOnCover`) with `f b ∈ L¹`, the transform started at time `a` has
the truncations

`Tⱼ f = z (f a) + ∑_{a < k ≤ j} v k (f k - f (k - 1))` (`TauCeti.martingaleTransform`).

If the transform is of weak type `(1, 1)` with constant `K` on finite tests, then its maximal
truncation is controlled pointwise by conditional moments of the terminal transform `T_b f` and of
the terminal value `f b`: for `0 < δ < 1`, almost everywhere,

`sup_{j ≤ b} ‖Tⱼ f‖ ≤ 2 ^ (1 / δ - 1) M_δ(T_b f) + (2 / (1 - δ)) ^ (1 / δ) K M₁(f b)`,

where `M_δ g = supⱼ (Eⱼ ‖g‖ ^ δ) ^ (1 / δ)` is `TauCeti.conditionalMaxPower`.

* `TauCeti.MartingaleOnCover.ae_iSup_eNorm_martingaleTransform_le_of_weak_one`: this inequality,
  assuming the weak `(1, 1)` bound only on the tests on `[a, b]` that vanish up to time `a`. The
  initial coefficient enters only through its measurability at time `a`.
* `TauCeti.MartingaleOnCover.ae_iSup_eNorm_martingaleTransform_le`: the inequality for predictable
  coefficients under a weak `(q, q)` bound `‖T_{b'} g‖_{q, ∞} ≤ K ‖g b'‖_q` on finite tests, for one
  `1 ≤ q < ∞`, with `K` replaced by `34 K` when `q > 1`. Here all levels of `ℱ` are assumed
  σ-finite.
* `TauCeti.MartingaleOnCover.eLorentzNorm_indicator_martingaleTransform_sub_le`: the localized
  weak bound behind both, `‖1_A (T_b f - Tⱼ f)‖_{1, ∞} ≤ K ∫_A ‖f b - Eⱼ (f b)‖` for `A` in `ℱ j`.
  It uses σ-finiteness at time `j` only.

## Implementation notes

The inequality is `TauCeti.ae_iSup_eNorm_le_conditionalMaxPower_add_conditionalMaxPower_one` for the
filtration restricted to the times of the window `[a, b]`, on which the truncations are adapted.
Restricting the filtration only decreases `M_δ`
(`MeasureTheory.Filtration.conditionalMaxPower_comp_le`), and the truncations before time `a` repeat
the one at time `a`. In this way `z` need not be measurable for the tail σ-algebra.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer (2016), Section 3.5.c, pp. 235–238.
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.MartingaleOnCover

section NormedField

variable {Ω 𝕜 E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℤ m}
  [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {z : Ω → E →L[𝕜] Y} {v : ℤ → Ω → E →L[𝕜] Y} {f : ℤ → Ω → E} {a b : ℤ} {K : ℝ≥0}

/-- **The localized weak bound for the truncations of a martingale transform.** Suppose that
`‖∑_{a < k ≤ b} v k (g k - g (k - 1))‖_{1, ∞} ≤ K ‖g b‖₁` for every martingale on a cover `g` that
vanishes up to time `a` and is constant from time `b` on, with `g b ∈ L¹`. Then, for `a ≤ j ≤ b`
such that `ℱ` is σ-finite at time `j`, every martingale on a cover `f` with `f b ∈ L¹` and every
`ℱ j`-measurable set `A` satisfy

`‖1_A (T_b f - Tⱼ f)‖_{1, ∞} ≤ K ∫_A ‖f b - E[f b | ℱ j]‖`. -/
theorem eLorentzNorm_indicator_martingaleTransform_sub_le {j : ℤ} [SigmaFinite (μ.trim (ℱ.le j))]
    (haj : a ≤ j) (hjb : j ≤ b) (hf : MartingaleOnCover f ℱ μ) (hfb : Integrable (f b) μ)
    (hK : ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ → (∀ k ≤ a, g k = 0) →
      (∀ k, b ≤ k → g k = g b) → Integrable (g b) μ →
      eLorentzNorm (fun ω ↦ ∑ k ∈ Ioc a b, v k ω (g k ω - g (k - 1) ω)) 1 ∞ μ ≤
        K * eLpNorm (g b) 1 μ)
    {A : Set Ω} (hA : MeasurableSet[ℱ j] A) :
    eLorentzNorm (A.indicator fun ω ↦
        martingaleTransform z v a f b ω - martingaleTransform z v a f j ω) 1 ∞ μ ≤
      K * ∫⁻ ω in A, ‖f b ω - μ[f b | ℱ j] ω‖ₑ ∂μ := by
  have hint : MemLp (f b - f j) 1 μ := (memLp_one_iff_integrable.2 hfb).sub
    (hf.memLp_of_le hjb le_rfl (memLp_one_iff_integrable.2 hfb))
  simp only [martingaleTransform_sub_eq_sum_Ioc z v haj hjb]
  refine (eLorentzNorm_indicator_sum_le haj hjb (fun g hg hga hgb hgi ↦
    hK hg hga hgb (memLp_one_iff_integrable.1 hgi)) hf hA
      (hint.indicator (ℱ.le j _ hA).nullMeasurableSet)).trans_eq ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (ℱ.le j _ hA).nullMeasurableSet,
    eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable.restrict]
  refine congrArg _ (lintegral_congr_ae (ae_restrict_of_ae ?_))
  filter_upwards [(hf.isRelativeCondExp hjb).ae_eq_condExp hfb] with ω hω
  rw [Pi.sub_apply, hω]

/-- **Cotlar's inequality for martingale transforms on a window of `ℤ`.** Let `ℱ` be a filtration
indexed by `ℤ` that is σ-finite at time `a`, let `f` be a martingale on a cover with `f b ∈ L¹`, and
let the coefficients be adapted on the window `[a, b]`: every orbit `ω ↦ z ω x` is strongly
measurable at time `a`, and every orbit `ω ↦ v k ω x`, `a < k ≤ b`, at time `k`. Suppose that
`‖∑_{a < k ≤ b} v k (g k - g (k - 1))‖_{1, ∞} ≤ K ‖g b‖₁` for every finite test `g` on `[a, b]` that
vanishes up to time `a`: a martingale on a cover with `g k = 0` for `k ≤ a`, constant from time `b`
on, with `g b ∈ L¹`. Then, for `0 < δ < 1`, almost everywhere

`sup_{j ≤ b} ‖Tⱼ f‖ ≤ 2 ^ (1 / δ - 1) M_δ(T_b f) + (2 / (1 - δ)) ^ (1 / δ) K M₁(f b)`. -/
theorem ae_iSup_eNorm_martingaleTransform_le_of_weak_one [SigmaFinite (μ.trim (ℱ.le a))]
    (hf : MartingaleOnCover f ℱ μ) (hab : a ≤ b) (hfb : Integrable (f b) μ)
    (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    (hv : ∀ k ∈ Ioc a b, ∀ x, StronglyMeasurable[ℱ k] fun ω ↦ v k ω x)
    (hK : ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ → (∀ k ≤ a, g k = 0) →
      (∀ k, b ≤ k → g k = g b) → Integrable (g b) μ →
      eLorentzNorm (fun ω ↦ ∑ k ∈ Ioc a b, v k ω (g k ω - g (k - 1) ω)) 1 ∞ μ ≤
        K * eLpNorm (g b) 1 μ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ ω ∂μ, ⨆ j ≤ b, ‖martingaleTransform z v a f j ω‖ₑ ≤
      (2 : ℝ≥0∞) ^ (1 / δ - 1) *
          conditionalMaxPower μ ℱ δ (martingaleTransform z v a f b) ω +
        ENNReal.ofReal ((2 / (1 - δ)) ^ (1 / δ)) * K * conditionalMaxPower μ ℱ 1 (f b) ω := by
  -- Restrict the filtration to the times of the window, at which the truncations are adapted.
  have hτ : Monotone (Subtype.val : Icc a b → ℤ) := Subtype.val_monotone _
  have : SigmaFiniteFiltration μ (ℱ.comp hτ) :=
    Filtration.sigmaFiniteFiltration_comp_of_le hτ fun j ↦ (mem_Icc.1 j.property).1
  have hT {j : ℤ} (haj : a ≤ j) (hjb : j ≤ b) :
      StronglyMeasurable[ℱ j] (martingaleTransform z v a f j) :=
    stronglyMeasurable_martingaleTransform (fun k _ ↦ hf.stronglyAdapted k) haj hz
      fun k hk ↦ hv k (Ioc_subset_Ioc_right hjb hk)
  have h := ae_iSup_eNorm_le_conditionalMaxPower_add_conditionalMaxPower_one (F := ℱ.comp hτ)
    hδ hδ1 ((hT hab le_rfl).mono (ℱ.le b)).aestronglyMeasurable
    (T := fun j ↦ martingaleTransform z v a f j)
    (fun j ↦ ((ℱ.stronglyMeasurable_comp_iff hτ j).2
      (hT (mem_Icc.1 j.property).1 (mem_Icc.1 j.property).2)).aestronglyMeasurable)
    (f b) K fun j A hA _ ↦ by
      have : SigmaFinite (μ.trim (ℱ.le j)) :=
        sigmaFiniteTrim_mono (ℱ.le j) (ℱ.mono (mem_Icc.1 j.property).1)
      simpa only [Filtration.comp_apply] using
        eLorentzNorm_indicator_martingaleTransform_sub_le (mem_Icc.1 j.property).1
          (mem_Icc.1 j.property).2 hf hfb hK ((ℱ.measurableSet_comp_iff hτ j).1 hA)
  filter_upwards [h] with ω hω
  rw [congrFun (iSup_le_eNorm_martingaleTransform_eq_iSup_Icc hab f) ω, iSup_subtype']
  refine hω.trans ?_
  gcongr <;> exact ℱ.conditionalMaxPower_comp_le hτ _ _ ω

end NormedField

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℤ m}
  [SigmaFiniteFiltration μ ℱ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y} {f : ℤ → Ω → E} {a b : ℤ} {K : ℝ≥0}

/-- **Cotlar's inequality for martingale transforms from a weak `(q, q)` bound.** Let `ℱ` be a
filtration indexed by `ℤ` with σ-finite levels, let the orbits `ω ↦ z ω x` be strongly measurable at
time `a` and let `v` be predictable: every orbit `ω ↦ v k ω x` is strongly measurable at time
`k - 1`. Suppose that, for some `1 ≤ q`, on every finite test `g` on a window `[a', b']`, a
martingale on a cover constant up to time `a'` and from time `b'` on with `g b' ∈ Lᵠ`, the transform
started at `a'` satisfies `‖T_{b'} g‖_{q, ∞} ≤ K ‖g b'‖_q`. Then, for `0 < δ < 1`, every martingale
on a cover `f` with `f b ∈ L¹`, `a ≤ b`, satisfies almost everywhere

`sup_{j ≤ b} ‖Tⱼ f‖ ≤ 2 ^ (1 / δ - 1) M_δ(T_b f) + (2 / (1 - δ)) ^ (1 / δ) c_q K M₁(f b)`

with `c₁ = 1` and `c_q = 34` for `q > 1`. -/
theorem ae_iSup_eNorm_martingaleTransform_le (hf : MartingaleOnCover f ℱ μ) (hab : a ≤ b)
    (hfb : Integrable (f b) μ) (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    (hv : ∀ k x, StronglyMeasurable[ℱ (k - 1)] fun ω ↦ v k ω x) {q : ℝ} (hq : 1 ≤ q)
    (hK : ∀ ⦃a' b' : ℤ⦄, a' ≤ b' → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a', g j = g a') → (∀ j, b' ≤ j → g j = g b') → MemLp (g b') (ENNReal.ofReal q) μ →
      eLorentzNorm (martingaleTransform z v a' g b') (ENNReal.ofReal q) ∞ μ ≤
        K * eLpNorm (g b') (ENNReal.ofReal q) μ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ ω ∂μ, ⨆ j ≤ b, ‖martingaleTransform z v a f j ω‖ₑ ≤
      (2 : ℝ≥0∞) ^ (1 / δ - 1) *
          conditionalMaxPower μ ℱ δ (martingaleTransform z v a f b) ω +
        ENNReal.ofReal ((2 / (1 - δ)) ^ (1 / δ)) * ((if q = 1 then 1 else 34) * K : ℝ≥0) *
          conditionalMaxPower μ ℱ 1 (f b) ω := by
  refine hf.ae_iSup_eNorm_martingaleTransform_le_of_weak_one hab hfb hz
    (fun k _ x ↦ (hv k x).mono (ℱ.mono (sub_le_self k zero_le_one)))
    (fun g hg hg₀ _ hgi ↦ ?_) hδ hδ1
  exact hg.eLorentzNorm_sum_le_ite_of_ae_eq_zero hab (fun j hj ↦ .of_eq (hg₀ j hj)) hgi
    (fun x ↦ ((hz x).mono (ℱ.le a)).aestronglyMeasurable) hv hq
    fun a' b' hab' g' hg' ha' hb' hgq ↦ by
      simpa only [← martingaleTransform_apply] using hK hab' hg' ha' hb' hgq

end TauCeti.MartingaleOnCover
