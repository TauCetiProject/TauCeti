/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.OuterMeasure.AE

/-!
# Fatou's lemma for real integrals

An almost everywhere limit along a countably generated filter of eventually nonnegative,
integrable functions whose integrals are frequently at most `D` is integrable, with integral
at most `D`. No dominating function is needed, so integrability of the limit is a conclusion.

## Main results

* `TauCeti.lintegral_ofReal_le_of_tendsto_of_integral_le`: the lower-integral bound.
* `TauCeti.integrable_of_tendsto_of_integral_le`: integrability of the limit.
* `TauCeti.integral_le_of_tendsto_of_integral_le`: the real-integral bound.
* `TauCeti.integrableOn_and_setIntegral_le_of_tendsto`: Fatou's lemma along domains. For
  nonnegative functions `fₙ` integrable on domains `Uₙ` that eventually contain every point of `s`,
  with `∫_{Uₙ} fₙ ≤ C`, the pointwise limit on `s` is integrable on `s` with integral at most `C`.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace TauCeti

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
  [l.IsCountablyGenerated] {F : ι → α → ℝ} {G : α → ℝ} {D : ℝ}

/-- Fatou's lemma for lower integrals: an almost everywhere limit along a countably generated
filter of eventually nonnegative, integrable real functions whose integrals are frequently at
most `D` has lower integral at most `ENNReal.ofReal D`. -/
theorem lintegral_ofReal_le_of_tendsto_of_integral_le (hF : ∀ᶠ i in l, Integrable (F i) μ)
    (hF₀ : ∀ᶠ i in l, 0 ≤ᵐ[μ] F i)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F i x) l (𝓝 (G x)))
    (hD : ∃ᶠ i in l, ∫ x, F i x ∂μ ≤ D) :
    ∫⁻ x, ENNReal.ofReal (G x) ∂μ ≤ ENNReal.ofReal D := by
  obtain ⟨u, hu, h⟩ := exists_seq_forall_of_frequently (hD.and_eventually (hF.and hF₀))
  calc ∫⁻ x, ENNReal.ofReal (G x) ∂μ
      = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (F (u n) x)) atTop ∂μ :=
        lintegral_congr_ae <| hlim.mono fun x hx ↦
          ((ENNReal.continuous_ofReal.tendsto _).comp (hx.comp hu)).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (F (u n) x) ∂μ) atTop :=
        lintegral_liminf_le' fun n ↦ (h n).2.1.aemeasurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal D := liminf_le_of_frequently_le' <| .of_forall fun n ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (h n).2.1 (h n).2.2]
        exact ENNReal.ofReal_le_ofReal (h n).1

/-- **Fatou's lemma for real integrals**, integrability: an almost everywhere limit along a
countably generated filter of eventually nonnegative, integrable functions whose integrals are
frequently at most `D` is integrable. -/
theorem integrable_of_tendsto_of_integral_le (hF : ∀ᶠ i in l, Integrable (F i) μ)
    (hF₀ : ∀ᶠ i in l, 0 ≤ᵐ[μ] F i)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F i x) l (𝓝 (G x)))
    (hD : ∃ᶠ i in l, ∫ x, F i x ∂μ ≤ D) : Integrable G μ := by
  have : l.NeBot := (frequently_true_iff_neBot l).1 (hD.mono fun _ _ ↦ trivial)
  obtain ⟨u, hu, hFu⟩ := exists_seq_forall_of_frequently hF.frequently
  exact ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hFu n).aestronglyMeasurable)
      (hlim.mono fun x hx ↦ hx.comp hu),
    (hasFiniteIntegral_iff_ofReal
      (ae_le_of_tendsto_of_tendsto_of_frequently
        (.of_forall fun _ ↦ tendsto_const_nhds) hlim hF₀.frequently)).2 <|
      (lintegral_ofReal_le_of_tendsto_of_integral_le hF hF₀ hlim hD).trans_lt
        ENNReal.ofReal_lt_top⟩

/-- **Fatou's lemma for real integrals**, integral bound: an almost everywhere limit along a
countably generated filter of eventually nonnegative, integrable functions whose integrals are
frequently at most `D` has integral at most `D`. -/
theorem integral_le_of_tendsto_of_integral_le (hF : ∀ᶠ i in l, Integrable (F i) μ)
    (hF₀ : ∀ᶠ i in l, 0 ≤ᵐ[μ] F i)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F i x) l (𝓝 (G x)))
    (hD : ∃ᶠ i in l, ∫ x, F i x ∂μ ≤ D) : ∫ x, G x ∂μ ≤ D := by
  have : l.NeBot := (frequently_true_iff_neBot l).1 (hD.mono fun _ _ ↦ trivial)
  obtain ⟨i, hiD, hi₀⟩ := (hD.and_eventually hF₀).exists
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_le_of_tendsto_of_tendsto_of_frequently
      (.of_forall fun _ ↦ tendsto_const_nhds) hlim hF₀.frequently)
    (integrable_of_tendsto_of_integral_le hF hF₀ hlim hD).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal ((integral_nonneg_of_ae hi₀).trans hiD)
    (lintegral_ofReal_le_of_tendsto_of_integral_le hF hF₀ hlim hD)

/-- **Fatou's lemma along domains.** Let `fₙ` be nonnegative and integrable on measurable sets `Uₙ`,
with `∫_{Uₙ} fₙ ≤ C`, and let every point of a measurable set `s` eventually lie in `Uₙ`, with
`fₙ` converging to `g` there. Then `g` is integrable on `s` and `∫_s g ≤ C`. Nothing is assumed of
`fₙ` off `Uₙ`: this is Fatou's lemma on `s` for the `fₙ` extended by zero off `Uₙ`. -/
theorem integrableOn_and_setIntegral_le_of_tendsto {f : ℕ → α → ℝ} {g : α → ℝ} {U : ℕ → Set α}
    {s : Set α} {C : ℝ} (hU : ∀ n, MeasurableSet (U n)) (hf : ∀ n, IntegrableOn (f n) (U n) μ)
    (hf0 : ∀ n, ∀ x ∈ U n, 0 ≤ f n x) (hC : ∀ n, ∫ x in U n, f n x ∂μ ≤ C)
    (hs : MeasurableSet s) (hsU : ∀ x ∈ s, ∀ᶠ n in atTop, x ∈ U n)
    (hfg : ∀ x ∈ s, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    IntegrableOn g s μ ∧ ∫ x in s, g x ∂μ ≤ C := by
  -- The functions `fₙ`, extended by zero off `Uₙ`, are integrable, nonnegative, converge to `g`
  -- on `s`, and have integrals at most `C`.
  have hF : ∀ᶠ n in atTop, Integrable ((U n).indicator (f n)) (μ.restrict s) :=
    .of_forall fun n ↦ ((hf n).integrable_indicator (hU n)).restrict
  have hF₀ : ∀ᶠ n in atTop, 0 ≤ᵐ[μ.restrict s] (U n).indicator (f n) :=
    .of_forall fun n ↦ .of_forall (Set.indicator_nonneg (hf0 n))
  have hlim : ∀ᵐ x ∂μ.restrict s, Tendsto (fun n ↦ (U n).indicator (f n) x) atTop (𝓝 (g x)) :=
    ae_restrict_of_forall_mem hs fun x hx ↦
      (hfg x hx).congr' ((hsU x hx).mono fun _ hn ↦ (Set.indicator_of_mem hn _).symm)
  have hD : ∃ᶠ n in atTop, ∫ x in s, (U n).indicator (f n) x ∂μ ≤ C :=
    .of_forall fun n ↦ (setIntegral_le_integral ((hf n).integrable_indicator (hU n))
      (.of_forall (Set.indicator_nonneg (hf0 n)))).trans
        ((integral_indicator (hU n)).trans_le (hC n))
  exact ⟨integrable_of_tendsto_of_integral_le hF hF₀ hlim hD,
    integral_le_of_tendsto_of_integral_le hF hF₀ hlim hD⟩

end TauCeti
