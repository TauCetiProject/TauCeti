/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IdentDistrib.Conditional
import TauCeti.MeasureTheory.MeasurableSpace.Preimage
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Global integral tests for equality of conditional laws

Two martingale increments are tangent if their laws agree on every event in the past.
On a σ-finite conditioning level this is equivalent to equality of the joint laws with
every past-measurable parameter. One may instead compare integrals over the whole space
of product-measurable tests of the increment and the parameter. Both nonnegative tests
and integrable tests taking values in a fixed nonzero real Banach space suffice.

The parameter space needs just one measurable set that is neither empty nor full.
In particular, Boolean parameters suffice even when the past is not countably generated.
The parameter can record membership in a finite-measure past event, so the global
Bochner tests recover the local real tests of `TauCeti.condIdentDistrib_iff_integral`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, 4.4.4–4.4.6, pp. 321–323.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω α β : Type*} {m mΩ : MeasurableSpace Ω} [MeasurableSpace α]
  [mβ : MeasurableSpace β] {μ : Measure Ω} {f g : Ω → α}

/-- Equality of conditional laws is equivalent to equality of the joint laws with every
past-measurable parameter in a fixed space with nontrivial σ-algebra. -/
theorem condIdentDistrib_iff_identDistrib_prodMk (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hβ : mβ ≠ ⊥) :
    CondIdentDistrib m f g μ ↔ ∀ v : Ω → β, Measurable[m] v →
      IdentDistrib (fun ω ↦ (f ω, v ω)) (fun ω ↦ (g ω, v ω)) μ μ := by
  refine ⟨fun h _ hv ↦ (h.prodMk hm hv).identDistrib, fun h ↦ condIdentDistrib_iff.mpr ?_⟩
  intro s hs
  obtain ⟨v, t, hv, ht, he⟩ := hs.exists_preimage_eq_of_ne_bot hβ
  exact condIdentDistrib_iff.mp (h v hv).condIdentDistrib_comap s
    (MeasurableSpace.measurableSet_comap.mpr ⟨t, ht, he⟩)

/-- Nonnegative measurable tests with a past-measurable parameter characterize equality
of conditional laws. The integrals are global and may be infinite. -/
theorem condIdentDistrib_iff_lintegral_comp_prodMk (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hβ : mβ ≠ ⊥) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    CondIdentDistrib m f g μ ↔ ∀ v : Ω → β, Measurable[m] v →
      ∀ u : α × β → ℝ≥0∞, Measurable u →
        ∫⁻ ω, u (f ω, v ω) ∂μ = ∫⁻ ω, u (g ω, v ω) ∂μ := by
  rw [condIdentDistrib_iff_identDistrib_prodMk hm hβ]
  refine ⟨fun h v hv _ hu ↦ ((h v hv).comp hu).lintegral_eq, fun h v hv ↦ ?_⟩
  have hv' := (hv.mono hm le_rfl).aemeasurable (μ := μ)
  refine ⟨hf.prodMk hv', hg.prodMk hv', Measure.ext_of_lintegral _ fun u hu ↦ ?_⟩
  rw [lintegral_map' hu.aemeasurable (hf.prodMk hv'),
    lintegral_map' hu.aemeasurable (hg.prodMk hv')]
  exact h v hv u hu

/-- Global Bochner tests with a past-measurable parameter characterize equality of
conditional laws. It suffices to compare tests integrable for both pairs, taking values
in any one nonzero real Banach space. -/
theorem condIdentDistrib_iff_integral_comp_prodMk (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] (hβ : mβ ≠ ⊥)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    CondIdentDistrib m f g μ ↔ ∀ v : Ω → β, Measurable[m] v →
      ∀ u : α × β → E, Measurable u → Integrable (fun ω ↦ u (f ω, v ω)) μ →
        Integrable (fun ω ↦ u (g ω, v ω)) μ →
          ∫ ω, u (f ω, v ω) ∂μ = ∫ ω, u (g ω, v ω) ∂μ := by
  refine ⟨fun h _ hv _ hu _ _ ↦ (h.comp_prodMk hm hv hu).identDistrib.integral_eq,
    fun h ↦ (condIdentDistrib_iff_integral hm hf hg).mpr ?_⟩
  intro s hs _ u hu huf hug
  obtain ⟨v, t, hv, ht, he⟩ := hs.exists_preimage_eq_of_ne_bot hβ
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  -- Localize the real test using the second coordinate, then embed it on the line through x.
  let w : α × β → ℝ := (Prod.snd ⁻¹' t).indicator (u ∘ Prod.fst)
  have hw : Measurable w := (hu.comp measurable_fst).indicator (measurable_snd ht)
  have hwk (k : Ω → α) : (fun ω ↦ w (k ω, v ω)) = s.indicator (u ∘ k) := by
    funext ω
    -- Pull back the indicator along the pair. Its two projections reduce to k and v.
    rw [← he]
    exact (indicator_comp_right (fun a ↦ (k a, v a)) (s := Prod.snd ⁻¹' t)
      (g := u ∘ Prod.fst) (x := ω)).symm
  have hi (k : Ω → α) (hk : IntegrableOn (u ∘ k) s μ) :
      Integrable (fun ω ↦ w (k ω, v ω) • x) μ := by
    apply Integrable.smul_const
    rw [hwk]
    exact (integrable_indicator_iff (hm s hs)).mpr hk
  have heq := h v hv _ (hw.smul_const x) (hi f huf) (hi g hug)
  simp only [integral_smul_const, hwk, integral_indicator (hm s hs)] at heq
  exact smul_left_injective ℝ hx heq

end TauCeti
