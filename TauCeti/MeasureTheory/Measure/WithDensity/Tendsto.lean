/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Constructions.BorelSpace.OuterApproxClosed
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Limits of functions under converging densities

Let the densities `f i` converge to `f₀` almost everywhere for a measure `μ`, along a countably
generated filter, and let the functions `g i` converge to `g₀` at almost every point where `f₀` is
not zero. No domination is assumed, and nothing about `g i` where `f₀` vanishes.

If `g i` is almost everywhere measurable for `μ.withDensity (f i)`, for all `i` from some point on,
then `g₀` is almost everywhere measurable for `μ.withDensity f₀`. If moreover the `g i` take values
in `[0, ∞]`, then the integral of `g₀` against `μ.withDensity f₀` is at most the lower limit of the
integrals of `g i` against `μ.withDensity (f i)`. This is Fatou's lemma for the products
`f i * g i`.

## Main results

* `MeasureTheory.aemeasurable_withDensity_of_tendsto`: measurability of the limit.
* `MeasureTheory.lintegral_withDensity_le_liminf`: Fatou's lemma with converging densities.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {α ι : Type*} {mα : MeasurableSpace α} {μ : Measure α} {l : Filter ι}
  [l.IsCountablyGenerated] {f : ι → α → ℝ≥0∞} {f₀ : α → ℝ≥0∞}

/-- Let the densities `f i` converge to `f₀` almost everywhere along a countably generated filter,
and let `g i` converge to `g₀` at almost every point where `f₀` is not zero. If eventually `g i` is
almost everywhere measurable for the measure with density `f i`, then `g₀` is almost everywhere
measurable for the measure with density `f₀`. The functions take values in a Borel space whose
closed sets have outer approximations, for example a pseudometrizable one. -/
theorem aemeasurable_withDensity_of_tendsto [l.NeBot] {E : Type*} [TopologicalSpace E]
    [HasOuterApproxClosed E] [MeasurableSpace E] [BorelSpace E] {g : ι → α → E} {g₀ : α → E}
    (hf : ∀ᶠ i in l, AEMeasurable (f i) μ) (hlim : ∀ᵐ a ∂μ, Tendsto (f · a) l (𝓝 (f₀ a)))
    (hglim : ∀ᵐ a ∂μ, f₀ a ≠ 0 → Tendsto (g · a) l (𝓝 (g₀ a)))
    (hg : ∀ᶠ i in l, AEMeasurable (g i) (μ.withDensity (f i))) :
    AEMeasurable g₀ (μ.withDensity f₀) := by
  obtain ⟨u, hu, h⟩ := exists_seq_forall_of_frequently (hf.and hg).frequently
  have hf₀ : AEMeasurable f₀ μ :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ (h n).1) (hlim.mono fun _ h ↦ h.comp hu)
  refine aemeasurable_of_tendsto_hasOuterApproxClosed_ae (l := atTop)
    (.of_forall fun n ↦ (h n).2.measurable_mk.aemeasurable) ((ae_withDensity_iff' hf₀).2 ?_)
  filter_upwards [hlim, hglim,
    ae_all_iff.2 fun n ↦ (ae_withDensity_iff' (h n).1).1 (h n).2.ae_eq_mk] with a h1 h2 h3 h0
  -- the densities at `a` are not zero from some index on
  exact ((h2 h0).comp hu).congr' (((h1.comp hu).eventually_ne h0).mono fun n hn ↦ h3 n hn)

/-- **Fatou's lemma with converging densities.** Let the densities `f i` converge to `f₀` almost
everywhere along a countably generated filter, and let `g i`, with values in `[0, ∞]`, converge to
`g₀` at almost every point where `f₀` is not zero. Then the integral of `g₀` against the measure
with density `f₀` is at most the lower limit of the integrals of `g i` against the measures with
density `f i`. -/
theorem lintegral_withDensity_le_liminf {g : ι → α → ℝ≥0∞} {g₀ : α → ℝ≥0∞}
    (hf : ∀ᶠ i in l, AEMeasurable (f i) μ) (hlim : ∀ᵐ a ∂μ, Tendsto (f · a) l (𝓝 (f₀ a)))
    (hglim : ∀ᵐ a ∂μ, f₀ a ≠ 0 → Tendsto (g · a) l (𝓝 (g₀ a)))
    (hg : ∀ᶠ i in l, AEMeasurable (g i) (μ.withDensity (f i))) :
    ∫⁻ a, g₀ a ∂μ.withDensity f₀ ≤ liminf (fun i ↦ ∫⁻ a, g i a ∂μ.withDensity (f i)) l := by
  classical
  rcases l.eq_or_neBot with rfl | _
  · simp
  obtain ⟨u, hu, h⟩ := exists_seq_forall_of_frequently hf.frequently
  have hf₀ : AEMeasurable f₀ μ :=
    aemeasurable_of_tendsto_metrizable_ae' h (hlim.mono fun _ h ↦ h.comp hu)
  have hg₀ := aemeasurable_withDensity_of_tendsto hf hlim hglim hg
  -- the products, replaced by `0` for the indices without measurability
  let F (i : ι) (a : α) : ℝ≥0∞ :=
    if AEMeasurable (f i) μ ∧ AEMeasurable (g i) (μ.withDensity (f i)) then f i a * g i a else 0
  have hFm (i : ι) : AEMeasurable (F i) μ := by
    by_cases h : AEMeasurable (f i) μ ∧ AEMeasurable (g i) (μ.withDensity (f i))
    · simpa only [F, h, and_self, ite_true] using h.1.mul_of_withDensity h.2
    · simp only [F, h, ite_false, aemeasurable_const]
  have hF : ∀ᶠ i in l, ∀ a, f i a * g i a = F i a :=
    (hf.and hg).mono fun i h a ↦ by simp only [F, h, and_self, ite_true]
  have hFi : ∀ᶠ i in l, ∫⁻ a, g i a ∂μ.withDensity (f i) = ∫⁻ a, F i a ∂μ := by
    filter_upwards [hf, hg, hF] with i h1 h2 h3
    rw [lintegral_withDensity_eq_lintegral_mul₀' h1 h2]
    exact lintegral_congr h3
  rw [lintegral_withDensity_eq_lintegral_mul₀' hf₀ hg₀, liminf_congr hFi]
  refine (lintegral_mono_ae ?_).trans (lintegral_liminf_le' hFm)
  filter_upwards [hlim, hglim] with a h1 h2
  rw [Pi.mul_apply]
  by_cases h0 : f₀ a * g₀ a = 0
  · simp [h0]
  rw [mul_eq_zero, not_or] at h0
  exact ((ENNReal.Tendsto.mul h1 (.inl h0.1) (h2 h0.1) (.inl h0.2)).congr'
    (hF.mono fun i h ↦ h a)).liminf_eq.ge

end MeasureTheory
