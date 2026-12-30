/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import TauCeti.MeasureTheory.Function.ConditionalExpectation.L1Projection
import TauCeti.MeasureTheory.Integral.Bochner.Fatou

/-!
# Order properties of conditional expectations

For a nonnegative integrable real random variable, its conditional expectation is
strictly positive almost everywhere on the event where the variable is strictly positive.
This applies to terminal densities, including conditioning at a bounded stopping time.
Dually, if a function `g` vanishes almost everywhere where such a variable `f` does, then
`μ[g | m]` vanishes almost everywhere where `μ[f | m]` does
(`MeasureTheory.Integrable.ae_condExp_eq_zero_imp_condExp_eq_zero`).

If nonnegative functions `D N` have integrals tending to `0`, then almost everywhere some
conditional expectation `μ[D N | m]` is below any given `ε > 0`
(`MeasureTheory.ae_exists_condExp_lt_of_tendsto_integral`).

Let `g` be an integrable real function, and let `f` be an `m`-measurable real function which is
integrable on every `m`-measurable set of finite measure. Then `f ≤ μ[g | m]` almost everywhere as
soon as the integral of `f` over each of these sets is at most that of `g`
(`MeasureTheory.ae_le_condExp_of_forall_setIntegral_le`).
-/

public section

open Filter Set Topology

namespace MeasureTheory

/-- The conditional expectation of a nonnegative integrable real random variable
is strictly positive almost everywhere on the event where the variable is strictly positive. -/
theorem Integrable.ae_pos_imp_condExp_pos {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hf₀ : 0 ≤ᵐ[μ] f) : ∀ᵐ ω ∂μ, 0 < f ω → 0 < μ[f | m] ω := by
  let A := {ω | μ[f | m] ω = 0}
  have hA : MeasurableSet[m] A :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton 0)
  have hint : ∫ ω in A, f ω ∂μ = 0 := by
    rw [← setIntegral_condExp hm hf hA]
    exact setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ hω
  have hz : f =ᵐ[μ.restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hf₀) hf.integrableOn).mp hint
  filter_upwards [ae_imp_of_ae_restrict hz, condExp_nonneg (m := m) hf₀] with ω hzero hnonneg hpos
  exact lt_of_le_of_ne hnonneg fun heq ↦ hpos.ne' (hzero heq.symm)

/-- If `f` is a nonnegative integrable real function and `g`, with values in a real Banach space,
vanishes almost everywhere where `f` does, then `μ[g | m]` vanishes almost everywhere where
`μ[f | m]` does. -/
theorem Integrable.ae_condExp_eq_zero_imp_condExp_eq_zero {Ω E : Type*}
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Ω → ℝ} {g : Ω → E} (hf : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f)
    (hfg : ∀ᵐ ω ∂μ, f ω = 0 → g ω = 0) :
    ∀ᵐ ω ∂μ, μ[f | m] ω = 0 → μ[g | m] ω = 0 := by
  by_cases hm : m ≤ mΩ
  swap
  · exact ae_of_all _ fun ω _ ↦ by simp [condExp_of_not_le hm]
  by_cases hσ : SigmaFinite (μ.trim hm)
  swap
  · exact ae_of_all _ fun ω _ ↦ by simp [condExp_of_not_sigmaFinite hm hσ]
  have hN : MeasurableSet[m] {ω | μ[f | m] ω = 0} :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton 0)
  have hg0 : g =ᵐ[μ.restrict {ω | μ[f | m] ω = 0}] 0 := by
    rw [EventuallyEq, ae_restrict_iff' (hm _ hN)]
    filter_upwards [hf.ae_pos_imp_condExp_pos hm hf₀, hf₀, hfg] with ω hpos hω₀ hω
      (hω' : μ[f | m] ω = 0)
    exact hω (le_antisymm (not_lt.1 fun h ↦ (hpos h).ne' hω') hω₀)
  exact ae_imp_of_ae_restrict (condExp_ae_eq_restrict_zero hN hg0)

/-- The conditional expectation of an integrable strictly positive real random variable
is strictly positive almost everywhere. -/
theorem Integrable.condExp_pos {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hpos : ∀ᵐ ω ∂μ, 0 < f ω) : ∀ᵐ ω ∂μ, 0 < μ[f | m] ω :=
  hpos.mp (hf.ae_pos_imp_condExp_pos hm (hpos.mono fun _ h ↦ h.le))

/-- If nonnegative functions `D N` have integrals tending to `0`, then almost everywhere some
conditional expectation `μ[D N | m]` is below any given `ε > 0`. -/
theorem ae_exists_condExp_lt_of_tendsto_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {D : ℕ → Ω → ℝ} (hD_nonneg : ∀ N, 0 ≤ᵐ[μ] D N)
    (hD : Tendsto (fun N ↦ ∫ y, D N y ∂μ) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∃ N, μ[D N | m] x < ε := by
  have h (δ : ℝ) (hδ : δ > 0) : ∃ᶠ N in atTop, ∫ y, μ[D N | m] y ∂μ < δ := by
    simpa only [integral_condExp hm] using (hD.eventually_lt_const hδ).frequently
  exact (TauCeti.ae_frequently_lt_of_frequently_integral_lt (.of_forall fun _ ↦ integrable_condExp)
    (.of_forall fun N ↦ condExp_nonneg (hD_nonneg N)) h hε).mono fun _ hx ↦ hx.exists

/-- Let `g` be integrable, and let `f` be almost everywhere strongly measurable for a sub-σ-algebra
`m` and integrable on every `m`-measurable set of finite measure. If the integral of `f` over each
of these sets is at most the integral of `g`, then `f ≤ μ[g | m]` almost everywhere. This is the
inequality version of `MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq`. -/
theorem ae_le_condExp_of_forall_setIntegral_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] {f g : Ω → ℝ}
    (hg : Integrable g μ) (hf : ∀ s, MeasurableSet[m] s → μ s < ⊤ → IntegrableOn f s μ)
    (h : ∀ s, MeasurableSet[m] s → μ s < ⊤ → ∫ ω in s, f ω ∂μ ≤ ∫ ω in s, g ω ∂μ)
    (hfm : AEStronglyMeasurable[m] f μ) : f ≤ᵐ[μ] μ[g | m] := by
  have hfin (n : ℕ) : μ (spanningSets (μ.trim hm) n) < ⊤ := by
    rw [← trim_measurableSet_eq hm (measurableSet_spanningSets _ n)]
    exact measure_spanningSets_lt_top _ n
  exact TauCeti.ae_le_of_forall_subset_setIntegral_le hm hfm
    stronglyMeasurable_condExp.aestronglyMeasurable (measurableSet_spanningSets (μ.trim hm))
    (iUnion_spanningSets (μ.trim hm)) (fun n ↦ hf _ (measurableSet_spanningSets _ n) (hfin n))
    (fun _ ↦ integrable_condExp.integrableOn) fun n s hs hsA ↦
      (h s hs ((measure_mono hsA).trans_lt (hfin n))).trans_eq (setIntegral_condExp hm hg hs).symm

end MeasureTheory
