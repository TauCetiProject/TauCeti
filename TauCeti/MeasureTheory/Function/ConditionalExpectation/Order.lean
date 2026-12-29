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

If nonnegative functions `D N` have integrals tending to `0`, then almost everywhere some
conditional expectation `μ[D N | m]` is below any given `ε > 0`
(`MeasureTheory.ae_exists_condExp_lt_of_tendsto_integral`).

Let `g` be an integrable real function, and let `f` be an `m`-measurable real function which is
integrable on every `m`-measurable set of finite measure. Then `f ≤ μ[g | m]` almost everywhere as
soon as the integral of `f` over each of these sets is at most that of `g`
(`MeasureTheory.ae_le_condExp_of_forall_setIntegral_le`).

If `f ≤ g` almost everywhere, `g` is integrable and `f` is known conditionally, then
`f ≤ μ[g | m]` (`MeasureTheory.Integrable.ae_le_condExp`), and likewise for upper bounds
(`MeasureTheory.Integrable.condExp_ae_le`). Here `f` need not be integrable.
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

/-- An almost everywhere strongly `m`-measurable lower bound `f` of an integrable function `g` is a
lower bound of its conditional expectation. The function `f` need not be integrable. -/
theorem Integrable.ae_le_condExp {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hg : Integrable g μ) (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hf : AEStronglyMeasurable[m] f μ) (hfg : f ≤ᵐ[μ] g) : f ≤ᵐ[μ] μ[g | m] := by
  obtain ⟨f', hf', hff'⟩ := hf
  -- On `s n` the function `f'` is bounded and the measure is finite, so `condExp_mono` applies.
  let s (n : ℕ) : Set Ω := {ω | ‖f' ω‖ ≤ n} ∩ spanningSets (μ.trim hm) n
  have hs (n : ℕ) : MeasurableSet[m] (s n) :=
    (measurableSet_le hf'.norm.measurable measurable_const).inter (measurableSet_spanningSets _ n)
  have hfin (n : ℕ) : μ (s n) < ⊤ := by
    refine (measure_mono inter_subset_right).trans_lt ?_
    rw [← trim_measurableSet_eq hm (measurableSet_spanningSets _ n)]
    exact measure_spanningSets_lt_top _ n
  have hint (n : ℕ) : Integrable ((s n).indicator f') μ :=
    (integrable_indicator_iff (hm _ (hs n))).2 <| Measure.integrableOn_of_bounded (M := n)
      (hfin n).ne (hf'.mono hm).aestronglyMeasurable <|
        (ae_restrict_mem (hm _ (hs n))).mono fun _ h ↦ h.1
  have hle (n : ℕ) : (s n).indicator f' ≤ᵐ[μ] (s n).indicator (μ[g | m]) := by
    have h := condExp_mono (m := m) (hint n) (hg.indicator (hm _ (hs n)))
      ((hff'.symm.trans_le hfg).mono fun _ h ↦ indicator_le_indicator h)
    rw [condExp_of_stronglyMeasurable hm (hf'.indicator (hs n)) (hint n)] at h
    exact h.trans_eq (condExp_indicator hg (hs n))
  filter_upwards [hff', ae_all_iff.2 hle] with ω hω h
  obtain ⟨n, hn⟩ := exists_nat_ge ‖f' ω‖
  obtain ⟨k, hk⟩ := mem_iUnion.1 ((iUnion_spanningSets (μ.trim hm)).ge (mem_univ ω))
  have hmem : ω ∈ s (max n k) :=
    ⟨hn.trans (by exact_mod_cast le_max_left n k), monotone_spanningSets _ (le_max_right n k) hk⟩
  simpa only [indicator_of_mem hmem, ← hω] using h (max n k)

/-- An almost everywhere strongly `m`-measurable upper bound `f` of an integrable function `g` is an
upper bound of its conditional expectation. The function `f` need not be integrable. -/
theorem Integrable.condExp_ae_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hg : Integrable g μ) (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hf : AEStronglyMeasurable[m] f μ) (hgf : g ≤ᵐ[μ] f) : μ[g | m] ≤ᵐ[μ] f := by
  filter_upwards [hg.neg.ae_le_condExp hm hf.neg (hgf.mono fun _ ↦ neg_le_neg), condExp_neg g m]
    with ω h h'
  rw [h'] at h
  exact neg_le_neg_iff.1 h

end MeasureTheory
