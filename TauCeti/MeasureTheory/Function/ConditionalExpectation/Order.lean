/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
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

Let `g` be integrable with values in a Banach space with a compatible preorder, let `μ` be σ-finite
on a sub-σ-algebra `m`, and let `f` be almost everywhere strongly `m`-measurable. If `f ≤ g` almost
everywhere, then `f ≤ μ[g | m]` almost everywhere (`MeasureTheory.Integrable.ae_le_condExp`), and
likewise for upper bounds (`MeasureTheory.Integrable.condExp_ae_le`) and for intervals
(`MeasureTheory.Integrable.condExp_mem_Icc`). Here `f` need not be integrable. A constant upper
bound of the conditional expectation of a nonnegative function is nonnegative
(`MeasureTheory.nonneg_of_condExp_le`).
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

/-- A constant that is almost everywhere an upper bound of the conditional expectation of a
nonnegative function is nonnegative, if the measure is not `0`. -/
theorem nonneg_of_condExp_le {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} [NeZero μ] {f : Ω → ℝ} {K : ℝ} (hf : 0 ≤ᵐ[μ] f)
    (h : μ[f | m] ≤ᵐ[μ] fun _ ↦ K) : 0 ≤ K :=
  let ⟨_, h0, h1⟩ := ((condExp_nonneg (m := m) hf).and h).exists
  h0.trans h1

section Bounds

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] [Preorder E] [ClosedIciTopology E] [IsOrderedAddMonoid E]
  [IsOrderedModule ℝ E]

/-- Let `m` be a sub-σ-algebra on which `μ` is σ-finite. An almost everywhere strongly
`m`-measurable lower bound `f` of an integrable function `g` is almost everywhere a lower bound of
the conditional expectation `μ[g | m]`. The function `f` need not be integrable. -/
theorem Integrable.ae_le_condExp {f g : Ω → E} (hg : Integrable g μ) (hm : m ≤ mΩ)
    [SigmaFinite (μ.trim hm)] (hf : AEStronglyMeasurable[m] f μ) (hfg : f ≤ᵐ[μ] g) :
    f ≤ᵐ[μ] μ[g | m] := by
  obtain ⟨f', hf', hff'⟩ := hf
  -- On `s n` the function `f'` is bounded and the measure is finite, so `f'` is integrable. The
  -- conditional expectation preserves the closed convex cone of nonnegative elements.
  obtain ⟨s, hs, hU⟩ := hf'.exists_spanning_measurableSet_norm_le hm μ
  have hint (n : ℕ) : Integrable ((s n).indicator f') μ :=
    (integrable_indicator_iff (hm _ (hs n).1)).2 <| Measure.integrableOn_of_bounded (M := n)
      (hs n).2.1.ne (hf'.mono hm).aestronglyMeasurable <|
        (ae_restrict_mem (hm _ (hs n).1)).mono (hs n).2.2
  have hconv : Convex ℝ (Ici (0 : E)) := fun x hx y hy a b ha hb _ ↦
    add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy)
  have hle (n : ℕ) : (s n).indicator f' ≤ᵐ[μ] (s n).indicator (μ[g | m]) := by
    have hgs := hg.indicator (hm _ (hs n).1)
    filter_upwards [hconv.condExp_mem hm (hgs.sub (hint n)) isClosed_Ici
      ((hff'.symm.trans_le hfg).mono fun _ h ↦ sub_nonneg.2 (indicator_le_indicator h)),
      condExp_sub hgs (hint n) m, condExp_indicator hg (hs n).1] with ω h1 h2 h3
    rw [h2, Pi.sub_apply, h3, condExp_of_stronglyMeasurable hm (hf'.indicator (hs n).1) (hint n)]
      at h1
    exact sub_nonneg.1 h1
  filter_upwards [hff', ae_all_iff.2 hle] with ω hω h
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hU.ge (mem_univ ω))
  simpa only [indicator_of_mem hn, ← hω] using h n

/-- Let `m` be a sub-σ-algebra on which `μ` is σ-finite. An almost everywhere strongly
`m`-measurable upper bound `f` of an integrable function `g` is almost everywhere an upper bound of
the conditional expectation `μ[g | m]`. The function `f` need not be integrable. -/
theorem Integrable.condExp_ae_le {f g : Ω → E} (hg : Integrable g μ) (hm : m ≤ mΩ)
    [SigmaFinite (μ.trim hm)] (hf : AEStronglyMeasurable[m] f μ) (hgf : g ≤ᵐ[μ] f) :
    μ[g | m] ≤ᵐ[μ] f := by
  filter_upwards [hg.neg.ae_le_condExp hm hf.neg (hgf.mono fun _ ↦ neg_le_neg_iff.2),
    condExp_neg g m] with ω h h'
  rw [h'] at h
  exact neg_le_neg_iff.1 h

/-- Let `m` be a sub-σ-algebra on which `μ` is σ-finite, and let `a` and `b` be almost everywhere
strongly `m`-measurable. If an integrable function takes values in `[a, b]` almost everywhere, then
so does its conditional expectation. For constant `a` and `b` see `Convex.condExp_mem`. -/
theorem Integrable.condExp_mem_Icc {f a b : Ω → E} (hf : Integrable f μ) (hm : m ≤ mΩ)
    [SigmaFinite (μ.trim hm)] (ha : AEStronglyMeasurable[m] a μ) (hb : AEStronglyMeasurable[m] b μ)
    (h : ∀ᵐ ω ∂μ, f ω ∈ Icc (a ω) (b ω)) : ∀ᵐ ω ∂μ, μ[f | m] ω ∈ Icc (a ω) (b ω) :=
  (hf.ae_le_condExp hm ha (h.mono fun _ h ↦ h.1)).and
    (hf.condExp_ae_le hm hb (h.mono fun _ h ↦ h.2))

end Bounds

end MeasureTheory
