/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Order properties of conditional expectations

For a nonnegative integrable real random variable, its conditional expectation is
strictly positive almost everywhere on the event where the variable is strictly positive.
This applies to terminal densities, including conditioning at a bounded stopping time.

If nonnegative functions `D N` have integrals tending to `0`, then by Markov's inequality almost
everywhere some conditional expectation `μ[D N | m]` is below any given `ε > 0`
(`MeasureTheory.ae_exists_condExp_lt_of_tendsto_integral`).

For values in an ordered Banach space, an upper bound `f n ≤ μ[g n | m]` passes to the limit under
dominated convergence of `g n` (`MeasureTheory.ae_le_condExp_of_dominated_convergence`).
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
conditional expectation `μ[D N | m]` is below any given `ε > 0`, by Markov's inequality. -/
theorem ae_exists_condExp_lt_of_tendsto_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {D : ℕ → Ω → ℝ} (hD_nonneg : ∀ N, 0 ≤ᵐ[μ] D N)
    (hD : Tendsto (fun N ↦ ∫ y, D N y ∂μ) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∃ N, μ[D N | m] x < ε := by
  rw [ae_iff]
  simp only [not_exists, not_lt]
  have hbound (N : ℕ) : μ.real {x | ∀ N, ε ≤ μ[D N | m] x} ≤ (∫ y, D N y ∂μ) / ε := by
    rw [le_div_iff₀ hε, mul_comm, ← integral_condExp hm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono
      (Set.ofPred_subset_ofPred.2 fun _ hx ↦ hx N)) hε.le).trans
      (mul_meas_ge_le_integral_of_nonneg (condExp_nonneg (hD_nonneg N)) integrable_condExp ε)
  have h0 : μ.real {x | ∀ N, ε ≤ μ[D N | m] x} ≤ 0 :=
    ge_of_tendsto' (by simpa using hD.div_const ε) hbound
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm h0 measureReal_nonneg)

/-- An almost everywhere upper bound of `f n` by the conditional expectation of `g n` passes to the
limit when `f n` converges to `f` almost everywhere and `g n` converges to `g` almost everywhere
with an integrable bound. -/
theorem ae_le_condExp_of_dominated_convergence {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Preorder E]
    [AddLeftMono E] [ClosedIciTopology E] {f g : ℕ → Ω → E} {f₀ g₀ : Ω → E} (bound : Ω → ℝ)
    (hg : ∀ n, AEStronglyMeasurable (g n) μ) (hbound : Integrable bound μ)
    (hg_bound : ∀ n, ∀ᵐ ω ∂μ, ‖g n ω‖ ≤ bound ω)
    (hf_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (f₀ ω)))
    (hg_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ g n ω) atTop (𝓝 (g₀ ω)))
    (hle : ∀ n, f n ≤ᵐ[μ] μ[g n | m]) : f₀ ≤ᵐ[μ] μ[g₀ | m] := by
  -- It suffices that the conditional expectations converge almost everywhere along a subsequence.
  suffices h : ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂μ, Tendsto (fun k ↦ μ[g (ns k) | m] ω) atTop (𝓝 (μ[g₀ | m] ω)) by
    obtain ⟨ns, hns, hlim⟩ := h
    filter_upwards [hf_lim, hlim, ae_all_iff.2 hle] with ω hfω hgω hleω
    exact sub_nonneg.1 (ge_of_tendsto' (hgω.sub (hfω.comp hns.tendsto_atTop))
      fun k ↦ sub_nonneg.2 (hleω (ns k)))
  by_cases hm : m ≤ mΩ
  swap; · exact ⟨id, strictMono_id, by simp [condExp_of_not_le hm]⟩
  by_cases hμm : SigmaFinite (μ.trim hm)
  swap; · exact ⟨id, strictMono_id, by simp [condExp_of_not_sigmaFinite hm hμm]⟩
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_condExpL1_of_dominated_convergence hm bound hg hbound hg_bound
      hg_lim)).exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hlim, condExp_ae_eq_condExpL1 hm g₀,
    ae_all_iff.2 fun n ↦ condExp_ae_eq_condExpL1 hm (g n)] with ω hω h₀ hn
  simpa only [h₀, hn] using hω

end MeasureTheory
