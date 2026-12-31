/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Martingale.OptionalSampling
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# Conditional optional sampling for supermartingales and norms of stopped martingales

`MeasureTheory.Supermartingale.stoppedProcess` shows that stopping a real supermartingale
at a stopping time preserves the supermartingale property for a sigma-finite filtration.
`MeasureTheory.Supermartingale.condExp_stoppedValue_ae_le` compares the conditional
expectation of a bounded stopped value with the process at a deterministic lower time.
The bounds on the stopping time need only hold almost surely, and no sigma-finiteness
assumption is needed.
`MeasureTheory.IsStoppingTime.integrable_stoppedValue_of_ae_le` gives integrability
of a stopped value using only integrability up to its almost-sure bound.
`MeasureTheory.integrable_stoppedValue_hittingBtwn` gives integrability of the value of a
process at its first entrance into a measurable set between two times, assuming only
integrability of the process at the times this hitting time can take, not that it is adapted or
measurable.
`MeasureTheory.Martingale.setLIntegral_eNorm_stoppedValue_le` shows that, on every set of the
stopped σ-algebra, the integrated norm of a Banach-valued martingale at a bounded stopping time
is at most the integrated norm at the bound.
`MeasureTheory.IsStoppingTime.integral_stoppedValue_eq_of_condExp_ae_eq` shows that the expected
value of a process at a bounded stopping time depends only on the conditional expectations of its
values given the filtration at the same time, so a reward that is not adapted can be replaced by
an adapted one with the same expected value at every bounded stopping time.
`MeasureTheory.IsStoppingTime.integral_stoppedValue_eq_of_ae_eq_condExp` shows that a process has
the same expected value at two bounded stopping times `σ ≤ τ` if it satisfies the one-step
martingale equation from `σ` until `τ`; it need not be a martingale outside this range.
-/

public section

open scoped MeasureTheory

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℕ m} {V : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {n N : ℕ}

/-- For a sigma-finite filtration, stopping a real supermartingale `V` at a stopping time `τ`
preserves the supermartingale property. -/
protected theorem Supermartingale.stoppedProcess [SigmaFiniteFiltration μ ℱ]
    (hV : Supermartingale V ℱ μ) (hτ : IsStoppingTime ℱ τ) :
    Supermartingale (stoppedProcess V τ) ℱ μ := by
  have hneg : stoppedProcess (-V) τ = -stoppedProcess V τ :=
    stoppedProcess_comp (τ := τ) (u := V) Neg.neg
  simpa only [hneg, neg_neg] using (hV.neg.stoppedProcess hτ).neg

/-- If a stopping time `τ` lies almost surely between deterministic times `n` and `N`,
then the conditional expected stopped value of a supermartingale `V` given `ℱ n`
is almost surely at most `V n`.

See Bingham, *M3A22 Mathematical Finance*, Lecture 13, §6, Proposition (ii),
for the stopped-supermartingale property on a finite sample space. -/
theorem Supermartingale.condExp_stoppedValue_ae_le (hV : Supermartingale V ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hn : ∀ᵐ ω ∂μ, (n : WithTop ℕ) ≤ τ ω)
    (hN : ∀ᵐ ω ∂μ, τ ω ≤ (N : WithTop ℕ)) :
    μ[stoppedValue V τ | ℱ n] ≤ᵐ[μ] V n := by
  by_cases hfin : SigmaFinite (μ.trim (ℱ.le n))
  · -- Sample at `max n i`, since sigma-finiteness is only needed from time `n` onward.
    have hmono : Monotone (fun i : ℕ ↦ max n i) := fun _ _ hij ↦ max_le_max_left n hij
    let 𝒢 := ℱ.comp hmono
    let W : ℕ → Ω → ℝ := fun i ↦ V (max n i)
    have : SigmaFiniteFiltration μ 𝒢 :=
      Filtration.sigmaFiniteFiltration_comp_of_le hmono fun i ↦ le_max_left n i
    have hW : Supermartingale W 𝒢 μ := hV.comp hmono
    have hleft : stoppedProcess W τ n =ᵐ[μ] V n := by
      filter_upwards [hn] with ω hω
      simpa only [W, max_self] using stoppedProcess_eq_of_le (i := n) (u := W) hω
    have hright : stoppedProcess W τ (max n N) =ᵐ[μ] stoppedValue V τ := by
      filter_upwards [hn, hN] with ω hlo hhi
      have hcap : τ ω ≤ (max n N : ℕ) := hhi.trans (WithTop.coe_le_coe.mpr (le_max_right n N))
      have hw : n ≤ (τ ω).untopA :=
        (WithTop.le_untopA_iff (ne_top_of_le_ne_top WithTop.coe_ne_top hhi)).2 hlo
      rw [stoppedProcess_eq_of_ge (i := max n N) (u := W) hcap, stoppedValue]
      simp only [W, max_eq_right hw]
    have hle : μ[stoppedProcess W τ (max n N) | ℱ n] ≤ᵐ[μ] stoppedProcess W τ n := by
      simpa only [𝒢, Filtration.comp_apply, max_self] using
        (hW.stoppedProcess (hτ.comp_of_le hmono (le_max_right n))).condExp_ae_le (le_max_left n N)
    filter_upwards [hle, condExp_congr_ae (m := ℱ n) hright, hleft] with ω hω hEq hVal using
      hEq ▸ hVal ▸ hω
  · simpa only [condExp_of_not_sigmaFinite (ℱ.le n) hfin] using hV.condExp_ae_le (le_refl n)

/-- The value at a stopping time `τ` almost surely bounded by `N` is integrable if
the process `u` is integrable at every time up to `N`. -/
theorem IsStoppingTime.integrable_stoppedValue_of_ae_le {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → Ω → E} (hτ : IsStoppingTime ℱ τ) (hint : ∀ k ≤ N, Integrable (u k) μ)
    (hN : ∀ᵐ ω ∂μ, τ ω ≤ (N : WithTop ℕ)) : Integrable (stoppedValue u τ) μ := by
  -- Freeze the process at `N` to apply integrability of the stopped process.
  refine (integrable_stoppedProcess hτ (u := fun k ↦ u (min k N))
    (fun k ↦ hint _ (min_le_right k N)) N).congr ?_
  filter_upwards [hN] with ω hω
  rw [stoppedProcess_eq_of_ge (i := N) hω, stoppedValue]
  exact congrArg (fun k ↦ u k ω) (min_eq_left (WithTop.untopA_le hω))

/-- The value of a process `u` at the first time in `[n, N]` at which it enters a measurable set,
or at time `N` if there is none, is integrable as soon as `u k` is integrable at every time `k`
between `min n N` and `N`, the only times this hitting time can take. No measurability of `u` is
assumed beyond the almost everywhere strong measurability that integrability gives. -/
theorem integrable_stoppedValue_hittingBtwn {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {u : ℕ → Ω → E}
    (hint : ∀ k, min n N ≤ k → k ≤ N → Integrable (u k) μ) {s : Set E} (hs : MeasurableSet s) :
    Integrable (stoppedValue u fun ω ↦ (↑(Function.hittingBtwn (u · ω) s n N) : WithTop ℕ)) μ := by
  classical
  -- A strongly measurable process equal to `u` almost everywhere at the times `min n N, …, N`
  -- and to `0` at all other times.
  let v : ℕ → Ω → E := fun k ↦
    if h : min n N ≤ k ∧ k ≤ N then (hint k h.1 h.2).aestronglyMeasurable.mk (u k) else 0
  have hvsm (k : ℕ) : StronglyMeasurable (v k) := by
    by_cases h : min n N ≤ k ∧ k ≤ N
    · simpa only [v, dite_eq_left h] using
        (hint k h.1 h.2).aestronglyMeasurable.stronglyMeasurable_mk
    · simpa only [v, dite_eq_right h] using
        (stronglyMeasurable_zero : StronglyMeasurable (0 : Ω → E))
  have huv (k : ℕ) (h : min n N ≤ k ∧ k ≤ N) : u k =ᵐ[μ] v k := by
    simpa only [v, dite_eq_left h] using (hint k h.1 h.2).aestronglyMeasurable.ae_eq_mk
  have hvint (k : ℕ) : Integrable (v k) μ := by
    by_cases h : min n N ≤ k ∧ k ≤ N
    · exact (hint k h.1 h.2).congr (huv k h)
    · simpa only [v, dite_eq_right h] using integrable_zero Ω E μ
  have hvu : ∀ᵐ ω ∂μ, ∀ k, min n N ≤ k → k ≤ N → v k ω = u k ω := by
    refine ae_all_iff.2 fun k ↦ ?_
    by_cases h : min n N ≤ k ∧ k ≤ N
    · filter_upwards [huv k h] with ω hω using fun _ _ ↦ hω.symm
    · exact ae_of_all _ fun _ hk hk' ↦ absurd ⟨hk, hk'⟩ h
  have hτ : IsStoppingTime (Filtration.natural v hvsm)
      fun ω ↦ (↑(Function.hittingBtwn (v · ω) s n N) : WithTop ℕ) :=
    (Filtration.stronglyAdapted_natural hvsm).adapted.isStoppingTime_hittingBtwn hs
  refine (hτ.integrable_stoppedValue_of_ae_le (fun k _ ↦ hvint k)
    (ae_of_all _ fun ω ↦ WithTop.coe_le_coe.2 (Function.hittingBtwn_le _ _ _ _))).congr ?_
  filter_upwards [hvu] with ω hω
  rw [stoppedValue_of_eq (ω := ω) (Nat.cast_withTop (Function.hittingBtwn (v · ω) s n N)),
    stoppedValue_of_eq (ω := ω) (Nat.cast_withTop (Function.hittingBtwn (u · ω) s n N)),
    hittingBtwn_congr fun k hk ↦ hω k ((min_le_left n N).trans hk)]
  refine hω _ ?_ (Function.hittingBtwn_le _ _ _ _)
  rcases le_total n N with hnN | hNn
  · exact (min_le_left n N).trans (Function.start_le_hittingBtwn hnN)
  · exact (Function.hittingBtwn_of_le hNn).symm ▸ min_le_right n N

/-- On a set `s` of the σ-algebra of a stopping time `τ` bounded by `n`, the integrated norm of a
martingale at `τ` is at most its integrated norm at time `n`. -/
theorem Martingale.setLIntegral_eNorm_stoppedValue_le {ι E : Type*} [LinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [Countable ι] [Nonempty ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ]
    {f : ι → Ω → E} {τ : Ω → WithTop ι} {n : ι} (hf : Martingale f ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hτ_le : ∀ ω, τ ω ≤ n)
    [SigmaFinite (μ.trim (hτ.measurableSpace_le_of_le hτ_le))] {s : Set Ω}
    (hs : MeasurableSet[hτ.measurableSpace] s) :
    ∫⁻ ω in s, ‖stoppedValue f τ ω‖ₑ ∂μ ≤ ∫⁻ ω in s, ‖f n ω‖ₑ ∂μ := by
  have hae := hf.stoppedValue_ae_eq_condExp_of_le_const hτ hτ_le
  rw [setLIntegral_congr_fun_ae (hτ.measurableSpace_le_of_le hτ_le _ hs)
      (hae.mono fun ω hω _ ↦ by rw [hω]),
    ← ofReal_integral_norm_eq_lintegral_eNorm integrable_condExp.integrableOn,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hf.integrable n).integrableOn]
  exact ENNReal.ofReal_le_ofReal (setIntegral_norm_condExp_le hs _)

/-- The expected value of a process `Z` at a stopping time `τ` bounded by `N` depends only on the
conditional expectations of `Z i` given `ℱ i`: if `μ[Z i | ℱ i] = Y i` almost everywhere for every
`i ≤ N`, then `Z` and `Y` have the same expected value at `τ`. -/
theorem IsStoppingTime.integral_stoppedValue_eq_of_condExp_ae_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]
    {Z Y : ℕ → Ω → E} (hτ : IsStoppingTime ℱ τ) (hτN : ∀ ω, τ ω ≤ N)
    (hZ : ∀ i ≤ N, Integrable (Z i) μ) (hY : ∀ i ≤ N, μ[Z i | ℱ i] =ᵐ[μ] Y i) :
    ∫ ω, stoppedValue Z τ ω ∂μ = ∫ ω, stoppedValue Y τ ω ∂μ := by
  have hYint : ∀ i ≤ N, Integrable (Y i) μ := fun i hi ↦ integrable_condExp.congr (hY i hi)
  have hmeasℱ : ∀ i : ℕ, MeasurableSet[ℱ i] {ω | τ ω = i} := fun i ↦ by
    rw [Nat.cast_withTop]
    exact hτ.measurableSet_eq i
  have hmeas : ∀ i : ℕ, MeasurableSet {ω | τ ω = i} := fun i ↦ ℱ.le i _ (hmeasℱ i)
  simp only [stoppedValue_eq hτN, Finset.sum_apply]
  rw [integral_finsetSum _ fun i hi ↦
      (hZ i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).indicator (hmeas i),
    integral_finsetSum _ fun i hi ↦
      (hYint i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).indicator (hmeas i)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiN := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [integral_indicator (hmeas i), integral_indicator (hmeas i),
    ← setIntegral_condExp (ℱ.le i) (hZ i hiN) (hmeasℱ i)]
  exact setIntegral_congr_ae (hmeas i) ((hY i hiN).mono fun ω hω _ ↦ hω)

/-- **Optional sampling between two stopping times.** Let `σ ≤ τ` be stopping times bounded by `N`.
If a process `U`, integrable up to time `N`, satisfies the one-step martingale equation
`U k = μ[U (k + 1) | ℱ k]` almost everywhere on `{σ ≤ k < τ}` for every `k < N`, then `U` has the
same expected value at `σ` and at `τ`. -/
theorem IsStoppingTime.integral_stoppedValue_eq_of_ae_eq_condExp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]
    {U : ℕ → Ω → E} {σ : Ω → WithTop ℕ} (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    (hle : σ ≤ τ) (hτN : ∀ ω, τ ω ≤ N) (hU : ∀ k ≤ N, Integrable (U k) μ)
    (hstep : ∀ k < N, ∀ᵐ ω ∂μ, σ ω ≤ k → k < τ ω → U k ω = μ[U (k + 1) | ℱ k] ω) :
    ∫ ω, stoppedValue U σ ω ∂μ = ∫ ω, stoppedValue U τ ω ∂μ := by
  have hUσ := hσ.integrable_stoppedValue_of_ae_le hU (ae_of_all μ fun ω ↦ (hle ω).trans (hτN ω))
  have hUτ := hτ.integrable_stoppedValue_of_ae_le hU (ae_of_all μ hτN)
  have hmeas (k : ℕ) : MeasurableSet[ℱ k] {ω | σ ω ≤ k ∧ k < τ ω} :=
    (hσ.measurableSet_le k).inter (hτ.measurableSet_gt k)
  have hempty (k : ℕ) (hk : N ≤ k) : {ω | σ ω ≤ k ∧ k < τ ω} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hω ↦
      absurd (hω.2.trans_le (hτN ω)) (not_lt.2 (mod_cast hk))
  rw [eq_comm, ← sub_eq_zero, ← integral_sub hUτ hUσ]
  refine (integral_congr_ae (ae_of_all _ (congrFun (stoppedValue_sub_eq_sum' hle hτN)))).trans ?_
  simp only [Finset.sum_apply]
  have hzero (k : ℕ) : Integrable ({ω | σ ω ≤ k ∧ k < τ ω}.indicator (U (k + 1) - U k)) μ ∧
      ∫ ω, {ω | σ ω ≤ k ∧ k < τ ω}.indicator (U (k + 1) - U k) ω ∂μ = 0 := by
    rcases lt_or_ge k N with hk | hk
    · refine ⟨((hU _ hk).sub (hU k hk.le)).indicator (ℱ.le k _ (hmeas k)), ?_⟩
      rw [integral_indicator (ℱ.le k _ (hmeas k)), integral_sub' (hU _ hk).integrableOn
        (hU k hk.le).integrableOn, sub_eq_zero, ← setIntegral_condExp (ℱ.le k) (hU _ hk) (hmeas k)]
      exact setIntegral_congr_ae (ℱ.le k _ (hmeas k))
        ((hstep k hk).mono fun ω hω hωk ↦ (hω hωk.1 hωk.2).symm)
    · simp [hempty k hk]
  rw [integral_finsetSum _ fun k _ ↦ (hzero k).1]
  exact Finset.sum_eq_zero fun k _ ↦ (hzero k).2

end MeasureTheory
