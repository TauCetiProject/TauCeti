/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.MarkovChain.Examples.Absorbing
public import TauCeti.Probability.Process.StoppedValue

/-!
# The last visit in an absorbing two-state chain

Let `p` be the one-step probability of staying at `false`. From `false`, the probability
that the last visit to `false` exceeds `n` is `p ^ (n + 1)`. For `p < 1` the last visit is
finite almost surely, and the path from it starts at `false` and moves immediately and
permanently to `true`.

This gives a counterexample to extending the strong Markov property to arbitrary measurable
times. The last visit cannot be detected from the history at that time. For `0 < p < 1`,
the path from the last visit differs in law from a fresh chain started at `false`.

See Vincent Tassion, *Applied Stochastic Processes* (2025), §2.3, Theorem 2.6, for the
strong Markov property at stopping times.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace TauCeti.Probability

/-- The last index where a Boolean path is `false`, with value `⊤` for infinitely many such
indices. The supremum is zero if there is no visit. -/
noncomputable def lastVisitFalse (ω : ℕ → Bool) : WithTop ℕ :=
  ⨆ n : ℕ, if ω n = false then (n : WithTop ℕ) else 0

/-- The last index at `false` is the supremum of the visit indices, with zero as the default. -/
theorem lastVisitFalse_def (ω : ℕ → Bool) :
    lastVisitFalse ω = ⨆ n : ℕ, if ω n = false then (n : WithTop ℕ) else 0 := (rfl)

/-- The last visit is at most `n` exactly when the path is `true` at every later time. -/
theorem lastVisitFalse_le_iff (ω : ℕ → Bool) (n : ℕ) :
    lastVisitFalse ω ≤ (n : WithTop ℕ) ↔ ∀ k > n, ω k = true := by
  rw [lastVisitFalse_def, iSup_le_iff]
  constructor
  · intro h k hk
    cases hω : ω k with
    | true => rfl
    | false =>
      have hle : (k : WithTop ℕ) ≤ (n : WithTop ℕ) := by simpa [hω] using h k
      exact (hk.not_ge (WithTop.coe_le_coe.mp hle)).elim
  · intro h k
    by_cases hω : ω k = false
    · have hle : k ≤ n := le_of_not_gt fun hk => Bool.false_ne_true (hω.symm.trans (h k hk))
      simp only [hω, ite_true]
      exact (WithTop.coe_le_coe.mpr hle : (k : WithTop ℕ) ≤ (n : WithTop ℕ))
    · simp [hω]

/-- If the path visits `false`, its last visit is `n` exactly when it is `false` at `n`
and `true` at every later time. -/
theorem lastVisitFalse_eq_coe_iff {ω : ℕ → Bool} (hvisit : ∃ k, ω k = false) (n : ℕ) :
    lastVisitFalse ω = (n : WithTop ℕ) ↔ ω n = false ∧ ∀ k > n, ω k = true := by
  rw [le_antisymm_iff, lastVisitFalse_le_iff]
  constructor
  · rintro ⟨hlater, hle⟩
    refine ⟨?_, hlater⟩
    cases n with
    | zero =>
      obtain ⟨k, hk⟩ := hvisit
      have hk₀ := Nat.eq_zero_of_not_pos fun hpos =>
        Bool.false_ne_true (hk.symm.trans (hlater k hpos))
      simpa [hk₀] using hk
    | succ n =>
      by_contra hfalse
      have hcut := (lastVisitFalse_le_iff ω n).2 fun k hk => by
        obtain h | h := (Nat.succ_le_of_lt hk).eq_or_lt
        · exact h ▸ Bool.eq_true_of_not_eq_false hfalse
        · exact hlater k h
      exact Nat.not_succ_le_self n (WithTop.coe_le_coe.mp (hle.trans hcut))
  · rintro ⟨hn, hlater⟩
    refine ⟨hlater, ?_⟩
    rw [lastVisitFalse_def]
    simpa [hn] using (le_iSup (fun k : ℕ => if ω k = false then (k : WithTop ℕ) else 0) n)

/-- The last-visit time is infinite exactly when there are arbitrarily late visits to `false`. -/
@[simp] theorem lastVisitFalse_eq_top_iff (ω : ℕ → Bool) :
    lastVisitFalse ω = ⊤ ↔ ∀ n : ℕ, ∃ k > n, ω k = false := by
  rw [lastVisitFalse_def, iSup_eq_top, WithTop.forall]
  simp only [lt_irrefl, false_implies, true_and, WithTop.coe_lt_top, true_implies]
  exact forall_congr' fun n => exists_congr fun k => by
    by_cases hk : ω k = false <;> simp [hk]

/-- On nondecreasing paths, the last visit is at most `n` exactly when the next state is
`true`. -/
theorem lastVisitFalse_le_iff_of_monotone {ω : ℕ → Bool} (hω : Monotone ω) (n : ℕ) :
    lastVisitFalse ω ≤ (n : WithTop ℕ) ↔ ω (n + 1) = true := by
  rw [lastVisitFalse_le_iff]
  refine ⟨fun h => h _ (Nat.lt_succ_self _), fun h k hk => ?_⟩
  have hle := hω (Nat.succ_le_of_lt hk)
  rw [h] at hle
  exact top_le_iff.mp hle

/-- The last visit is measurable on the entire path space. -/
@[fun_prop]
theorem measurable_lastVisitFalse : Measurable lastVisitFalse := by
  apply Measurable.iSup
  intro n
  exact measurable_const.piecewise ((measurable_pi_apply (X := fun _ : ℕ => Bool) n)
    (measurableSet_singleton false)) measurable_const

/-- The last visit to `false` is not a stopping time for the canonical path filtration.
Paths first entering `true` at times one and two have the same time-zero history. -/
theorem not_isStoppingTime_lastVisitFalse :
    ¬ IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => Bool)) lastVisitFalse := by
  intro h
  have hEvent := h.measurableSet_le 0
  rw [Filtration.piLE_eq_comap_prefix] at hEvent
  obtain ⟨A, _, hA⟩ := hEvent
  let x : ℕ → Bool := fun k => decide (0 < k)
  let y : ℕ → Bool := fun k => decide (1 < k)
  have hprefix : (fun i : Fin 1 => x i.val) = fun i : Fin 1 => y i.val := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  have hx := (Set.ext_iff.mp hA x).mpr
    ((lastVisitFalse_le_iff x 0).2 fun k hk => decide_eq_true hk)
  have hy : (fun i : Fin 1 => y i.val) ∈ A := by
    exact hprefix ▸ hx
  have := (lastVisitFalse_le_iff y 0).1 ((Set.ext_iff.mp hA y).mp hy) 1 (by decide)
  simp [y] at this

variable (p : unitInterval)

/-- The mass of paths whose last visit to `false` exceeds `n` is the initial mass at `false`
times `p ^ (n + 1)`. -/
theorem measure_lt_lastVisitFalse_absorbingChain (ν : Measure Bool) (n : ℕ) :
    markovChainLaw ν (absorbingChain p) {ω | (n : WithTop ℕ) < lastVisitFalse ω} =
      ν {false} * (unitInterval.toNNReal p : ℝ≥0∞) ^ (n + 1) := by
  calc
    _ = markovChainLaw ν (absorbingChain p) {ω | ω (n + 1) = false} := by
      apply measure_congr
      filter_upwards [ae_monotone_absorbingChain p ν] with ω hω
      simp [lt_iff_not_ge, lastVisitFalse_le_iff_of_monotone hω]
    _ = _ := absorbingChain_measure_apply_eq_false p ν (n + 1)

/-- For `p < 1` the last visit to `false` is finite almost surely under every initial measure. -/
theorem ae_lastVisitFalse_ne_top_absorbingChain (ν : Measure Bool) (hp : p < 1) :
    ∀ᵐ ω ∂markovChainLaw ν (absorbingChain p), lastVisitFalse ω ≠ ⊤ := by
  rw [Measure.markovChainLaw_eq_comp]
  refine Measure.ae_comp_of_ae_ae
    (measurableSet_eq_fun measurable_lastVisitFalse measurable_const).compl ?_
  apply ae_of_all
  intro b
  rw [Kernel.markovChainKernel_apply, ae_iff]
  simp only [ne_eq, not_not]
  apply le_antisymm _ bot_le
  have hp' : (unitInterval.toNNReal p : ℝ≥0∞) < 1 := by exact_mod_cast hp
  have hlim : Tendsto (fun n : ℕ => (unitInterval.toNNReal p : ℝ≥0∞) ^ (n + 1))
      atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp').comp (tendsto_add_atTop_nat 1)
  have hlim' : Tendsto (fun n : ℕ => Measure.dirac b {false} *
      (unitInterval.toNNReal p : ℝ≥0∞) ^ (n + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim
      (Or.inr (measure_ne_top (Measure.dirac b) {false}))
  refine ge_of_tendsto' hlim' fun n => ?_
  rw [← measure_lt_lastVisitFalse_absorbingChain]
  refine measure_mono fun ω hω => Set.mem_ofPred_eq.mpr ?_
  rw [Set.mem_ofPred_eq.mp hω]
  exact WithTop.coe_lt_top n

/-- For `p < 1`, the path from the last visit in the chain started at `false` has Dirac law
at the path that moves from `false` to `true` at its first step and stays there. -/
theorem hasLaw_stoppedValue_processShift_lastVisitFalse_dirac (hp : p < 1) :
    HasLaw (stoppedValue (processShift (fun n (ω : ℕ → Bool) => ω n)) lastVisitFalse)
      (Measure.dirac (fun k : ℕ => decide (0 < k)))
      (markovChainLaw (Measure.dirac false) (absorbingChain p)) := by
  have hstart : ∀ᵐ ω ∂markovChainLaw (Measure.dirac false) (absorbingChain p), ω 0 = false :=
    markovChainLaw_dirac_ae_apply_zero (absorbingChain p) false
  apply hasLaw_dirac_of_ae_eq
  filter_upwards [hstart, ae_lastVisitFalse_ne_top_absorbingChain p (Measure.dirac false) hp]
    with ω h₀ hfin
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
  obtain ⟨hfalse, hlater⟩ := (lastVisitFalse_eq_coe_iff ⟨0, h₀⟩ n).mp hn.symm
  rw [stoppedValue_of_eq hn.symm]
  funext k
  rw [processShift_apply]
  cases k with
  | zero => simpa using hfalse
  | succ k => simpa using hlater (n + (k + 1)) (by omega)

/-- For `0 < p < 1`, the path from the last visit differs in law from a fresh chain started
at `false`, the almost-sure stopped state. -/
theorem not_hasLaw_stoppedValue_processShift_lastVisitFalse_markovChainLaw
    (hpos : 0 < p) (hp : p < 1) :
    ¬ HasLaw (stoppedValue (processShift (fun n (ω : ℕ → Bool) => ω n)) lastVisitFalse)
      (markovChainLaw (Measure.dirac false) (absorbingChain p))
      (markovChainLaw (Measure.dirac false) (absorbingChain p)) := by
  intro h
  have heq := h.map_eq.symm.trans
    (hasLaw_stoppedValue_processShift_lastVisitFalse_dirac p hp).map_eq
  have hmass := congrArg (fun μ : Measure (ℕ → Bool) => μ {ω | ω 1 = false}) heq
  have hB : MeasurableSet {ω : ℕ → Bool | ω 1 = false} :=
    measurableSet_eq_fun (measurable_pi_apply 1) measurable_const
  have hleave : (fun k : ℕ => decide (0 < k)) ∉ {ω : ℕ → Bool | ω 1 = false} := by simp
  have hzero : Measure.dirac (fun k : ℕ => decide (0 < k)) {ω | ω 1 = false} = 0 :=
    (dirac_eq_zero_iff_notMem hB).2 hleave
  rw [absorbingChain_measure_apply_eq_false, hzero] at hmass
  have hp' : 0 < (unitInterval.toNNReal p : ℝ≥0∞) := by exact_mod_cast hpos
  exact hp'.ne' (by simpa using hmass)

end TauCeti.Probability
