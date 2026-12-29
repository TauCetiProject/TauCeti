/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Poisson.Filtered
public import TauCeti.Probability.Process.Poisson.Microscopic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Examples: the microscopic characterization of Poisson processes

Worked instances of the microscopic characterization
`ProbabilityTheory.HasIndepIncrements.hasLaw_sub_poissonMeasure_iff_stationary_small_time`: a count
process with stationary independent increments has Poisson increments of rate `r` exactly when
`P(N h = 1) = r h + o(h)` and `P(N h ≥ 2) = o(h)` as `h ↓ 0`.

* A Poisson process of rate `r` has exactly one point by time `h` with probability `r h e^{-r h}`,
  and two or more points with probability `O(h²)`.
* Counting every point of a Poisson count `N` of rate `r ≠ 0` twice gives the doubled process
  `2 N`. It starts at zero, is nondecreasing, has stationary independent increments and never has
  exactly one point, so it satisfies the one-occurrence condition with rate zero. But it has two or
  more points by time `h` with probability `1 - e^{-r h}`, which is asymptotic to `r h` and hence
  not `o(h)`. So no rate gives its values or its increments the Poisson laws, and it is a Poisson
  process for no filtration: the multiple-occurrence condition of the characterization cannot be
  dropped.

## References

* Vincent Tassion, *Applied Stochastic Processes*, lecture notes, ETH Zürich, Spring 2025, §9.5,
  Theorem 9.4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.PoissonMicroscopic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {r : ℝ≥0}

/-! ### One and several points of a Poisson process -/

section Filtered

variable {ℱ : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℕ}

-- Exactly one point by time `t` has probability `r t e^{-r t}`.
example (h : IsFilteredPoissonProcess ℱ r (fun t ω ↦ (N t ω : ℝ)) P) (t : ℝ≥0) :
    P.real {ω | N t ω = 1} = r * t * Real.exp (-(r * t)) := by
  rw [(h.hasLaw_eval_nat t).measureReal_eq (p := fun n ↦ n = 1) .of_discrete,
    Set.ofPred_eq_eq_singleton, poissonMeasure_real_singleton]
  simp [mul_comm]

-- Two or more points by time `t` have probability at most `(r t)² / 2`, hence `O(t²)` as `t → 0`.
example (h : IsFilteredPoissonProcess ℱ r (fun t ω ↦ (N t ω : ℝ)) P) :
    (fun t : ℝ≥0 ↦ P.real {ω | 2 ≤ N t ω}) =O[𝓝 0] fun t ↦ (t : ℝ) ^ 2 := by
  refine isBigO_of_le' (c := (r : ℝ) ^ 2 / 2) _ fun t ↦ ?_
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (by positivity),
    (h.hasLaw_eval_nat t).measureReal_eq (p := fun n ↦ 2 ≤ n) .of_discrete, Set.Ici_def]
  exact (poissonMeasure_real_Ici_two_le (r * t)).trans_eq (by push_cast; ring)

end Filtered

/-! ### The doubled Poisson process -/

section Doubled

variable {N : ℝ≥0 → Ω → ℕ}

/-- The doubled process `2 N` has two or more points by time `h` exactly when `N` has at least
one. For a count with Poisson marginals of rate `r` this has probability `r h + o(h)`. -/
theorem tendsto_measureReal_two_le_two_mul_div
    (hmarg : ∀ t, HasLaw (N t) (poissonMeasure (r * t)) P) :
    Tendsto (fun h : ℝ≥0 ↦ P.real {ω | 2 ≤ 2 * N h ω} / h) (𝓝[>] 0) (𝓝 (r : ℝ)) := by
  have hset (h : ℝ≥0) : {ω | 2 ≤ 2 * N h ω} = {ω | N h ω ≠ 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    omega
  simpa only [hset] using tendsto_measureReal_ne_zero_div_of_hasLaw_poissonMeasure r hmarg

/-- The doubled process of a count with Poisson marginals of rate `r ≠ 0` does not have Poisson
marginals of any rate `r'`: its multiple-occurrence probability is not `o(h)`. -/
theorem not_forall_hasLaw_two_mul_poissonMeasure
    (hmarg : ∀ t, HasLaw (N t) (poissonMeasure (r * t)) P) (hr : r ≠ 0) (r' : ℝ≥0) :
    ¬ ∀ t, HasLaw (fun ω ↦ 2 * N t ω) (poissonMeasure (r' * t)) P := by
  intro h
  have h1 := tendsto_measureReal_two_le_two_mul_div hmarg
  have h2 := (tendsto_small_time_of_hasLaw_poissonMeasure r' h).2
  exact hr (by exact_mod_cast tendsto_nhds_unique h1 h2)

/-- A count with Poisson marginals of rate `r` starts at zero. -/
theorem ae_eval_zero_eq_zero (hmarg : ∀ t, HasLaw (N t) (poissonMeasure (r * t)) P) :
    ∀ᵐ ω ∂P, N 0 ω = 0 := by
  have h := hmarg 0
  rw [mul_zero, poissonMeasure_zero] at h
  exact h.ae_eq_of_dirac

/-- The doubled process of a count with Poisson marginals of rate `r ≠ 0` does not have Poisson
increments of any rate `r'`. -/
theorem not_forall_hasLaw_two_mul_sub_poissonMeasure
    (hmarg : ∀ t, HasLaw (N t) (poissonMeasure (r * t)) P) (hr : r ≠ 0) (r' : ℝ≥0) :
    ¬ ∀ s t, s ≤ t →
      HasLaw (fun ω ↦ 2 * N t ω - 2 * N s ω) (poissonMeasure (r' * (t - s))) P := by
  refine fun h ↦ not_forall_hasLaw_two_mul_poissonMeasure hmarg hr r' fun t ↦ ?_
  refine (tsub_zero t ▸ h 0 t zero_le).congr ?_
  filter_upwards [ae_eval_zero_eq_zero hmarg] with ω hω
  simp [hω]

-- The doubled process has independent increments.
example (hN : HasIndepIncrements N P) : HasIndepIncrements (fun t ω ↦ 2 * N t ω) P :=
  hN.const_mul 2

-- It starts at zero and is nondecreasing between any two fixed times.
example (h0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hmono : ∀ s t, s ≤ t → ∀ᵐ ω ∂P, N s ω ≤ N t ω) :
    (∀ᵐ ω ∂P, 2 * N 0 ω = 0) ∧ ∀ s t, s ≤ t → ∀ᵐ ω ∂P, 2 * N s ω ≤ 2 * N t ω :=
  ⟨h0.mono fun ω hω ↦ by rw [hω], fun s t hst ↦ (hmono s t hst).mono fun ω hω ↦ by omega⟩

/-- The increments of the doubled process are stationary. -/
theorem identDistrib_two_mul_sub (h0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hlaw : ∀ s t, s ≤ t → HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (r * (t - s))) P)
    (s t : ℝ≥0) :
    IdentDistrib (fun ω ↦ 2 * N (s + t) ω - 2 * N s ω) (fun ω ↦ 2 * N t ω) P P := by
  have hmarg (u : ℝ≥0) : HasLaw (N u) (poissonMeasure (r * u)) P := by
    refine (tsub_zero u ▸ hlaw 0 u zero_le).congr ?_
    filter_upwards [h0] with ω hω
    simp [hω]
  simpa only [Function.comp_def, ← Nat.mul_sub] using
    (identDistrib_sub_of_hasLaw_poissonMeasure hlaw hmarg s t).comp
      (measurable_of_countable fun n : ℕ ↦ 2 * n)

-- It never has exactly one point, so it satisfies the one-occurrence condition with rate zero.
example : Tendsto (fun h : ℝ≥0 ↦ P.real {ω | 2 * N h ω = 1} / h) (𝓝[>] 0) (𝓝 0) := by
  have hset (h : ℝ≥0) : {ω | 2 * N h ω = 1} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    omega
  simpa only [hset, measureReal_empty, zero_div] using tendsto_const_nhds

-- Two or more points by time `h` have probability `1 - e^{-r h}`.
example (hmarg : ∀ t, HasLaw (N t) (poissonMeasure (r * t)) P) (h : ℝ≥0) :
    P.real {ω | 2 ≤ 2 * N h ω} = 1 - Real.exp (-(r * h)) := by
  have hset : {n : ℕ | 2 ≤ 2 * n} = {0}ᶜ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
    omega
  rw [(hmarg h).measureReal_eq (p := fun n ↦ 2 ≤ 2 * n) .of_discrete, hset,
    probReal_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_real_singleton_zero,
    NNReal.coe_mul]

-- This probability is asymptotic to `r h`.
example (hmarg : ∀ t, HasLaw (N t) (poissonMeasure (r * t)) P) (hr : r ≠ 0) :
    (fun h : ℝ≥0 ↦ P.real {ω | 2 ≤ 2 * N h ω}) ~[𝓝[>] 0] fun h ↦ (r : ℝ) * h := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  refine isEquivalent_of_tendsto_one ?_
  have hlim := (tendsto_measureReal_two_le_two_mul_div hmarg).div_const (r : ℝ)
  rw [div_self hr'] at hlim
  refine hlim.congr fun h ↦ ?_
  simp only [Pi.div_apply, div_div, mul_comm]

-- In particular it is not `o(h)`.
example (hmarg : ∀ t, HasLaw (N t) (poissonMeasure (r * t)) P) (hr : r ≠ 0) :
    ¬ Tendsto (fun h : ℝ≥0 ↦ P.real {ω | 2 ≤ 2 * N h ω} / h) (𝓝[>] 0) (𝓝 0) := fun h ↦
  hr <| by exact_mod_cast tendsto_nhds_unique (tendsto_measureReal_two_le_two_mul_div hmarg) h

-- The doubled process satisfies the standing hypotheses of the characterization, which therefore
-- rules out Poisson increments of every rate through the multiple-occurrence condition alone.
example (hN : HasIndepIncrements N P) (hmono : ∀ s t, s ≤ t → ∀ᵐ ω ∂P, N s ω ≤ N t ω)
    (hmarg : ∀ t, HasLaw (N t) (poissonMeasure (r * t)) P) (hr : r ≠ 0) (r' : ℝ≥0) :
    ¬ ∀ s t, s ≤ t →
      HasLaw (fun ω ↦ 2 * N t ω - 2 * N s ω) (poissonMeasure (r' * (t - s))) P := by
  rw [(hN.const_mul 2).hasLaw_sub_poissonMeasure_iff_stationary_small_time
    ((ae_eval_zero_eq_zero hmarg).mono fun ω hω ↦ by rw [hω])
    (fun s t hst ↦ (hmono s t hst).mono fun ω hω ↦ by omega) r']
  rintro ⟨-, -, h2⟩
  have h1 := tendsto_measureReal_two_le_two_mul_div hmarg
  exact hr (by exact_mod_cast tendsto_nhds_unique h1 h2)

-- The doubled process of a Poisson process of rate `r ≠ 0` is a Poisson process for no
-- filtration and no rate.
example {𝒢 ℱ : Filtration ℝ≥0 mΩ} (hN : IsFilteredPoissonProcess 𝒢 r (fun t ω ↦ (N t ω : ℝ)) P)
    (hr : r ≠ 0) (r' : ℝ≥0) :
    ¬ IsFilteredPoissonProcess ℱ r' (fun t ω ↦ ((2 * N t ω : ℕ) : ℝ)) P := fun h ↦
  not_forall_hasLaw_two_mul_poissonMeasure hN.hasLaw_eval_nat hr r' h.hasLaw_eval_nat

end Doubled

end TauCeti.Examples.PoissonMicroscopic
