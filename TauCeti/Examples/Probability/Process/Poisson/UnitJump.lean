/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Poisson.Filtered
public import TauCeti.Probability.Process.SimpleCountingPath
import TauCeti.Examples.Probability.Process.Poisson.Microscopic
import TauCeti.Probability.LevyProcesses.Poisson.Basic
import TauCeti.Probability.Process.Poisson.Existence
import TauCeti.Probability.Process.Poisson.UnitJump
import TauCeti.Topology.Order.LeftRightLim

/-!
# Examples: counting processes with unit jumps

Let `Y : ℝ≥0 → Ω → ℕ` have independent and stationary increments, and let almost every path be
nondecreasing and right-continuous with jumps of size at most one. Then the increments of `Y` are
Poisson of mean `r (t - s)` for some rate `r ≥ 0`
(`ProbabilityTheory.HasIndepIncrements.exists_hasLaw_sub_poissonMeasure_of_jump_le_one`). The
examples below are the case of rate `0` and two processes which are not Poisson, each of which
satisfies all but one of the hypotheses.

* The process `0` satisfies the hypotheses with rate `0`: the Poisson law of mean `0` is the point
  mass at `0`.
* Twice a Poisson process `N` of rate `r ≠ 0` satisfies all the hypotheses except the bound on the
  jumps, since `2 N` jumps by two.
* The left-continuous version of `2 N` satisfies all the hypotheses except right-continuity: a
  left-continuous path has no jumps from the left at all. At every fixed time it is almost surely
  equal to `2 N`, so its increments have the same laws.

For both processes no rate makes the increments Poisson, because `2 N` is never equal to `1` but
`P(2 N t = 0) = e^{-r t} < 1` for `t > 0`. So neither hypothesis on the jumps of the paths can be
dropped from the theorem.

## References

* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2, Theorem 8.1.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.UnitJump

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Rate zero -/

-- The zero process satisfies every hypothesis of the theorem.
example [IsProbabilityMeasure P] : ∃ r : ℝ≥0, ∀ s t, s ≤ t →
    HasLaw (fun ω ↦ (0 : ℝ≥0 → Ω → ℕ) t ω - (0 : ℝ≥0 → Ω → ℕ) s ω)
      (poissonMeasure (r * (t - s))) P :=
  HasIndepIncrements.exists_hasLaw_sub_poissonMeasure_of_jump_le_one
    (IsFilteredPoissonProcess.hasIndepIncrements_nat (ℱ := ⊤) (α := 0)
      (by simpa [Pi.zero_def] using IsFilteredPoissonProcess.zero))
    (fun s t ↦ .refl aemeasurable_const) (.of_forall fun _ ↦ monotone_const)
    (.of_forall fun _ ↦ IsSimpleCountingPath.zero.isRightContinuous)
    (.of_forall fun _ ↦ IsSimpleCountingPath.zero.le_add_one)

-- Its rate can only be `0`: no other Poisson law is the point mass at `0`.
example [IsProbabilityMeasure P] {r : ℝ≥0}
    (h : HasLaw (fun _ : Ω ↦ (0 : ℕ)) (poissonMeasure r) P) : r = 0 := by
  have h0 := h.map_eq
  rw [Measure.map_const, measure_univ, one_smul] at h0
  have h1 := congrArg (fun μ : Measure ℕ ↦ μ.real {0}) h0
  simpa [poissonMeasure_real_singleton_zero, eq_comm (a := (1 : ℝ))] using h1

/-! ### Twice a Poisson process -/

section Doubled

variable {ℱ : Filtration ℝ≥0 mΩ} {r : ℝ≥0} {N : ℝ≥0 → Ω → ℕ}

/-- The increments of twice a Poisson process are stationary. -/
theorem identDistrib_two_mul_sub (h : IsFilteredPoissonProcess ℱ r (fun t ω ↦ (N t ω : ℝ)) P)
    (s t : ℝ≥0) :
    IdentDistrib (fun ω ↦ 2 * N (s + t) ω - 2 * N s ω) (fun ω ↦ 2 * N t ω) P P := by
  simpa only [comp_def, ← Nat.mul_sub] using
    (identDistrib_sub_of_hasLaw_poissonMeasure (fun s t _ ↦ h.hasLaw_sub_nat s t)
      h.hasLaw_eval_nat s t).comp (measurable_of_countable fun n : ℕ ↦ 2 * n)

/-- No rate makes the increments of twice a Poisson process of rate `r ≠ 0` Poisson. -/
theorem not_exists_hasLaw_two_mul_sub
    (h : IsFilteredPoissonProcess ℱ r (fun t ω ↦ (N t ω : ℝ)) P) (hr : r ≠ 0) :
    ¬ ∃ r' : ℝ≥0, ∀ s t, s ≤ t →
      HasLaw (fun ω ↦ 2 * N t ω - 2 * N s ω) (poissonMeasure (r' * (t - s))) P := by
  rintro ⟨r', hr'⟩
  refine PoissonMicroscopic.not_forall_hasLaw_two_mul_poissonMeasure h.hasLaw_eval_nat hr r'
    fun t ↦ ?_
  refine (tsub_zero t ▸ hr' 0 t zero_le).congr ?_
  filter_upwards [h.eval_zero_ae_eq_zero] with ω hω
  simp [Nat.cast_eq_zero.1 hω]

end Doubled

/-- **The bound on the jumps cannot be dropped.** There is a process with independent and stationary
increments, all of whose paths are nondecreasing and right-continuous, whose increments are not
Poisson for any rate: twice a Poisson process of rate `1`. -/
theorem exists_isRightContinuous_not_exists_hasLaw_sub :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : ℝ≥0 → Ω → ℕ),
      HasIndepIncrements Y P ∧
      (∀ s t, IdentDistrib (fun ω ↦ Y (s + t) ω - Y s ω) (Y t) P P) ∧
      (∀ ω, Monotone (Y · ω)) ∧ (∀ ω, IsRightContinuous (Y · ω)) ∧
      ¬ ∃ r : ℝ≥0, ∀ s t, s ≤ t →
        HasLaw (fun ω ↦ Y t ω - Y s ω) (poissonMeasure (r * (t - s))) P := by
  obtain ⟨Ω, _, P, N, _, hN, hpath⟩ := exists_isFilteredPoissonProcess 1
  exact ⟨Ω, _, P, fun t ω ↦ 2 * N t ω, hN.hasIndepIncrements_nat.const_mul 2,
    identDistrib_two_mul_sub hN,
    fun ω ↦ (hpath ω).monotone.const_mul' 2,
    fun ω t ↦ ((hpath ω).isRightContinuous t).const_mul 2,
    not_exists_hasLaw_two_mul_sub hN one_ne_zero⟩

/-! ### The left-continuous version -/

/-- **Right-continuity cannot be dropped.** There is a process with independent and stationary
increments, all of whose paths are nondecreasing with jumps from the left of size at most one, whose
increments are not Poisson for any rate: the left-continuous version of twice a Poisson process of
rate `1`. -/
theorem exists_le_add_one_not_exists_hasLaw_sub :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : ℝ≥0 → Ω → ℕ),
      HasIndepIncrements Y P ∧
      (∀ s t, IdentDistrib (fun ω ↦ Y (s + t) ω - Y s ω) (Y t) P P) ∧
      (∀ ω, Monotone (Y · ω)) ∧ (∀ ω, ∀ t > 0, ∃ s < t, Y t ω ≤ Y s ω + 1) ∧
      ¬ ∃ r : ℝ≥0, ∀ s t, s ≤ t →
        HasLaw (fun ω ↦ Y t ω - Y s ω) (poissonMeasure (r * (t - s))) P := by
  obtain ⟨Ω, _, P, N, _, hN, hpath⟩ := exists_isFilteredPoissonProcess 1
  have hmono (ω : Ω) : Monotone fun t ↦ 2 * N t ω := (hpath ω).monotone.const_mul' 2
  -- A Poisson process has no fixed jump times, so this is a modification of twice the process.
  have hae (t : ℝ≥0) :
      (fun ω ↦ 2 * N t ω) =ᵐ[P] fun ω ↦ leftLim (fun t ↦ 2 * N t ω) t := by
    filter_upwards [hN.isLevyProcessInLaw.ae_leftLim_eq t] with ω hω
    have hlim : ∃ y, Tendsto (N · ω) (𝓝[<] t) (𝓝 y) :=
      ⟨_, (hpath ω).monotone.tendsto_leftLim t⟩
    have hcast := (continuous_of_discreteTopology
      (f := (Nat.cast : ℕ → ℝ))).continuousAt.leftLim_comp hlim
    have hmul := (continuous_of_discreteTopology
      (f := fun n : ℕ ↦ 2 * n)).continuousAt.leftLim_comp hlim
    have h1 : leftLim (N · ω) t = N t ω := Nat.cast_injective (hcast.symm.trans hω)
    exact (hmul.trans (congrArg (2 * ·) h1)).symm
  refine ⟨Ω, _, P, fun t ω ↦ leftLim (fun t ↦ 2 * N t ω) t,
    (hN.hasIndepIncrements_nat.const_mul 2).congr hae, fun s t ↦ ?_, fun ω ↦ (hmono ω).leftLim,
    fun ω t ht ↦ ?_, fun ⟨r, hr⟩ ↦ not_exists_hasLaw_two_mul_sub hN one_ne_zero
      ⟨r, fun s t hst ↦ (hr s t hst).congr ((hae t).sub (hae s))⟩⟩
  · have h := identDistrib_two_mul_sub hN s t
    have hs := IdentDistrib.of_ae_eq h.aemeasurable_fst ((hae (s + t)).sub (hae s))
    exact (hs.symm.trans h).trans (.of_ae_eq h.aemeasurable_snd (hae t))
  · -- The path of left limits is left-continuous, so it takes its value at `t` before `t`.
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    have h := (hmono ω).leftLim.tendsto_leftLim t
    rw [leftLim_leftLim ((hmono ω).tendsto_leftLim t)] at h
    obtain ⟨s, hs, hst⟩ := ((h.eventually ((isOpen_discrete
      {leftLim (fun t ↦ 2 * N t ω) t}).mem_nhds rfl)).and self_mem_nhdsWithin).exists
    exact ⟨s, hst, (show leftLim _ s = _ from hs).ge.trans (Nat.le_succ _)⟩

end TauCeti.Examples.UnitJump
