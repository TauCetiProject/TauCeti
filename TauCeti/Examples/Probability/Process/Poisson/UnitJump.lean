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
* Let `N` be a Poisson process of rate `r ≠ 0` all of whose paths are simple counting paths, that
  is, nondecreasing and right-continuous with jumps of size one. Then `2 N` satisfies all the
  hypotheses except the bound on the jumps, since `2 N` jumps by two.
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
  refine poissonMeasure_singleton_zero_eq_one_iff.1 ?_
  rw [← h.map_eq, Measure.map_const, measure_univ, one_smul]
  simp

/-! ### Twice a Poisson process -/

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
    PoissonMicroscopic.identDistrib_two_mul_sub
      (PoissonMicroscopic.ae_eval_zero_eq_zero hN.hasLaw_eval_nat)
      (fun s t _ ↦ hN.hasLaw_sub_nat s t),
    fun ω ↦ (hpath ω).monotone.const_mul' 2,
    fun ω t ↦ ((hpath ω).isRightContinuous t).const_mul 2,
    fun ⟨r, hr⟩ ↦ PoissonMicroscopic.not_forall_hasLaw_two_mul_sub_poissonMeasure
      hN.hasLaw_eval_nat one_ne_zero r hr⟩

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
    fun ω t ht ↦ ?_, fun ⟨r, hr⟩ ↦
      PoissonMicroscopic.not_forall_hasLaw_two_mul_sub_poissonMeasure hN.hasLaw_eval_nat
        one_ne_zero r fun s t hst ↦ (hr s t hst).congr ((hae t).sub (hae s))⟩
  · have h := PoissonMicroscopic.identDistrib_two_mul_sub
      (PoissonMicroscopic.ae_eval_zero_eq_zero hN.hasLaw_eval_nat)
      (fun s t _ ↦ hN.hasLaw_sub_nat s t) s t
    have hs := IdentDistrib.of_ae_eq h.aemeasurable_fst ((hae (s + t)).sub (hae s))
    exact (hs.symm.trans h).trans (.of_ae_eq h.aemeasurable_snd (hae t))
  · -- The path of left limits is left-continuous, so it takes its value at `t` before `t`.
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    have h := (hmono ω).leftLim.tendsto_leftLim t
    rw [leftLim_leftLim ((hmono ω).tendsto_leftLim t), nhds_discrete ℕ, tendsto_pure] at h
    obtain ⟨s, hs, hst⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨s, hst, hs.ge.trans (Nat.le_succ _)⟩

end TauCeti.Examples.UnitJump
