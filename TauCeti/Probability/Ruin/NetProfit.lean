/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Ruin.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistribIndep
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.StrongLaw

/-!
# The net-profit condition

For a random walk `Sₙ = ∑ i ∈ Finset.range n, Y i` with independent, identically distributed real
increments, the sign of the mean `∫ Y 0 dP` decides whether ruin is certain:

* if the mean is positive, the walk tends to `+∞` and ruin is certain from every capital;
* if the mean is negative, the walk tends to `-∞`, so its supremum is finite. Ruin from a
  nonnegative capital `u` then has probability less than one, and this probability tends to zero
  as `u → ∞`.

In the insurance reading `Y i` is a claim minus the premium earned since the previous claim, so a
negative mean is the net-profit condition: on average premiums exceed claims.

Both signs of the mean contain the integrability of `Y 0`, since a Bochner integral of a
non-integrable function is zero; the zero-mean case is not treated here. No measurability of the
increments is assumed: identical distribution makes them almost everywhere measurable, and the ruin
probability does not see the change to a measurable version.

The bound below one at capital `0` restarts the walk. With positive probability the first `m`
increments are all at most `-ε`, which brings the walk down to `-m ε` while keeping it at most `0`.
The walk restarted at time `m` is independent of these increments and has the law of the original
walk, so it stays at most `m ε` with positive probability once `m ε` exceeds a capital `u₀` with
ruin probability less than one.

## Main results

* `TauCeti.Probability.ruinProb_eq_one`: with positive mean, ruin is certain from every capital.
* `TauCeti.Probability.tendsto_ruinProb_atTop`: with negative mean, the ruin probability tends to
  zero as the capital grows.
* `TauCeti.Probability.ruinProb_lt_one`: with negative mean, ruin from a nonnegative capital has
  probability less than one.
* `TauCeti.Probability.ruinProb_shift`: the walk restarted at a fixed time has the same ruin
  probability.

## References

* P. Kevei, *Financial mathematics and risk theory*, lecture notes, University of Szeged,
  version of 19 November 2026, Proposition 5, p. 72: the net-profit condition in the renewal model.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : ℕ → Ω → ℝ}

/-- **Positive drift makes ruin certain.** For independent, identically distributed increments of
positive mean, the walk exceeds every capital `u` almost surely. -/
theorem ruinProb_eq_one (hind : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hmean : 0 < ∫ ω, Y 0 ω ∂P) (u : ℝ) : ruinProb P Y u = 1 := by
  have := hind.isProbabilityMeasure
  rw [ruinProb_def, ← measure_univ (μ := P)]
  refine measure_congr (Eventually.set_eq ?_)
  filter_upwards [ae_tendsto_sum_atTop_of_integral_pos (fun _ _ hij ↦ hind.indepFun hij) hident
    hmean] with ω hω
  simpa using (hω.eventually_gt_atTop u).exists

/-- **Negative drift makes ruin from a large capital unlikely.** For independent, identically
distributed increments of negative mean, the ruin probability tends to zero as the capital tends
to infinity. -/
theorem tendsto_ruinProb_atTop (hind : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hmean : ∫ ω, Y 0 ω ∂P < 0) :
    Tendsto (ruinProb P Y) atTop (𝓝 0) := by
  have := hind.isProbabilityMeasure
  let s (u : ℝ) : Set Ω := {ω | ∃ n, u < ∑ i ∈ Finset.range n, Y i ω}
  have hs : ruinProb P Y = P ∘ s := funext fun u ↦ ruinProb_def P Y u
  have hnull (u : ℝ) : NullMeasurableSet (s u) P := by
    simp only [s, Set.ofPred_exists]
    exact .iUnion fun n ↦ nullMeasurableSet_lt aemeasurable_const
      (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst)
  have hlim := tendsto_measure_iInter_atTop hnull
    (fun u v huv ω ⟨n, hn⟩ ↦ ⟨n, huv.trans_lt hn⟩) ⟨0, measure_ne_top P _⟩
  -- Almost every path of the walk is bounded above, so it avoids `s u` for some `u`.
  have h0 : P (⋂ u, s u) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_tendsto_sum_atBot_of_integral_neg (fun _ _ hij ↦ hind.indepFun hij) hident
      hmean] with ω hω
    obtain ⟨b, hb⟩ := bddAbove_range_of_tendsto_atTop_atBot hω
    simp only [s, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_exists, not_lt]
    exact ⟨b, fun n ↦ hb ⟨n, rfl⟩⟩
  rwa [hs, ← h0]

/-- If every one of the first `m` increments is at most `-ε`, and the walk restarted at time `m`
stays at most `m ε`, then the walk stays at most `0`. -/
private theorem sum_range_nonpos_of_restart {y : ℕ → ℝ} {ε : ℝ} {m : ℕ} (hε : 0 < ε)
    (hy : ∀ i < m, y i ≤ -ε) (hrest : ∀ n, ∑ i ∈ Finset.range n, y (m + i) ≤ m * ε) (n : ℕ) :
    ∑ i ∈ Finset.range n, y i ≤ 0 := by
  rcases le_or_gt n m with hnm | hnm
  · exact Finset.sum_nonpos fun i hi ↦
      ((hy i ((Finset.mem_range.1 hi).trans_le hnm)).trans (neg_nonpos.2 hε.le))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm.le
    have hm : ∑ i ∈ Finset.range m, y i ≤ -(m * ε) := by
      simpa using Finset.sum_le_sum fun i hi ↦ hy i (Finset.mem_range.1 hi)
    rw [Finset.sum_range_add]
    linarith [hrest k]

/-- **Restarting the walk.** For independent, identically distributed increments, the walk
restarted at time `m`, with increments `Y m, Y (m + 1), …`, has the same ruin probability as the
original walk. -/
theorem ruinProb_shift (hind : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (m : ℕ) : ruinProb P (fun i ↦ Y (m + i)) = ruinProb P Y := by
  funext u
  have hid := IdentDistrib.pi (fun i ↦ (hident (m + i)).trans (hident i).symm)
    (hind.precomp (g := (m + ·)) (add_right_injective m)) hind
  rw [ruinProb_def, ruinProb_def]
  exact hid.measure_mem_eq (measurableSet_ruin (fun i (x : ℕ → ℝ) ↦ x i) measurable_pi_apply u)

/-- The event that the first `m` increments are at most `-ε` is independent of the event that the
walk restarted at time `m` never exceeds `u`. -/
private theorem measure_inter_restart_eq_mul (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (m : ℕ) (ε u : ℝ) :
    P ((⋂ i ∈ Finset.range m, {ω | Y i ω ≤ -ε}) ∩
      {ω | ∃ n, u < ∑ i ∈ Finset.range n, Y (m + i) ω}ᶜ) =
      P (⋂ i ∈ Finset.range m, {ω | Y i ω ≤ -ε}) *
        P {ω | ∃ n, u < ∑ i ∈ Finset.range n, Y (m + i) ω}ᶜ := by
  have hI := indep_iSup_of_disjoint (fun i ↦ (hY i).comap_le) hind.iIndep
    (S := {i | i < m}) (T := {i | m ≤ i}) (Set.disjoint_left.2 fun i hi hi' ↦
      (Nat.not_le.2 hi) hi')
  have hle (S : Set ℕ) (i : ℕ) (hi : i ∈ S) :
      Measurable[⨆ j ∈ S, MeasurableSpace.comap (Y j) inferInstance] (Y i) :=
    Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ S) ↦
      MeasurableSpace.comap (Y j) inferInstance) i hi)
  refine (Indep_iff _ _ _).1 hI _ _ ?_ ?_
  · exact .biInter (Finset.range m).countable_toSet fun i hi ↦
      measurableSet_le (hle _ i (Finset.mem_range.1 hi)) measurable_const
  · simp only [Set.ofPred_exists]
    exact (MeasurableSet.iUnion fun n ↦ measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun i _ ↦ hle _ (m + i) (Nat.le_add_right m i))).compl

/-- The ruin probability at capital `0` is less than one for measurable, independent, identically
distributed increments of negative mean. -/
private theorem ruinProb_zero_lt_one_of_measurable (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hmean : ∫ ω, Y 0 ω ∂P < 0) : ruinProb P Y 0 < 1 := by
  have := hind.isProbabilityMeasure
  obtain ⟨u₀, hu₀⟩ := ((tendsto_ruinProb_atTop hind hident hmean).eventually
    (gt_mem_nhds zero_lt_one)).exists
  -- Take `ε = -∫ Y 0`: the first moment method makes `Y 0 ≤ -ε` an event of positive probability.
  set ε := -∫ ω, Y 0 ω ∂P with hε_def
  have hε : 0 < ε := neg_pos.2 hmean
  have hpε : 0 < P {ω | Y 0 ω ≤ -ε} := by
    simpa [hε_def] using measure_le_integral_pos (.of_integral_ne_zero hmean.ne)
  obtain ⟨m, hm⟩ := exists_nat_ge (u₀ / ε)
  have hmε : u₀ ≤ m * ε := (div_le_iff₀ hε).1 hm
  -- `A`: the first `m` increments are at most `-ε`; `B`: the restarted walk stays at most `u₀`.
  let A : Set Ω := ⋂ i ∈ Finset.range m, {ω | Y i ω ≤ -ε}
  let B : Set Ω := {ω | ∃ n, u₀ < ∑ i ∈ Finset.range n, Y (m + i) ω}ᶜ
  have hsub : A ∩ B ⊆ {ω | ∃ n, 0 < ∑ i ∈ Finset.range n, Y i ω}ᶜ := by
    rintro ω ⟨hA, hB⟩
    simp only [A, B, Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff, Set.mem_ofPred_eq,
      not_exists, not_lt] at hA hB ⊢
    exact sum_range_nonpos_of_restart hε hA fun n ↦ (hB n).trans hmε
  have hA : P A = P {ω | Y 0 ω ≤ -ε} ^ m := by
    have h (i : ℕ) : P {ω | Y i ω ≤ -ε} = P {ω | Y 0 ω ≤ -ε} :=
      (hident i).measure_mem_eq measurableSet_Iic
    rw [hind.meas_biInter (s := fun i ↦ {ω | Y i ω ≤ -ε})
        fun i _ ↦ ⟨Set.Iic (-ε), measurableSet_Iic, rfl⟩, Finset.prod_congr rfl fun i _ ↦ h i]
    simp
  have hB : P B = 1 - ruinProb P Y u₀ := by
    rw [prob_compl_eq_one_sub (measurableSet_ruin _ (fun i ↦ hY (m + i)) u₀), ← ruinProb_def,
      ruinProb_shift hind hident]
  have hpos : P {ω | ∃ n, 0 < ∑ i ∈ Finset.range n, Y i ω}ᶜ ≠ 0 := by
    refine (pos_iff_ne_zero.1 (lt_of_lt_of_le ?_ (measure_mono hsub)))
    rw [measure_inter_restart_eq_mul hY hind, hA, hB]
    exact ENNReal.mul_pos (pow_ne_zero _ hpε.ne') (tsub_pos_of_lt hu₀).ne'
  rw [prob_compl_eq_one_sub (measurableSet_ruin Y hY 0), ← ruinProb_def] at hpos
  exact tsub_pos_iff_lt.1 (pos_iff_ne_zero.2 hpos)

/-- **The net-profit condition.** For independent, identically distributed increments of negative
mean, ruin from a nonnegative capital has probability less than one. The restriction to `0 ≤ u`
is needed, since ruin from a negative capital is certain. -/
theorem ruinProb_lt_one (hind : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hmean : ∫ ω, Y 0 ω ∂P < 0) {u : ℝ} (hu : 0 ≤ u) : ruinProb P Y u < 1 := by
  obtain ⟨Y', hY', hae, hind', hident', -⟩ := hind.exists_measurable_ae_eq_of_identDistrib hident
  rw [ruinProb_congr_ae hae]
  refine (antitone_ruinProb P Y' hu).trans_lt
    (ruinProb_zero_lt_one_of_measurable hY' hind' hident' ?_)
  rwa [← integral_congr_ae (hae 0)]

end TauCeti.Probability
