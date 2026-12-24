/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PatternRace.Race
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Termination of a pattern race

Fix one nonempty pattern of length `L` and probability `p`. If the race lasts more than `j * L`
draws, none of the first `j` disjoint blocks of length `L` spells that pattern. Independence
therefore bounds the tail probability by `(1 - p) ^ j` (`measureReal_lt_raceTime_le`). When
`p > 0`, the race ends almost surely and its mean length is at most `L / p` (`race_terminates`).
These are the finiteness estimates needed to pass from the stopped fair-game identity to
Li's system for the winning probabilities.

The bounds hold for any history and even for an uncountable family of competitors. In that
case the tail probabilities are outer measures and the integral is the lower Lebesgue integral:
only the events specifying the letters of a single block need to be measurable.

## References

* D. H. Kang, *A martingale approach to the study of occurrence of sequence patterns in repeated
  experiments*, notes for MATH 833, University of Wisconsin-Madison, Fall 2012,
  https://people.math.wisc.edu/~roch/teaching_files/833.f12/DaeHanKang.pdf, proof sketch of
  Lemma 2.4, step 1 (geometric domination).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability.PatternRace

variable {α Ω ι : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace Ω]
  {P : Measure Ω} {X : ℕ → Ω → α} {μ : Measure α}

/-- The probability that the consecutive draws starting at index `n` spell `w` is the product
of the probabilities of its letters. -/
theorem IsIIDLetters.measureReal_block_eq (hX : IsIIDLetters P X μ) (n : ℕ) (w : List α) :
    P.real {ω | (fun k : Fin w.length ↦ X (n + k) ω) = w.get} =
      (w.map fun a ↦ μ.real {a}).prod := by
  have : IsProbabilityMeasure μ := (hX.hasLaw 0).isProbabilityMeasure_iff.mp hX.isProbabilityMeasure
  have hind := hX.indep.precomp (g := fun k : Fin w.length ↦ n + k)
    (fun _ _ h ↦ Fin.ext (Nat.add_left_cancel h))
  have hlaw := hind.hasLaw_pi (μ := fun _ : Fin w.length ↦ μ) (fun k ↦ hX.hasLaw (n + k))
  rw [hlaw.measureReal_eq (p := (· = w.get)) (measurableSet_singleton _)]
  simp only [Set.ofPred_eq_eq_singleton, measureReal_def, Measure.pi_singleton,
    ENNReal.toReal_prod, List.get_eq_getElem]
  exact Fin.prod_univ_fun_getElem w (fun a ↦ (μ {a}).toReal)

/-- For a pattern of length `L > 0` and probability `p`, the probability of surviving `j * L`
draws is at most `(1 - p) ^ j`. No positivity assumption on the letters is needed. -/
theorem measureReal_lt_raceTime_le (hX : IsIIDLetters P X μ) (A : ι → List α) (h : List α)
    {i : ι} (hne : A i ≠ []) (j : ℕ) :
    P.real {ω | ((j * (A i).length : ℕ) : ℕ∞) < raceTime A h X ω} ≤
      (1 - ((A i).map fun a ↦ μ.real {a}).prod) ^ j := by
  have := hX.isProbabilityMeasure
  let L := (A i).length
  let B (r : ℕ) := Set.Ico (r * L) ((r + 1) * L)
  let E (r : ℕ) := {ω | (fun k : Fin L ↦ X (r * L + k) ω) = (A i).get}
  have hmono : Monotone (fun r : ℕ ↦ r * L) := fun _ _ h ↦ Nat.mul_le_mul_right L h
  have hind := hX.indep.iIndep_blockSigma (B := B) (fun _ k _ ↦ hX.measurable k)
    hmono.pairwise_disjoint_on_Ico_succ
  have hE (r : ℕ) : MeasurableSet[blockSigma X (B r)] (E r) := by
    simp only [E, funext_iff, Set.ofPred_forall]
    refine .iInter fun k ↦ measurable_blockSigma_of_mem (Z := X) (i := r * L + k) ?_
      (measurableSet_singleton _)
    simp only [B, Set.mem_Ico, Nat.succ_mul]
    omega
  have hsub : {ω | ((j * L : ℕ) : ℕ∞) < raceTime A h X ω} ⊆ ⋂ r ∈ Finset.range j, (E r)ᶜ := by
    intro ω hω
    refine Set.mem_iInter₂.mpr fun r hr hmatch ↦ ?_
    have hrj := hmono (Nat.succ_le_of_lt (Finset.mem_range.mp hr))
    have hL : 0 < L := List.length_pos_iff.mpr hne
    refine lt_raceTime_iff.mp hω ((r + 1) * L) (Nat.mul_pos (Nat.succ_pos r) hL) hrj i ?_
    -- The entire matching block is a suffix at its right endpoint.
    have hw := (congrArg List.ofFn hmatch).trans (List.ofFn_get (A i))
    rw [Nat.succ_mul, observed_def, List.ofFn_add, ← List.append_assoc]
    simp only [Fin.val_natAdd, hw]
    exact List.suffix_append _ _
  refine (measureReal_mono hsub).trans_eq ?_
  rw [measureReal_def, hind.meas_biInter (fun r _ ↦ (hE r).compl), ENNReal.toReal_prod]
  have hprob (r : ℕ) : (P (E r)ᶜ).toReal = 1 - ((A i).map fun a ↦ μ.real {a}).prod := by
    rw [← measureReal_def, probReal_compl_eq_one_sub
      (blockSigma_le _ (fun k _ ↦ hX.measurable k) _ (hE r)), hX.measureReal_block_eq]
  simp [hprob]

/-- **Termination of a pattern race.** If one nonempty pattern has positive-probability letters,
the race ends almost surely and its mean length is at most the length of that pattern times its
fair payoff, i.e. its length divided by its probability. -/
theorem race_terminates (hX : IsIIDLetters P X μ) (A : ι → List α) (h : List α)
    {i : ι} (hne : A i ≠ []) (hpos : ∀ a ∈ A i, 0 < μ.real {a}) :
    (∀ᵐ ω ∂P, raceTime A h X ω ≠ ⊤) ∧
      ∫⁻ ω, (raceTime A h X ω : ℝ≥0∞) ∂P ≤
        ENNReal.ofReal ((A i).length * chainPayoff μ (A i)) := by
  have := hX.isProbabilityMeasure
  let L := (A i).length
  let p := ((A i).map fun a ↦ μ.real {a}).prod
  let S (n : ℕ) := {ω | (n : ℕ∞) < raceTime A h X ω}
  have : NeZero L := ⟨(List.length_pos_iff.mpr hne).ne'⟩
  have hp : 0 < p := by
    refine List.prod_pos fun x hx ↦ ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hpos a ha
  have hp' : p ≤ 1 := (hX.measureReal_block_eq 0 (A i)).symm.trans_le measureReal_le_one
  have hgeom : ∑' j : ℕ, ENNReal.ofReal ((1 - p) ^ j) = ENNReal.ofReal (chainPayoff μ (A i)) := by
    have hseries := hasSum_geometric_of_lt_one (sub_nonneg.mpr hp') (sub_lt_self 1 hp)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ pow_nonneg (sub_nonneg.mpr hp') j)
      hseries.summable, hseries.tsum_eq, sub_sub_cancel, chainPayoff_eq_inv_prod]
  -- Group consecutive tails in blocks of length `L` and bound each by the first in its block.
  have hsum : ∑' n, P (S n) ≤ ENNReal.ofReal (L * chainPayoff μ (A i)) := by
    have hs := (CompleteLattice.summable (f := fun n ↦ P (S n))).hasSum
    rw [← (hs.sum_fin_mul_add_nat L).tsum_eq]
    calc
      _ ≤ ∑' j : ℕ, (L : ℝ≥0∞) * ENNReal.ofReal ((1 - p) ^ j) := by
        refine tsum_le_tsum fun j ↦ ?_
        rw [← nsmul_eq_mul, ← Fin.sum_const]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← ofReal_measureReal]
        refine ENNReal.ofReal_le_ofReal ((measureReal_mono ?_).trans
          (measureReal_lt_raceTime_le hX A h hne j))
        exact fun ω hω ↦ lt_of_le_of_lt (ENat.natCast_le_natCast.mpr (Nat.le_add_right _ _)) hω
      _ = _ := by
        rw [ENNReal.tsum_mul_left, hgeom, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
  refine ⟨?_, (lintegral_enat_le_tsum P (raceTime A h X)).trans hsum⟩
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum)]
    with ω hω
  obtain ⟨n, hn⟩ := hω.exists
  exact fun htop ↦ hn (lt_of_lt_of_eq (ENat.natCast_lt_top n) htop.symm)

end TauCeti.Probability.PatternRace
