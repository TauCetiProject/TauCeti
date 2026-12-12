/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Extending masses on nested compact levels

A finite family of disjoint closed cells at each level carries weights consistent under
the parent map. Normalization on level zero and a compact root yield a Borel probability
with the prescribed masses on all cells, concentrated on the intersection of the level unions.

The finite construction places one atom in each terminal cell of positive weight. A weak
cluster point of these probabilities has at least the prescribed mass on each closed cell.
Finite additivity and normalization force equality.

## References

* V. Beresnevich and S. Velani, *A Mass Transference Principle and the Duffin–Schaeffer
  conjecture for Hausdorff measures*, §5, construction of the measure on the Cantor set.
* Tau Ceti roadmap, *Probabilistic and Metric Number Theory*, §3.9.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace MassTransference

/-- An atomic probability measure on terminal representatives realizes all cylinder
lower bounds through any prescribed finite level. -/
private theorem exists_atomic_realization {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E]
    (K : Set E) (I : ℕ → Finset ℕ) (A : ℕ → ℕ → Set E) (w : ℕ → ℕ → ℝ≥0∞)
    (p : ℕ → ℕ → ℕ) (hclosed : ∀ n, ∀ i ∈ I n, IsClosed (A n i))
    (hne : ∀ n, ∀ i ∈ I n, w n i ≠ 0 → (A n i).Nonempty) (hK : ∀ n, ∀ i ∈ I n, A n i ⊆ K)
    (hdisj : ∀ n, (↑(I n) : Set ℕ).PairwiseDisjoint (A n))
    (hsum : ∀ n, ∑ i ∈ I n, w n i = 1)
    (hparent : ∀ n, ∀ j ∈ I (n + 1), p n j ∈ I n ∧ A (n + 1) j ⊆ A n (p n j))
    (hchild : ∀ n, ∀ i ∈ I n, ∑ j ∈ (I (n + 1)).filter (fun j ↦ p n j = i),
      w (n + 1) j = w n i) (N : ℕ) :
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧ μ K = 1 ∧
      ∀ n ≤ N, ∀ i ∈ I n, w n i ≤ μ (A n i) := by
  classical
  obtain ⟨i₀, hi₀, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i ∈ I N, w N i ≠ 0 by rw [hsum]; simp)
  let x (i : ℕ) := if h : i ∈ I N ∧ w N i ≠ 0 then (hne N i h.1 h.2).choose
    else (hne N i₀ hi₀ hpos).choose
  have hx (i) (hi : i ∈ I N) (hn : w N i ≠ 0) : x i ∈ A N i := by
    simpa [x, hi, hn] using (hne N i hi hn).choose_spec
  let μ : Measure E := ∑ i ∈ I N, w N i • Measure.dirac (x i)
  have he (S : Set E) : μ S = ∑ i ∈ I N, if x i ∈ S then w N i else 0 := by
    rw [show μ = ∑ i ∈ I N, w N i • Measure.dirac (x i) from rfl, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : x i ∈ S <;> simp [Measure.dirac_apply, h]
  have hprob : IsProbabilityMeasure μ := ⟨by simpa [he] using hsum N⟩
  refine ⟨μ, hprob, ?_, ?_⟩
  · rw [he, ← hsum N]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hz : w N i = 0
    · simp [hz]
    · exact ite_eq_left (hK N i hi (hx i hi hz))
  · intro n hn
    induction hn using Nat.decreasingInduction with
    | self =>
      intro i hi
      by_cases hz : w N i = 0
      · simp [hz]
      rw [he]
      simpa only [ite_eq_left (hx i hi hz)] using
        (Finset.single_le_sum (f := fun j ↦ if x j ∈ A N i then w N j else 0)
          (fun _ _ ↦ zero_le) hi)
    | of_succ n _ ih =>
      intro i hi
      let F := (I (n + 1)).filter (fun j ↦ p n j = i)
      calc
        w n i = ∑ j ∈ F, w (n + 1) j := (hchild n i hi).symm
        _ ≤ ∑ j ∈ F, μ (A (n + 1) j) :=
          Finset.sum_le_sum fun j hj ↦ ih j (Finset.mem_filter.mp hj).1
        _ = μ (⋃ j ∈ F, A (n + 1) j) := by
          symm
          apply measure_biUnion_finset
          · exact (hdisj _).subset (by exact_mod_cast Finset.filter_subset _ _)
          · exact fun j hj ↦ (hclosed _ j (Finset.mem_filter.mp hj).1).measurableSet
        _ ≤ μ (A n i) := by
          refine measure_mono (iUnion₂_subset fun j hj ↦ ?_)
          obtain ⟨hj', heq⟩ := Finset.mem_filter.mp hj
          simpa only [heq] using (hparent n j hj').2

/-- In a finite disjoint level whose prescribed masses sum to one, lower bounds on all cells
are necessarily equalities for a probability measure. -/
private theorem level_exact {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {I : Finset ℕ} {A : ℕ → Set E} {w : ℕ → ℝ≥0∞}
    (hm : ∀ i ∈ I, MeasurableSet (A i)) (hd : (I : Set ℕ).PairwiseDisjoint A)
    (hw : ∑ i ∈ I, w i = 1) (hl : ∀ i ∈ I, w i ≤ μ (A i)) :
    μ (⋃ i ∈ I, A i) = 1 ∧ ∀ i ∈ I, μ (A i) = w i := by
  have he := measure_biUnion_finset (μ := μ) hd hm
  have hub : ∑ i ∈ I, μ (A i) ≤ 1 := he ▸ prob_le_one
  have hs : ∑ i ∈ I, μ (A i) = 1 := le_antisymm hub (hw ▸ Finset.sum_le_sum hl)
  refine ⟨he.trans hs, fun i hi ↦ le_antisymm ?_ (hl i hi)⟩
  by_contra! h
  have hrest := Finset.sum_le_sum (s := I.erase i) fun j hj ↦ hl j (Finset.mem_of_mem_erase hj)
  have hfin : ∑ j ∈ I.erase i, w j ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    rw [← hw]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by simp)
  have hh := (ENNReal.add_lt_add_left hfin h).trans_le (add_le_add_left hrest (μ (A i)))
  rw [Finset.sum_erase_add _ _ hi, Finset.sum_erase_add _ _ hi, hw, hs] at hh
  exact hh.false

/-- A compactly supported probability distribution realizing every prescribed finite prefix
of closed disjoint levels extends to all levels. The intersection of the level unions is full. -/
private theorem exists_probability_of_finite_levels {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {K : Set E} (hK : IsCompact K)
    (I : ℕ → Finset ℕ) (A : ℕ → ℕ → Set E) (w : ℕ → ℕ → ℝ≥0∞)
    (hc : ∀ n i, i ∈ I n → IsClosed (A n i))
    (hd : ∀ n, (I n : Set ℕ).PairwiseDisjoint (A n))
    (hw : ∀ n, ∑ i ∈ I n, w n i = 1)
    (hreal : ∀ N : ℕ, ∃ μ : Measure E, IsProbabilityMeasure μ ∧ μ K = 1 ∧
      ∀ n ≤ N, ∀ i ∈ I n, w n i ≤ μ (A n i)) :
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧ μ (⋂ n, ⋃ i ∈ I n, A n i) = 1 ∧
      ∀ n, ∀ i ∈ I n, μ (A n i) = w n i := by
  classical
  choose ν hp hk hν using hreal
  let P (n : ℕ) : ProbabilityMeasure E := ⟨ν n, hp n⟩
  have hcomp := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u := fun _ ↦ 0) (K := fun _ ↦ K) tendsto_const_nhds (fun _ ↦ hK) (Or.inr monotone_const)
  have hmem n : P n ∈ {p : ProbabilityMeasure E | ∀ _ : ℕ, p Kᶜ ≤ 0} := by
    intro _
    have := hp n
    have hz := (prob_compl_eq_zero_iff hK.isClosed.measurableSet).mpr (hk n)
    change ((ν n) Kᶜ).toNNReal ≤ 0
    simp [hz]
  obtain ⟨p, -, hcluster⟩ := hcomp.exists_mapClusterPt (u := P) (f := atTop)
    (le_principal_iff.mpr (show ∀ᶠ n in atTop, _ from Eventually.of_forall hmem))
  obtain ⟨U, hU, ht⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hl n i (hi : i ∈ I n) : w n i ≤ (p : Measure E) (A n i) := by
    have hb := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht (hc n i hi)
    have he : (fun _ : ℕ ↦ w n i) ≤ᶠ[U] (fun j ↦ (P j : Measure E) (A n i)) :=
      (eventually_ge_atTop n).filter_mono hU |>.mono fun j hj ↦ hν j n hj i hi
    exact (show w n i ≤ _ by simpa only [limsup_const] using limsup_le_limsup he).trans hb
  have hlevel n := level_exact (p : Measure E) (fun i hi ↦ (hc n i hi).measurableSet)
    (hd n) (hw n) (hl n)
  refine ⟨p, inferInstance, ?_, fun n ↦ (hlevel n).2⟩
  have hm n : MeasurableSet (⋃ i ∈ I n, A n i) :=
    (isClosed_biUnion_finset fun i hi ↦ hc n i hi).measurableSet
  apply (mem_ae_iff_prob_eq_one (MeasurableSet.iInter hm)).mp
  exact (countable_iInter_mem.mpr fun n ↦ (mem_ae_iff_prob_eq_one (hm n)).mpr (hlevel n).1)

/-- Consistent nonnegative masses on closed, disjoint levels extend to a Borel probability
on their limit set. Only the initial level needs a normalization and a common compact container,
and only positive-weight cells must be nonempty. -/
theorem exists_probability_of_compact_levels {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {K : Set E} (hK : IsCompact K) (I : ℕ → Finset ℕ)
    (A : ℕ → ℕ → Set E) (w : ℕ → ℕ → ℝ≥0∞) (p : ℕ → ℕ → ℕ)
    (hc : ∀ n, ∀ i ∈ I n, IsClosed (A n i))
    (hne : ∀ n, ∀ i ∈ I n, w n i ≠ 0 → (A n i).Nonempty)
    (hroot : ∀ i ∈ I 0, A 0 i ⊆ K) (hd : ∀ n, (I n : Set ℕ).PairwiseDisjoint (A n))
    (hw : ∑ i ∈ I 0, w 0 i = 1)
    (hp : ∀ n, ∀ j ∈ I (n + 1), p n j ∈ I n ∧ A (n + 1) j ⊆ A n (p n j))
    (hchild : ∀ n, ∀ i ∈ I n, ∑ j ∈ (I (n + 1)).filter (fun j ↦ p n j = i),
      w (n + 1) j = w n i) :
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧ μ (⋂ n, ⋃ i ∈ I n, A n i) = 1 ∧
      ∀ n, ∀ i ∈ I n, μ (A n i) = w n i := by
  have hcontain n : ∀ i ∈ I n, A n i ⊆ K := by
    induction n with
    | zero => exact hroot
    | succ n ih => exact fun j hj ↦ (hp n j hj).2.trans (ih _ (hp n j hj).1)
  have htotal n : ∑ i ∈ I n, w n i = 1 := by
    induction n with
    | zero => exact hw
    | succ n ih =>
      rw [← ih, ← Finset.sum_fiberwise_of_maps_to (fun j hj ↦ (hp n j hj).1) (w (n + 1))]
      exact Finset.sum_congr rfl (hchild n)
  exact exists_probability_of_finite_levels hK I A w hc hd htotal
    (exists_atomic_realization K I A w p hc hne hcontain hd htotal hp hchild)

end MassTransference
