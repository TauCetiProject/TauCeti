/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EscapeProbability
public import TauCeti.Probability.MarkovChain.KilledVisits
public import TauCeti.Probability.MarkovChain.Invariant
public import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.ENat
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard

/-!
# The diagonal Green function of an electrical network

Start the walk at `a` and stop it when it first reaches a different vertex `z`. Each visit
to `a`, including time zero, gives the walk a fresh chance to escape to `z` before returning.
On a connected network the number of visits has the geometric law on the positive integers
with parameter `escapeProb {a} {z} a`. Its expectation, the diagonal Green function, is the
weight of `a` times the effective resistance between the vertices. A loop at `a` is a one-step
return.

See Levin and Peres, *Markov chains and mixing times*, second edition, §9.4,
Lemma 9.6 and equation (9.17).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {N : ElectricalNetwork V} {a z : V}

omit [Fintype V] in
/-- On a finite network, every vertex is positive recurrent, even in a disconnected network, and
vertices of weight zero are absorbing. -/
theorem isPositiveRecurrent_walk [Finite V] (N : ElectricalNetwork V) (a : V) :
    N.walk.IsPositiveRecurrent a := by
  cases nonempty_fintype V
  rcases (N.weight_nonneg a).lt_or_eq with h | h
  · have ht := h.trans_le (N.weight_le_totalWeight a)
    have := N.isProbabilityMeasure_stationaryMeasure ht
    apply N.invariant_walk.isPositiveRecurrent_of_apply_singleton_pos
    rw [stationaryMeasure_singleton]
    exact ENNReal.ofReal_pos.mpr (div_pos h ht)
  · have hi : N.walk.Invariant (Measure.dirac a) := by
      rw [Kernel.Invariant, Measure.dirac_bind N.walk.measurable,
        N.walk_apply_of_weight_eq_zero h.symm]
    exact hi.isPositiveRecurrent_of_apply_singleton_pos (by simp)

/-- For distinct vertices, the probability of returning to `a` before reaching `z` is
one minus the escape probability, even when the network is disconnected. -/
theorem markovChainLaw_dirac_hittingAfter_one_lt_hittingAfter_eq_one_sub_escapeProb (ha : a ≠ z) :
    markovChainLaw (Measure.dirac a) N.walk
      {x | Function.hittingAfter x {a} 1 < Function.hittingAfter x {z} 0} =
      1 - ENNReal.ofReal (N.escapeProb {a} {z} a) := by
  rw [escapeProb_def, ofReal_measureReal,
    ← prob_compl_eq_one_sub (measurableSet_hittingAfter_coord_lt
      (measurableSet_singleton z) (measurableSet_singleton a) 0 1)]
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [(N.isPositiveRecurrent_walk a).isRecurrent.ae_hittingAfter_one_ne_top]
    with x hx
  -- The only possible tie between the two times is at infinity.
  have hne : Function.hittingAfter x {a} 1 ≠ Function.hittingAfter x {z} 0 := by
    intro he
    have hxa := Function.hittingAfter_mem_of_ne_top hx
    rw [he] at hxa
    exact ha ((Set.mem_singleton_iff.mp hxa).symm.trans
      (Set.mem_singleton_iff.mp (Function.hittingAfter_mem_of_ne_top (he.symm.trans_ne hx))))
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  exact ⟨le_of_lt, fun h => h.lt_of_ne hne⟩

/-- **Geometric tail of visits before hitting a vertex.** For `a ≠ z`, the probability that
the walk started at `a` visits `a` more than `k` times before reaching `z`, counting time zero,
is `(1 - escapeProb {a} {z} a) ^ k`. -/
theorem markovChainLaw_walk_setOf_lt_encard_before_hittingAfter (ha : a ≠ z)
    (k : ℕ) :
    markovChainLaw (Measure.dirac a) N.walk {x | (k : ℕ∞) <
      {n : ℕ | (n : WithTop ℕ) < Function.hittingAfter x {z} 0 ∧ x n = a}.encard} =
      (1 - ENNReal.ofReal (N.escapeProb {a} {z} a)) ^ k := by
  rw [Measure.markovChainLaw_setOf_lt_encard_before_hittingAfter _ _
      (measurableSet_singleton a) (measurableSet_singleton z),
    markovChainLaw_dirac_hittingAfter_lt_eq_one_of_mem_of_notMem (Set.mem_singleton a)
      (Set.mem_singleton_iff.not.mpr ha), one_mul,
    markovChainLaw_dirac_hittingAfter_one_lt_hittingAfter_eq_one_sub_escapeProb ha]

/-- **Law of the visit count.** For `a ≠ z` and positive escape probability, the count has
Mathlib's geometric law shifted up by one, since the initial visit counts. On a
preconnected network positivity follows from `escapeProb_eq`, `weight_pos_of_preconnected`
and `effResistance_pos`. -/
theorem hasLaw_encard_before_hittingAfter (ha : a ≠ z) (hp : 0 < N.escapeProb {a} {z} a) :
    HasLaw (fun x : ℕ → V =>
      {n : ℕ | (n : WithTop ℕ) < Function.hittingAfter x {z} 0 ∧ x n = a}.encard)
      ((geometricMeasure ⟨N.escapeProb {a} {z} a, hp.le, escapeProb_le_one {a} {z} a⟩).map
        (fun n : ℕ => ((n + 1 : ℕ) : ℕ∞))) (markovChainLaw (Measure.dirac a) N.walk) := by
  let p : unitInterval := ⟨N.escapeProb {a} {z} a, hp.le, escapeProb_le_one {a} {z} a⟩
  have hp' : p ≠ 0 := (unitInterval.coe_pos.mp hp).ne'
  let C := fun x : ℕ → V =>
    {n : ℕ | (n : WithTop ℕ) < Function.hittingAfter x {z} 0 ∧ x n = a}.encard
  have hm : Measurable C :=
    measurable_encard_before_hittingAfter (measurableSet_singleton a) (measurableSet_singleton z) 0
  refine ⟨hm.aemeasurable, Measure.ext_of_Iic _ _ fun t => ?_⟩
  induction t using ENat.recTopCoe with
  | top => simp
  | coe k =>
    rw [← Set.compl_Ioi]
    simp only [prob_compl_eq_one_sub measurableSet_Ioi]
    rw [Measure.map_apply hm measurableSet_Ioi, geometricMeasure_map_cast_succ_Ioi hp']
    exact congrArg (1 - ·) (markovChainLaw_walk_setOf_lt_encard_before_hittingAfter ha k (N := N))

/-- **Diagonal Green function.** If `N.graph.Preconnected`, the expected number of visits to `a`
before first reaching `z` is `c(a) R(a ↔ z)`. Time zero counts exactly when `a ≠ z`. -/
theorem lintegral_encard_before_hittingAfter [DecidableEq V] (hN : N.graph.Preconnected)
    (a z : V) :
    ∫⁻ x, ({n : ℕ | (n : WithTop ℕ) < Function.hittingAfter x {z} 0 ∧ x n = a}.encard : ℝ≥0∞)
        ∂markovChainLaw (Measure.dirac a) N.walk =
      ENNReal.ofReal (N.weight a * N.effResistance a z) := by
  rcases eq_or_ne a z with rfl | ha
  · have hzero (x : ℕ → V) :
        {n : ℕ | (n : WithTop ℕ) < Function.hittingAfter x {a} 0 ∧ x n = a} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun n hn => ?_
      exact (Function.notMem_of_lt_hittingAfter (Nat.zero_le n) hn.1) hn.2
    simp [hzero]
  have : Nontrivial V := ⟨a, z, ha⟩
  have hp := mul_pos (N.weight_pos_of_preconnected hN a) (N.effResistance_pos hN ha)
  have he : ENNReal.ofReal (N.escapeProb {a} {z} a) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (escapeProb_le_one {a} {z} a)
  rw [lintegral_enat_eq_tsum]
  · simp_rw [markovChainLaw_walk_setOf_lt_encard_before_hittingAfter ha]
    rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top he,
      escapeProb_eq hN ha, ENNReal.ofReal_inv_of_pos hp, inv_inv]
  · intro k
    exact measurableSet_lt measurable_const
      (measurable_encard_before_hittingAfter (measurableSet_singleton a)
        (measurableSet_singleton z) 0)

end TauCeti.ElectricalNetwork
