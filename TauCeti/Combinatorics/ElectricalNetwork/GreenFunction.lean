/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Capacity
public import TauCeti.Probability.MarkovChain.KilledVisits
public import TauCeti.Probability.MarkovChain.Invariant
public import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.ENat

/-!
# The Green function of an electrical network

For a walk from `x` killed on entering `B`, the expected number of visits to `y` is the
probability of hitting `y` before `B` divided by the probability of escaping from `y` to `B`.
When every component meets the boundary, this identifies the entries of the inverse
Dirichlet Laplacian with occupation times divided by the weight of the visited vertex.

Start the walk at `a` and stop it when it first reaches a different vertex `z`. Each visit
to `a`, including time zero, gives the walk a fresh chance to escape to `z` before returning.
On a connected network the number of visits has the geometric law on the positive integers
with parameter `escapeProb {a} {z} a`. The diagonal entry of `dirichletGreen {z}` at `a` is
the effective resistance `R(a ↔ z)`. The expected visit count is this entry multiplied by
the weight of `a`, giving `c(a) R(a ↔ z)`. A loop at `a` is a one-step return.

See Levin and Peres, *Markov chains and mixing times*, second edition, §9.4,
Lemma 9.6 and equation (9.17). For the Green function through capacities see Bovier,
Eckhoff, Gayrard and Klein, *Metastability and low lying spectra in reversible Markov chains*,
arXiv:math/0007160v1, Theorem 3.1. Related statement references for the visit factorization
are PaperLib (google-deepmind/formal-papers),
`ProbabilityTheory.Kernel.killedGreen_eq_hitBefore_mul_self`
and `ProbabilityTheory.Kernel.killedGreenENNReal_self_eq_inv_lt`. The mean visit count
specializes `MeasureTheory.Measure.lintegral_encard_before_hittingAfter_eq_markovChainLaw`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {N : ElectricalNetwork V} {a : V}

omit [Fintype V] in
/-- On a finite network every vertex is positive recurrent, even in a disconnected network. -/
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

/-- The probability of returning to `a` before hitting `B` complements the escape probability,
even if the component of `a` misses `B`. -/
theorem markovChainLaw_dirac_hittingAfter_one_lt_hittingAfter_eq_one_sub_escapeProb
    (a : V) (B : Set V) :
    markovChainLaw (Measure.dirac a) N.walk
      {x | Function.hittingAfter x {a} 1 < Function.hittingAfter x B 0} =
      1 - ENNReal.ofReal (N.escapeProb {a} B a) := by
  rw [escapeProb_def, ofReal_measureReal,
    ← prob_compl_eq_one_sub (measurableSet_hittingAfter_coord_lt
      B.toFinite.measurableSet (measurableSet_singleton a) 0 1)]
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [(N.isPositiveRecurrent_walk a).isRecurrent.ae_hittingAfter_one_ne_top,
    markovChainLaw_dirac_ae_apply_zero N.walk a] with x hx hx₀
  -- A finite tie forces a visit to B already at time zero.
  have hne : Function.hittingAfter x {a} 1 ≠ Function.hittingAfter x B 0 := by
    intro he
    have hxa := Function.hittingAfter_mem_of_ne_top hx
    rw [he] at hxa
    have haB : a ∈ B := Set.mem_singleton_iff.mp hxa ▸
      Function.hittingAfter_mem_of_ne_top (he.symm.trans_ne hx)
    have hxB : x 0 ∈ B := hx₀.symm ▸ haB
    have hle : (1 : WithTop ℕ) ≤ 0 := (Function.start_le_hittingAfter x {a} 1).trans
      (he.le.trans (Function.hittingAfter_le_of_mem le_rfl hxB))
    exact (not_le_of_gt zero_lt_one) hle
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  exact ⟨le_of_lt, fun h => h.lt_of_ne hne⟩

/-- The probability that the walk from `v` visits `a` more than `k` times strictly before
hitting `B`, counting time zero, is `hitBefore {a} B v * (1 - escapeProb {a} B a) ^ k`. -/
theorem markovChainLaw_walk_setOf_lt_encard_before_hittingAfter (v a : V) (B : Set V)
    (k : ℕ) :
    markovChainLaw (Measure.dirac v) N.walk {x | (k : ℕ∞) <
      {n : ℕ | (n : WithTop ℕ) < Function.hittingAfter x B 0 ∧ x n = a}.encard} =
      ENNReal.ofReal (N.hitBefore {a} B v) * (1 - ENNReal.ofReal (N.escapeProb {a} B a)) ^ k := by
  rw [Measure.markovChainLaw_setOf_lt_encard_before_hittingAfter _ _
      (measurableSet_singleton a) B.toFinite.measurableSet,
    markovChainLaw_dirac_hittingAfter_one_lt_hittingAfter_eq_one_sub_escapeProb,
    hitBefore_def, ofReal_measureReal]

/-- **Law of the visit count.** For `a ∉ B` and positive escape probability, the count has
Mathlib's geometric law shifted up by one, since the initial visit counts. -/
theorem hasLaw_encard_before_hittingAfter {B : Set V} (ha : a ∉ B) (hp : 0 < N.escapeProb {a} B a) :
    HasLaw (fun x : ℕ → V =>
      {n : ℕ | (n : WithTop ℕ) < Function.hittingAfter x B 0 ∧ x n = a}.encard)
      ((geometricMeasure ⟨N.escapeProb {a} B a, hp.le, escapeProb_le_one {a} B a⟩).map
        (fun n : ℕ => ((n + 1 : ℕ) : ℕ∞))) (markovChainLaw (Measure.dirac a) N.walk) := by
  let p : unitInterval := ⟨N.escapeProb {a} B a, hp.le, escapeProb_le_one {a} B a⟩
  have hp' : p ≠ 0 := (unitInterval.coe_pos.mp hp).ne'
  let C := fun x : ℕ → V =>
    {n : ℕ | (n : WithTop ℕ) < Function.hittingAfter x B 0 ∧ x n = a}.encard
  have hm : Measurable C :=
    measurable_encard_before_hittingAfter (measurableSet_singleton a) B.toFinite.measurableSet 0
  refine ⟨hm.aemeasurable, Measure.ext_of_Iic _ _ fun t => ?_⟩
  induction t using ENat.recTopCoe with
  | top => simp
  | coe k =>
    rw [← Set.compl_Ioi]
    simp only [prob_compl_eq_one_sub measurableSet_Ioi]
    rw [Measure.map_apply hm measurableSet_Ioi, geometricMeasure_map_cast_succ_Ioi hp']
    have ht := markovChainLaw_walk_setOf_lt_encard_before_hittingAfter (N := N) a a B k
    rw [hitBefore_eq_one_of_mem_of_notMem (Set.mem_singleton a) ha, ENNReal.ofReal_one,
      one_mul] at ht
    exact congrArg (1 - ·) ht

/-- The expected number of visits to `a` by the walk from `v` strictly before hitting `B`,
counting time zero, is `hitBefore {a} B v / escapeProb {a} B a` in `ℝ≥0∞`. This is infinite
when the walk can visit `a` but cannot escape, and zero when the probability of visiting
`a` before hitting `B` is zero. -/
theorem lintegral_encard_before_hittingAfter_eq_hitBefore_div_escapeProb (v a : V) (B : Set V) :
    ∫⁻ x, ({n : ℕ | (n : WithTop ℕ) < Function.hittingAfter x B 0 ∧ x n = a}.encard : ℝ≥0∞)
        ∂markovChainLaw (Measure.dirac v) N.walk =
      ENNReal.ofReal (N.hitBefore {a} B v) / ENNReal.ofReal (N.escapeProb {a} B a) := by
  have he := ENNReal.ofReal_le_one.mpr (N.escapeProb_le_one {a} B a)
  rw [Measure.lintegral_encard_before_hittingAfter_eq_markovChainLaw _ _
      (measurableSet_singleton a) B.toFinite.measurableSet,
    markovChainLaw_dirac_hittingAfter_one_lt_hittingAfter_eq_one_sub_escapeProb,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top he, hitBefore_def, ofReal_measureReal]

/-- **Occupation interpretation of the Dirichlet Green matrix.** If every component meets
`B`, the expected number of visits from `x` to `y` strictly before hitting `B` is
`g_B(x,y) c(y)`. -/
theorem lintegral_encard_before_hittingAfter_eq_dirichletGreen_mul_weight [DecidableEq V]
    {B : Finset V} (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) (x y : {v // v ∉ B}) :
    ∫⁻ ω, ({n : ℕ | (n : WithTop ℕ) < Function.hittingAfter ω B 0 ∧ ω n = y}.encard : ℝ≥0∞)
        ∂markovChainLaw (Measure.dirac (x : V)) N.walk =
      ENNReal.ofReal (N.dirichletGreen B x y * N.weight y) := by
  obtain ⟨b, hb, hyb⟩ := hB y
  have hcap := capacity_pos_of_reachable (Finset.disjoint_singleton_left.2 y.property)
    (Finset.mem_singleton_self (y : V)) hb hyb
  rw [capacity_singleton_left] at hcap
  rw [lintegral_encard_before_hittingAfter_eq_hitBefore_div_escapeProb,
    dirichletGreen_mul_weight hB, ENNReal.ofReal_div_of_pos
      (pos_of_mul_pos_right hcap (N.weight_nonneg y))]

/-- If `N.graph.Preconnected`, the expected number of visits to the starting vertex `a`
before first reaching `z` is `c(a) R(a ↔ z)`. Time zero counts exactly when `a ≠ z`. -/
theorem lintegral_encard_before_hittingAfter [DecidableEq V] (hN : N.graph.Preconnected)
    (a z : V) :
    ∫⁻ x, ({n : ℕ | (n : WithTop ℕ) < Function.hittingAfter x {z} 0 ∧ x n = a}.encard : ℝ≥0∞)
        ∂markovChainLaw (Measure.dirac a) N.walk =
      ENNReal.ofReal (N.weight a * N.effResistance a z) := by
  rw [lintegral_encard_before_hittingAfter_eq_hitBefore_div_escapeProb]
  rcases eq_or_ne a z with rfl | ha
  · simp
  have : Nontrivial V := ⟨a, z, ha⟩
  have hp := mul_pos (N.weight_pos_of_preconnected hN a) (N.effResistance_pos hN ha)
  rw [hitBefore_eq_one_of_mem_of_notMem (Set.mem_singleton a) (Set.mem_singleton_iff.not.mpr ha),
    escapeProb_eq hN ha, ENNReal.ofReal_one, one_div, ENNReal.ofReal_inv_of_pos hp, inv_inv]

end TauCeti.ElectricalNetwork
