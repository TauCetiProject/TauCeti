/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Probability.MarkovChain.Harmonic
import TauCeti.MeasureTheory.Constructions.BorelSpace.ENat
import TauCeti.Probability.MarkovChain.Cylinder

/-!
# A Markov chain whose tail events are not shift-invariant events

For a *lazy* Markov chain, one that stays put with probability at least `1/2` at every step, every
tail event agrees up to a null set with an event invariant under the shift of path space. This file
gives the standard example showing that laziness cannot be dropped, even for an irreducible chain
with the Liouville property.

The chain is the random walk of the network on `ℕ` in which the edge `{k - 1, k}` has conductance
`2 ^ (k.choose 2)`: from `k` it crosses one of the edges at `k`, with probability proportional to
its conductance. From `0` it always moves to `1`, and from `k ≥ 1` it steps back to `k - 1` with
probability `1 / (1 + 2 ^ k)`, which is summable in `k`.

* Harmonic functions of this chain are constant, so its shift-invariant events have probability
  `0` or `1` for every initial probability measure.
* Started at `0`, the chain has positive probability of oscillating `m` times between `0` and `1`
  and then moving up forever, for every `m`. On that path the lag `n - X n` is eventually `2 * m`.
  So the tail events `limsup (n - X n) = 2 * m` all have probabilities strictly between `0` and
  `1`, and none of them agrees almost surely with a shift-invariant event.

## Main results

* `TauCeti.Examples.TailInvariants.pathNetwork`: the network, whose walk is the chain.
* `TauCeti.Examples.TailInvariants.walk_pathNetwork_apply_singleton_self`: it never stays put.
* `TauCeti.Examples.TailInvariants.isIrreducible_count_walk_pathNetwork`: it is irreducible.
* `TauCeti.Examples.TailInvariants.hasLiouvilleProperty_walk_pathNetwork` and
  `TauCeti.Examples.TailInvariants.markovChainLaw_walk_pathNetwork_eq_zero_or_one`: the Liouville
  property, and triviality of the shift-invariant σ-algebra.
* `TauCeti.Examples.TailInvariants.measurableSet_pathTail_limsupLagEqTwoMul`,
  `TauCeti.Examples.TailInvariants.markovChainLaw_limsupLagEqTwoMul_ne_zero` and
  `TauCeti.Examples.TailInvariants.markovChainLaw_limsupLagEqTwoMul_ne_one`: tail events of
  probability strictly between `0` and `1`.
* `TauCeti.Examples.TailInvariants.not_exists_measurableSet_invariants_ae_eq_limsupLagEqTwoMul`: no
  shift-invariant event agrees almost surely with one of them.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Example 14.15, §14.2.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.TailInvariants

/-! ### The chain -/

/-- The network on `ℕ` in which the edge `{k, k + 1}` has conductance `2 ^ ((k + 1).choose 2)`. -/
noncomputable def pathNetwork : ElectricalNetwork ℕ where
  cond x y := if x + 1 = y ∨ y + 1 = x then 2 ^ (max x y).choose 2 else 0
  symm x y := by simp only [or_comm, max_comm]
  nonneg x y := by split_ifs <;> positivity

/-- The conductances of the network. -/
@[simp]
theorem pathNetwork_cond (x y : ℕ) :
    pathNetwork.cond x y = if x + 1 = y ∨ y + 1 = x then 2 ^ (max x y).choose 2 else 0 := (rfl)

/-- Two vertices of the network are adjacent exactly when they are consecutive. -/
theorem pathNetwork_adj {x y : ℕ} : pathNetwork.graph.Adj x y ↔ x + 1 = y ∨ y + 1 = x := by
  rw [ElectricalNetwork.graph_adj, pathNetwork_cond]
  split_ifs with h
  · simp only [h, iff_true]
    exact ⟨by omega, by positivity⟩
  · simp [h]

/-- The graph of the network is the infinite path `0 - 1 - 2 - ⋯`. -/
theorem graph_pathNetwork : pathNetwork.graph = SimpleGraph.hasse ℕ := by
  ext x y
  rw [pathNetwork_adj, SimpleGraph.hasse_adj, Nat.covBy_iff_add_one_eq, Nat.covBy_iff_add_one_eq]

/-- Every vertex of the network has finitely many neighbours. -/
theorem isLocallyFiniteNetwork_pathNetwork : pathNetwork.IsLocallyFiniteNetwork :=
  (ElectricalNetwork.isLocallyFiniteNetwork_def _).2 fun x =>
    (Set.finite_Iic (x + 1)).subset fun y hy => by
      by_contra h
      rw [Set.mem_Iic] at h
      exact hy (by rw [pathNetwork_cond, ite_eq_right (by omega)])

/-- Every vertex of the network has positive weight. -/
theorem weight_pathNetwork_pos (k : ℕ) : 0 < pathNetwork.weight k :=
  pathNetwork.weight_pos_of_adj (pathNetwork_adj.2 (.inl rfl))
    ((ElectricalNetwork.isLocallyFiniteNetwork_def _).1 isLocallyFiniteNetwork_pathNetwork k)

/-- The two edges at `k + 1` have total conductance `2 ^ ((k + 1).choose 2) * (1 + 2 ^ (k + 1))`. -/
theorem weight_pathNetwork_add_one (k : ℕ) :
    pathNetwork.weight (k + 1) = 2 ^ (k + 1).choose 2 * (1 + 2 ^ (k + 1)) := by
  have hsupp : Function.support (pathNetwork.cond (k + 1)) ⊆ ({k, k + 2} : Finset ℕ) := by
    intro y hy
    by_contra h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at h
    exact hy (by rw [pathNetwork_cond, ite_eq_right (by omega)])
  have hchoose : (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := by
    rw [Nat.choose_succ_succ' (k + 1) 1, Nat.choose_one_right, add_comm]
  rw [ElectricalNetwork.weight_def, finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_pair (by omega)]
  simp [hchoose, pow_add, mul_add]

/-- From `k + 1` the walk steps back with probability `1 / (1 + 2 ^ (k + 1))`. -/
theorem walk_pathNetwork_apply_singleton_back (k : ℕ) :
    pathNetwork.walk (k + 1) {k} = (1 + 2 ^ (k + 1))⁻¹ := by
  have h : (0 : ℝ) < 1 + 2 ^ (k + 1) := by positivity
  rw [ElectricalNetwork.walk_apply_singleton _ (weight_pathNetwork_pos _),
    weight_pathNetwork_add_one, pathNetwork_cond, ite_eq_left (.inr rfl),
    max_eq_left k.le_succ, div_mul_cancel_left₀ (by positivity), ENNReal.ofReal_inv_of_pos h,
    ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_pow zero_le_two]
  simp

/-- The walk steps from `x` to `y` with positive probability exactly when `x` and `y` are
consecutive. -/
theorem walk_pathNetwork_apply_singleton_ne_zero_iff {x y : ℕ} :
    pathNetwork.walk x {y} ≠ 0 ↔ x + 1 = y ∨ y + 1 = x := by
  rw [ElectricalNetwork.walk_apply_singleton _ (weight_pathNetwork_pos _),
    ENNReal.ofReal_ne_zero_iff, div_pos_iff_of_pos_right (weight_pathNetwork_pos _),
    pathNetwork_cond]
  split_ifs with h <;> simp [h]

/-- The walk never stays put; in particular it is not lazy. -/
theorem walk_pathNetwork_apply_singleton_self (k : ℕ) : pathNetwork.walk k {k} = 0 := by
  by_contra h
  have := walk_pathNetwork_apply_singleton_ne_zero_iff.1 h
  omega

/-- The probability of not stepping forward from `k` is at most `2 ^ (-k)`. -/
theorem walk_pathNetwork_apply_compl_singleton_add_one_le (k : ℕ) :
    pathNetwork.walk k {k + 1}ᶜ ≤ 2⁻¹ ^ k := by
  cases k with
  | zero => simpa using prob_le_one
  | succ k =>
    -- The step that is not forward is the step back, up to an event of probability `0`.
    have hae : ∀ᵐ y ∂pathNetwork.walk (k + 1), y ∈ ({k + 2} : Set ℕ)ᶜ → y ∈ ({k} : Set ℕ) := by
      refine ae_iff_of_countable.2 fun y hy hy₂ => ?_
      have := walk_pathNetwork_apply_singleton_ne_zero_iff.1 hy
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hy₂
      rw [Set.mem_singleton_iff]
      omega
    have hsub := measure_mono_ae hae
    rw [walk_pathNetwork_apply_singleton_back] at hsub
    exact hsub.trans (by rw [← ENNReal.inv_pow]; exact ENNReal.inv_le_inv.2 le_add_self)

/-- **The walk is irreducible.** -/
theorem isIrreducible_count_walk_pathNetwork :
    Kernel.IsIrreducible Measure.count pathNetwork.walk :=
  isLocallyFiniteNetwork_pathNetwork.isIrreducible_walk
    (graph_pathNetwork ▸ SimpleGraph.preconnected_hasse_of_succOrder ℕ)

/-! ### Invariant events are trivial -/

/-- Every harmonic function of the walk is constant, whether or not it is bounded. -/
theorem eq_apply_zero_of_isHarmonic_walk_pathNetwork {u : ℕ → ℝ}
    (hu : pathNetwork.walk.IsHarmonic u) (k : ℕ) : u k = u 0 := by
  -- If `u` takes the same value at `k` and at the vertex below, if any, then the mean value
  -- property at `k` gives `u (k + 1) = u k`.
  have hnext (k : ℕ) (h : ∀ j, j + 1 = k → u j = u k) : u (k + 1) = u k := by
    have hae : u =ᵐ[pathNetwork.walk k]
        fun y => u k + ({k + 1} : Set ℕ).indicator (fun _ => u (k + 1) - u k) y := by
      refine ae_iff_of_countable.2 fun y hy => ?_
      rcases walk_pathNetwork_apply_singleton_ne_zero_iff.1 hy with rfl | hy'
      · simp
      · simp [h y hy', show y ≠ k + 1 by omega]
    have hmean := Kernel.isHarmonic_iff.1 hu k
    rw [integral_congr_ae hae, integral_add (integrable_const _)
      ((integrable_const _).indicator (measurableSet_singleton _)), integral_const,
      integral_indicator_const _ (measurableSet_singleton _), probReal_univ, one_smul,
      left_eq_add, smul_eq_mul, mul_eq_zero, sub_eq_zero] at hmean
    exact hmean.resolve_left ((measureReal_ne_zero_iff (by finiteness)).2
      (walk_pathNetwork_apply_singleton_ne_zero_iff.2 (.inl rfl)))
  have hconst (k : ℕ) : u (k + 1) = u k := by
    induction k with
    | zero => exact hnext 0 (by omega)
    | succ k ih => exact hnext (k + 1) fun j hj => by rw [ih, Nat.succ_injective hj]
  induction k with
  | zero => rfl
  | succ k ih => rw [hconst, ih]

/-- **The chain has the Liouville property.** -/
theorem hasLiouvilleProperty_walk_pathNetwork : pathNetwork.walk.HasLiouvilleProperty :=
  Kernel.hasLiouvilleProperty_iff.2 fun _ _ _ hu x y =>
    (eq_apply_zero_of_isHarmonic_walk_pathNetwork hu x).trans
    (eq_apply_zero_of_isHarmonic_walk_pathNetwork hu y).symm

/-- **The shift-invariant σ-algebra is trivial.** For every initial probability measure, every
shift-invariant event has probability `0` or `1`. -/
theorem markovChainLaw_walk_pathNetwork_eq_zero_or_one (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {A : Set (ℕ → ℕ)} (hA : MeasurableSet[MeasurableSpace.invariants (shift ℕ)] A) :
    markovChainLaw ν pathNetwork.walk A = 0 ∨ markovChainLaw ν pathNetwork.walk A = 1 :=
  Kernel.invariants_trivial_of_hasLiouvilleProperty hasLiouvilleProperty_walk_pathNetwork ν hA

/-! ### Tail events of intermediate probability -/

/-- The event that the lag `n - x n` of the path behind the path `0, 1, 2, …` has upper limit
`2 * m`. The subtraction is truncated, which makes no difference for nearest-neighbour paths
started at `0`, as these satisfy `x n ≤ n`. -/
def limsupLagEqTwoMul (m : ℕ) : Set (ℕ → ℕ) :=
  {x | limsup (fun n => ((n - x n : ℕ) : ℕ∞)) atTop = 2 * m}

/-- Membership in `limsupLagEqTwoMul m`. -/
theorem mem_limsupLagEqTwoMul_iff {m : ℕ} {x : ℕ → ℕ} :
    x ∈ limsupLagEqTwoMul m ↔ limsup (fun n => ((n - x n : ℕ) : ℕ∞)) atTop = 2 * m := Iff.rfl

/-- The events `limsupLagEqTwoMul m` are tail events. -/
theorem measurableSet_pathTail_limsupLagEqTwoMul (m : ℕ) :
    MeasurableSet[pathTail ℕ] (limsupLagEqTwoMul m) := by
  rw [pathTail_eq_tailProcess, tailProcess_eq_iInf_tailFamily, MeasurableSpace.measurableSet_iInf]
  intro r
  have hset : limsupLagEqTwoMul m =
      (fun x : ℕ → ℕ => limsup (fun n => ((n + r - x (n + r) : ℕ) : ℕ∞)) atTop) ⁻¹'
        {(2 * m : ℕ∞)} := by
    ext x
    rw [mem_limsupLagEqTwoMul_iff, ← limsup_nat_add _ r]
    rfl
  rw [hset]
  refine Measurable.limsup (fun n => ?_) (measurableSet_singleton _)
  exact (measurable_from_nat (f := fun y : ℕ => ((n + r - y : ℕ) : ℕ∞))).comp
    (measurable_tailFamily_of_le (X := fun k (x : ℕ → ℕ) => x k) (Nat.le_add_left r n))

/-- Distinct values of the upper limit give disjoint events. -/
theorem disjoint_limsupLagEqTwoMul {m m' : ℕ} (h : m ≠ m') :
    Disjoint (limsupLagEqTwoMul m) (limsupLagEqTwoMul m') := by
  refine Set.disjoint_left.2 fun x hx hx' => h ?_
  have h2 : (2 * m : ℕ∞) = 2 * m' := (mem_limsupLagEqTwoMul_iff.1 hx).symm.trans hx'
  have h3 : 2 * m = 2 * m' := by exact_mod_cast h2
  omega

/-- The path that oscillates `m` times between `0` and `1` and then moves up forever. -/
private def oscillate (m n : ℕ) : ℕ := if n < 2 * m then n % 2 else n - 2 * m

private theorem oscillate_mem_limsupLagEqTwoMul (m : ℕ) : oscillate m ∈ limsupLagEqTwoMul m := by
  have h : (fun n => ((n - oscillate m n : ℕ) : ℕ∞)) =ᶠ[atTop] fun _ => 2 * m := by
    filter_upwards [eventually_ge_atTop (2 * m)] with n hn
    have : n - oscillate m n = 2 * m := by simp only [oscillate]; split_ifs <;> omega
    rw [this]
    push_cast
    rfl
  rw [mem_limsupLagEqTwoMul_iff, limsup_congr h, limsup_const]

/-- Every step of the oscillating path is a possible step of the chain. -/
private theorem walk_pathNetwork_oscillate_ne_zero (m n : ℕ) :
    pathNetwork.walk (oscillate m n) {oscillate m (n + 1)} ≠ 0 := by
  refine walk_pathNetwork_apply_singleton_ne_zero_iff.2 ?_
  simp only [oscillate]
  split_ifs <;> omega

/-- The probabilities of leaving the oscillating path are summable. -/
private theorem tsum_walk_pathNetwork_oscillate_compl_ne_top (m : ℕ) :
    ∑' n, pathNetwork.walk (oscillate m n) {oscillate m (n + 1)}ᶜ ≠ ∞ := by
  have hle (n : ℕ) : pathNetwork.walk (oscillate m n) {oscillate m (n + 1)}ᶜ ≤
      2 ^ (2 * m) * 2⁻¹ ^ n := by
    rcases lt_or_ge n (2 * m) with hn | hn
    · -- During the oscillations the bound is at least `1`.
      refine prob_le_one.trans ?_
      rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp) (by simp),
        one_mul]
      exact pow_le_pow_right₀ one_le_two hn.le
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have h₀ : oscillate m (2 * m + k) = k := by simp [oscillate]
      have h₁ : oscillate m (2 * m + k + 1) = k + 1 := by simp only [oscillate]; split_ifs <;> omega
      rw [h₀, h₁, pow_add, ← mul_assoc, ← mul_pow,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
      exact walk_pathNetwork_apply_compl_singleton_add_one_le k
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  finiteness

/-- **Every value `2 * m` of the upper limit of the lag has positive probability** for the chain
started at `0`. -/
theorem markovChainLaw_limsupLagEqTwoMul_ne_zero (m : ℕ) :
    markovChainLaw (Measure.dirac 0) pathNetwork.walk (limsupLagEqTwoMul m) ≠ 0 := by
  refine fun h => Measure.markovChainLaw_singleton_ne_zero (a := oscillate m) ?_
    (walk_pathNetwork_oscillate_ne_zero m) (tsum_walk_pathNetwork_oscillate_compl_ne_top m)
    (measure_mono_null (Set.singleton_subset_iff.2 (oscillate_mem_limsupLagEqTwoMul m)) h)
  have : oscillate m 0 = 0 := by simp [oscillate]
  simp [this]

/-- **No value `2 * m` of the upper limit of the lag is almost sure** for the chain started
at `0`. -/
theorem markovChainLaw_limsupLagEqTwoMul_ne_one (m : ℕ) :
    markovChainLaw (Measure.dirac 0) pathNetwork.walk (limsupLagEqTwoMul m) ≠ 1 := by
  intro h
  have hm : MeasurableSet (limsupLagEqTwoMul m) :=
    (pathTail_eq_tailProcess.trans_le
      (tailProcess_le_ambient 0 fun k _ => measurable_pi_apply k)) _
      (measurableSet_pathTail_limsupLagEqTwoMul m)
  exact markovChainLaw_limsupLagEqTwoMul_ne_zero (m + 1) (measure_mono_null
    (disjoint_limsupLagEqTwoMul (Nat.succ_ne_self m)).subset_compl_right
    ((prob_compl_eq_zero_iff hm).2 h))

/-- **Laziness cannot be dropped from the comparison of tail and invariant events.** For the chain
started at `0`, no shift-invariant event agrees almost surely with the tail event
`limsupLagEqTwoMul m`. -/
theorem not_exists_measurableSet_invariants_ae_eq_limsupLagEqTwoMul (m : ℕ) :
    ¬ ∃ B, MeasurableSet[MeasurableSpace.invariants (shift ℕ)] B ∧
      limsupLagEqTwoMul m =ᵐ[markovChainLaw (Measure.dirac 0) pathNetwork.walk] B := by
  rintro ⟨B, hB, hAB⟩
  rcases markovChainLaw_walk_pathNetwork_eq_zero_or_one (Measure.dirac 0) hB with h | h
  · exact markovChainLaw_limsupLagEqTwoMul_ne_zero m ((measure_congr hAB).trans h)
  · exact markovChainLaw_limsupLagEqTwoMul_ne_one m ((measure_congr hAB).trans h)

end TauCeti.Examples.TailInvariants
