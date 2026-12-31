/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EffectiveResistance
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Probability.MarkovChain.HitBefore

/-!
# Hitting probabilities of the random walk of a network

For sets `A` and `B` of vertices of a finite electrical network, `N.hitBefore A B x` is the
probability `P_x(τ_A < τ_B)` that the random walk started at `x` enters `A` strictly before it
enters `B`, where entrance times count time zero and an event `τ_A < τ_B` fails when neither set
is ever entered. This is the function through which voltages describe the walk: it equals `1` on
`A \ B` and `0` on `B`, and it is harmonic at every vertex outside `A ∪ B`,
`∑ y, c x y * (h y - h x) = 0`. On a connected network with `A`, `B` nonempty and disjoint, it is
therefore the solution of the discrete Dirichlet problem with these boundary values, which is how
hitting probabilities are expressed through voltages and effective resistance.

Harmonicity is first-step analysis
(`TauCeti.Probability.markovChainLaw_dirac_hittingAfter_lt_of_notMem`): from a vertex `x` of
positive weight outside `A ∪ B`, the walk steps to `y` with probability `c x y / c x` and the
event is decided by the walk from `y`, so `h x = ∑ y, (c x y / c x) * h y`. At a vertex of weight
zero every conductance vanishes and there is nothing to prove. No connectivity is assumed.

For two vertices `a ≠ z` of a preconnected network, uniqueness of the harmonic extension then
identifies hitting probabilities with voltages: if `v` is the voltage of a unit current from `a` to
`z`, then `P_x(τ_a < τ_z) = v x / R(a ↔ z)` and `P_x(τ_z < τ_a) = 1 - v x / R(a ↔ z)`. The same
uniqueness shows that for disjoint `A` and `B` the walk from a vertex `x` from which `A ∪ B` is
reachable enters `A ∪ B` almost surely: `P_x(τ_A < τ_B) + P_x(τ_B < τ_A) = 1`, since both sides
are harmonic off `A ∪ B` and equal `1` on it. On a component that does not meet `A ∪ B` the
hitting probability is harmonic everywhere, hence constant.

## Main definitions

* `TauCeti.ElectricalNetwork.hitBefore`: the probability `P_x(τ_A < τ_B)`.

## Main results

* `TauCeti.ElectricalNetwork.hitBefore_eq_one_of_mem_of_notMem` and
  `TauCeti.ElectricalNetwork.hitBefore_eq_zero_of_mem`: the boundary values `1` on `A \ B` and
  `0` on `B`.
* `TauCeti.ElectricalNetwork.hitBefore_eq_sum`: the mean-value property at a vertex of positive
  weight outside `A ∪ B`.
* `TauCeti.ElectricalNetwork.sum_cond_mul_hitBefore_sub_eq_zero` and
  `TauCeti.ElectricalNetwork.harmonicAt_hitBefore`: harmonicity outside `A ∪ B`.
* `TauCeti.ElectricalNetwork.harmonicAt_ite_hitBefore`: the hitting probability stays harmonic
  outside `A ∪ B` when it is replaced by `1` outside a set that borders only on `A`.
* `TauCeti.ElectricalNetwork.hitBefore_eq_of_harmonicAt`: the hitting probability is the only
  potential equal to `1` on `A \ B`, to `0` on `B` and harmonic outside `A ∪ B`, if every vertex can
  reach `A ∪ B`; `TauCeti.ElectricalNetwork.eqOn_hitBefore` is the agreement on `A ∪ B`.
* `TauCeti.ElectricalNetwork.hitBefore_singleton_eq_voltage_div`: on a preconnected network,
  `P_x(τ_a < τ_z) = v x / R(a ↔ z)`; both sides vanish when `a = z`.
* `TauCeti.ElectricalNetwork.hitBefore_singleton_eq_one_sub_voltage_div`: on a preconnected
  network with `a ≠ z`, `P_x(τ_z < τ_a) = 1 - v x / R(a ↔ z)`.
* `TauCeti.ElectricalNetwork.hitBefore_add_hitBefore`: for disjoint `A` and `B`, the walk from a
  vertex from which `A ∪ B` is reachable enters `A ∪ B` almost surely.
* `TauCeti.ElectricalNetwork.hitBefore_eq_of_reachable`: on a component that does not meet
  `A ∪ B` the hitting probability is constant.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Proposition 9.1 and its proof, (9.3)–(9.4).
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §2.1, (2.2).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti

namespace ElectricalNetwork

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  (N : ElectricalNetwork V)

/-- The probability `P_x(τ_A < τ_B)` that the random walk of the network started at `x` enters
`A` strictly before it enters `B`. Entrance times count time zero, and the event fails when the
walk enters neither set. -/
noncomputable def hitBefore (A B : Set V) (x : V) : ℝ :=
  (markovChainLaw (Measure.dirac x) N.walk).real
    {ω | Function.hittingAfter ω A 0 < Function.hittingAfter ω B 0}

/-- `hitBefore A B x` is the real probability, under the walk started at `x`, of entering `A`
strictly before `B`. -/
theorem hitBefore_def (A B : Set V) (x : V) :
    N.hitBefore A B x = (markovChainLaw (Measure.dirac x) N.walk).real
      {ω | Function.hittingAfter ω A 0 < Function.hittingAfter ω B 0} := (rfl)

variable {N}

/-- A walk cannot enter a subset of `B` strictly before it enters `B`. -/
theorem hitBefore_eq_zero_of_subset {A B : Set V} (h : A ⊆ B) : N.hitBefore A B = 0 := by
  ext x
  simp [hitBefore_def, (Function.hittingAfter_set_antitone _ 0 h).not_gt]

/-- A walk cannot enter a set strictly before it enters the same set. -/
@[simp]
theorem hitBefore_self (A : Set V) : N.hitBefore A A = 0 :=
  hitBefore_eq_zero_of_subset Set.Subset.rfl

/-- Enlarging the set `A` can only increase the probability of entering `A` strictly
before `B`. -/
theorem hitBefore_mono_left {A A' : Set V} (h : A ⊆ A') (B : Set V) (x : V) :
    N.hitBefore A B x ≤ N.hitBefore A' B x := by
  rw [hitBefore_def, hitBefore_def]
  exact measureReal_mono fun ω hω =>
    (Function.hittingAfter_set_antitone ω 0 h).trans_lt hω

/-- Hitting probabilities are nonnegative. -/
theorem hitBefore_nonneg (A B : Set V) (x : V) : 0 ≤ N.hitBefore A B x :=
  measureReal_nonneg

/-- Hitting probabilities are at most one. -/
theorem hitBefore_le_one (A B : Set V) (x : V) : N.hitBefore A B x ≤ 1 :=
  measureReal_le_one

variable {A B : Set V} {x : V}

/-- Started in `A` outside `B`, the walk enters `A` strictly before `B`. -/
@[simp]
theorem hitBefore_eq_one_of_mem_of_notMem (hxA : x ∈ A) (hxB : x ∉ B) :
    N.hitBefore A B x = 1 := by
  rw [hitBefore_def, measureReal_def,
    markovChainLaw_dirac_hittingAfter_lt_eq_one_of_mem_of_notMem hxA hxB, ENNReal.toReal_one]

/-- For disjoint `A` and `B`, started in `A` the walk enters `A` strictly before `B`. -/
theorem hitBefore_eq_one_of_mem_of_disjoint (hAB : Disjoint A B) (hxA : x ∈ A) :
    N.hitBefore A B x = 1 :=
  hitBefore_eq_one_of_mem_of_notMem hxA (Set.disjoint_left.1 hAB hxA)

/-- Started in `B`, the walk does not enter `A` strictly before `B`. -/
@[simp]
theorem hitBefore_eq_zero_of_mem (hxB : x ∈ B) : N.hitBefore A B x = 0 := by
  rw [hitBefore_def, measureReal_def, markovChainLaw_dirac_hittingAfter_lt_eq_zero_of_mem hxB,
    ENNReal.toReal_zero]

/-- **The mean-value property of hitting probabilities.** At a vertex `x` of positive weight
outside `A` and `B`, the probability of entering `A` strictly before `B` is its average over one
step of the walk, `h x = ∑ y, (c x y / c x) * h y`. -/
theorem hitBefore_eq_sum (hx : 0 < N.weight x) (hxA : x ∉ A) (hxB : x ∉ B) :
    N.hitBefore A B x = ∑ y, N.cond x y / N.weight x * N.hitBefore A B y := by
  simp_rw [hitBefore_def, measureReal_def]
  rw [markovChainLaw_dirac_hittingAfter_lt_of_notMem A.toFinite.measurableSet
    B.toFinite.measurableSet hxA hxB, lintegral_fintype,
    ENNReal.toReal_sum fun y _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ENNReal.toReal_mul, N.toReal_walk_apply_singleton hx, mul_comm]

/-- **Hitting probabilities are harmonic** off the two sets: at every vertex `x` outside `A` and
`B`, `∑ y, c x y * (h y - h x) = 0` for `h = N.hitBefore A B`. No connectivity is assumed. -/
theorem sum_cond_mul_hitBefore_sub_eq_zero (hxA : x ∉ A) (hxB : x ∉ B) :
    ∑ y, N.cond x y * (N.hitBefore A B y - N.hitBefore A B x) = 0 := by
  rcases (N.weight_nonneg x).lt_or_eq with hx | hx
  · simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← N.weight_eq_sum]
    rw [hitBefore_eq_sum hx hxA hxB, Finset.mul_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun y _ => ?_
    field_simp
  · simp [N.weight_eq_zero_iff.1 hx.symm]

/-- **Hitting probabilities are harmonic** off the two sets, in the sense of
`TauCeti.ElectricalNetwork.HarmonicAt`. No connectivity is assumed. -/
theorem harmonicAt_hitBefore (hxA : x ∉ A) (hxB : x ∉ B) : N.HarmonicAt (N.hitBefore A B) x :=
  N.harmonicAt_def.2 (sum_cond_mul_hitBefore_sub_eq_zero hxA hxB)

/-- **Hitting probabilities are harmonic** at every vertex outside `A ∪ B`. -/
theorem harmonicAt_hitBefore_of_notMem_union (hx : x ∉ A ∪ B) :
    N.HarmonicAt (N.hitBefore A B) x := by
  rw [Set.mem_union, not_or] at hx
  exact harmonicAt_hitBefore hx.1 hx.2

/-- **Cutting off a hitting probability.** Suppose that a set `S` of vertices containing `A ∩ B`
borders only on vertices of `A`. The potential equal to `P_·(τ_A < τ_B)` on `S` and to `1` outside
`S` is harmonic at every vertex outside `A` and `B`. No connectivity is assumed. -/
theorem harmonicAt_ite_hitBefore {S : Set V} [DecidablePred (· ∈ S)] (hAB : A ∩ B ⊆ S)
    (hS : ∀ u ∈ S, ∀ v ∉ S, v ∉ A → N.cond u v = 0) (hxA : x ∉ A) (hxB : x ∉ B) :
    N.HarmonicAt (fun u => if u ∈ S then N.hitBefore A B u else 1) x := by
  rw [harmonicAt_def]
  by_cases hxS : x ∈ S
  · refine (Finset.sum_congr rfl fun u _ => ?_).trans
      (sum_cond_mul_hitBefore_sub_eq_zero (N := N) hxA hxB)
    by_cases huS : u ∈ S
    · simp [hxS, huS]
    by_cases huA : u ∈ A
    · have huB : u ∉ B := fun huB => huS (hAB ⟨huA, huB⟩)
      simp [hxS, huS, hitBefore_eq_one_of_mem_of_notMem (N := N) huA huB]
    · simp [hS x hxS u huS huA]
  · refine Finset.sum_eq_zero fun u _ => ?_
    by_cases huS : u ∈ S
    · simp [N.symm x u, hS u huS x hxS hxA]
    · simp [hxS, huS]

/-- A potential equal to `1` on `A \ B` and to `0` on `B` agrees with the hitting probability
`P_·(τ_A < τ_B)` on `A ∪ B`. -/
theorem eqOn_hitBefore {f : V → ℝ} (hfA : ∀ v ∈ A, v ∉ B → f v = 1) (hfB : ∀ v ∈ B, f v = 0) :
    Set.EqOn f (N.hitBefore A B) (A ∪ B) := by
  intro v hv
  by_cases hvB : v ∈ B
  · rw [hfB v hvB, hitBefore_eq_zero_of_mem hvB]
  · have hvA := hv.resolve_right hvB
    rw [hfA v hvA hvB, hitBefore_eq_one_of_mem_of_notMem hvA hvB]

/-- **Hitting probabilities solve the Dirichlet problem.** If every vertex can reach `A ∪ B`, a
potential equal to `1` on `A \ B`, to `0` on `B` and harmonic outside `A ∪ B` is
`P_·(τ_A < τ_B)`. -/
theorem hitBefore_eq_of_harmonicAt (hAB : ∀ v, ∃ b ∈ A ∪ B, N.graph.Reachable v b) {f : V → ℝ}
    (hfA : ∀ v ∈ A, v ∉ B → f v = 1) (hfB : ∀ v ∈ B, f v = 0)
    (hf : ∀ v ∉ A ∪ B, N.HarmonicAt f v) : N.hitBefore A B = f :=
  N.eq_of_eqOn_of_harmonicAt (eqOn_hitBefore hfA hfB).symm
    (fun _ hv => harmonicAt_hitBefore_of_notMem_union hv) hf hAB

variable {a z : V}

section Voltage

variable [DecidableEq V]

/-- **Hitting probabilities are normalized voltages.** On a preconnected network, the probability
that the walk started at `x` reaches `a` before `z` is `v x / R(a ↔ z)`, where `v` is the voltage
of a unit current from `a` to `z`. For `a = z` both sides vanish. -/
theorem hitBefore_singleton_eq_voltage_div (hN : N.graph.Preconnected) (x : V) :
    N.hitBefore {a} {z} x = N.voltage a z x / N.effResistance a z := by
  rcases eq_or_ne a z with rfl | ha
  · simp
  have hW (y : V) (hy : y ∉ ({a, z} : Set V)) : N.HarmonicAt (N.hitBefore {a} {z}) y := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
    exact harmonicAt_hitBefore (Set.mem_singleton_iff.not.2 hy.1)
      (Set.mem_singleton_iff.not.2 hy.2)
  rw [N.apply_eq_add_div_effResistance_mul_voltage hN hW x,
    hitBefore_eq_one_of_mem_of_notMem (Set.mem_singleton a) (Set.mem_singleton_iff.not.2 ha),
    hitBefore_eq_zero_of_mem (Set.mem_singleton z)]
  ring

/-- On a preconnected network with `a ≠ z`, the probability that the walk started at `x` reaches
`z` before `a` is `1 - v x / R(a ↔ z)`, where `v` is the voltage of a unit current from `a` to
`z`. -/
theorem hitBefore_singleton_eq_one_sub_voltage_div (hN : N.graph.Preconnected) (ha : a ≠ z)
    (x : V) :
    N.hitBefore {z} {a} x = 1 - N.voltage a z x / N.effResistance a z := by
  have hW (y : V) (hy : y ∉ ({a, z} : Set V)) : N.HarmonicAt (N.hitBefore {z} {a}) y := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
    exact harmonicAt_hitBefore (Set.mem_singleton_iff.not.2 hy.2)
      (Set.mem_singleton_iff.not.2 hy.1)
  rw [N.apply_eq_add_div_effResistance_mul_voltage hN hW x,
    hitBefore_eq_one_of_mem_of_notMem (Set.mem_singleton z)
      (Set.mem_singleton_iff.not.2 ha.symm),
    hitBefore_eq_zero_of_mem (Set.mem_singleton a)]
  ring

end Voltage

/-- **Complementary hitting probabilities.** For disjoint sets `A` and `B` and a vertex `x` from
which `A ∪ B` is reachable, the walk from `x` enters `A ∪ B` almost surely: the probabilities
`P_x(τ_A < τ_B)` and `P_x(τ_B < τ_A)` of entering `A` first and of entering `B` first add up to
`1`. On a preconnected network this holds at every vertex as soon as `A ∪ B` is nonempty. -/
theorem hitBefore_add_hitBefore (hAB : Disjoint A B)
    (hx : ∃ b ∈ A ∪ B, N.graph.Reachable x b) : N.hitBefore A B x + N.hitBefore B A x = 1 := by
  -- Both `h_{A,B} + h_{B,A}` and the constant `1` are harmonic off `A ∪ B` and equal `1` on it.
  refine N.apply_eq_of_eqOn_of_harmonicAt (B := A ∪ B) (f := N.hitBefore A B + N.hitBefore B A)
    (g := fun _ => 1) x hx ?_ (fun v _ hv => ?_) (fun v _ _ => N.harmonicAt_const 1 v)
  · rintro v ⟨hv | hv, -⟩
    · simp [hv, Set.disjoint_left.1 hAB hv]
    · simp [hv, Set.disjoint_right.1 hAB hv]
  · exact (harmonicAt_hitBefore_of_notMem_union hv).add
      (harmonicAt_hitBefore_of_notMem_union (Set.union_comm A B ▸ hv))

/-- If no vertex of `A ∪ B` is reachable from `x`, the hitting probability `P_·(τ_A < τ_B)` is
constant on the connected component of `x`: it is harmonic on that component, which has no
boundary. -/
theorem hitBefore_eq_of_reachable (hx : ∀ b ∈ A ∪ B, ¬N.graph.Reachable x b) {y : V}
    (hxy : N.graph.Reachable x y) : N.hitBefore A B y = N.hitBefore A B x := by
  refine N.apply_eq_of_eqOn_of_harmonicAt (B := {x}) (g := fun _ => N.hitBefore A B x) y
    ⟨x, rfl, hxy.symm⟩ (fun v hv => by rw [Set.mem_singleton_iff.1 hv.1]) (fun v hyv _ => ?_)
    (fun v _ _ => N.harmonicAt_const _ v)
  exact harmonicAt_hitBefore_of_notMem_union fun hv => hx v hv (hxy.trans hyv)

end ElectricalNetwork

end TauCeti
