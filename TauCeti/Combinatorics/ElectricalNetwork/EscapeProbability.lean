/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.HitBefore
public import TauCeti.Combinatorics.ElectricalNetwork.ResistanceMetric

/-!
# Escape probabilities

For sets `A` and `B` of vertices of a finite electrical network and a vertex `x`,
`N.escapeProb A B x` is the probability `P_x(τ_B < τ_A⁺)` that the random walk started at `x`
enters `B` strictly before it returns to `A`. Here `τ_B` is the first entrance time of `B`,
counting time zero, and `τ_A⁺` is the first time at least `1` at which the walk is in `A`; the
event fails when the walk never enters `B`. For `x ∈ A` outside `B` this is the probability that
the walk reaches `B` before it comes back to `A`, and at a vertex of `B` it is `1`. The escape
probabilities from the vertices of `A` weighted by the weights `c x` add up to the capacity
`TauCeti.ElectricalNetwork.capacity` between `A` and `B`.

The escape probability is the probabilistic face of effective resistance: on a preconnected
network with `a ≠ z` the escape probability `P_a(τ_z < τ_a⁺)` from `a` to `z` equals
`1 / (c a * R(a ↔ z))`, where `c a` is the weight of `a`. Hence the effective conductance
`1 / R(a ↔ z)` is `c a` times the probability of escaping from `a` to `z`, and Rayleigh's
monotonicity law becomes a statement about the walk: raising conductances without changing `c a`
does not decrease the escape probability from `a`.

Behind this lies first-step analysis. Off `B`, the walk first takes a step and then has to enter
`B` before `A`, so `P_x(τ_B < τ_A⁺)` is the average over one step of the hitting probability
`P_y(τ_B < τ_A)`. For `A` and `B` disjoint, the walk from a neighbour `y` of a vertex of `A` enters
`A ∪ B` almost surely, so `P_y(τ_B < τ_A) = 1 - P_y(τ_A < τ_B)`, and at a vertex `x` of `A` the
escape probability times `c x` is the current `∑ y, c x y * (h x - h y)` that the equilibrium
potential `h = P_·(τ_A < τ_B)` sends out of `x`. For two vertices the equilibrium
potential is a normalized voltage
(`TauCeti.ElectricalNetwork.hitBefore_singleton_eq_one_sub_voltage_div`), which gives the escape
probability formula.

## Main definitions

* `TauCeti.ElectricalNetwork.escapeProb`: the escape probability `P_x(τ_B < τ_A⁺)`.

## Main results

* `TauCeti.ElectricalNetwork.escapeProb_eq_sum`: first-step analysis of the escape probability,
  and `TauCeti.ElectricalNetwork.weight_mul_escapeProb`, its form with conductances.
* `TauCeti.ElectricalNetwork.sum_cond_mul_sub_hitBefore`: the escape probability from a vertex of
  `A` is the current leaving it under the equilibrium potential.
* `TauCeti.ElectricalNetwork.exists_reachable_of_escapeProb_pos`: a vertex with a positive escape
  probability to `B` can reach `B`.
* `TauCeti.ElectricalNetwork.escapeProb_eq`: on a preconnected network with `a ≠ z`,
  `P_a(τ_z < τ_a⁺) = (c a * R(a ↔ z))⁻¹`.
* `TauCeti.ElectricalNetwork.escapeProb_le_of_cond_le`: raising conductances without changing the
  weight of `a` does not decrease the escape probability from `a`.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, §9.4, Proposition 9.5, (9.12), and Corollary 9.13.
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §2.2, (2.4).
* P. G. Doyle and J. L. Snell, *Random walks and electric networks*, Carus Mathematical
  Monographs 22, Mathematical Association of America, 1984, §1.3.4.
* C. Landim, *Metastable Markov chains*, Probab. Surveys 16 (2019), 143–227, §14, (14.1) and the
  identity before (14.7).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  (N : ElectricalNetwork V)

/-- The escape probability `P_x(τ_B < τ_A⁺)` that the random walk of the network started at `x`
enters `B` strictly before it returns to `A`. The entrance time of `B` counts time zero, the return
time to `A` is the first time at least `1` in `A`, and the event fails when the walk never enters
`B`. -/
noncomputable def escapeProb (A B : Set V) (x : V) : ℝ :=
  (markovChainLaw (Measure.dirac x) N.walk).real
    {ω | Function.hittingAfter ω B 0 < Function.hittingAfter ω A 1}

/-- `escapeProb A B x` is the real probability, under the walk started at `x`, of entering `B`
strictly before returning to `A`. -/
theorem escapeProb_def (A B : Set V) (x : V) :
    N.escapeProb A B x = (markovChainLaw (Measure.dirac x) N.walk).real
      {ω | Function.hittingAfter ω B 0 < Function.hittingAfter ω A 1} :=
  (rfl)

variable {N} {A B : Set V} {x a z : V}

/-- Escape probabilities are nonnegative. -/
theorem escapeProb_nonneg (A B : Set V) (x : V) : 0 ≤ N.escapeProb A B x :=
  measureReal_nonneg

/-- Escape probabilities are at most one. -/
theorem escapeProb_le_one (A B : Set V) (x : V) : N.escapeProb A B x ≤ 1 :=
  measureReal_le_one

/-- The walk started in `B` enters `B` at time zero, strictly before it can return to `A`, so its
escape probability is `1`. -/
@[simp]
theorem escapeProb_eq_one_of_mem (hx : x ∈ B) : N.escapeProb A B x = 1 := by
  rw [escapeProb_def, measureReal_def, ENNReal.toReal_eq_one_iff,
    ← measure_univ (μ := markovChainLaw (Measure.dirac x) N.walk)]
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [markovChainLaw_dirac_ae_apply_zero N.walk x] with ω hω
  refine iff_of_true ((Function.hittingAfter_le_of_mem le_rfl (show ω 0 ∈ B by rwa [hω])).trans_lt
    (lt_of_lt_of_le ?_ (Function.start_le_hittingAfter ω A 1))) (Set.mem_univ ω)
  exact_mod_cast zero_lt_one

/-- The walk never enters the empty set, so it never escapes to it. -/
@[simp]
theorem escapeProb_empty_right (A : Set V) (x : V) : N.escapeProb A ∅ x = 0 := by
  simp [escapeProb_def, Function.hittingAfter_empty]

/-- **First-step analysis of the escape probability.** For `x ∉ B`, the escape probability
`P_x(τ_B < τ_A⁺)` is the probability `P_y(τ_B < τ_A)` of entering `B` before `A`, averaged over
one step of the walk from `x`. -/
theorem escapeProb_eq_sum (hx : x ∉ B) :
    N.escapeProb A B x = ∑ y, (N.walk x).real {y} * N.hitBefore B A y := by
  simp_rw [escapeProb_def, hitBefore_def, measureReal_def]
  rw [markovChainLaw_dirac_hittingAfter_lt_hittingAfter_one B.toFinite.measurableSet
    A.toFinite.measurableSet hx, lintegral_fintype,
    ENNReal.toReal_sum fun y _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun y _ => by rw [ENNReal.toReal_mul, mul_comm]

/-- **First-step analysis of the escape probability**, with conductances. For `x ∉ B`,
`c x * P_x(τ_B < τ_A⁺) = ∑ y, c x y * P_y(τ_B < τ_A)`. At a vertex of weight zero both sides
vanish. -/
theorem weight_mul_escapeProb (hx : x ∉ B) :
    N.weight x * N.escapeProb A B x = ∑ y, N.cond x y * N.hitBefore B A y := by
  rcases (N.weight_nonneg x).lt_or_eq with hw | hw
  · rw [escapeProb_eq_sum hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [measureReal_def, N.toReal_walk_apply_singleton hw]
    field_simp
  · simp [← hw, N.weight_eq_zero_iff.1 hw.symm]

/-- **The current of the equilibrium potential.** For disjoint `A` and `B`, the current
`∑ y, c x y * (h x - h y)` leaving a vertex `x ∈ A` under the equilibrium potential
`h = P_·(τ_A < τ_B)` is `c x * P_x(τ_B < τ_A⁺)`. No connectivity is assumed. -/
theorem sum_cond_mul_sub_hitBefore (hAB : Disjoint A B) (hx : x ∈ A) :
    ∑ y, N.cond x y * (N.hitBefore A B x - N.hitBefore A B y) =
      N.weight x * N.escapeProb A B x := by
  rw [weight_mul_escapeProb (Set.disjoint_left.1 hAB hx),
    hitBefore_eq_one_of_mem_of_disjoint hAB hx]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases (N.nonneg x y).eq_or_lt with hc | hc
  · simp [← hc]
  -- A vertex `y` with `c x y > 0` is `x` or a neighbour of `x ∈ A`, so it reaches `A ∪ B`.
  rw [← hitBefore_add_hitBefore hAB ⟨x, Or.inl hx, (N.reachable_of_cond_pos hc).symm⟩,
    add_sub_cancel_left]

/-- If the walk from `x` can enter `B` before it returns to `x`, then `x` can reach `B`. -/
theorem exists_reachable_of_escapeProb_pos (h : 0 < N.escapeProb {x} B x) :
    ∃ b ∈ B, N.graph.Reachable x b := by
  classical
  by_contra! hB
  have hx : x ∉ B := fun hx => hB x hx .rfl
  rcases (N.weight_nonneg x).eq_or_lt with hw | hw
  · -- At a vertex of weight zero the walk stays.
    rw [escapeProb_eq_sum hx, N.walk_apply_of_weight_eq_zero hw.symm] at h
    refine h.ne' (Finset.sum_eq_zero fun y _ => ?_)
    rcases eq_or_ne y x with rfl | hy
    · rw [hitBefore_eq_zero_of_mem rfl, mul_zero]
    · simp [measureReal_def, hy.symm]
  -- Otherwise the equilibrium potential is `1` at the neighbours of `x`, and no current leaves `x`.
  have h1 (y : V) (hxy : N.graph.Reachable x y) : N.hitBefore {x} B y = 1 := by
    refine N.apply_eq_of_eqOn_of_harmonicAt (B := {x} ∪ B) (g := fun _ => 1) y
      ⟨x, .inl rfl, hxy.symm⟩ ?_ (fun v _ hv => harmonicAt_hitBefore_of_notMem_union hv)
      fun v _ _ => N.harmonicAt_const _ _
    rintro v ⟨rfl | hv, hyv⟩
    · exact hitBefore_eq_one_of_mem_of_notMem rfl hx
    · exact absurd (hxy.trans hyv) (hB v hv)
  have hsum := sum_cond_mul_sub_hitBefore (N := N) (Set.disjoint_singleton_left.2 hx) rfl
  rw [Finset.sum_eq_zero fun y _ => ?_] at hsum
  · exact (mul_pos hw h).ne hsum
  · rcases (N.nonneg x y).eq_or_lt with hc | hc
    · rw [← hc, zero_mul]
    · rw [h1 x .rfl, h1 y (N.reachable_of_cond_pos hc), sub_self, mul_zero]

section Voltage

variable [DecidableEq V]

/-- **The escape probability formula.** On a preconnected network with `a ≠ z`, the walk started
at `a` reaches `z` before it returns to `a` with probability `1 / (c a * R(a ↔ z))`. -/
theorem escapeProb_eq (hN : N.graph.Preconnected) (ha : a ≠ z) :
    N.escapeProb {a} {z} a = (N.weight a * N.effResistance a z)⁻¹ := by
  have : Nontrivial V := ⟨a, z, ha⟩
  have hw := N.weight_pos_of_preconnected hN a
  have hR := N.effResistance_pos hN ha
  -- The unit current leaving `a`, with `v a = R(a ↔ z)`.
  have hcur := N.sum_cond_mul_voltage_sub_eq_one hN ha
  rw [← effResistance_def] at hcur
  have h : N.weight a * N.escapeProb {a} {z} a = (N.effResistance a z)⁻¹ :=
    calc N.weight a * N.escapeProb {a} {z} a
        = ∑ y, N.cond a y * (1 - N.voltage a z y / N.effResistance a z) := by
          simp_rw [weight_mul_escapeProb (Set.mem_singleton_iff.not.2 ha),
            hitBefore_singleton_eq_one_sub_voltage_div hN ha]
      _ = (N.effResistance a z)⁻¹ * ∑ y, N.cond a y * (N.effResistance a z - N.voltage a z y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          field_simp
      _ = (N.effResistance a z)⁻¹ := by rw [hcur, mul_one]
  rw [mul_inv, ← h]
  field_simp

end Voltage

/-- **Escape probabilities and Rayleigh's monotonicity law.** If `N` is preconnected, every
conductance of `N'` is at least that of `N`, and `a` has the same weight in both networks, then
the escape probability `P_a(τ_z < τ_a⁺)` from `a` to any `z` is at least as large in `N'` as in
`N`. In particular, adding an edge that is not at `a` does not decrease the escape probability
from `a`. -/
theorem escapeProb_le_of_cond_le {N N' : ElectricalNetwork V} (hN : N.graph.Preconnected)
    (h : ∀ x y, N.cond x y ≤ N'.cond x y) (hw : N.weight a = N'.weight a) (z : V) :
    N.escapeProb {a} {z} a ≤ N'.escapeProb {a} {z} a := by
  classical
  rcases eq_or_ne a z with rfl | ha
  · simp
  have : Nontrivial V := ⟨a, z, ha⟩
  have hN' := hN.mono (graph_le_of_cond_le h)
  rw [N.escapeProb_eq hN ha, N'.escapeProb_eq hN' ha, ← hw]
  exact inv_anti₀ (mul_pos (N.weight_pos_of_preconnected hN a) (N'.effResistance_pos hN' ha))
    (mul_le_mul_of_nonneg_left (effResistance_le_of_cond_le hN h a z) (N.weight_nonneg a))

end TauCeti.ElectricalNetwork
