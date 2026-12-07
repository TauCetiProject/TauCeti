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

For vertices `a` and `z` of a finite electrical network, `N.escapeProb a z` is the probability
`P_a(τ_z < τ_a⁺)` that the random walk started at `a` reaches `z` before it returns to `a`. Here
`τ_z` is the first entrance time of `z`, counting time zero, and `τ_a⁺` is the first return time
to `a`, which is at least `1`; the event fails when the walk never reaches `z`.

The escape probability is the probabilistic face of effective resistance: on a preconnected
network with `a ≠ z` it equals `1 / (c a * R(a ↔ z))`, where `c a` is the weight of `a`. Hence the
effective conductance `1 / R(a ↔ z)` is `c a` times the probability of escaping from `a` to `z`,
and Rayleigh's monotonicity law becomes a statement about the walk: raising conductances without
changing `c a` does not decrease the escape probability from `a`.

Behind this lies the identification of hitting probabilities with voltages. For the voltage `v`
of a unit current from `a` to `z`, the function `x ↦ P_x(τ_a < τ_z)` is harmonic off `{a, z}`
with values `1` at `a` and `0` at `z`, so by uniqueness of the harmonic extension it is
`v x / R(a ↔ z)`. In particular the walk reaches `{a, z}` almost surely. First-step analysis at
`a` then expresses the escape probability through the current `∑ y, c a y * (v a - v y) = 1`
leaving `a`.

## Main definitions

* `TauCeti.ElectricalNetwork.escapeProb`: the escape probability `P_a(τ_z < τ_a⁺)`.

## Main results

* `TauCeti.ElectricalNetwork.hitBefore_singleton_eq_voltage_div` and
  `TauCeti.ElectricalNetwork.hitBefore_singleton_eq_one_sub_voltage_div`: on a preconnected
  network, `P_x(τ_a < τ_z) = v x / R(a ↔ z)` and `P_x(τ_z < τ_a) = 1 - v x / R(a ↔ z)`.
* `TauCeti.ElectricalNetwork.escapeProb_eq_sum`: first-step analysis of the escape probability.
* `TauCeti.ElectricalNetwork.escapeProb_eq`: on a preconnected network with `a ≠ z`,
  `P_a(τ_z < τ_a⁺) = (c a * R(a ↔ z))⁻¹`.
* `TauCeti.ElectricalNetwork.escapeProb_le_of_cond_le`: raising conductances without changing the
  weight of `a` does not decrease the escape probability from `a`.
* `TauCeti.ElectricalNetwork.escapeProb_self`: the walk started at `a` reaches `a` before it
  returns there, so the formula needs `a ≠ z`.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, §9.4, Proposition 9.5, (9.12), and Corollary 9.13.
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §2.2, (2.4).
* P. G. Doyle and J. L. Snell, *Random walks and electric networks*, Carus Mathematical
  Monographs 22, Mathematical Association of America, 1984, §1.3.4.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  (N : ElectricalNetwork V)

/-- The escape probability `P_a(τ_z < τ_a⁺)` that the random walk of the network started at `a`
reaches `z` before it returns to `a`. The entrance time of `z` counts time zero, the return time
to `a` is at least `1`, and the event fails when the walk never reaches `z`. -/
noncomputable def escapeProb (a z : V) : ℝ :=
  (markovChainLaw (Measure.dirac a) N.walk).real
    {ω | hittingAfter (fun n ω => ω n) {z} 0 ω < hittingAfter (fun n ω => ω n) {a} 1 ω}

/-- `escapeProb a z` is the real probability, under the walk started at `a`, of entering `z`
strictly before returning to `a`. -/
theorem escapeProb_def (a z : V) :
    N.escapeProb a z = (markovChainLaw (Measure.dirac a) N.walk).real
      {ω | hittingAfter (fun n ω => ω n) {z} 0 ω < hittingAfter (fun n ω => ω n) {a} 1 ω} :=
  (rfl)

variable {N} {a z : V}

/-- Escape probabilities are nonnegative. -/
theorem escapeProb_nonneg (a z : V) : 0 ≤ N.escapeProb a z :=
  measureReal_nonneg

/-- Escape probabilities are at most one. -/
theorem escapeProb_le_one (a z : V) : N.escapeProb a z ≤ 1 :=
  measureReal_le_one

/-- The walk started at `a` enters `a` at time zero, strictly before it returns there, so the
escape probability from `a` to itself is `1`. -/
@[simp]
theorem escapeProb_self (a : V) : N.escapeProb a a = 1 := by
  rw [escapeProb_def, measureReal_def, ENNReal.toReal_eq_one_iff,
    ← measure_univ (μ := markovChainLaw (Measure.dirac a) N.walk)]
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [markovChainLaw_dirac_ae_apply_zero N.walk a] with ω hω
  refine iff_of_true ((hittingAfter_le_of_mem le_rfl (Set.mem_singleton_iff.2 hω)).trans_lt
    (lt_of_lt_of_le ?_ (le_hittingAfter ω))) (Set.mem_univ ω)
  exact_mod_cast zero_lt_one

/-- **First-step analysis of the escape probability.** For `a ≠ z`, the escape probability from
`a` to `z` is the probability of reaching `z` before `a`, averaged over one step of the walk from
`a`. At a vertex of weight zero both sides vanish: the walk stays at `a` and returns at time
`1`. -/
theorem escapeProb_eq_sum (ha : a ≠ z) :
    N.escapeProb a z = ∑ y, N.cond a y / N.weight a * N.hitBefore {z} {a} y := by
  simp_rw [escapeProb_def, hitBefore_def, measureReal_def]
  rw [markovChainLaw_dirac_hittingAfter_lt_hittingAfter_one (measurableSet_singleton z)
    (measurableSet_singleton a) (Set.mem_singleton_iff.not.2 ha)]
  rcases (N.weight_nonneg a).lt_or_eq with hw | hw
  · rw [lintegral_fintype,
      ENNReal.toReal_sum fun y _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ENNReal.toReal_mul, N.toReal_walk_apply_singleton hw, mul_comm]
  · rw [N.walk_apply_of_weight_eq_zero hw.symm, lintegral_dirac,
      markovChainLaw_dirac_hittingAfter_lt_eq_zero_of_mem (Set.mem_singleton a)]
    simp [N.weight_eq_zero_iff.1 hw.symm]

section Voltage

variable [DecidableEq V]

/-- **Hitting probabilities are normalized voltages.** On a preconnected network, the probability
that the walk started at `x` reaches `a` before `z` is `v x / R(a ↔ z)`, where `v` is the voltage
of a unit current from `a` to `z`. For `a = z` both sides vanish. -/
theorem hitBefore_singleton_eq_voltage_div (hN : N.graph.Preconnected) (x : V) :
    N.hitBefore {a} {z} x = N.voltage a z x / N.effResistance a z := by
  rcases eq_or_ne a z with rfl | ha
  · simp [hitBefore_def]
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

/-- **The escape probability formula.** On a preconnected network with `a ≠ z`, the walk started
at `a` reaches `z` before it returns to `a` with probability `1 / (c a * R(a ↔ z))`. -/
theorem escapeProb_eq (hN : N.graph.Preconnected) (ha : a ≠ z) :
    N.escapeProb a z = (N.weight a * N.effResistance a z)⁻¹ := by
  have : Nontrivial V := ⟨a, z, ha⟩
  have hw := N.weight_pos_of_preconnected hN a
  have hR := N.effResistance_pos hN ha
  -- The unit current leaving `a`, with `v a = R(a ↔ z)`.
  have hcur := N.sum_cond_mul_voltage_sub_eq_one hN ha
  rw [← effResistance_def] at hcur
  calc N.escapeProb a z
      = ∑ y, N.cond a y / N.weight a * (1 - N.voltage a z y / N.effResistance a z) := by
        simp_rw [escapeProb_eq_sum ha, hitBefore_singleton_eq_one_sub_voltage_div hN ha]
    _ = (N.weight a * N.effResistance a z)⁻¹ *
          ∑ y, N.cond a y * (N.effResistance a z - N.voltage a z y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        field_simp
    _ = (N.weight a * N.effResistance a z)⁻¹ := by rw [hcur, mul_one]

end Voltage

/-- On a preconnected network with `a ≠ z`, the walk from any vertex reaches `{a, z}` almost
surely: the probabilities of reaching `a` first and of reaching `z` first add up to `1`. -/
theorem hitBefore_singleton_add_hitBefore_singleton (hN : N.graph.Preconnected) (ha : a ≠ z)
    (x : V) : N.hitBefore {a} {z} x + N.hitBefore {z} {a} x = 1 := by
  classical
  rw [hitBefore_singleton_eq_voltage_div hN, hitBefore_singleton_eq_one_sub_voltage_div hN ha,
    add_sub_cancel]

/-- **Escape probabilities and Rayleigh's monotonicity law.** If `N` is preconnected, every
conductance of `N'` is at least that of `N`, and `a` has the same weight in both networks, then
the escape probability from `a` to any `z` is at least as large in `N'` as in `N`. In particular,
adding an edge that is not at `a` does not decrease the escape probability from `a`. -/
theorem escapeProb_le_of_cond_le {N N' : ElectricalNetwork V} (hN : N.graph.Preconnected)
    (h : ∀ x y, N.cond x y ≤ N'.cond x y) (hw : N.weight a = N'.weight a) (z : V) :
    N.escapeProb a z ≤ N'.escapeProb a z := by
  classical
  rcases eq_or_ne a z with rfl | ha
  · simp
  have : Nontrivial V := ⟨a, z, ha⟩
  have hN' := hN.mono (graph_le_of_cond_le h)
  rw [N.escapeProb_eq hN ha, N'.escapeProb_eq hN' ha, ← hw]
  exact inv_anti₀ (mul_pos (N.weight_pos_of_preconnected hN a) (N'.effResistance_pos hN' ha))
    (mul_le_mul_of_nonneg_left (effResistance_le_of_cond_le hN h a z) (N.weight_nonneg a))

end TauCeti.ElectricalNetwork
