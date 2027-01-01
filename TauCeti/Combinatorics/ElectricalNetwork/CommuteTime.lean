/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EffectiveResistance
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Probability.MarkovChain.MeanHittingTime.LinearSystem

/-!
# The commute time identity

For vertices `a` and `b` of a finite electrical network, the expected time for the random walk to
go from `a` to `b` plus the expected time to go back from `b` to `a` is the total weight times the
effective resistance:

`E_a τ_b + E_b τ_a = c_G R(a ↔ b)`,

where `τ_b` is the first entrance time of `b`, counting time zero, and `c_G = ∑ x, c x` counts a
loop once. Both sides are read in `ℝ≥0∞`, so that the identity also says that the walk on a
preconnected network reaches every vertex in finite mean time.

The mean hitting times `h_b x = E_x τ_b` solve the first-step equations
`h_b x = 1 + ∑ y, (c x y / c x) h_b y` away from `b`. Multiplied by `c x` these say that the current
`∑ y, c x y * (h_b x - h_b y)` leaving `x` is `c x` at every `x ≠ b`; since the currents leaving
all vertices sum to `0`, the current leaving `b` is `c b - c_G`. Hence the Laplacian of `h_b` is
`c - c_G δ_b` (`TauCeti.ElectricalNetwork.laplacian_mulVec_toReal_meanHittingTime`). The difference
`h_b - h_a` is then harmonic away from `a` and `b` and sends the current `c_G` out of `a`, while
its drop from `a` to `b` is `h_b a + h_a b`; effective resistance is voltage drop over current
(`TauCeti.ElectricalNetwork.effResistance_eq_div`). This is the argument of Chandra, Raghavan,
Ruzzo, Smolensky and Tiwari, in which `x ↦ E_x τ_b` is the voltage when a current `c x` enters at
every vertex `x` and the current `c_G` leaves at `b`; it uses neither the stationary law of the walk
nor Kac's formula.

## Main results

* `TauCeti.ElectricalNetwork.meanHittingTime_walk_ne_top_of_forall_reachable`: if every vertex of a
  finite network can reach a set `B`, every mean hitting time `E_x τ_B` is finite;
  `TauCeti.ElectricalNetwork.meanHittingTime_walk_ne_top` is the case of one target vertex on a
  preconnected network.
* `TauCeti.ElectricalNetwork.sum_cond_mul_toReal_meanHittingTime_sub_eq_weight`: the current of
  `x ↦ E_x τ_B` leaving a vertex `x ∉ B` is the weight `c x`.
* `TauCeti.ElectricalNetwork.laplacian_mulVec_toReal_meanHittingTime`: on a preconnected network
  the Laplacian of `x ↦ E_x τ_b` is `c - c_G δ_b`.
* `TauCeti.ElectricalNetwork.toReal_meanHittingTime_add_toReal_meanHittingTime` and
  `TauCeti.ElectricalNetwork.meanHittingTime_add_meanHittingTime`: the commute time identity
  `E_a τ_b + E_b τ_a = c_G R(a ↔ b)`, in `ℝ` and in `ℝ≥0∞`.
* `TauCeti.ElectricalNetwork.meanHittingTime_le_totalWeight_mul_effResistance`: hence
  `E_a τ_b ≤ c_G R(a ↔ b)`.

## References

* A. K. Chandra, P. Raghavan, W. L. Ruzzo, R. Smolensky and P. Tiwari, The electrical resistance
  of a graph captures its commute and cover times, *Computational Complexity* 6 (1996/97),
  312–340.
* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Proposition 10.7.
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Corollary 2.21.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  (N : ElectricalNetwork V) {x : V} {B : Set V}

omit [Fintype V] in
/-- On a finite network in which every vertex can reach a set `B`, the walk started at any vertex
reaches `B` in finite mean time. -/
theorem meanHittingTime_walk_ne_top_of_forall_reachable [Finite V]
    (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) (x : V) :
    N.walk.meanHittingTime (Measure.dirac x) B ≠ ⊤ := by
  refine Kernel.meanHittingTime_dirac_ne_top (fun y => ?_) x
  obtain ⟨b, hb, hyb⟩ := hB y
  obtain ⟨n, hn⟩ := (Kernel.reaches_def y b).1 (N.reaches_walk_of_reachable hyb)
  exact ⟨n, hn.trans_le (measure_mono (Set.singleton_subset_iff.2 hb))⟩

omit [Fintype V] in
/-- On a finite preconnected network, in particular on a finite connected one, the walk started at
any vertex reaches any vertex `b` in finite mean time. -/
theorem meanHittingTime_walk_ne_top [Finite V] (hN : N.graph.Preconnected) (x b : V) :
    N.walk.meanHittingTime (Measure.dirac x) {b} ≠ ⊤ :=
  N.meanHittingTime_walk_ne_top_of_forall_reachable (fun v => ⟨b, rfl, hN v b⟩) x

/-- **First-step analysis for mean hitting times, in electrical form.** If the mean hitting time
`E_x τ_B` from a vertex `x ∉ B` is finite, the current `∑ y, c x y * (E_x τ_B - E_y τ_B)` that
`y ↦ E_y τ_B` sends out of `x` is the weight `c x`. -/
theorem sum_cond_mul_toReal_meanHittingTime_sub_eq_weight (hx : x ∉ B)
    (hfin : N.walk.meanHittingTime (Measure.dirac x) B ≠ ⊤) :
    ∑ y, N.cond x y * ((N.walk.meanHittingTime (Measure.dirac x) B).toReal -
      (N.walk.meanHittingTime (Measure.dirac y) B).toReal) = N.weight x := by
  rcases (N.weight_nonneg x).eq_or_lt with h0 | hpos
  · simp [N.weight_eq_zero_iff.1 h0.symm, ← h0]
  have h := Kernel.toReal_meanHittingTime_dirac_of_notMem hx hfin
  simp_rw [measureReal_def, N.toReal_walk_apply_singleton hpos, div_mul_eq_mul_div,
    ← Finset.sum_div] at h
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← weight_eq_sum]
  rw [h]
  field_simp
  ring

variable [DecidableEq V]

/-- **The Laplacian of mean hitting times.** On a preconnected network, the Laplacian of
`x ↦ E_x τ_b`, read in `ℝ`, is `c - c_G δ_b`: the current leaving every vertex `x ≠ b` is its
weight `c x`, and the current leaving `b` is `c b - c_G`. -/
theorem laplacian_mulVec_toReal_meanHittingTime (hN : N.graph.Preconnected) (b : V) :
    N.laplacian *ᵥ (fun x => (N.walk.meanHittingTime (Measure.dirac x) {b}).toReal) =
      N.weight - N.totalWeight • Pi.single b 1 := by
  -- The entries of `c - c_G δ_b` sum to `0`, so it suffices to compute away from `b`.
  refine N.laplacian_mulVec_eq_of_forall_ne b (fun x hx => ?_)
    (by simp [sum_sub_distrib, ← totalWeight_def, ← mul_sum])
  rw [N.laplacian_mulVec_apply, N.sum_cond_mul_toReal_meanHittingTime_sub_eq_weight
    (Set.mem_singleton_iff.not.2 hx) (N.meanHittingTime_walk_ne_top hN x b)]
  simp [hx]

/-- **The commute time identity, in `ℝ`.** On a preconnected network, the mean hitting times read
in `ℝ` satisfy `E_a τ_b + E_b τ_a = c_G R(a ↔ b)`. -/
theorem toReal_meanHittingTime_add_toReal_meanHittingTime (hN : N.graph.Preconnected) (a b : V) :
    (N.walk.meanHittingTime (Measure.dirac a) {b}).toReal +
        (N.walk.meanHittingTime (Measure.dirac b) {a}).toReal =
      N.totalWeight * N.effResistance a b := by
  rcases eq_or_ne a b with rfl | hab
  · simp [Kernel.meanHittingTime_dirac_of_mem (measurableSet_singleton a) rfl]
  set m : V → V → ℝ := fun t x => (N.walk.meanHittingTime (Measure.dirac x) {t}).toReal
  have hm0 (t : V) : m t t = 0 := by
    simp [m, Kernel.meanHittingTime_dirac_of_mem (measurableSet_singleton t) rfl]
  -- `W = h_b - h_a` has Laplacian `c_G (δ_a - δ_b)`: it is harmonic away from `a` and `b` and
  -- sends the current `c_G` out of `a`.
  have hLW : N.laplacian *ᵥ (m b - m a) =
      N.totalWeight • (Pi.single a 1 - Pi.single b 1 : V → ℝ) := by
    rw [Matrix.mulVec_sub, N.laplacian_mulVec_toReal_meanHittingTime hN b,
      N.laplacian_mulVec_toReal_meanHittingTime hN a, smul_sub]
    abel
  have hW : ∀ x ∉ ({a, b} : Set V), N.HarmonicAt (m b - m a) x := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    rw [harmonicAt_iff_laplacian_mulVec_apply_eq_zero, hLW]
    simp [hx.1, hx.2]
  -- The drop `E_a τ_b + E_b τ_a` of `W` from `a` to `b` is at least `1`, since `E_a τ_b ≥ 1`.
  have hWab : (m b - m a) a - (m b - m a) b = m b a + m a b := by simp [hm0]
  have hpos : 1 ≤ m b a + m a b := by
    have h := ENNReal.toReal_mono (N.meanHittingTime_walk_ne_top hN a b)
      (Kernel.one_le_meanHittingTime_dirac_of_notMem (κ := N.walk) (measurableSet_singleton b)
        (Set.mem_singleton_iff.not.2 hab))
    have : 0 ≤ m a b := ENNReal.toReal_nonneg
    rw [ENNReal.toReal_one] at h
    linarith
  have hR := N.effResistance_eq_div hN hW (sub_ne_zero.1 (by linarith))
  rw [← N.laplacian_mulVec_apply, hLW, hWab] at hR
  have : Nontrivial V := ⟨⟨a, b, hab⟩⟩
  have hG : 0 < N.totalWeight :=
    (N.weight_pos_of_preconnected hN a).trans_le (N.weight_le_totalWeight a)
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab, sub_zero,
    smul_eq_mul, mul_one] at hR
  rw [hR, mul_div_cancel₀ _ hG.ne']

/-- **The commute time identity** (Chandra–Raghavan–Ruzzo–Smolensky–Tiwari): on a
preconnected network, in particular on a connected one, the expected time for the walk to go from
`a` to `b` plus the expected time to go back from `b` to `a` is the total weight times the
effective resistance, `E_a τ_b + E_b τ_a = c_G R(a ↔ b)`. For `a = b` both sides are `0`. -/
theorem meanHittingTime_add_meanHittingTime (hN : N.graph.Preconnected) (a b : V) :
    N.walk.meanHittingTime (Measure.dirac a) {b} + N.walk.meanHittingTime (Measure.dirac b) {a} =
      ENNReal.ofReal (N.totalWeight * N.effResistance a b) := by
  rw [← N.toReal_meanHittingTime_add_toReal_meanHittingTime hN a b,
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (N.meanHittingTime_walk_ne_top hN a b),
    ENNReal.ofReal_toReal (N.meanHittingTime_walk_ne_top hN b a)]

/-- **A mean hitting time is at most a commute time.** On a connected network,
`E_a τ_b ≤ c_G R(a ↔ b)` for all vertices `a` and `b`, where `c_G` is the total weight. -/
theorem meanHittingTime_le_totalWeight_mul_effResistance (hN : N.graph.Preconnected) (a b : V) :
    N.walk.meanHittingTime (Measure.dirac a) {b} ≤
      ENNReal.ofReal (N.totalWeight * N.effResistance a b) :=
  N.meanHittingTime_add_meanHittingTime hN a b ▸ le_self_add

end TauCeti.ElectricalNetwork
