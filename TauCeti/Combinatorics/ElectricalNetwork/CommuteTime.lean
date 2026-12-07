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

* `TauCeti.ElectricalNetwork.meanHittingTime_walk_ne_top`: on a preconnected network every mean
  hitting time `E_x τ_b` is finite.
* `TauCeti.ElectricalNetwork.sum_cond_mul_toReal_meanHittingTime_sub_eq_weight`: the current of
  `x ↦ E_x τ_b` leaving a vertex `x ≠ b` is the weight `c x`.
* `TauCeti.ElectricalNetwork.laplacian_mulVec_toReal_meanHittingTime`: on a preconnected network
  the Laplacian of `x ↦ E_x τ_b` is `c - c_G δ_b`.
* `TauCeti.ElectricalNetwork.toReal_meanHittingTime_add_toReal_meanHittingTime` and
  `TauCeti.ElectricalNetwork.meanHittingTime_add_meanHittingTime`: the commute time identity
  `E_a τ_b + E_b τ_a = c_G R(a ↔ b)`, in `ℝ` and in `ℝ≥0∞`.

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
  (N : ElectricalNetwork V) {x b : V}

/-- On a preconnected network, in particular on a connected one, the walk started at any vertex
reaches any vertex `b` in finite mean time. -/
theorem meanHittingTime_walk_ne_top (hN : N.graph.Preconnected) (x b : V) :
    N.walk.meanHittingTime (Measure.dirac x) {b} ≠ ⊤ :=
  Kernel.meanHittingTime_dirac_ne_top
    (fun y => (Kernel.reaches_def y b).1 (N.reaches_walk_of_reachable (hN y b))) x

/-- **First-step analysis for mean hitting times, in electrical form.** If the mean hitting time
`E_x τ_b` from a vertex `x ≠ b` is finite, the current `∑ y, c x y * (E_x τ_b - E_y τ_b)` that
`y ↦ E_y τ_b` sends out of `x` is the weight `c x`. -/
theorem sum_cond_mul_toReal_meanHittingTime_sub_eq_weight (hx : x ≠ b)
    (hfin : N.walk.meanHittingTime (Measure.dirac x) {b} ≠ ⊤) :
    ∑ y, N.cond x y * ((N.walk.meanHittingTime (Measure.dirac x) {b}).toReal -
      (N.walk.meanHittingTime (Measure.dirac y) {b}).toReal) = N.weight x := by
  rcases (N.weight_nonneg x).eq_or_lt with h0 | hpos
  · simp [N.weight_eq_zero_iff.1 h0.symm, ← h0]
  have h := Kernel.toReal_meanHittingTime_dirac_of_notMem (Set.mem_singleton_iff.not.2 hx) hfin
  simp_rw [measureReal_def, N.toReal_walk_apply_singleton hpos, div_mul_eq_mul_div,
    ← Finset.sum_div] at h
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← weight_def]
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
  set h : V → ℝ := fun x => (N.walk.meanHittingTime (Measure.dirac x) {b}).toReal
  set w : V → ℝ := N.weight - N.totalWeight • Pi.single b 1
  have hoff (x : V) (hx : x ≠ b) : (N.laplacian *ᵥ h) x = w x := by
    rw [N.laplacian_mulVec_apply, N.sum_cond_mul_toReal_meanHittingTime_sub_eq_weight hx
      (N.meanHittingTime_walk_ne_top hN x b)]
    simp [w, hx]
  -- The entries of the Laplacian of a potential sum to `0`, as do those of `c - c_G δ_b`.
  have hsum : ∑ x, (N.laplacian *ᵥ h) x = ∑ x, w x := by
    rw [← one_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      N.isSymm_laplacian.eq, laplacian_mulVec_one, zero_dotProduct]
    simp [w, sum_sub_distrib, ← totalWeight_def, ← mul_sum]
  funext x
  rcases eq_or_ne x b with rfl | hx
  · rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ (mem_univ x),
      sum_congr rfl fun y hy => hoff y (ne_of_mem_erase hy)] at hsum
    exact add_right_cancel hsum
  · exact hoff x hx

/-- **The commute time identity, in `ℝ`.** On a preconnected network, the mean hitting times read
in `ℝ` satisfy `E_a τ_b + E_b τ_a = c_G R(a ↔ b)`. -/
theorem toReal_meanHittingTime_add_toReal_meanHittingTime (hN : N.graph.Preconnected) (a b : V) :
    (N.walk.meanHittingTime (Measure.dirac a) {b}).toReal +
        (N.walk.meanHittingTime (Measure.dirac b) {a}).toReal =
      N.totalWeight * N.effResistance a b := by
  rcases eq_or_ne a b with rfl | hab
  · simp [Kernel.meanHittingTime_dirac_of_mem (measurableSet_singleton a) rfl]
  set m : V → V → ℝ := fun t x => (N.walk.meanHittingTime (Measure.dirac x) {t}).toReal
  have hL (t x : V) : ∑ y, N.cond x y * (m t x - m t y) = N.weight x -
      N.totalWeight * (Pi.single t 1 : V → ℝ) x := by
    simpa [N.laplacian_mulVec_apply] using
      congrFun (N.laplacian_mulVec_toReal_meanHittingTime hN t) x
  have hm0 (t : V) : m t t = 0 := by
    simp [m, Kernel.meanHittingTime_dirac_of_mem (measurableSet_singleton t) rfl]
  -- `W = h_b - h_a` is harmonic away from `a` and `b` and sends the current `c_G` out of `a`.
  set W : V → ℝ := fun x => m b x - m a x
  have hcur (x : V) : ∑ y, N.cond x y * (W x - W y) =
      N.totalWeight * ((Pi.single a 1 : V → ℝ) x - (Pi.single b 1 : V → ℝ) x) := by
    rw [show ∑ y, N.cond x y * (W x - W y) = ∑ y, N.cond x y * (m b x - m b y) -
        ∑ y, N.cond x y * (m a x - m a y) from by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring, hL, hL]
    ring
  have hW : ∀ x ∉ ({a, b} : Set V), N.HarmonicAt W x := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    rw [harmonicAt_def, ← neg_eq_zero, ← sum_neg_distrib]
    simpa [mul_sub, Pi.single_apply, hx.1, hx.2] using hcur x
  have hWab : W a - W b = m b a + m a b := by simp only [W, hm0]; ring
  -- The drop `E_a τ_b + E_b τ_a` is at least `1`, since `E_a τ_b ≥ 1` for `a ≠ b`.
  have hpos : 1 ≤ m b a + m a b := by
    have h := Kernel.toReal_meanHittingTime_dirac_of_notMem (κ := N.walk)
      (Set.mem_singleton_iff.not.2 hab) (N.meanHittingTime_walk_ne_top hN a b)
    have : 0 ≤ ∑ y, (N.walk a).real {y} * m b y :=
      sum_nonneg fun y _ => mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg
    have : 0 ≤ m a b := ENNReal.toReal_nonneg
    simp only [m] at *
    linarith
  have hR := N.effResistance_eq_div hN hW (by linarith)
  rw [hcur a, Pi.single_eq_same, Pi.single_eq_of_ne hab, hWab] at hR
  have : Nontrivial V := ⟨⟨a, b, hab⟩⟩
  have hG : 0 < N.totalWeight :=
    (N.weight_pos_of_preconnected hN a).trans_le (N.weight_le_totalWeight a)
  rw [hR, sub_zero, mul_one, mul_div_cancel₀ _ hG.ne']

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

end TauCeti.ElectricalNetwork
