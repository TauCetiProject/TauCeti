/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.BrownianMotion.Excursion
public import TauCeti.Probability.RandomWalk.Simple
public import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.MeasureTheory.Constructions.Cylinder.Events
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.LocalLimit.SimpleRandomWalk
import TauCeti.Probability.RandomWalk.Ballot
import TauCeti.Probability.RandomWalk.MarkovProperty
import TauCeti.Probability.RandomWalk.Reflection
import TauCeti.Topology.Algebra.Order.Field

/-!
# The marginals of the simple random walk excursion

Let `S j = partialSum ξ j` be a simple random walk, conditioned to be at `-1` for the first time at
the odd time `n`. Before time `n` its path is an excursion above `0`: for `n = 2N + 1` it is uniform
on the nonnegative paths of length `2N` from `0` to `0`, that is on the contours of the plane trees
with `N` edges. This file proves that the finite-dimensional marginals of this excursion have
those of the normalized Brownian excursion `e` as local limits when `n → ∞`. For times `k r` with
`k r / n → t r`, where `0 < t 0 < ⋯ < t p < 1`, and heights `y r` of the parity of `k r` with
`y r / √n → x r`,

`(√n / 2)^(p + 1) · P(S (k r) = y r for r = 0, …, p | first passage to -1 at time n)`

tends to the density of `(e (t 0), …, e (t p))` at `(x 0, …, x p)`. Each time has a factor
`√n / 2` because the heights of a given parity have spacing `2 / √n` after scaling.

By the Markov property, the probability is a product, and each factor has a limit after scaling:

* between two times, the reflection principle gives the transition probability of the walk killed
  at `-1` as a difference `P(S m = y - x) - P(S m = x + y + 2)`; multiplied by `√n / 2`, it tends to
  the transition density `killedHeatKernel` of Brownian motion killed at `0`;
* after the last time, the hitting-time theorem gives the probability `(y + 1) / m · P(S m = y + 1)`
  of a first passage at `-1` at time `m`; multiplied by `n / 2`, it tends to `hittingDensity`;
* before the first time, the ballot theorem reduces the probability to that of a first passage;
  multiplied by `n / 4`, it tends to `hittingDensity`.

## Main results

* `TauCeti.Probability.IsSimpleRandomWalk.tendsto_sqrt_div_two_mul_measureReal_killed`: the local
  limit of the walk killed at `-1`.
* `TauCeti.Probability.IsSimpleRandomWalk.tendsto_div_two_mul_measureReal_firstPassage`: the local
  limit of the first passage time to `-1`, from a height of order `√N`.
* `TauCeti.Probability.IsSimpleRandomWalk.tendsto_div_four_mul_measureReal_forall_nonneg`: the
  local limit of the walk started at `0` that stays nonnegative.
* `TauCeti.Probability.IsSimpleRandomWalk.tendsto_mul_sqrt_div_two_mul_measureReal_firstPassage`:
  the asymptotics of the probability of a first passage to `-1` at time `n`, from `0`.
* `TauCeti.Probability.IsSimpleRandomWalk.tendsto_pow_mul_cond_real_forall_partialSum_eq`: the
  local limits of the marginals of the excursion.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), 155–211, arXiv:1101.4856v2, proof of Theorem 2.10,
  pp. 12–14, for the one-time marginal and a sketch of the two-time marginal.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace TauCeti

namespace Probability.IsSimpleRandomWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ} {ι : Type*}
  {l : Filter ι}

section LocalLimits

variable {N : ι → ℝ} {m x y : ι → ℕ} {t a b : ℝ}

/-- **The local limit of the killed walk.** If `N → ∞`, `m / N → t > 0`, `x / √N → a`,
`y / √N → b` and `m + x + y` is even, then the probability that the walk started at `x` stays
nonnegative up to time `m` and ends at `y`, multiplied by `√N / 2`, tends to the transition density
`p*_t(a, b)` of Brownian motion killed at `0`. -/
theorem tendsto_sqrt_div_two_mul_measureReal_killed (h : IsSimpleRandomWalk P ξ) (ht : 0 < t)
    (hN : Tendsto N l atTop) (hm : Tendsto (fun i ↦ (m i : ℝ) / N i) l (𝓝 t))
    (hx : Tendsto (fun i ↦ (x i : ℝ) / √(N i)) l (𝓝 a))
    (hy : Tendsto (fun i ↦ (y i : ℝ) / √(N i)) l (𝓝 b))
    (hpar : ∀ᶠ i in l, Even (m i + x i + y i)) :
    Tendsto (fun i ↦ √(N i) / 2 * P.real {ω | (∀ j ≤ m i, 0 ≤ (x i : ℤ) + partialSum ξ j ω) ∧
        (x i : ℤ) + partialSum ξ (m i) ω = y i}) l (𝓝 (killedHeatKernel t a b)) := by
  have hsub := h.tendsto_sqrt_div_two_mul_measureReal_partialSum_eq_of_tendsto_div
    (j := fun i ↦ (y i : ℤ) - x i) ht hN hm (by simpa [sub_div] using hy.sub hx)
    (hpar.mono fun i hi ↦ by
      rw [Nat.even_iff] at hi
      rw [Int.even_iff]
      omega)
  have hadd := h.tendsto_sqrt_div_two_mul_measureReal_partialSum_eq_of_tendsto_div
    (j := fun i ↦ (x i : ℤ) + y i + 2) ht hN hm
    (by simpa [add_div, add_assoc] using
      hx.add (hy.add_const_div_atTop (Real.tendsto_sqrt_atTop.comp hN) 2))
    (hpar.mono fun i hi ↦ by
      rw [Nat.even_iff] at hi
      rw [Int.even_iff]
      omega)
  rw [killedHeatKernel_eq_sub]
  refine (hsub.sub hadd).congr fun i ↦ ?_
  rw [h.measureReal_forall_nonneg_and_add_partialSum_eq, mul_sub]

/-- **The local limit of the first passage time to `-1`.** If `N → ∞`, `m / N → t > 0`,
`y / √N → b` and `m + y` is odd, then the probability that the walk started at `y` is at `-1` for
the first time at time `m`, multiplied by `N / 2`, tends to the density `q_t(b)`. -/
theorem tendsto_div_two_mul_measureReal_firstPassage (h : IsSimpleRandomWalk P ξ) (ht : 0 < t)
    (hN : Tendsto N l atTop) (hm : Tendsto (fun i ↦ (m i : ℝ) / N i) l (𝓝 t))
    (hy : Tendsto (fun i ↦ (y i : ℝ) / √(N i)) l (𝓝 b)) (hpar : ∀ᶠ i in l, Odd (m i + y i)) :
    Tendsto (fun i ↦ N i / 2 * P.real {ω | (∀ j < m i, 0 ≤ (y i : ℤ) + partialSum ξ j ω) ∧
        (y i : ℤ) + partialSum ξ (m i) ω = -1}) l (𝓝 (hittingDensity t b)) := by
  have hy1 := hy.add_const_div_atTop (Real.tendsto_sqrt_atTop.comp hN) 1
  have hloc := h.tendsto_sqrt_div_two_mul_measureReal_partialSum_eq_of_tendsto_div
    (j := fun i ↦ ((y i + 1 : ℕ) : ℤ)) ht hN hm (by simpa using hy1) (hpar.mono fun i hi ↦ by
      rw [Nat.odd_iff] at hi
      rw [Int.even_iff]
      omega)
  rw [hittingDensity_eq_div_mul_gaussianPDFReal]
  refine ((hy1.div hm ht.ne').mul hloc).congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0, hm.eventually_const_lt ht] with i hi hmi
  have hm0 : (0 : ℝ) < m i := (div_pos_iff_of_pos_right hi).1 hmi
  have hhit := congrArg ENNReal.toReal
    (h.natCast_mul_measure_forall_lt_nonneg_and_add_partialSum_eq_neg_one (m i) (y i))
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at hhit
  rw [Pi.div_apply, ← mul_right_inj' hm0.ne', mul_left_comm _ (N i / 2), hhit]
  have hs : √(N i) ≠ 0 := (Real.sqrt_pos.2 hi).ne'
  push_cast
  field_simp

/-- **The local limit of the walk that stays nonnegative.** If `N → ∞`, `m / N → t > 0`,
`y / √N → b` and `m + y` is even, then the probability that the walk stays nonnegative up to
time `m` and ends at `y`, multiplied by `N / 4`, tends to the density `q_t(b)`. -/
theorem tendsto_div_four_mul_measureReal_forall_nonneg (h : IsSimpleRandomWalk P ξ) (ht : 0 < t)
    (hN : Tendsto N l atTop) (hm : Tendsto (fun i ↦ (m i : ℝ) / N i) l (𝓝 t))
    (hy : Tendsto (fun i ↦ (y i : ℝ) / √(N i)) l (𝓝 b)) (hpar : ∀ᶠ i in l, Even (m i + y i)) :
    Tendsto (fun i ↦ N i / 4 * P.real {ω | (∀ j ≤ m i, 0 ≤ partialSum ξ j ω) ∧
        partialSum ξ (m i) ω = y i}) l (𝓝 (hittingDensity t b)) := by
  -- By the ballot theorem, this is twice the probability of a first passage at time `m + 1`.
  have hm1 : Tendsto (fun i ↦ ((m i + 1 : ℕ) : ℝ) / N i) l (𝓝 t) := by
    simpa using hm.add_const_div_atTop hN 1
  refine (h.tendsto_div_two_mul_measureReal_firstPassage ht hN hm1 hy
    (hpar.mono fun i hi ↦ by grind)).congr fun i ↦ ?_
  have hhit := (h.natCast_mul_measure_forall_nonneg_and_partialSum_eq (m i) (y i)).trans
    (congrArg (2 * ·) (h.natCast_mul_measure_forall_lt_nonneg_and_add_partialSum_eq_neg_one
      (m i + 1) (y i)).symm)
  have hhit := congrArg ENNReal.toReal hhit
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ← measureReal_def]
    at hhit
  have hpos : ((m i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_left_comm (2 : ℝ), mul_right_inj' hpos] at hhit
  rw [hhit]
  ring

end LocalLimits

/-- **The total mass of the excursions.** The probability that the walk is at `-1` for the first
time at time `n`, multiplied by `n^(3/2) / 2`, tends to `(2π)^(-1/2)` as `n → ∞` along the odd
numbers. -/
theorem tendsto_mul_sqrt_div_two_mul_measureReal_firstPassage (h : IsSimpleRandomWalk P ξ)
    {n : ι → ℕ} (hn : Tendsto n l atTop) (hodd : ∀ᶠ i in l, Odd (n i)) :
    Tendsto (fun i ↦ (n i : ℝ) * √(n i) / 2 *
        P.real {ω | (∀ j < n i, 0 ≤ partialSum ξ j ω) ∧ partialSum ξ (n i) ω = -1}) l
      (𝓝 (√(2 * Real.pi))⁻¹) := by
  have hN : Tendsto (fun i ↦ (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hloc := h.tendsto_sqrt_div_two_mul_measureReal_partialSum_eq (j := fun _ ↦ 1) (x := 0) hn
    (by simpa using (Real.tendsto_sqrt_atTop.comp hN).const_div_atTop 1)
    (hodd.mono fun i hi ↦ by exact_mod_cast hi.add_one)
  rw [gaussianPDFReal_zero_one] at hloc
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, mul_one] at hloc
  refine hloc.congr fun i ↦ ?_
  have hhit := congrArg ENNReal.toReal
    (h.natCast_mul_measure_forall_lt_nonneg_and_add_partialSum_eq_neg_one (n i) 0)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def, Nat.cast_zero,
    zero_add, Nat.cast_one, one_mul] at hhit
  rw [← hhit]
  ring

/-- The probability of an excursion with prescribed heights at the times `k 0 ≤ ⋯ ≤ k p` is the
product of the probabilities of its pieces. -/
private theorem measureReal_firstPassage_and_forall_eq (h : IsSimpleRandomWalk P ξ) {p n : ℕ}
    {k : Fin (p + 1) → ℕ} (hk : Monotone k) (hkn : k (Fin.last p) ≤ n) (y : Fin (p + 1) → ℕ) :
    P.real ({ω | (∀ j < n, 0 ≤ partialSum ξ j ω) ∧ partialSum ξ n ω = -1} ∩
        {ω | ∀ r, partialSum ξ (k r) ω = y r}) =
      P.real {ω | (∀ j ≤ k 0, 0 ≤ partialSum ξ j ω) ∧ partialSum ξ (k 0) ω = y 0} *
        (∏ r : Fin p, P.real {ω | (∀ j ≤ k r.succ - k r.castSucc,
          0 ≤ (y r.castSucc : ℤ) + partialSum ξ j ω) ∧
            (y r.castSucc : ℤ) + partialSum ξ (k r.succ - k r.castSucc) ω = y r.succ}) *
        P.real {ω | (∀ j < n - k (Fin.last p), 0 ≤ (y (Fin.last p) : ℤ) + partialSum ξ j ω) ∧
          (y (Fin.last p) : ℤ) + partialSum ξ (n - k (Fin.last p)) ω = -1} := by
  have hprod := h.indep.measure_forall_lt_mem_and_add_partialSum_eq_and_forall
    (fun i ↦ (h.hasLaw i).identDistrib (h.hasLaw 0)) (Set.Ici 0) 0 (-1) hk hkn
    (y := fun r ↦ (y r : ℤ)) (Set.mem_Ici.2 (Int.natCast_nonneg _))
  simp only [zero_add, Set.mem_Ici] at hprod
  simp only [← Set.ofPred_and, measureReal_def, ← ENNReal.toReal_mul, ← ENNReal.toReal_prod,
    ← hprod]

/-- The powers of the scale `s = √n` in the limit of the marginals: the normalizations of the
factors combine to one factor `s / 2` for each of the `p + 1` times. -/
private theorem two_mul_scaled_div_eq (s : ℝ) (p : ℕ) (F W H T : ℝ) :
    2 * (s ^ 2 / 4 * F * ((s / 2) ^ p * W) * (s ^ 2 / 2 * H) / (s ^ 2 * s / 2 * T)) =
      (s / 2) ^ (p + 1) * (F * W * H / T) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rw [pow_succ (s / 2)]
  field_simp
  norm_num

/-- **The marginals of the simple random walk excursion.** Condition the simple random walk to be
at `-1` for the first time at the odd time `n`, with `n → ∞`. If the times `k 0, …, k p` satisfy
`k r / n → t r` with `0 < t 0 < ⋯ < t p < 1`, the heights `y 0, …, y p` satisfy
`y r / √n → x r`, and `y r` has the parity of `k r`, then the conditional probability that the walk
is at `y r` at each time `k r`, multiplied by `(√n / 2)^(p + 1)`, tends to the density at
`(x 0, …, x p)` of the normalized Brownian excursion at the times `t 0, …, t p`. -/
theorem tendsto_pow_mul_cond_real_forall_partialSum_eq (h : IsSimpleRandomWalk P ξ)
    {n : ι → ℕ} (hn : Tendsto n l atTop) (hodd : ∀ᶠ i in l, Odd (n i)) {p : ℕ}
    {k y : ι → Fin (p + 1) → ℕ} {t x : Fin (p + 1) → ℝ} (ht : StrictMono t) (ht0 : 0 < t 0)
    (ht1 : t (Fin.last p) < 1) (hk : ∀ r, Tendsto (fun i ↦ (k i r : ℝ) / n i) l (𝓝 (t r)))
    (hy : ∀ r, Tendsto (fun i ↦ (y i r : ℝ) / √(n i)) l (𝓝 (x r)))
    (hpar : ∀ᶠ i in l, ∀ r, Even (k i r + y i r)) :
    Tendsto (fun i ↦ (√(n i) / 2) ^ (p + 1) *
        (P[|{ω | (∀ j < n i, 0 ≤ partialSum ξ j ω) ∧ partialSum ξ (n i) ω = -1}]).real
          {ω | ∀ r, partialSum ξ (k i r) ω = y i r}) l (𝓝 (excursionDensity t x)) := by
  have hN : Tendsto (fun i ↦ (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hn0 : ∀ᶠ i in l, (0 : ℝ) < n i := hN.eventually_gt_atTop 0
  -- Eventually the times are in increasing order and before `n`.
  have hstep : ∀ᶠ i in l, ∀ r : Fin p, k i r.castSucc ≤ k i r.succ := by
    refine eventually_all.2 fun r ↦ ?_
    filter_upwards [(hk r.castSucc).eventually_lt (hk r.succ) (ht r.castSucc_lt_succ), hn0]
      with i hi hi0
    exact_mod_cast ((div_lt_div_iff_of_pos_right hi0).1 hi).le
  have hlast : ∀ᶠ i in l, k i (Fin.last p) ≤ n i := by
    filter_upwards [(hk (Fin.last p)).eventually_lt_const ht1, hn0] with i hi hi0
    exact_mod_cast ((div_lt_one hi0).1 hi).le
  -- The limits of the factors.
  have hF := h.tendsto_div_four_mul_measureReal_forall_nonneg ht0 hN (hk 0) (hy 0)
    (hpar.mono fun i hi ↦ hi 0)
  have hW (r : Fin p) := h.tendsto_sqrt_div_two_mul_measureReal_killed
    (m := fun i ↦ k i r.succ - k i r.castSucc) (sub_pos.2 (ht r.castSucc_lt_succ)) hN
    (((hk r.succ).sub (hk r.castSucc)).congr' (hstep.mono fun i hi ↦ by
      beta_reduce
      rw [Nat.cast_sub (hi r), sub_div])) (hy r.castSucc) (hy r.succ)
    (by filter_upwards [hpar, hstep] with i hi hi' using by grind)
  have hH := h.tendsto_div_two_mul_measureReal_firstPassage
    (m := fun i ↦ n i - k i (Fin.last p)) (sub_pos.2 ht1) hN
    ((tendsto_const_nhds.sub (hk (Fin.last p))).congr' (by
      filter_upwards [hlast, hn0] with i hi hi0
      rw [Nat.cast_sub hi, sub_div, div_self hi0.ne'])) (hy (Fin.last p))
    (by filter_upwards [hpar, hlast, hodd] with i hi hi' hi'' using by grind)
  have hT := h.tendsto_mul_sqrt_div_two_mul_measureReal_firstPassage hn hodd
  have hlim := (((hF.mul (tendsto_finsetProd Finset.univ fun r _ ↦ hW r)).mul hH).div hT
    (by positivity)).const_mul 2
  have hdens : excursionDensity t x = 2 * (hittingDensity (t 0) (x 0) *
      (∏ r : Fin p, killedHeatKernel (t r.succ - t r.castSucc) (x r.castSucc) (x r.succ)) *
      hittingDensity (1 - t (Fin.last p)) (x (Fin.last p)) / (√(2 * Real.pi))⁻¹) := by
    rw [excursionDensity_def, div_inv_eq_mul]
    ring
  rw [hdens]
  refine hlim.congr' ?_
  filter_upwards [hstep, hlast, hn0] with i hi hi' hi0
  have hnull : NullMeasurableSet
      {ω | (∀ j < n i, 0 ≤ partialSum ξ j ω) ∧ partialSum ξ (n i) ω = -1} P :=
    DependsOn.nullMeasurableSet_setOf (Δ := Set.Iic (n i))
      (q := fun s ↦ (∀ j < n i, 0 ≤ s j) ∧ s (n i) = -1)
      (fun s t hst ↦ propext <| and_congr (forall₂_congr fun j hj ↦ by rw [hst j hj.le])
        (by rw [hst _ Set.self_mem_Iic])) (Set.finite_Iic _) fun j _ ↦ h.aemeasurable_partialSum j
  have hcomb := two_mul_scaled_div_eq √(n i : ℝ) p
  rw [Real.sq_sqrt hi0.le] at hcomb
  rw [cond_real_apply hnull,
    h.measureReal_firstPassage_and_forall_eq (Fin.monotone_iff_le_succ.2 hi) hi', ← hcomb,
    Pi.div_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Probability.IsSimpleRandomWalk

end TauCeti
