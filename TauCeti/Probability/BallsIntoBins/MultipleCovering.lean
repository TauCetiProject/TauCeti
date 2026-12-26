/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.UniformOn
public import TauCeti.Combinatorics.Optimization.ListSchedule
import Mathlib.Algebra.Order.Interval.Set.SuccPred
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.Probability.BallsIntoBins.Poissonization
import TauCeti.Probability.Distributions.Multinomial.StochasticOrder
import TauCeti.Probability.Distributions.Poisson.Tail
import TauCeti.Probability.UniformSampling

/-!
# Covering every bin several times: the Erdős–Rényi limit

Throw `N` balls independently and uniformly into `n` bins; an outcome is a map
`ω : Fin N → Fin n`, under the uniform law on all `n ^ N` maps, and `TauCeti.load 1 ω j` is the
number of balls in bin `j`. Let `r ≥ 1` be fixed. If
`N(n) = n log n + (r - 1) n log log n + x n + o(n)`, the probability that every bin receives at
least `r` balls tends to `exp(-e^(-x) / (r - 1)!)` (`TauCeti.Probability.tendsto_forall_le_load`).
For `r = 1` this is the limit law `P(T_n ≤ n log n + x n + o(n)) → exp(-e^(-x))` of the coupon
collector's time `T_n`, stated with the bin counts `#{i | ω i = j}` in
`Real.tendsto_uniformOn_real_forall_one_le_card` and for the event that `ω` is surjective in
`Real.tendsto_uniformOn_real_surjective`.

Erdős and Rényi compute the factorial moments of the number of bins with exactly `r - 1` balls and
apply Bonferroni's inequalities. The proof here compares the loads with independent Poisson loads
instead. Write `k = r - 1`.

* If the `n` loads are independent Poisson variables of mean `u = log n + k log log n + y`, the
  probability that all of them exceed `k` is `(1 - P(Po(u) ≤ k))^n`. As `P(Po(u) ≤ k)` is asymptotic
  to `e^(-u) u^k / k!`, which is asymptotic to `e^(-y) / (k! n)`, this tends to `exp(-e^(-y) / k!)`.
* The event is increasing in the loads. So its probability for `N(n)` balls is at least the Poisson
  one minus `P(Po(n u) > N(n))`, and at most the Poisson one plus `P(Po(n u) < N(n))`.
* By Chebyshev's inequality the first error tends to `0` for `y < x` and the second for `y > x`,
  since `N(n) - n u = (x - y) n + o(n)`, while `Po(n u)` has variance `n u = o(n^2)`.

Letting `y` tend to `x` from both sides gives the limit.

## Main results

* `TauCeti.Probability.tendsto_forall_le_load`: for `r ≥ 1` and
  `N(n) = n log n + (r - 1) n log log n + x n + o(n)`, the probability that each of `n` bins
  receives at least `r` of `N(n)` balls tends to `exp(-e^(-x) / (r - 1)!)`.
* `Real.tendsto_uniformOn_real_forall_one_le_card`: for `N(n) = n log n + x n + o(n)`, the
  probability that every bin `j` holds at least one ball, `1 ≤ #{i | ω i = j}`, tends to
  `exp(-e^(-x))`.
* `Real.tendsto_uniformOn_real_surjective`: the same limit for the event that `N(n)` balls hit each
  of `n` bins.

## References

* P. Erdős and A. Rényi, *On a classical problem of probability theory*, Magyar Tud. Akad. Mat.
  Kutató Int. Közl. 6 (1961), 215–220, formula (2), proved on pp. 216–217.
* M. Mitzenmacher and E. Upfal, *Probability and Computing*, Cambridge University Press, 2005,
  for the comparison with independent Poisson loads in the case `r = 1`.
-/

public section

open Asymptotics Convexity Filter Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal Nat Topology

namespace TauCeti.Probability

/-! ### Independent Poisson loads -/

section Rate

variable (k : ℕ) (y : ℝ)

/-- The mean load `log n + k log log n + y` of one of `n` bins, as a Poisson rate. It is replaced
by `0` where it is negative, which happens for finitely many `n` only. -/
private noncomputable def coverRate (n : ℕ) : ℝ≥0 :=
  (log n + k * log (log n) + y).toNNReal

/-- The mean load tends to infinity with the number of bins. -/
private theorem tendsto_coverRate : Tendsto (coverRate k y) atTop atTop := by
  refine (tendsto_real_toNNReal_atTop.comp <|
    ((Real.isEquivalent_log_add_mul_log_log_add k y).symm.tendsto_atTop
      tendsto_log_atTop).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  rw [coverRate, Function.comp_apply, Function.comp_apply]

/-- For all large `n`, the rate is `log n + k log log n + y`. -/
private theorem eventually_coe_coverRate : ∀ᶠ n : ℕ in atTop,
    (coverRate k y n : ℝ) = log n + k * log (log n) + y := by
  filter_upwards [(tendsto_coverRate k y).eventually_gt_atTop 0] with n hn
  rw [coverRate] at hn ⊢
  exact Real.coe_toNNReal _ (Real.toNNReal_pos.1 hn).le

/-- For Poisson loads of mean `u = log n + k log log n + y`, the expected number of the `n` bins
with at most `k` balls tends to `e^(-y) / k!`. It is asymptotic to `n e^(-u) u^k / k!`, where
`n e^(-u) = e^(-y) (log n)^(-k)`. -/
private theorem tendsto_natCast_mul_poissonMeasure_real_Iic :
    Tendsto (fun n : ℕ ↦ n * Po(coverRate k y n).real (Set.Iic k)) atTop
      (𝓝 (exp (-y) / k !)) := by
  have hlog : ∀ᶠ n : ℕ in atTop, 0 < log n :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  have hratio : Tendsto (fun n : ℕ ↦ (log n + k * log (log n) + y) / log n) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hlog.mono fun _ hn ↦ hn.ne')).1
      ((Real.isEquivalent_log_add_mul_log_log_add k y).comp_tendsto
        tendsto_natCast_atTop_atTop)
  have hatom : Tendsto (fun n : ℕ ↦ n * Po(coverRate k y n).real {k}) atTop
      (𝓝 (exp (-y) / k !)) := by
    have h := ((hratio.pow k).const_mul (exp (-y))).div_const (k ! : ℝ)
    rw [one_pow, mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_coe_coverRate k y, hlog, eventually_gt_atTop 0] with n hu hl hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hexp : exp (-(log n + k * log (log n) + y)) = exp (-y) / (n * log n ^ k) := by
      rw [exp_neg, exp_add, exp_add, exp_natCast_mul, exp_log hn', exp_log hl, exp_neg]
      field
    rw [poissonMeasure_real_singleton, hu, hexp, div_pow]
    field
  exact (IsEquivalent.refl.mul ((isEquivalent_poissonMeasure_real_Iic k).comp_tendsto
    (tendsto_coverRate k y))).symm.tendsto_nhds hatom

/-- For independent Poisson loads of mean `log n + k log log n + y`, the probability that each of
`n` bins holds more than `k` balls tends to `exp(-e^(-y) / k!)`. -/
private theorem tendsto_one_sub_poissonMeasure_real_Iic_pow :
    Tendsto (fun n : ℕ ↦ (1 - Po(coverRate k y n).real (Set.Iic k)) ^ n) atTop
      (𝓝 (exp (-(exp (-y) / k !)))) := by
  simp only [sub_eq_add_neg]
  exact Real.tendsto_one_add_pow_exp_of_tendsto <| by
    simpa only [mul_neg] using (tendsto_natCast_mul_poissonMeasure_real_Iic k y).neg

/-! ### The number of balls -/

variable {k y} {x : ℝ} {N : ℕ → ℕ}

/-- If `N(n) = n log n + k n log log n + x n + o(n)`, then `N(n)` differs from
`n (log n + k log log n + y)` by `(x - y) n + o(n)`. -/
private theorem tendsto_sub_mul_coverRate_div (y : ℝ)
    (hN : Tendsto (fun n : ℕ ↦
      ((N n : ℝ) - n * log n - k * n * log (log n) - x * n) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((N n : ℝ) - (n * coverRate k y n : ℝ≥0)) / n) atTop (𝓝 (x - y)) := by
  have h := hN.add_const (x - y)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_coe_coverRate k y, eventually_ne_atTop 0] with n hu hn
  rw [NNReal.coe_mul, NNReal.coe_natCast, hu]
  field

/-- If `N(n) = n log n + k n log log n + x n + o(n)` and `y ≠ x`, then a Poisson variable of mean
`m = n (log n + k log log n + y)` is at least as far from `m` as `N(n)` is with probability
tending to `0`. By Chebyshev's inequality this probability is at most `m / (N(n) - m)^2`, where
`m = o(n^2)` and `(N(n) - m) / n → x - y ≠ 0`. -/
private theorem tendsto_poissonMeasure_real_abs_sub_le (hxy : x - y ≠ 0)
    (hN : Tendsto (fun n : ℕ ↦
      ((N n : ℝ) - n * log n - k * n * log (log n) - x * n) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Po(n * coverRate k y n).real
      {j | |(N n : ℝ) - (n * coverRate k y n : ℝ≥0)| ≤ |(j : ℝ) - (n * coverRate k y n : ℝ≥0)|})
      atTop (𝓝 0) := by
  have hdiff := tendsto_sub_mul_coverRate_div y hN
  have hrate : Tendsto (fun n : ℕ ↦ (coverRate k y n : ℝ) / n) atTop (𝓝 0) := by
    have h : (fun n : ℕ ↦ log n + k * log (log n) + y) =o[atTop] fun n : ℕ ↦ (n : ℝ) :=
      ((Real.isEquivalent_log_add_mul_log_log_add k y).trans_isLittleO
        isLittleO_log_id_atTop).comp_tendsto tendsto_natCast_atTop_atTop
    refine h.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_coe_coverRate k y] with n hu
    rw [hu]
  have hlim := hrate.div (hdiff.pow 2) (pow_ne_zero 2 hxy)
  rw [zero_div] at hlim
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [hdiff.eventually_ne hxy, eventually_ne_atTop 0] with n hne hn
  refine (poissonMeasure_real_le_abs_sub_le _ (abs_pos.2 (div_ne_zero_iff.1 hne).1)).trans_eq ?_
  rw [Pi.div_apply, sq_abs, NNReal.coe_mul, NNReal.coe_natCast]
  field

/-- For `y < x`, a Poisson variable of mean `n (log n + k log log n + y)` exceeds
`N(n) = n log n + k n log log n + x n + o(n)` with probability tending to `0`. -/
private theorem tendsto_poissonMeasure_real_Ioi (hyx : y < x)
    (hN : Tendsto (fun n : ℕ ↦
      ((N n : ℝ) - n * log n - k * n * log (log n) - x * n) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Po(n * coverRate k y n).real (Set.Ioi (N n))) atTop (𝓝 0) := by
  have hpos := sub_pos.2 hyx
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_poissonMeasure_real_abs_sub_le hpos.ne' hN)
  filter_upwards [(tendsto_sub_mul_coverRate_div y hN).eventually_const_lt hpos,
    eventually_gt_atTop 0] with n hdiv hn
  have hle := ((div_pos_iff_of_pos_right (Nat.cast_pos.2 hn)).1 hdiv).le
  exact measureReal_mono fun j hj ↦
    abs_le_abs_of_nonneg hle (sub_le_sub_right (Nat.cast_le.2 (Set.mem_Ioi.1 hj).le) _)

/-- For `y > x`, a Poisson variable of mean `n (log n + k log log n + y)` is smaller than
`N(n) = n log n + k n log log n + x n + o(n)` with probability tending to `0`. -/
private theorem tendsto_poissonMeasure_real_Iio (hxy : x < y)
    (hN : Tendsto (fun n : ℕ ↦
      ((N n : ℝ) - n * log n - k * n * log (log n) - x * n) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Po(n * coverRate k y n).real (Set.Iio (N n))) atTop (𝓝 0) := by
  have hneg := sub_neg.2 hxy
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_poissonMeasure_real_abs_sub_le hneg.ne hN)
  filter_upwards [(tendsto_sub_mul_coverRate_div y hN).eventually_lt_const hneg] with n hdiv
  have hle := (neg_of_div_neg_left hdiv n.cast_nonneg).le
  exact measureReal_mono fun j hj ↦
    abs_le_abs_of_nonpos hle (sub_le_sub_right (Nat.cast_le.2 (Set.mem_Iio.1 hj).le) _)

end Rate

/-! ### Comparison of the two models -/

section Comparison

variable {n : ℕ} [NeZero n] (N k : ℕ) (u : ℝ≥0)

/-- Independent Poisson loads of mean `u`, written with the total rate `n u` and equal weights,
all exceed `k` with probability `(1 - P(Po(u) ≤ k))^n`. -/
private theorem pi_poissonMeasure_real_Ici :
    (Measure.pi fun i : Fin n ↦ Po(n * u *
      (StdSimplex.barycenter : StdSimplex ℝ (Fin n)).toNNReal.weights i)).real
        (Set.Ici fun _ ↦ k + 1) = (1 - Po(u).real (Set.Iic k)) ^ n := by
  have hn : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  simp only [weights_toNNReal_barycenter_apply, Fintype.card_fin, mul_right_comm _ u,
    mul_inv_cancel₀ hn, one_mul]
  rw [← probReal_compl_eq_one_sub .of_discrete, Set.compl_Iic, ← Set.Ici_add_one_eq_Ioi,
    ← Set.pi_univ_Ici, measureReal_def, Measure.pi_pi, prod_const, card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, measureReal_def]

/-- The probability that each of `n ≥ 1` bins holds more than `k` of `N` balls, as a probability
under the multinomial law with equal weights. -/
private theorem uniformOn_real_forall_succ_le_load :
    (uniformOn (Set.univ : Set (Fin N → Fin n))).real {ω | ∀ j, k + 1 ≤ load 1 ω j} =
      (multinomialMeasure N (StdSimplex.barycenter : StdSimplex ℝ (Fin n)).toNNReal).real
        (Set.Ici fun _ ↦ k + 1) := by
  have hlaw := map_load_one_uniformOn (J := Fin N) (I := Fin n)
  have hpre : {ω : Fin N → Fin n | ∀ j, k + 1 ≤ load 1 ω j} =
      load 1 ⁻¹' Set.Ici fun _ ↦ k + 1 := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, Pi.le_def]
  rw [Fintype.card_fin] at hlaw
  rw [← hlaw, map_measureReal_apply .of_discrete .of_discrete, hpre]

/-- The probability that all of `n` independent Poisson loads of mean `u` exceed `k` is at most
that for the loads of `N` balls plus `P(Po(n u) > N)`. -/
private theorem one_sub_poissonMeasure_real_Iic_pow_le :
    (1 - Po(u).real (Set.Iic k)) ^ n ≤
      (uniformOn (Set.univ : Set (Fin N → Fin n))).real {ω | ∀ j, k + 1 ≤ load 1 ω j} +
        Po(n * u).real (Set.Ioi N) := by
  have := isProbabilityMeasure_multinomialMeasure N
    (StdSimplex.barycenter : StdSimplex ℝ (Fin n)).toNNReal
  rw [← pi_poissonMeasure_real_Ici, uniformOn_real_forall_succ_le_load]
  simp only [measureReal_def]
  exact ENNReal.toReal_le_add
    (StdSimplex.pi_poissonMeasure_le_multinomialMeasure_add _ _ N (.Ici _))
    (by finiteness) (by finiteness)

/-- The probability that all loads of `N` balls in `n` bins exceed `k` is at most that for `n`
independent Poisson loads of mean `u` plus `P(Po(n u) < N)`. -/
private theorem uniformOn_real_forall_succ_le_load_le :
    (uniformOn (Set.univ : Set (Fin N → Fin n))).real {ω | ∀ j, k + 1 ≤ load 1 ω j} ≤
      (1 - Po(u).real (Set.Iic k)) ^ n + Po(n * u).real (Set.Iio N) := by
  rw [← pi_poissonMeasure_real_Ici, uniformOn_real_forall_succ_le_load]
  simp only [measureReal_def]
  exact ENNReal.toReal_le_add
    (StdSimplex.multinomialMeasure_le_pi_poissonMeasure_add _ _ N (.Ici _))
    (by finiteness) (by finiteness)

end Comparison

/-! ### The limit -/

/-- **The Erdős–Rényi limit** (Erdős–Rényi 1961, formula (2)). Let `r ≥ 1`, let `x` be real, and
let `N(n) = n log n + (r - 1) n log log n + x n + o(n)`. The probability that each of `n` bins
receives at least `r` of `N(n)` uniformly thrown balls tends to `exp(-e^(-x) / (r - 1)!)`.

For `r = 1` this is the coupon collector's limit
`Real.tendsto_uniformOn_real_forall_one_le_card`. For `r = 0` the event always holds, so its
probability tends to `1` and not to the value `exp(-e^(-x))` of the formula with `(0 - 1)! = 1`. -/
theorem tendsto_forall_le_load {r : ℕ} (hr : 1 ≤ r) (x : ℝ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦
      ((N n : ℝ) - n * log n - (r - 1 : ℝ) * n * log (log n) - x * n) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (uniformOn (Set.univ : Set (Fin (N n) → Fin n))).real
      {ω | ∀ j, r ≤ load 1 ω j}) atTop (𝓝 (exp (-(exp (-x) / (r - 1)!)))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.cast_add_one, add_sub_cancel_right] at hN
  rw [Nat.add_sub_cancel]
  have hcont : Continuous fun y : ℝ ↦ exp (-(exp (-y) / k !)) := by fun_prop
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · -- Compare with Poisson loads for some `y < x`.
    obtain ⟨y, hay, hyx⟩ := (((hcont.tendsto x).eventually_const_lt ha).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Iio x))).exists
    have h := (tendsto_one_sub_poissonMeasure_real_Iic_pow k y).sub
      (tendsto_poissonMeasure_real_Ioi hyx hN)
    rw [sub_zero] at h
    filter_upwards [h.eventually_const_lt hay, eventually_ne_atTop 0] with n hlt hn
    have : NeZero n := ⟨hn⟩
    exact hlt.trans_le (sub_le_iff_le_add.2 (one_sub_poissonMeasure_real_Iic_pow_le _ _ _))
  · -- Compare with Poisson loads for some `y > x`.
    obtain ⟨y, hya, hxy⟩ := (((hcont.tendsto x).eventually_lt_const ha).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi x))).exists
    have h := (tendsto_one_sub_poissonMeasure_real_Iic_pow k y).add
      (tendsto_poissonMeasure_real_Iio hxy hN)
    rw [add_zero] at h
    filter_upwards [h.eventually_lt_const hya, eventually_ne_atTop 0] with n hlt hn
    have : NeZero n := ⟨hn⟩
    exact (uniformOn_real_forall_succ_le_load_le _ _ _).trans_lt hlt

/-- **The coupon collector's limit, with bin counts.** If `N(n) = n log n + x n + o(n)`, the
probability that every one of `n` bins receives at least one of `N(n)` uniformly thrown balls,
`1 ≤ #{i | ω i = j}` for all `j`, tends to `exp(-e^(-x))`. -/
theorem _root_.Real.tendsto_uniformOn_real_forall_one_le_card (x : ℝ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - x * n) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (uniformOn (Set.univ : Set (Fin (N n) → Fin n))).real
      {ω | ∀ j, 1 ≤ #{i | ω i = j}}) atTop (𝓝 (exp (-exp (-x)))) := by
  simpa using tendsto_forall_le_load le_rfl x (by simpa using hN)

/-- **The coupon collector's limit** (Erdős–Rényi, formula (2) with `m = 1`). If
`N(n) = n log n + x n + o(n)`, the probability that `N(n)` balls thrown uniformly into `n` bins
hit every bin tends to `exp(-e^(-x))`. -/
theorem _root_.Real.tendsto_uniformOn_real_surjective (x : ℝ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - x * n) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (uniformOn (Set.univ : Set (Fin (N n) → Fin n))).real
      {ω | Function.Surjective ω}) atTop (𝓝 (exp (-exp (-x)))) := by
  simpa only [Finset.one_le_card, Finset.filter_nonempty_iff, mem_univ, true_and,
    Function.Surjective] using x.tendsto_uniformOn_real_forall_one_le_card hN

/-! ### Example -/

/-- Four balls put at least two balls in each of two bins with probability `C(4, 2) / 2^4 = 3/8`. -/
example : (uniformOn (Set.univ : Set (Fin 4 → Fin 2))).real {ω | ∀ j, 2 ≤ load 1 ω j} = 3 / 8 := by
  have hcard : Fintype.card {ω : Fin 4 → Fin 2 // ∀ j, 2 ≤ #{i | ω i = j}} = 6 := by decide
  rw [measureReal_def, uniformOn_toReal, Set.univ_inter, Nat.card_univ, Nat.card_fun]
  simp only [Set.mem_ofPred_eq, load_one_apply, Nat.cast_id, Nat.card_eq_fintype_card, hcard]
  norm_num

end TauCeti.Probability
