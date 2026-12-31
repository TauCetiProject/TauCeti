/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Algebra.Order.Field.GeomSum
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Overlap
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Basic.Real.Sign
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.MeasureTheory.Integral.Asymptotics
import TauCeti.MeasureTheory.Function.LpSeminorm.HalfLine
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.SchurTest
import TauCeti.Topology.Compactness.Normed

/-!
# Exponential integrals on the real line and radial exponentials

This file records integrability and evaluation of exponential integrands: on a half-line or the
whole real line, natural powers multiplied by an exponentially decaying factor, the exact rate at
which a bare exponential is integrable on a right half-line, and integrability and the integral
of the two-sided exponential; and, on a finite-dimensional real normed space, integrability of the
radial exponential `exp (-a ‖x‖)` for every additive Haar measure, by integrating in polar
coordinates, and the resulting `Lᵖ` membership of continuous functions decaying at that rate.
The radial exponential then bounds the overlap of two functions that decay exponentially about two
points: it decays exponentially in the distance between the points.

Mathlib supplies the *sufficient* direction of the right-half-line integrability criterion,
`integrableOn_exp_mul_Ioi`, for a negative rate.  `integrableOn_exp_mul_Ioi_iff` adds the converse,
which is what lets a caller describe an exponential-moment domain as an exact set rather than an
inclusion.

## Main results

* `TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi`: integrability on `(0, ∞)`.
* `TauCeti.integrableOn_rpow_mul_exp_mul_sub_mul_rpow`: integrability of
  `t ^ q * exp (a * t - b * t ^ p)` on `(0, ∞)` when `1 < p`, `-1 < q`, and `0 < b`.
* `TauCeti.integrableOn_exp_neg_mul_mul_rpow_mul_one_add_rpow`: integrability of
  `exp (-(b * t)) * t ^ s * (1 + t) ^ m` on `(0, ∞)` when `0 < b` and `-1 < s`, for every real `m`.
* `TauCeti.integral_pow_mul_exp_neg_mul_Ioi`: evaluation in terms of a factorial.
* `TauCeti.lintegral_ofReal_exp_neg_mul_mul_lintegral`: an iterated exponential integral is a
  Stieltjes-kernel integral.
* `TauCeti.integrableOn_Ioi_of_norm_le_mul_exp_neg_mul`: a measurable function bounded by
  `C * exp (-(c * t))` with `0 < c` is integrable on `(a, ∞)`.
* `TauCeti.integrableOn_exp_mul_Ioi_iff`: `exp (a * ·)` is integrable on `(c, ∞)` exactly when
  `a < 0`.
* `TauCeti.integrableOn_exp_mul_Iic_iff`: `exp (a * ·)` is integrable on `(-∞, c]` exactly when
  `0 < a`.
* `TauCeti.not_integrableOn_rpow_mul_exp_mul_Ioi`,
  `TauCeti.integrableOn_rpow_mul_exp_mul_Ioi_iff`,
  `TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos`: `x ↦ x ^ s * exp (a * x)` is not
  integrable on `(c, ∞)` for any `c : ℝ` when `0 < a`, and for `0 < c` is integrable on `(c, ∞)`
  precisely when `a < 0`, or `a = 0` and `s < -1`.
* `TauCeti.integrable_exp_neg_mul_pow_four_add_mul_sq_iff`: the quartic weight
  `exp (-λ x⁴ + b x²)` is integrable on `ℝ` exactly when `0 < λ`, or `λ = 0` and `b < 0`;
  `TauCeti.integrable_exp_neg_mul_pow_four_add_mul_sq` is the case `0 < λ`.
* `TauCeti.integrable_exp_neg_mul_abs`: `exp (-(a * |·|))` is integrable when `0 < a`.
* `TauCeti.integrable_sign_mul_exp_neg_mul_abs`: so is the odd two-sided exponential
  `sign · exp (-(a * |·|))`.
* `TauCeti.memLp_exp_neg_mul_abs`: it lies in every `Lᵖ` with `p ≠ 0`.
* `TauCeti.memLp_exp_neg_mul_Ioi`: the decaying exponential `exp (-a t)` lies in every `Lᵖ`,
  `p ≠ 0`, of a right half-line.
* `TauCeti.integral_exp_neg_mul_abs`: its integral is `2 / a`.
* `TauCeti.lintegral_ofReal_mul_exp_neg_mul_abs`: the same evaluation as a lower Lebesgue integral
  of `c * exp (-(a * |·|))`.
* `TauCeti.eLpNorm_le_of_enorm_le_lintegral_exp_neg_mul_abs`: an integral operator whose kernel is
  bounded by `c * exp (-(a * |t - s|))` is bounded on every `Lᵖ` with norm at most `2 c / a`.
* `TauCeti.integrable_exp_mul_I_mul_exp_neg_mul_abs`: the same times the oscillation
  `exp (b * x * I)`.
* `TauCeti.integrable_one_add_abs_rpow_mul_exp_neg_mul_abs`: `(1 + |·|) ^ K * exp (-(a * |·|))`
  is integrable for every `K : ℝ` when `0 < a`.
* `TauCeti.tendsto_one_add_abs_rpow_mul_exp_neg_mul_abs`: it tends to `0` along `cocompact ℝ`.
* `TauCeti.ae_norm_neg_le_one_add_abs_rpow_mul_exp_neg_mul_abs`: reflecting `y ↦ -y` preserves
  the polynomial–exponential decay bound `‖g y‖ ≤ C (1 + |y|) ^ R e^{-α |y|}` almost everywhere.
* `TauCeti.integrable_exp_neg_mul_norm`: `exp (-(a * ‖·‖))` is integrable on a finite-dimensional
  space when `0 < a`.
* `TauCeti.integrable_exp_neg_norm_rpow`: so is `exp (-‖·‖ ^ q)` when `0 < q`.
* `TauCeti.memLp_exp_neg_mul_norm`: it lies in every `Lᵖ` with `p ≠ 0`.
* `Continuous.memLp_of_isBigO_exp_neg_mul_norm`: so does every continuous function which is
  `O(exp (-(a * ‖·‖)))` at infinity.
* `TauCeti.integral_norm_mul_norm_le_mul_exp_neg_mul_norm`: two functions decaying
  exponentially at rates `c₁` and `c₂` about points at distance `‖a‖` overlap, after integration,
  by `O(exp (-(c' ‖a‖)))` for every `0 ≤ c'` with `c' < c₁` and `c' ≤ c₂`, with an explicit
  constant depending only on the two decay constants.
  `TauCeti.exists_integral_mul_le_mul_exp_neg_mul_norm_of_forall_lt` restates the bound for
  nonnegative functions decaying at every rate below a threshold. The pointwise overlap bounds
  are in `TauCeti.Analysis.SpecialFunctions.Exp.Overlap`.
* `TauCeti.integral_mul_le_mul_exp_of_forall_le_norm_sub`: the same for functions decaying in the
  distance to two finite multisets of centres at distance at least `δ` from each other: their
  overlap integral is `O(exp (-(c δ)))`, with a constant depending only on the decay constants and
  the number of centres. It integrates the radial exponentials about finitely many centres,
  `TauCeti.integrable_sum_map_exp_neg_mul_norm_sub` and
  `TauCeti.integral_sum_map_exp_neg_mul_norm_sub`.
* `TauCeti.integrable_norm_mul_norm_comp_add`, `TauCeti.integrable_mul_comp_add`: the overlap of
  an exponentially decaying function with a translate of a bounded one is integrable, and
  `TauCeti.integrable_mul_comp_add_of_forall_lt` restates this for nonnegative functions decaying
  at every rate below a threshold.
* `TauCeti.locallyIntegrableOn_of_integrableOn_exp_neg_mul_smul`: for any measure `μ` with
  `NullSingletonClass μ`, integrability of `t ↦ exp (-(p * t)) • f t` on `(a, ∞)` implies
  `LocallyIntegrableOn f (Ici a) μ`.
* `TauCeti.integrableOn_exp_neg_mul_mul_pow_smul_of_lt`: integrability of
  `t ↦ exp (-(q * t)) • f t` on `(0, ∞)` with respect to `μ` implies integrability of all
  polynomial moments `t ↦ (exp (-(p * t)) * t ^ j) • f t` for every `p > q`.
* `TauCeti.integrableOn_exp_neg_mul_mul_pow_smul_of_isBigO_one`: exponential-polynomial moment
  integrability on `(0, ∞)` for a function continuous on `[0, ∞)` and bounded at `+∞`.
* `TauCeti.integrableOn_and_norm_integral_exp_neg_mul_mul_pow_smul_le`: quantitative moment
  integrability and norm bound on `(0, ∞)` for a locally integrable function bounded almost
  everywhere on a tail. `TauCeti.integrableOn_exp_neg_mul_smul_of_ae_norm_le` is the absolute
  convergence of the Laplace integral of such a function.
* `TauCeti.integrableOn_exp_neg_mul_smul_of_isBigO_id`,
  `TauCeti.integrableOn_exp_neg_mul_smul_of_forall_integral_norm_le`: the Laplace integral of a
  function locally integrable on `[0, ∞)` converges absolutely at every real `x > 0` if the function
  grows at most linearly, or if its integrals over intervals of a fixed length are bounded.
* `TauCeti.memLp_exp_mul_mul_of_eventually_eq`,
  `TauCeti.not_memLp_exp_mul_of_eventually_eq_one`: a cutoff `χ` equal to `1` near `-∞` and `0`
  near `+∞` stays in every `Lᵖ` against a growing exponential, `exp (c s) χ s` for `c > 0`, but
  against a weight `w` bounded below near `-∞` the product `exp (w s) χ s` is in no `Lᵖ` with
  `0 < p < ∞`.
* `TauCeti.memLp_exp_mul_smul_exp_neg_smul_add_smul`: if `exp (c s - w s)` is bounded and
  `exp (c s) χ s ∈ Lᵖ(μ)`, then `exp (c s) • (exp (-w s) • x s + χ s • d) ∈ Lᵖ(μ)` for every
  `x ∈ Lᵖ(μ)`.
* `TauCeti.norm_integral_Ioi_le_of_norm_le_mul_exp`,
  `TauCeti.tendsto_integral_Ioi_of_norm_le_mul_exp`: if `‖f t‖ ≤ C * exp (-(a * t))` for almost
  every `t > x`, where `0 < a`, then `‖∫ t in Ioi x, f t‖ ≤ C / a * exp (-(a * x))`, and dominated
  convergence for almost everywhere strongly measurable functions with such a norm bound.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- A function on `(a, ∞)` bounded in norm by `C * exp (-(c * t))` with `0 < c` is integrable. -/
theorem integrableOn_Ioi_of_norm_le_mul_exp_neg_mul {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    {C c a : ℝ} (hc : 0 < c) (hg : AEStronglyMeasurable g (volume.restrict (Ioi a)))
    (hb : ∀ t ∈ Ioi a, ‖g t‖ ≤ C * Real.exp (-(c * t))) : IntegrableOn g (Ioi a) := by
  simp only [← neg_mul] at hb
  exact ((exp_neg_integrableOn_Ioi a hc).const_mul C).mono' hg
    ((ae_restrict_mem measurableSet_Ioi).mono hb)

/-- Natural powers times an exponentially decaying factor are integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_exp_neg_mul_Ioi (n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(b * t))) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := (n : ℝ)) (b := b)
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)) one_pos hb
  simpa only [Real.rpow_one, Real.rpow_natCast, neg_mul] using h

/-- For `1 < p`, `-1 < q`, and `0 < b`, a linear drift `a * t` in the exponent is dominated by
`-b * t ^ p`, so `t ^ q * exp (a * t - b * t ^ p)` is integrable on `(0, ∞)`. -/
theorem integrableOn_rpow_mul_exp_mul_sub_mul_rpow {p q b : ℝ} (hp : 1 < p) (hq : -1 < q)
    (hb : 0 < b) (a : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ q * Real.exp (a * t - b * t ^ p)) (Set.Ioi 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set M : ℝ := max 1 ((2 * |a| / b) ^ (p - 1)⁻¹)
  have hmajor : IntegrableOn
      (fun t : ℝ => Real.exp (|a| * M) * (t ^ q * Real.exp (-(b / 2) * t ^ p))) (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow hq hp0 (half_pos hb)).const_mul _
  refine hmajor.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hexp : a * t - b * t ^ p ≤ |a| * M - b / 2 * t ^ p := by
    have hat : a * t ≤ |a| * t := mul_le_mul_of_nonneg_right (le_abs_self a) ht.le
    rcases le_total t M with htM | hMt
    · have h1 : |a| * t ≤ |a| * M := mul_le_mul_of_nonneg_left htM (abs_nonneg a)
      have h2 : 0 ≤ b / 2 * t ^ p := by positivity
      linarith
    · have h2ab : 2 * |a| / b ≤ t ^ (p - 1) := by
        rcases eq_or_lt_of_le (abs_nonneg a) with ha0 | ha0
        · rw [← ha0, mul_zero, zero_div]; positivity
        · have hbase : 0 < 2 * |a| / b := by positivity
          calc 2 * |a| / b
              = ((2 * |a| / b) ^ (p - 1)⁻¹) ^ (p - 1) := by
                  rw [← Real.rpow_mul hbase.le, inv_mul_cancel₀ hp1.ne', Real.rpow_one]
            _ ≤ M ^ (p - 1) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hp1.le
            _ ≤ t ^ (p - 1) := Real.rpow_le_rpow (by positivity) hMt hp1.le
      have hbt : 2 * |a| ≤ t ^ (p - 1) * b := (div_le_iff₀ hb).mp h2ab
      have hbtp : 2 * (|a| * t) ≤ b * t ^ p := by
        calc 2 * (|a| * t) = (2 * |a|) * t := by ring
          _ ≤ (t ^ (p - 1) * b) * t := mul_le_mul_of_nonneg_right hbt ht.le
          _ = b * (t ^ (p - 1) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = b * t ^ p := by rw [← Real.rpow_add ht, sub_add_cancel]
      have hM0 : 0 ≤ |a| * M := mul_nonneg (abs_nonneg a) (zero_le_one.trans (le_max_left _ _))
      linarith
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht q) (Real.exp_pos _)),
    mul_left_comm, ← Real.exp_add]
  gcongr
  linarith

/-- The weight `exp (-(b * t)) * t ^ s * (1 + t) ^ m` is integrable on `(0, ∞)` for `0 < b`,
`-1 < s` and every real `m`. -/
theorem integrableOn_exp_neg_mul_mul_rpow_mul_one_add_rpow {b s : ℝ} (hb : 0 < b) (hs : -1 < s)
    (m : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(b * t)) * t ^ s * (1 + t) ^ m) (Ioi 0) := by
  have hint {q : ℝ} (hq : -1 < q) :
      IntegrableOn (fun t : ℝ ↦ t ^ q * Real.exp (-(b * t))) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow hq one_pos hb
  have hM : 0 ≤ max 0 m := le_max_left 0 m
  refine (((hint hs).add (hint (by linarith : -1 < s + max 0 m))).const_mul
    (2 ^ max 0 m)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hle : (1 + t) ^ m ≤ 2 ^ max 0 m * (1 + t ^ max 0 m) := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right 0 m)).trans ?_
    have h2 : (0 : ℝ) < 2 ^ max 0 m := by positivity
    have htm := Real.rpow_nonneg ht.le (max 0 m)
    rcases le_total t 1 with ht1 | ht1
    · have := Real.rpow_le_rpow (by positivity) (by linarith : 1 + t ≤ 2) hM
      nlinarith
    · have := Real.rpow_le_rpow (by positivity) (by linarith : 1 + t ≤ 2 * t) hM
      rw [Real.mul_rpow zero_le_two ht.le] at this
      nlinarith
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, Real.rpow_add ht]
  calc Real.exp (-(b * t)) * t ^ s * (1 + t) ^ m
      ≤ Real.exp (-(b * t)) * t ^ s * (2 ^ max 0 m * (1 + t ^ max 0 m)) := by gcongr
    _ = _ := by ring

/-- The integral of a natural power times an exponentially decaying factor on `(0, ∞)`. -/
theorem integral_pow_mul_exp_neg_mul_Ioi (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ in Set.Ioi 0, t ^ n * Real.exp (-(a * t)) = n.factorial / a ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := ((n + 1 : ℕ) : ℝ)) (r := a) (by positivity) ha
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    Real.Gamma_nat_eq_factorial] at h
  have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by norm_num
  rw [hcast, Real.rpow_natCast] at h
  have h' : ∫ t : ℝ in Set.Ioi 0, t ^ n * Real.exp (-(a * t)) =
      (1 / a) ^ (n + 1) * n.factorial := by
    rw [← h]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp
    rw [Real.rpow_natCast t n]
  rw [h', one_div, div_eq_mul_inv, inv_pow]
  ring

/-- **The Stieltjes kernel is an iterated exponential integral.** Swapping the two integrations
turns the outer Laplace integral of the inner one into the Stieltjes integral of `ν`. -/
theorem lintegral_ofReal_exp_neg_mul_mul_lintegral (ν : Measure ℝ≥0) [SFinite ν] {t : ℝ}
    (ht : 0 < t) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(t * s))) *
        ∫⁻ x : ℝ≥0, ENNReal.ofReal (Real.exp (-(s * (x : ℝ)))) ∂ν
      = ∫⁻ x : ℝ≥0, ENNReal.ofReal (t + (x : ℝ))⁻¹ ∂ν := by
  have hmeas : AEMeasurable (Function.uncurry fun (s : ℝ) (x : ℝ≥0) =>
      ENNReal.ofReal (Real.exp (-((t + (x : ℝ)) * s))))
      ((volume.restrict (Ioi (0 : ℝ))).prod ν) := by
    refine Measurable.aemeasurable ?_
    simp only [Function.uncurry_def]
    fun_prop
  calc
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(t * s))) *
          ∫⁻ x : ℝ≥0, ENNReal.ofReal (Real.exp (-(s * (x : ℝ)))) ∂ν
        = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x : ℝ≥0,
            ENNReal.ofReal (Real.exp (-((t + (x : ℝ)) * s))) ∂ν := by
          refine lintegral_congr fun s => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2
          ring
    _ = ∫⁻ x : ℝ≥0, (∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-((t + (x : ℝ)) * s)))) ∂ν := lintegral_lintegral_swap hmeas
    _ = ∫⁻ x : ℝ≥0, ENNReal.ofReal (t + (x : ℝ))⁻¹ ∂ν := by
          refine lintegral_congr fun x => ?_
          have htx : 0 < t + (x : ℝ) := add_pos_of_pos_of_nonneg ht x.coe_nonneg
          have hint : IntegrableOn
              (fun s : ℝ => Real.exp (-((t + (x : ℝ)) * s))) (Ioi 0) := by
            simpa only [pow_zero, one_mul] using
              integrableOn_pow_mul_exp_neg_mul_Ioi 0 htx
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (.of_forall fun s => (Real.exp_pos _).le)]
          simpa using congrArg ENNReal.ofReal
            (integral_pow_mul_exp_neg_mul_Ioi 0 htx)

/-- The radial exponential `exp (-(a * ‖x‖))` is integrable for every additive Haar measure on a
finite-dimensional real normed space, when `0 < a`. -/
theorem integrable_exp_neg_mul_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E ↦ Real.exp (-(a * ‖x‖))) μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : CompactSpace E := Finite.compactSpace
    exact (integrable_const (1 : ℝ)).congr (.of_forall fun x ↦ by simp [Subsingleton.elim x 0])
  · refine (integrable_fun_norm_addHaar μ (f := fun t ↦ Real.exp (-(a * t)))).mpr ?_
    simpa only [smul_eq_mul] using integrableOn_pow_mul_exp_neg_mul_Ioi _ ha

/-- The radial weight `exp (-‖x‖ ^ q)` is integrable for every additive Haar measure on a
finite-dimensional real normed space, when `0 < q`: in polar coordinates this is the convergence
of `∫₀^∞ r ^ (n - 1) exp (-r ^ q) dr`. -/
theorem integrable_exp_neg_norm_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {q : ℝ} (hq : 0 < q) :
    Integrable (fun x : E ↦ Real.exp (-‖x‖ ^ q)) μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : CompactSpace E := Finite.compactSpace
    exact (integrable_const (Real.exp (-‖(0 : E)‖ ^ q))).congr
      (.of_forall fun x ↦ by rw [Subsingleton.elim x 0])
  · refine (integrable_fun_norm_addHaar μ (f := fun r ↦ Real.exp (-r ^ q))).mpr
      ((integrableOn_rpow_mul_exp_neg_rpow (s := ((Module.finrank ℝ E - 1 : ℕ) : ℝ))
        (neg_one_lt_zero.trans_le (Nat.cast_nonneg _)) hq).congr_fun (fun r _ ↦ ?_)
        measurableSet_Ioi)
    simp only [Real.rpow_natCast, smul_eq_mul]

/-- The radial exponential `exp (-a ‖x‖)` lies in every `Lᵖ`, `p ≠ 0`, for every additive Haar
measure on a finite-dimensional real normed space, when `0 < a`: its `p`-th power is the radial
exponential with rate `p a`. -/
theorem memLp_exp_neg_mul_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {a : ℝ} (ha : 0 < a) (p : ℝ≥0∞) (hp0 : p ≠ 0) :
    MemLp (fun x : E ↦ Real.exp (-(a * ‖x‖))) p μ := by
  have hm : AEStronglyMeasurable (fun x : E ↦ Real.exp (-(a * ‖x‖))) μ :=
    (by fun_prop : Continuous fun x : E ↦ Real.exp (-(a * ‖x‖))).aestronglyMeasurable
  rcases eq_or_ne p ∞ with rfl | hptop
  · refine memLp_top_of_bound hm 1 (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    positivity
  · rw [← integrable_norm_rpow_iff hm hp0 hptop]
    refine (integrable_exp_neg_mul_norm μ (mul_pos (ENNReal.toReal_pos hp0 hptop) ha)).congr
      (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
    ring_nf

/-- A continuous function which is `O(exp (-a ‖x‖))` at infinity, for some `0 < a`, lies in every
`Lᵖ`, `p ≠ 0`, for every additive Haar measure on a finite-dimensional real normed space. -/
theorem _root_.Continuous.memLp_of_isBigO_exp_neg_mul_norm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F] {f : E → F}
    (hf : Continuous f) {a : ℝ} (ha : 0 < a)
    (hdec : f =O[Filter.cocompact E] fun x ↦ Real.exp (-(a * ‖x‖))) (p : ℝ≥0∞) (hp : p ≠ 0) :
    MemLp f p μ := by
  obtain ⟨C, hC⟩ := hdec.bound
  obtain ⟨K, hK⟩ := exists_forall_le_mul_exp_of_eventually_le hf.norm
    (hC.mono fun x hx ↦ by rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hx)
  refine ((memLp_exp_neg_mul_norm μ ha p hp).const_mul K).of_le hf.aestronglyMeasurable
    (.of_forall fun x ↦ (hK x).trans ?_)
  rw [Real.norm_eq_abs]
  exact le_abs_self _

section Overlap

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [SeminormedAddCommGroup F] [SeminormedAddCommGroup G] {K L c : ℝ}

/-- **Overlap of exponentially decaying functions, integrated.** If `‖f z‖ ≤ K exp (-(c₁ ‖z‖))`
and `‖g z‖ ≤ L exp (-(c₂ ‖z‖))` on a finite-dimensional space, then for every rate `0 ≤ c'` with
`c' < c₁` and `c' ≤ c₂` the overlap integral `∫ ‖f z‖ ‖g (z + a)‖` of `f` with the translate
`g (· + a)` is at most `K L (∫ exp (-((c₁ - c') ‖z‖))) exp (-(c' ‖a‖))`, for every additive Haar
measure. The constant depends on `f` and `g` only through `K` and `L`. -/
theorem integral_norm_mul_norm_le_mul_exp_neg_mul_norm {f : E → F} {g : E → G} {c₁ c₂ c' : ℝ}
    (hc'₀ : 0 ≤ c') (hc'₁ : c' < c₁) (hc'₂ : c' ≤ c₂)
    (hf : ∀ z, ‖f z‖ ≤ K * Real.exp (-(c₁ * ‖z‖)))
    (hg : ∀ z, ‖g z‖ ≤ L * Real.exp (-(c₂ * ‖z‖))) (a : E) :
    ∫ z, ‖f z‖ * ‖g (z + a)‖ ∂μ ≤
      K * L * (∫ z, Real.exp (-((c₁ - c') * ‖z‖)) ∂μ) * Real.exp (-(c' * ‖a‖)) := by
  have hint := integrable_exp_neg_mul_norm μ (sub_pos.2 hc'₁)
  calc ∫ z, ‖f z‖ * ‖g (z + a)‖ ∂μ
      ≤ ∫ z, K * L * Real.exp (-(c' * ‖a‖)) * Real.exp (-((c₁ - c') * ‖z‖)) ∂μ :=
        integral_mono_of_nonneg (.of_forall fun z ↦ by positivity) (hint.const_mul _)
          (.of_forall fun z ↦ norm_mul_norm_le_mul_exp_mul_exp hc'₀ hc'₂ hf hg z a)
    _ = K * L * Real.exp (-(c' * ‖a‖)) * ∫ z, Real.exp (-((c₁ - c') * ‖z‖)) ∂μ :=
        integral_const_mul _ _
    _ = _ := by ring

/-- **Integrability of the overlap of an exponentially decaying function with a bounded one.**
If `f` and `g` are almost everywhere strongly measurable with `‖f z‖ ≤ K exp (-(c ‖z‖))` for some
`0 < c` on a finite-dimensional space and `‖g z‖ ≤ L`, then the overlap `‖f z‖ ‖g (z + a)‖` of
`f` with the translate `g (· + a)` is integrable for every additive Haar measure. -/
theorem integrable_norm_mul_norm_comp_add {f : E → F} {g : E → G} (hc : 0 < c)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf : ∀ z, ‖f z‖ ≤ K * Real.exp (-(c * ‖z‖))) (hg : ∀ z, ‖g z‖ ≤ L) (a : E) :
    Integrable (fun z ↦ ‖f z‖ * ‖g (z + a)‖) μ := by
  refine ((integrable_exp_neg_mul_norm μ hc).const_mul (K * L)).mono'
    (hfm.norm.mul (hgm.comp_quasiMeasurePreserving
      (measurePreserving_add_right μ a).quasiMeasurePreserving).norm)
    (.of_forall fun z ↦ ?_)
  have hK : 0 ≤ K * Real.exp (-(c * ‖z‖)) := (norm_nonneg _).trans (hf z)
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖f z‖ * ‖g (z + a)‖ ≤ K * Real.exp (-(c * ‖z‖)) * L :=
        mul_le_mul (hf z) (hg _) (norm_nonneg _) hK
    _ = K * L * Real.exp (-(c * ‖z‖)) := by ring

/-- **Integrability of the product of an exponentially decaying function with a bounded one.**
In a normed ring, if `f` and `g` are almost everywhere strongly measurable with
`‖f z‖ ≤ K exp (-(c ‖z‖))` for some `0 < c` on a finite-dimensional space and `‖g z‖ ≤ L`, then
the product `f z * g (z + a)` of `f` with the translate `g (· + a)` is integrable for every
additive Haar measure. -/
theorem integrable_mul_comp_add {R : Type*} [NonUnitalNormedRing R] {f g : E → R} (hc : 0 < c)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf : ∀ z, ‖f z‖ ≤ K * Real.exp (-(c * ‖z‖))) (hg : ∀ z, ‖g z‖ ≤ L) (a : E) :
    Integrable (fun z ↦ f z * g (z + a)) μ :=
  (integrable_norm_mul_norm_comp_add μ hc hfm hgm hf hg a).mono'
    (hfm.mul (hgm.comp_quasiMeasurePreserving
      (measurePreserving_add_right μ a).quasiMeasurePreserving))
    (.of_forall fun _ ↦ norm_mul_le _ _)

/-- **Overlap of nonnegative functions decaying at every rate below `r`, integrated.** If
`0 ≤ f`, `0 ≤ g` and both are at most `K exp (-(c ‖z‖))` for every rate `c < r`, with `K`
depending on `c`, then `∫ f z g (z + a) ≤ K exp (-(c ‖a‖))` for every rate `c < r`, on a
finite-dimensional space with an additive Haar measure. -/
theorem exists_integral_mul_le_mul_exp_neg_mul_norm_of_forall_lt {f g : E → ℝ} {r : ℝ}
    (hf₀ : ∀ z, 0 ≤ f z) (hg₀ : ∀ z, 0 ≤ g z)
    (hf : ∀ c < r, ∃ K, ∀ z, f z ≤ K * Real.exp (-(c * ‖z‖)))
    (hg : ∀ c < r, ∃ K, ∀ z, g z ≤ K * Real.exp (-(c * ‖z‖))) (hr : 0 < r) (hc : c < r) :
    ∃ K, ∀ a, ∫ z, f z * g (z + a) ∂μ ≤ K * Real.exp (-(c * ‖a‖)) := by
  -- Spend a rate strictly between `max c 0` and `r` on the decay of `f` and `g`.
  obtain ⟨c₁, hc₁, hc₁r⟩ := exists_between (max_lt hc hr)
  obtain ⟨Kf, hKf⟩ := hf c₁ hc₁r
  obtain ⟨Kg, hKg⟩ := hg c₁ hc₁r
  refine ⟨Kf * Kg * ∫ z, Real.exp (-((c₁ - max c 0) * ‖z‖)) ∂μ, fun a ↦ ?_⟩
  have h := integral_norm_mul_norm_le_mul_exp_neg_mul_norm μ (le_max_right c 0) hc₁ hc₁.le
    (f := f) (g := g) (fun w ↦ (Real.norm_of_nonneg (hf₀ w)).trans_le (hKf w))
    (fun w ↦ (Real.norm_of_nonneg (hg₀ w)).trans_le (hKg w)) a
  simp only [Real.norm_of_nonneg (hf₀ _), Real.norm_of_nonneg (hg₀ _)] at h
  have hKfg : 0 ≤ Kf * Kg * ∫ z, Real.exp (-((c₁ - max c 0) * ‖z‖)) ∂μ :=
    nonneg_of_mul_nonneg_left ((integral_nonneg fun z ↦ mul_nonneg (hf₀ z) (hg₀ _)).trans h)
      (Real.exp_pos _)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hKfg)
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (norm_nonneg a)))

/-- **Integrability of the overlap of nonnegative functions decaying at every rate below `r`.**
If `f` and `g` are nonnegative and almost everywhere strongly measurable, and both are at most
`K exp (-(c ‖z‖))` for every rate `c < r`, with `K` depending on `c`, then for `0 < r` the overlap
`f z g (z + a)` is integrable on a finite-dimensional space with an additive Haar measure. -/
theorem integrable_mul_comp_add_of_forall_lt {f g : E → ℝ} {r : ℝ}
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf₀ : ∀ z, 0 ≤ f z) (hg₀ : ∀ z, 0 ≤ g z)
    (hf : ∀ c < r, ∃ K, ∀ z, f z ≤ K * Real.exp (-(c * ‖z‖)))
    (hg : ∀ c < r, ∃ K, ∀ z, g z ≤ K * Real.exp (-(c * ‖z‖))) (hr : 0 < r) (a : E) :
    Integrable (fun z ↦ f z * g (z + a)) μ := by
  obtain ⟨Kf, hKf⟩ := hf (r / 2) (half_lt_self hr)
  obtain ⟨Kg, hKg⟩ := hg 0 hr
  exact integrable_mul_comp_add μ (half_pos hr) hfm hgm
    (fun z ↦ (Real.norm_of_nonneg (hf₀ z)).trans_le (hKf z))
    (fun z ↦ (Real.norm_of_nonneg (hg₀ z)).trans_le (by simpa using hKg z)) a

/-- **Radial exponentials about finitely many centres are integrable.** For `0 < a` and a finite
multiset `S` of centres, `z ↦ ∑_{x ∈ S} exp (-(a ‖z - x‖))` is integrable on a finite-dimensional
space for every additive Haar measure. -/
theorem integrable_sum_map_exp_neg_mul_norm_sub {a : ℝ} (ha : 0 < a) (S : Multiset E) :
    Integrable (fun z ↦ (S.map fun x ↦ Real.exp (-(a * ‖z - x‖))).sum) μ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ((integrable_exp_neg_mul_norm μ ha).comp_sub_right x).add ih

/-- **The integral of radial exponentials about finitely many centres.** For `0 < a` and a finite
multiset `S` of centres, `∫ ∑_{x ∈ S} exp (-(a ‖z - x‖)) = card S ∫ exp (-(a ‖z‖))` on a
finite-dimensional space, for every additive Haar measure. -/
theorem integral_sum_map_exp_neg_mul_norm_sub {a : ℝ} (ha : 0 < a) (S : Multiset E) :
    ∫ z, (S.map fun x ↦ Real.exp (-(a * ‖z - x‖))).sum ∂μ =
      Multiset.card S * ∫ z, Real.exp (-(a * ‖z‖)) ∂μ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    rw [integral_add ((integrable_exp_neg_mul_norm μ ha).comp_sub_right x)
      (integrable_sum_map_exp_neg_mul_norm_sub μ ha S), ih,
      integral_sub_right_eq_self (fun z ↦ Real.exp (-(a * ‖z‖)))]
    push_cast
    ring

/-- **Overlap of functions decaying away from separated finite sets of centres, integrated.**
Let `0 ≤ c < b`. Suppose that `0 ≤ f z ≤ K exp (-(b ρ))` whenever every point of the multiset
`S` is at distance at least `ρ` from `z`, that `0 ≤ g z ≤ L exp (-(b ρ))` whenever every point of
`T` is, and that every point of `S` is at distance at least `δ` from every point of `T`. Then on a
finite-dimensional space, for every additive Haar measure,

`∫ f z g z ≤ K L (card S ∫ exp (-((b - c) ‖z‖))) exp (-(c δ))`.

The constant depends on `f`, `g`, `S` and `T` only through `K`, `L` and the number of points
of `S`. -/
theorem integral_mul_le_mul_exp_of_forall_le_norm_sub {f g : E → ℝ} {S T : Multiset E}
    {b δ : ℝ} (hc : 0 ≤ c) (hcb : c < b) (hf₀ : ∀ z, 0 ≤ f z) (hg₀ : ∀ z, 0 ≤ g z)
    (hf : ∀ z ρ, (∀ a ∈ S, ρ ≤ ‖z - a‖) → f z ≤ K * Real.exp (-(b * ρ)))
    (hg : ∀ z ρ, (∀ a ∈ T, ρ ≤ ‖z - a‖) → g z ≤ L * Real.exp (-(b * ρ)))
    (hST : ∀ a ∈ S, ∀ a' ∈ T, δ ≤ ‖a - a'‖) :
    ∫ z, f z * g z ∂μ ≤
      K * L * (Multiset.card S * ∫ z, Real.exp (-((b - c) * ‖z‖)) ∂μ) *
        Real.exp (-(c * δ)) := by
  have hint := integrable_sum_map_exp_neg_mul_norm_sub μ (sub_pos.2 hcb) S
  calc ∫ z, f z * g z ∂μ
      ≤ ∫ z, K * L * Real.exp (-(c * δ)) *
          (S.map fun a ↦ Real.exp (-((b - c) * ‖z - a‖))).sum ∂μ :=
        integral_mono_of_nonneg (.of_forall fun z ↦ mul_nonneg (hf₀ z) (hg₀ z))
          (hint.const_mul _)
          (.of_forall (mul_le_mul_exp_mul_sum_exp_of_forall_le_norm_sub hc hcb hf₀ hg₀ hf hg hST))
    _ = _ := by
      rw [integral_const_mul, integral_sum_map_exp_neg_mul_norm_sub μ (sub_pos.2 hcb)]
      ring

end Overlap

/-- The two-sided exponential is integrable on the line. -/
theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.exp (-(a * |x|))) := by
  simpa only [neg_mul] using MeasureTheory.integrable_comp_abs
    (integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0)

/-- The odd two-sided exponential `x ↦ sign x * exp (-(a * |x|))` is integrable for `0 < a`. -/
theorem integrable_sign_mul_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.sign x * Real.exp (-(a * |x|))) := by
  refine (integrable_exp_neg_mul_abs ha).mono'
    (measurable_real_sign.aestronglyMeasurable.mul (by fun_prop)) (.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sign_le_one x)

/-- The two-sided exponential lies in every `Lᵖ` space, `p ≠ 0`, of the line when `0 < a`. -/
theorem memLp_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) (p : ℝ≥0∞) (hp0 : p ≠ 0) :
    MemLp (fun x : ℝ ↦ Real.exp (-(a * |x|))) p := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-(a * |x|))) :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(a * |x|))).aestronglyMeasurable
  rcases eq_or_ne p ∞ with rfl | hptop
  · refine memLp_top_of_bound hm 1 (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    positivity
  -- The `p`-th power of the two-sided exponential is the two-sided exponential of rate `p a`.
  refine (integrable_norm_rpow_iff hm hp0 hptop).1 ((integrable_exp_neg_mul_abs
    (mul_pos (ENNReal.toReal_pos hp0 hptop) ha)).congr (.of_forall fun x ↦ ?_))
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_mul]
  congr 1
  ring

/-- The decaying exponential `exp (-a t)` lies in every `Lᵖ` space, `p ≠ 0`, of a right half-line
`(c, ∞)` when `0 < a`. -/
theorem memLp_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) (c : ℝ) (p : ℝ≥0∞) (hp0 : p ≠ 0) :
    MemLp (fun t : ℝ ↦ Real.exp (-a * t)) p (volume.restrict (Ioi c)) := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-a * t)) (volume.restrict (Ioi c)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-a * t)).aestronglyMeasurable
  rcases eq_or_ne p ∞ with rfl | hptop
  · refine memLp_top_of_bound hm (Real.exp (-a * c)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (by nlinarith [ht.out])
  -- The `p`-th power of `exp (-a t)` is the exponential of rate `-p a`.
  refine (integrable_norm_rpow_iff hm hp0 hptop).1 ((integrableOn_exp_mul_Ioi
    (a := -a * p.toReal) (by nlinarith [ENNReal.toReal_pos hp0 hptop]) c).congr_fun
    (fun t _ ↦ ?_) measurableSet_Ioi)
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_mul]
  congr 1
  ring

/-- The two-sided exponential `exp (-(a * |x|))` has integral `2 / a` when `0 < a`. -/
theorem integral_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, Real.exp (-(a * |x|)) = 2 / a := by
  rw [integral_comp_abs (f := fun x ↦ Real.exp (-(a * x)))]
  simp only [← neg_mul]
  rw [integral_exp_mul_Ioi (neg_neg_of_pos ha), mul_zero, Real.exp_zero, neg_div_neg_eq]
  ring

/-- The lower Lebesgue integral of a constant multiple of the two-sided exponential:
`∫⁻ x, ofReal (c * exp (-(a * |x|))) = ofReal (2 * c / a)` when `0 < a`. For `c ≤ 0` both sides
vanish. -/
theorem lintegral_ofReal_mul_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (c * Real.exp (-(a * |x|))) = ENNReal.ofReal (2 * c / a) := by
  rcases le_total 0 c with hc | hc
  · rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_abs ha).const_mul c)
      (.of_forall fun _ ↦ by positivity), integral_const_mul, integral_exp_neg_mul_abs ha]
    ring_nf
  · have hc' : 2 * c / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
    simp only [ENNReal.ofReal_of_nonpos hc',
      ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hc (Real.exp_pos _).le),
      lintegral_zero]

/-- **Integral operators with a two-sided exponential kernel are bounded on `Lᵖ`.** If `‖u t‖ₑ` is
at most the integral of `‖f‖ₑ` against the kernel `c * exp (-(a * |t - s|))` for almost every `t`,
then `‖u‖_{Lᵖ} ≤ 2 c / a * ‖f‖_{Lᵖ}` for every `1 ≤ p ≤ ∞`. This is Schur's test
(`TauCeti.eLpNorm_lintegral_mul_le`) for a kernel whose row and column integrals are both
`2 c / a`. -/
theorem eLpNorm_le_of_enorm_le_lintegral_exp_neg_mul_abs {E F : Type*} [TopologicalSpace E]
    [ENorm E] [TopologicalSpace F] [ContinuousENorm F] {a : ℝ} (ha : 0 < a) (c : ℝ) {u : ℝ → E}
    {f : ℝ → F} (hu : AEStronglyMeasurable u) (hf : AEStronglyMeasurable f)
    (h : ∀ᵐ t, ‖u t‖ₑ ≤ ∫⁻ s, ENNReal.ofReal (c * Real.exp (-(a * |t - s|))) * ‖f s‖ₑ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm u p volume ≤ ENNReal.ofReal (2 * c / a) * eLpNorm f p volume := by
  set k : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ ENNReal.ofReal (c * Real.exp (-(a * |t - s|)))
  have hk : AEMeasurable (Function.uncurry k) (volume.prod volume) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_fst.sub continuous_snd).abs).neg))).measurable.aemeasurable
  have hrow (t : ℝ) : ∫⁻ s, k t s ≤ ENNReal.ofReal (2 * c / a) :=
    (lintegral_sub_left_eq_self (fun x ↦ ENNReal.ofReal (c * Real.exp (-(a * |x|)))) t).trans
      (lintegral_ofReal_mul_exp_neg_mul_abs ha c) |>.le
  have hcol (s : ℝ) : ∫⁻ t, k t s ≤ ENNReal.ofReal (2 * c / a) :=
    (lintegral_sub_right_eq_self (fun x ↦ ENNReal.ofReal (c * Real.exp (-(a * |x|)))) s).trans
      (lintegral_ofReal_mul_exp_neg_mul_abs ha c) |>.le
  have hexp : (1 - p.toReal⁻¹) + p.toReal⁻¹ = 1 := sub_add_cancel _ _
  calc eLpNorm u p volume
      ≤ eLpNorm (fun t ↦ ∫⁻ s, k t s * ‖f s‖ₑ) p volume :=
        eLpNorm_mono_eNorm_ae hu (h.mono fun t ht ↦ by simpa only [eNorm_eq_self] using ht)
    _ ≤ ENNReal.ofReal (2 * c / a) ^ (1 - p.toReal⁻¹) *
          ENNReal.ofReal (2 * c / a) ^ p.toReal⁻¹ * eLpNorm (fun s ↦ ‖f s‖ₑ) p volume :=
        eLpNorm_lintegral_mul_le hk hf.eNorm hp (ae_of_all _ hrow) (ae_of_all _ hcol)
    _ = ENNReal.ofReal (2 * c / a) * eLpNorm f p volume := by
      have h₀ : 0 ≤ 1 - p.toReal⁻¹ := by
        simpa only [one_div] using ENNReal.one_sub_one_div_toReal_nonneg hp
      rw [← ENNReal.rpow_add_of_nonneg _ _ h₀ (inv_nonneg.2 ENNReal.toReal_nonneg), hexp,
        ENNReal.rpow_one, eLpNorm_eNorm _ hf]

/-- The two-sided exponential times a unimodular oscillation `exp (b * x * I)` is integrable on
the line. -/
theorem integrable_exp_mul_I_mul_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable
      (fun x : ℝ ↦ Complex.exp ((b : ℂ) * x * Complex.I) * (Real.exp (-(a * |x|)) : ℂ)) :=
  ((integrable_exp_neg_mul_abs ha).ofReal).bdd_mul (c := 1) (by fun_prop)
    (.of_forall fun x ↦ by simp [Complex.norm_exp])

/-- Any real power of `1 + |x|` times a two-sided decaying exponential `exp (-(a * |x|))` is
integrable on the line when `0 < a`. -/
theorem integrable_one_add_abs_rpow_mul_exp_neg_mul_abs (K : ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ (1 + |x|) ^ K * Real.exp (-(a * |x|))) := by
  set M : ℝ := max K 0
  have hM : 0 ≤ M := le_max_right K 0
  set c : ℝ := a / (2 * (M + 1))
  have hc : 0 < c := by positivity
  refine ((integrable_exp_neg_mul_abs (half_pos ha)).const_mul ((max 1 c⁻¹) ^ M)).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    exact ((continuous_const.add continuous_abs).rpow_const fun x ↦
      Or.inl (add_pos_of_pos_of_nonneg one_pos (abs_nonneg x)).ne').mul (by fun_prop)
  · refine .of_forall fun x ↦ ?_
    have h1x : 1 ≤ 1 + |x| := le_add_of_nonneg_right (abs_nonneg x)
    have hlin : 1 + |x| ≤ max 1 c⁻¹ * Real.exp (c * |x|) := by
      calc 1 + |x| = 1 * 1 + c⁻¹ * (c * |x|) := by
              rw [inv_mul_cancel_left₀ hc.ne', one_mul]
        _ ≤ max 1 c⁻¹ * 1 + max 1 c⁻¹ * (c * |x|) :=
              add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le_one)
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        _ = max 1 c⁻¹ * (c * |x| + 1) := by ring
        _ ≤ max 1 c⁻¹ * Real.exp (c * |x|) :=
              mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
    have hrpow : (1 + |x|) ^ K ≤ (max 1 c⁻¹) ^ M * Real.exp (a / 2 * |x|) := by
      calc (1 + |x|) ^ K ≤ (1 + |x|) ^ M :=
              Real.rpow_le_rpow_of_exponent_le h1x (le_max_left K 0)
        _ ≤ (max 1 c⁻¹ * Real.exp (c * |x|)) ^ M :=
              Real.rpow_le_rpow (by positivity) hlin hM
        _ = (max 1 c⁻¹) ^ M * (Real.exp (c * |x|)) ^ M :=
              Real.mul_rpow (by positivity) (Real.exp_pos _).le
        _ = (max 1 c⁻¹) ^ M * Real.exp (c * |x| * M) := by
              rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        _ ≤ (max 1 c⁻¹) ^ M * Real.exp (a / 2 * |x|) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have hMc : c * (M + 1) = a / 2 := by
                dsimp [c]
                field_simp
              nlinarith [abs_nonneg x]
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + |x|) ^ K * Real.exp (-(a * |x|))
        ≤ (max 1 c⁻¹) ^ M * Real.exp (a / 2 * |x|) * Real.exp (-(a * |x|)) :=
            mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le
      _ = (max 1 c⁻¹) ^ M * Real.exp (-(a / 2 * |x|)) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring

open Filter Topology in
/-- Any real power of `1 + |x|` times a two-sided decaying exponential `exp (-(a * |x|))` tends to
`0` as `|x| → ∞` when `0 < a`. -/
theorem tendsto_one_add_abs_rpow_mul_exp_neg_mul_abs (K : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ (1 + |x|) ^ K * Real.exp (-(a * |x|))) (cocompact ℝ) (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero K a ha
  have h2 : Tendsto (fun x : ℝ ↦ 1 + |x|) (cocompact ℝ) atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_abs_cocompact_atTop
  have h3 := (h1.comp h2).const_mul (Real.exp a)
  rw [mul_zero] at h3
  refine h3.congr fun x ↦ ?_
  simp only [Function.comp_apply]
  rw [mul_left_comm, ← Real.exp_add]
  ring_nf

/-- Reflecting `y ↦ -y` preserves the polynomial–exponential decay bound
`‖g y‖ ≤ C * (1 + |y|) ^ R * Real.exp (-α * |y|)` almost everywhere on `ℝ`. -/
theorem ae_norm_neg_le_one_add_abs_rpow_mul_exp_neg_mul_abs {E : Type*}
    [SeminormedAddCommGroup E] {g : ℝ → E} {C R α : ℝ}
    (hg : ∀ᵐ y : ℝ, ‖g y‖ ≤ C * (1 + |y|) ^ R * Real.exp (-α * |y|)) :
    ∀ᵐ y : ℝ, ‖g (-y)‖ ≤ C * (1 + |y|) ^ R * Real.exp (-α * |y|) := by
  have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [hqmp.tendsto_ae.eventually hg] with y hy
  simpa only [abs_neg] using hy

/-- At a nonnegative rate the integrand is bounded below by a positive constant on `(c, ∞)`, a set
of infinite measure, so it is not integrable there. -/
private theorem not_integrableOn_exp_mul_Ioi {a c : ℝ} (ha : 0 ≤ a) :
    ¬ IntegrableOn (fun x : ℝ => Real.exp (a * x)) (Set.Ioi c) := by
  intro h
  have hsub : Set.Ioi c ⊆ {x : ℝ | Real.exp (a * c) ≤ Real.exp (a * x)} := by
    intro x hx
    exact Real.exp_le_exp.2 (by nlinarith [le_of_lt (Set.mem_Ioi.mp hx)])
  have h1 : (volume.restrict (Set.Ioi c)) (Set.Ioi c) < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) (h.measure_ge_lt_top (Real.exp_pos (a * c)))
  rw [Measure.restrict_apply_self, Real.volume_Ioi] at h1
  exact absurd h1 (by simp)

/-- **The exact integrability rate.**  `fun x => exp (a * x)` is integrable on `(c, ∞)` precisely
when the rate is negative.  Mathlib's `integrableOn_exp_mul_Ioi` is the `←` direction. -/
@[simp]
theorem integrableOn_exp_mul_Ioi_iff {a c : ℝ} :
    IntegrableOn (fun x : ℝ => Real.exp (a * x)) (Set.Ioi c) ↔ a < 0 := by
  refine ⟨fun h => ?_, fun ha => integrableOn_exp_mul_Ioi ha c⟩
  by_contra hne
  exact not_integrableOn_exp_mul_Ioi (not_lt.mp hne) h

/-- **The exact integrability rate on a left half-line.** `fun x => exp (a * x)` is integrable
on `(-∞, c]` precisely when the rate is positive. -/
@[simp]
theorem integrableOn_exp_mul_Iic_iff {a c : ℝ} :
    IntegrableOn (fun x : ℝ => Real.exp (a * x)) (Set.Iic c) ↔ 0 < a := by
  rw [integrableOn_Iic_iff_integrableOn_Iio,
    ← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, neg_preimage, neg_Iio, neg_neg, mul_neg, neg_mul,
    neg_lt_zero] using (integrableOn_exp_mul_Ioi_iff (a := -a) (c := -c))

/-- The weight `exp (-λ φ⁴ + b φ²)` is Lebesgue integrable for `λ > 0`, since
`-λ φ⁴ + b φ² ≤ (b + 1)² / (4 λ) - φ²`. -/
theorem integrable_exp_neg_mul_pow_four_add_mul_sq {lam : ℝ} (hlam : 0 < lam) (b : ℝ) :
    Integrable fun φ : ℝ ↦ Real.exp (-lam * φ ^ 4 + b * φ ^ 2) := by
  refine ((integrable_exp_neg_mul_sq one_pos).const_mul
    (Real.exp ((b + 1) ^ 2 / (4 * lam)))).mono' (by fun_prop) (ae_of_all _ fun φ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  have key : (b + 1) ^ 2 / (4 * lam) + -1 * φ ^ 2 - (-lam * φ ^ 4 + b * φ ^ 2) =
      (2 * lam * φ ^ 2 - (b + 1)) ^ 2 / (4 * lam) := by
    field_simp
    ring
  have : 0 ≤ (2 * lam * φ ^ 2 - (b + 1)) ^ 2 / (4 * lam) := by positivity
  linarith

/-- For `λ < 0`, and for `λ = 0` and `b ≥ 0`, the exponent `-λ φ⁴ + b φ²` is eventually
nonnegative as `φ → ∞`. -/
private theorem eventually_nonneg_neg_mul_pow_four_add_mul_sq {lam b : ℝ} (hlam : lam ≤ 0)
    (hb : lam = 0 → 0 ≤ b) : ∀ᶠ φ in atTop, 0 ≤ -lam * φ ^ 4 + b * φ ^ 2 := by
  rcases hlam.lt_or_eq with hlam | rfl
  · -- For `φ ≥ |b| / (-λ) + 1 ≥ 1`, `-λ φ² ≥ -λ φ ≥ |b| ≥ -b`.
    filter_upwards [eventually_ge_atTop (|b| / -lam + 1)] with φ hφ
    have hl : 0 < -lam := neg_pos.mpr hlam
    have hR : -lam * (|b| / -lam + 1) = |b| + -lam := by
      rw [mul_add, mul_div_cancel₀ _ hl.ne', mul_one]
    have h1 : 1 ≤ φ := by linarith [div_nonneg (abs_nonneg b) hl.le]
    have h2 : |b| + -lam ≤ -lam * φ := hR ▸ mul_le_mul_of_nonneg_left hφ hl.le
    have h3 : -lam * φ ≤ -lam * φ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hl.le
    have h4 : 0 ≤ -lam * φ ^ 2 + b := by linarith [neg_abs_le b]
    rw [show -lam * φ ^ 4 + b * φ ^ 2 = (-lam * φ ^ 2 + b) * φ ^ 2 by ring]
    exact mul_nonneg h4 (sq_nonneg φ)
  · exact Eventually.of_forall fun φ ↦ by simpa using mul_nonneg (hb rfl) (sq_nonneg φ)

/-- The weight `exp (-λ φ⁴ + b φ²)` is Lebesgue integrable exactly when `0 < λ`, or `λ = 0` and
`b < 0`. -/
theorem integrable_exp_neg_mul_pow_four_add_mul_sq_iff {lam b : ℝ} :
    (Integrable fun φ : ℝ ↦ Real.exp (-lam * φ ^ 4 + b * φ ^ 2)) ↔ 0 < lam ∨ lam = 0 ∧ b < 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hcon
    obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_nonneg_neg_mul_pow_four_add_mul_sq
      hcon.1 hcon.2)
    -- Beyond `R` the weight is at least `1`, which is not integrable on `[R, ∞)`.
    have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici R) :=
      h.integrableOn.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ici).mpr
        (ae_of_all _ fun φ hφ ↦ by simpa using Real.one_le_exp (hR φ hφ)))
    simp [integrableOn_const_iff] at h1
  · rintro (hlam | ⟨rfl, hb⟩)
    · exact integrable_exp_neg_mul_pow_four_add_mul_sq hlam b
    · simpa using integrable_exp_neg_mul_sq (neg_pos.mpr hb)

/-- If `t ↦ exp (-(p * t)) • f t` is integrable on `(a, ∞)` with respect to a measure `μ`
satisfying `NullSingletonClass μ`, then `f` is locally integrable on `[a, ∞)` with respect to `μ`.
-/
theorem locallyIntegrableOn_of_integrableOn_exp_neg_mul_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} [NullSingletonClass μ] {f : ℝ → E} {a p : ℝ}
    (hf : IntegrableOn (fun t : ℝ ↦ Real.exp (-(p * t)) • f t) (Ioi a) μ) :
    LocallyIntegrableOn f (Ici a) μ :=
  (((integrableOn_Ici_iff_integrableOn_Ioi eNorm_ne_top).mpr hf).locallyIntegrableOn
      |>.continuousOn_smul isClosed_Ici.isLocallyClosed
      (by fun_prop : ContinuousOn (fun t : ℝ ↦ Real.exp (p * t)) (Ici a))).congr
    (ae_of_all _ fun t ↦ by simp [smul_smul, ← Real.exp_add])

/-- At a positive rate `0 < a`, `exp (a * x)` dominates `x ^ (-s)` for large `x`, so
`x ↦ x ^ s * exp (a * x)` is not integrable on `(c, ∞)` for any `c : ℝ`. -/
theorem not_integrableOn_rpow_mul_exp_mul_Ioi {a s c : ℝ} (ha : 0 < a) :
    ¬ IntegrableOn (fun x : ℝ => x ^ s * Real.exp (a * x)) (Set.Ioi c) := by
  refine MeasureTheory.not_integrableOn_Ioi_of_eventually_le_norm one_pos c ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    (tendsto_exp_mul_div_rpow_atTop (-s) a ha).eventually_ge_atTop 1] with x hx hge
  rw [Real.rpow_neg hx.le, div_inv_eq_mul, mul_comm] at hge
  exact hge.trans ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm)

/-- On a right half-line `(c, ∞)` bounded away from zero (`0 < c`), a real power times an
exponential `x ↦ x ^ s * exp (a * x)` is integrable precisely when either `a < 0`, or `a = 0` and
`s < -1`. -/
@[simp]
theorem integrableOn_rpow_mul_exp_mul_Ioi_iff {a s c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ s * Real.exp (a * x)) (Set.Ioi c) ↔
      a < 0 ∨ (a = 0 ∧ s < -1) := by
  refine ⟨fun hint => ?_, fun h => ?_⟩
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · exact Or.inl ha
    · refine Or.inr ⟨rfl, (integrableOn_Ioi_rpow_iff hc).mp ?_⟩
      simpa using hint
    · exact absurd hint (not_integrableOn_rpow_mul_exp_mul_Ioi ha)
  · -- For `a < 0`, dominate `(x / c) ^ s ≤ (x / c) ^ max s 0` across `c < x`.
    rcases h with ha | ⟨rfl, hs⟩
    · set s' := max s 0
      have hs' : -1 < s' := lt_of_lt_of_le (by norm_num) (le_max_right s 0)
      have hbase : IntegrableOn (fun x : ℝ => x ^ s' * Real.exp (a * x)) (Set.Ioi c) := by
        refine ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hs' one_pos
          (neg_pos.mpr ha)).mono_set (Set.Ioi_subset_Ioi hc.le)).congr_fun (fun x _ => ?_)
          measurableSet_Ioi
        simp
      refine Integrable.mono' (hbase.const_mul (c ^ s * (c ^ s')⁻¹))
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hc.trans hx
      have hdiv : (x / c) ^ s ≤ (x / c) ^ s' :=
        Real.rpow_le_rpow_of_exponent_le ((one_le_div hc).mpr hx.le) (le_max_left s 0)
      rw [Real.div_rpow hx0.le hc.le, Real.div_rpow hx0.le hc.le,
        div_le_iff₀ (Real.rpow_pos_of_pos hc s), div_eq_mul_inv] at hdiv
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc x ^ s * Real.exp (a * x)
          ≤ (x ^ s' * (c ^ s')⁻¹ * c ^ s) * Real.exp (a * x) :=
            mul_le_mul_of_nonneg_right hdiv (Real.exp_nonneg _)
        _ = c ^ s * (c ^ s')⁻¹ * (x ^ s' * Real.exp (a * x)) := by ring
    · simpa using integrableOn_Ioi_rpow_of_lt hs hc

/-- Sufficient condition for integrability of `x ↦ x ^ s * exp (-a * x)` on `(c, ∞)` (`0 < c`):
either positive decay rate `0 < a`, or nonnegative rate `0 ≤ a` with integrable power `s < -1`. -/
theorem integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos {a s c : ℝ} (hc : 0 < c)
    (h : 0 < a ∨ (0 ≤ a ∧ s < -1)) :
    IntegrableOn (fun x : ℝ => x ^ s * Real.exp (-a * x)) (Set.Ioi c) := by
  rw [integrableOn_rpow_mul_exp_mul_Ioi_iff hc]
  rcases h with ha | ⟨ha, hs⟩
  · exact Or.inl (neg_lt_zero.mpr ha)
  · rcases ha.eq_or_lt with rfl | ha'
    · exact Or.inr ⟨neg_zero, hs⟩
    · exact Or.inl (neg_lt_zero.mpr ha')

/-- If `t ↦ exp (-(q * t)) • f t` is Bochner integrable on `(0, ∞)` with respect to `μ` and
`q < p`, then every polynomial moment `t ↦ (exp (-(p * t)) * t ^ j) • f t` is Bochner integrable on
`(0, ∞)` with respect to `μ`. -/
theorem integrableOn_exp_neg_mul_mul_pow_smul_of_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} {f : ℝ → E} {q p : ℝ} (hqp : q < p)
    (hf : IntegrableOn (fun t : ℝ ↦ Real.exp (-(q * t)) • f t) (Ioi 0) μ) (j : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-(p * t)) * t ^ j) • f t) (Ioi 0) μ := by
  obtain ⟨M, _, hM⟩ := exists_rpow_mul_exp_neg_mul_le (Nat.cast_nonneg j) (sub_pos.mpr hqp)
  refine (hf.bdd_smul M
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-((p - q) * t)) * t ^ j).aestronglyMeasurable
    ?_).congr (ae_of_all _ fun t ↦ ?_)
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht.le _)), mul_comm,
      ← Real.rpow_natCast]
    exact hM t ht.le
  · have hexp : -((p - q) * t) + -(q * t) = -(p * t) := by ring
    rw [Pi.smul_apply', smul_smul, mul_right_comm, ← Real.exp_add, hexp]

/-- Exponential-polynomial moment integrability on `(0, ∞)` for a function `h` continuous on
`[0, ∞)` and bounded at `+∞` (`h =O[atTop] (1 : ℝ → ℝ)`). -/
theorem integrableOn_exp_neg_mul_mul_pow_smul_of_isBigO_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : ℝ → E} {p : ℝ} (hp : 0 < p) (k : ℕ)
    (hh_cont : ContinuousOn h (Ici 0)) (hh_top : h =O[atTop] (1 : ℝ → ℝ)) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-(p * t)) * t ^ k) • h t) (Ioi 0) :=
  ((integrableOn_pow_mul_exp_neg_mul_Ioi k hp).congr_fun
    (fun t _ ↦ mul_comm (t ^ k) (Real.exp (-(p * t))))
    measurableSet_Ioi).smul_of_continuousOn_of_isBigO_one Ioi_subset_Ici_self hh_cont hh_top

/-- Quantitative exponential-polynomial moment integrability and norm bound on `(0, ∞)`: if `h` is
locally integrable on `[0, ∞)` and bounded by `c` almost everywhere on `(T, ∞)` (`0 ≤ T`), then
`t ↦ (exp (-(p * t)) * t ^ j) • h t` is integrable on `(0, ∞)` with norm integral at most
`T ^ j * ∫ t in Ioc 0 T, ‖h t‖ + c * (j ! / p ^ (j + 1))`. -/
theorem integrableOn_and_norm_integral_exp_neg_mul_mul_pow_smul_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {h : ℝ → E} {p T c : ℝ} (hp : 0 < p) (hT : 0 ≤ T)
    (j : ℕ) (hh : LocallyIntegrableOn h (Ici 0))
    (hbound : ∀ᵐ t ∂volume.restrict (Ioi T), ‖h t‖ ≤ c) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-(p * t)) * t ^ j) • h t) (Ioi 0) ∧
      ‖∫ t in Ioi 0, (Real.exp (-(p * t)) * t ^ j) • h t‖ ≤
        T ^ j * (∫ t in Ioc 0 T, ‖h t‖) + c * (j.factorial / p ^ (j + 1)) := by
  have hc : 0 ≤ c := by
    have : (ae (volume.restrict (Ioi T))).NeBot := ae_restrict_neBot.2 (by simp)
    obtain ⟨t, ht⟩ := hbound.exists
    exact (norm_nonneg _).trans ht
  have hh_Ioc : IntegrableOn h (Ioc 0 T) :=
    (hh.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h1_w : ∀ t ∈ Ioc 0 T, ‖Real.exp (-(p * t)) * t ^ j‖ ≤ T ^ j := fun t ht ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht.1.le _))]
    exact (mul_le_of_le_one_left (pow_nonneg ht.1.le _)
      (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))).trans (pow_le_pow_left₀ ht.1.le ht.2 j)
  have h1_int : IntegrableOn (fun t : ℝ ↦ (Real.exp (-(p * t)) * t ^ j) • h t) (Ioc 0 T) :=
    hh_Ioc.bdd_smul (T ^ j)
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(p * t)) * t ^ j).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc h1_w)
  have hdom_T : IntegrableOn (fun t : ℝ ↦ c * (t ^ j * Real.exp (-(p * t)))) (Ioi T) :=
    ((integrableOn_pow_mul_exp_neg_mul_Ioi j hp).mono_set (Ioi_subset_Ioi hT)).const_mul c
  have h2_ae : ∀ᵐ t ∂volume.restrict (Ioi T),
      ‖(Real.exp (-(p * t)) * t ^ j) • h t‖ ≤ c * (t ^ j * Real.exp (-(p * t))) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi, hbound] with t ht htc
    have ht0 : 0 ≤ t := hT.trans (mem_Ioi.mp ht).le
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht0 _)),
      mul_comm (Real.exp _), mul_comm c]
    exact mul_le_mul_of_nonneg_left htc
      (mul_nonneg (pow_nonneg ht0 _) (Real.exp_pos _).le)
  have h2_int : IntegrableOn (fun t : ℝ ↦ (Real.exp (-(p * t)) * t ^ j) • h t) (Ioi T) :=
    hdom_T.mono' ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(p * t)) * t ^ j
      ).aestronglyMeasurable.smul (hh.aestronglyMeasurable.mono_set (Ioi_subset_Ici hT))) h2_ae
  refine ⟨Ioc_union_Ioi_eq_Ioi hT ▸ h1_int.union h2_int, ?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi hT, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    h1_int h2_int]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_integral_le_of_norm_le (hh_Ioc.norm.const_mul (T ^ j))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (h1_w t ht) (norm_nonneg _))).trans_eq
      (integral_const_mul _ _)
  · refine (norm_integral_le_of_norm_le hdom_T h2_ae).trans ?_
    rw [← integral_pow_mul_exp_neg_mul_Ioi j hp, ← integral_const_mul]
    exact setIntegral_mono_set ((integrableOn_pow_mul_exp_neg_mul_Ioi j hp).const_mul c)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg hc (mul_nonneg (pow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le))
      (Eventually.of_forall (Ioi_subset_Ioi hT))

/-- If `f` is locally integrable on `[0, ∞)` and bounded almost everywhere on `[τ, ∞)`, then its
Laplace integral converges absolutely at every real `x > 0`. -/
theorem integrableOn_exp_neg_mul_smul_of_ae_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {τ M x : ℝ} (hf : LocallyIntegrableOn f (Ici 0))
    (hM : ∀ᵐ t ∂volume.restrict (Ici τ), ‖f t‖ ≤ M) (hx : 0 < x) :
    IntegrableOn (fun t ↦ Real.exp (-(x * t)) • f t) (Ioi 0) := by
  simpa using (integrableOn_and_norm_integral_exp_neg_mul_mul_pow_smul_le hx (le_max_right τ 0) 0
    hf (ae_restrict_of_ae_restrict_of_subset
      ((Ioi_subset_Ioi (le_max_left τ 0)).trans Ioi_subset_Ici_self) hM)).1

/-- If `f` is locally integrable on `[0, ∞)` and grows at most linearly, then its Laplace integral
converges absolutely at every real `x > 0`. -/
theorem integrableOn_exp_neg_mul_smul_of_isBigO_id {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ} (hf : LocallyIntegrableOn f (Ici 0))
    (ho : f =O[atTop] id) (hx : 0 < x) :
    IntegrableOn (fun t ↦ Real.exp (-(x * t)) • f t) (Ioi 0) := by
  have ho' : f =O[atTop] fun t ↦ Real.exp (x / 2 * t) :=
    ho.trans (by simpa [Function.id_def] using
      (isLittleO_pow_exp_pos_mul_atTop 1 (half_pos hx)).isBigO)
  simpa only [neg_mul] using
    (integrableOn_exp_neg_smul_of_isBigO_exp hf ho' (half_lt_self hx)).mono_set Ioi_subset_Ici_self

/-- If `f` is locally integrable on `[0, ∞)` and `∫_t^{t+δ} ‖f‖ ≤ M` for every `t ≥ a`, for some
`δ > 0`, then its Laplace integral converges absolutely at every real `x > 0`. -/
theorem integrableOn_exp_neg_mul_smul_of_forall_integral_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {a δ M x : ℝ}
    (hf : LocallyIntegrableOn f (Ici 0)) (hδ : 0 < δ) (hM : ∀ t ≥ a, ∫ r in t..t + δ, ‖f r‖ ≤ M)
    (hx : 0 < x) :
    IntegrableOn (fun t ↦ Real.exp (-(x * t)) • f t) (Ioi 0) := by
  set b := max a 0
  have hb : 0 ≤ b := le_max_right a 0
  set q := Real.exp (-(x * δ)) with hq
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hx hδ))
  have hM0 : 0 ≤ M := (intervalIntegral.integral_nonneg (by linarith)
    fun _ _ ↦ norm_nonneg _).trans (hM a le_rfl)
  have hg : LocallyIntegrableOn (fun t ↦ Real.exp (-(x * t)) • f t) (Ici 0) :=
    hf.continuousOn_smul isClosed_Ici.isLocallyClosed (by fun_prop)
  -- The integral over the `k`-th interval `[b + k δ, b + (k + 1) δ]` is at most `M q ^ k`.
  have hblock (k : ℕ) : ∫ t in b + k * δ..b + (k + 1 : ℕ) * δ, ‖Real.exp (-(x * t)) • f t‖ ≤
      M * q ^ k := by
    set s := b + k * δ
    have hs : uIcc s (s + δ) ⊆ Ici 0 := fun t ht ↦
      (le_min (by positivity) (by positivity)).trans ht.1
    rw [show b + (k + 1 : ℕ) * δ = s + δ by push_cast; ring]
    calc _ ≤ ∫ t in s..s + δ, Real.exp (-(x * s)) * ‖f t‖ := by
          refine intervalIntegral.integral_mono_on (by linarith) (hg.intervalIntegrable hs).norm
            ((hf.intervalIntegrable hs).norm.const_mul _) fun t ht ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [ht.1])) (norm_nonneg _)
      _ ≤ M * q ^ k := by
          rw [intervalIntegral.integral_const_mul, mul_comm M, hq, ← Real.exp_natCast_mul]
          exact mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) (hM s (le_add_of_le_of_nonneg
            (le_max_left a 0) (by positivity))) (intervalIntegral.integral_nonneg (by linarith)
              fun _ _ ↦ norm_nonneg _) (Real.exp_pos _).le
  rw [← Ioc_union_Ioi_eq_Ioi hb]
  refine IntegrableOn.union (hg.integrableOn_Ioc_of_Ici b) ?_
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (M / (1 - q)) b
    (b := fun n : ℕ ↦ b + n * δ) (fun n ↦ ?_)
    (tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hδ))
    (.of_forall fun n ↦ ?_)
  · exact (hg.mono_set (Ici_subset_Ici.2 hb)).integrableOn_Ioc_of_Ici _
  · have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun t ↦ ‖Real.exp (-(x * t)) • f t‖) (a := fun k : ℕ ↦ b + k * δ) (n := n)
      fun k _ ↦ (hg.intervalIntegrable fun t ht ↦
        (le_min (by positivity) (by positivity)).trans ht.1).norm
    simp only [Nat.cast_zero, zero_mul, add_zero] at hsum
    rw [← hsum]
    exact (Finset.sum_le_sum fun k _ ↦ hblock k).trans
      (sum_range_mul_pow_le_div_one_sub hM0 (Real.exp_pos _).le hq1 n)

/-! ### Tail integrals with an exponential majorant -/

/-- If `‖f t‖ ≤ C * exp (-(a * t))` for almost every `t > x`, where `0 < a`, then
`‖∫ t in Ioi x, f t‖ ≤ C / a * exp (-(a * x))`, the tail integral of the bound. No regularity of `f`
is needed: if `f` is not integrable, its integral is `0`. -/
theorem norm_integral_Ioi_le_of_norm_le_mul_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {C a x : ℝ} (ha : 0 < a)
    (h : ∀ᵐ t ∂volume.restrict (Ioi x), ‖f t‖ ≤ C * Real.exp (-(a * t))) :
    ‖∫ t in Ioi x, f t‖ ≤ C / a * Real.exp (-(a * x)) := by
  simp only [← neg_mul] at h ⊢
  have hb := norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) x).const_mul C) h
  rwa [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos ha), neg_div_neg_eq,
    mul_div_left_comm, mul_comm] at hb

/-- **Dominated convergence for tail integrals with an exponential majorant.** Let `l` be a
countably generated filter and `0 < a`. If, eventually along `l`, `f n` is a.e. strongly measurable
on `(x, ∞)` with `‖f n t‖ ≤ C * exp (-(a * t))` for a.e. `t > x`, and if `f n t` tends to `f₀ t`
along `l` for a.e. `t > x`, then the integrals of `f n` over `(x, ∞)` tend to that of `f₀`. -/
theorem tendsto_integral_Ioi_of_norm_le_mul_exp {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {l : Filter ι} [l.IsCountablyGenerated] {f : ι → ℝ → E} {f₀ : ℝ → E}
    {C a x : ℝ} (ha : 0 < a) (hf : ∀ᶠ n in l, AEStronglyMeasurable (f n) (volume.restrict (Ioi x)))
    (h : ∀ᶠ n in l, ∀ᵐ t ∂volume.restrict (Ioi x), ‖f n t‖ ≤ C * Real.exp (-(a * t)))
    (hlim : ∀ᵐ t ∂volume.restrict (Ioi x), Tendsto (f · t) l (𝓝 (f₀ t))) :
    Tendsto (fun n ↦ ∫ t in Ioi x, f n t) l (𝓝 (∫ t in Ioi x, f₀ t)) :=
  tendsto_integral_filter_of_dominated_convergence _ hf h (by
    simpa only [neg_mul] using (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) x).const_mul C) hlim

section Cutoff

/-- **A cutoff at `-∞` against a growing exponential.** If the continuous cutoff `χ` is `1` near
`-∞` and `0` near `+∞`, then `exp (c s) χ s` lies in every `Lᵖ` with `p ≠ 0` for every `c > 0`
(not in `L⁰`, as `χ = 1` on a half-line): it vanishes near `+∞` and decays like `exp (c s)` at
`-∞`, so it is dominated by a multiple of the two-sided exponential `exp (-(c |s|))`. -/
theorem memLp_exp_mul_mul_of_eventually_eq {χ : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hχ : Continuous χ)
    (hbot : ∀ᶠ s in atBot, χ s = 1) (htop : ∀ᶠ s in atTop, χ s = 0) (p : ℝ≥0∞) (hp : p ≠ 0) :
    MemLp (fun s ↦ Real.exp (c * s) * χ s) p := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 htop
  obtain ⟨b, hb⟩ := eventually_atBot.1 hbot
  -- The cutoff is bounded: it is constant outside the compact interval `[b, a]`.
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc b a) hχ.continuousOn
  have hbd (s : ℝ) : |χ s| ≤ max K 1 := by
    rcases lt_or_ge s b with hs | hs
    · rw [hb s hs.le, abs_one]
      exact le_max_right _ _
    rcases le_or_gt s a with hs' | hs'
    · exact (hK s ⟨hs, hs'⟩).trans (le_max_left _ _)
    · rw [ha s hs'.le, abs_zero]
      exact (zero_le_one.trans (le_max_right _ _))
  -- On `(-∞, a]` the growing exponential is at most `exp (2 c |a|)` times `exp (-(c |s|))`.
  refine (memLp_exp_neg_mul_abs hc p hp).of_le_mul (c := max K 1 * Real.exp (2 * c * |a|))
    ((continuous_const.mul continuous_id).rexp.mul hχ).aestronglyMeasurable
    (.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_eq_abs, mul_assoc, ← Real.exp_add]
  rcases le_or_gt s a with hs | hs
  · have hexp : c * s ≤ 2 * c * |a| + -(c * |s|) := by
      have : s + |s| ≤ 2 * |a| := by
        rcases le_or_gt s 0 with h0 | h0
        · rw [abs_of_nonpos h0]
          linarith [abs_nonneg a]
        · rw [abs_of_pos h0]
          linarith [le_abs_self a]
      nlinarith
    rw [mul_comm (max K 1)]
    exact mul_le_mul (Real.exp_le_exp.2 hexp) (hbd s) (abs_nonneg _) (Real.exp_pos _).le
  · rw [ha s hs.le, abs_zero, mul_zero]
    exact mul_nonneg ((zero_le_one).trans (le_max_right _ _)) (Real.exp_pos _).le

/-- **A cutoff at `-∞` against a weight bounded below.** If the cutoff `χ` is `1` near `-∞` and
the weight `w` is bounded below there, then `exp (w s) χ s` is in no `Lᵖ` with `0 < p < ∞`: it is
at least `exp m` on a half-line. So a free variable extended into the line by `χ` is never in the
weighted space. -/
theorem not_memLp_exp_mul_of_eventually_eq_one {w χ : ℝ → ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) {m : ℝ} (hw : ∀ᶠ s in atBot, m ≤ w s) (hχ : ∀ᶠ s in atBot, χ s = 1) :
    ¬MemLp (fun s ↦ Real.exp (w s) * χ s) p := by
  intro h
  have hfin := h.meas_ge_lt_top hp0 hp (Real.toNNReal_pos.2 (Real.exp_pos m)).ne'
  obtain ⟨b, hb⟩ := eventually_atBot.1 (hw.and hχ)
  refine (measure_mono (μ := volume) fun s (hs : s ∈ Iic b) ↦ ?_).trans_lt hfin |>.ne
    (by rw [Real.volume_Iic])
  obtain ⟨hws, hχs⟩ := hb s hs
  refine Real.toNNReal_le_iff_le_coe.2 ?_
  rw [coe_nnNorm, hχs, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.2 hws

/-- **Rescaling a weighted path with a cutoff tail.** If `exp (c s - w s)` is bounded and
`exp (c s) χ s` lies in `Lᵖ(μ)`, then the rescaling by `exp (c s)` of `exp (-w) • x + χ • d` lies
in `Lᵖ(μ)` for every `x ∈ Lᵖ(μ)` and every constant vector `d`. -/
theorem memLp_exp_mul_smul_exp_neg_smul_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} {p : ℝ≥0∞} {w χ : ℝ → ℝ} {c : ℝ} {x : ℝ → E}
    (hw : Continuous w) (hbdd : ∃ M, ∀ s, c * s - w s ≤ M)
    (hχc : MemLp (fun s ↦ Real.exp (c * s) * χ s) p μ) (hx : MemLp x p μ) (d : E) :
    MemLp (fun s ↦ Real.exp (c * s) • (Real.exp (-w s) • x s + χ s • d)) p μ := by
  obtain ⟨M, hM⟩ := hbdd
  have hζ (s : ℝ) : Real.exp (c * s) • (Real.exp (-w s) • x s + χ s • d) =
      Real.exp (c * s - w s) • x s + (Real.exp (c * s) * χ s) • d := by
    rw [smul_add, smul_smul, smul_smul, ← Real.exp_add, ← sub_eq_add_neg]
  simp_rw [hζ]
  refine MemLp.add ?_ ?_
  · refine hx.of_le_mul (c := Real.exp M)
      ((((continuous_const.mul continuous_id).sub hw).rexp).aestronglyMeasurable.smul
        hx.aestronglyMeasurable) (.of_forall fun s ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hM s)) (norm_nonneg _)
  · refine hχc.of_le_mul (c := ‖d‖) (hχc.aestronglyMeasurable.smul_const d)
      (.of_forall fun s ↦ ?_)
    rw [norm_smul, mul_comm]

end Cutoff

end TauCeti
