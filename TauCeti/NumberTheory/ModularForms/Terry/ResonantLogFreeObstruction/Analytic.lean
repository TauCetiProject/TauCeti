/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ModularForms.Terry.ResonantLogFreeObstruction
public import Mathlib.Analysis.Analytic.Uniqueness
/-! ### Analytic coefficient data and realization -/
@[expose] public noncomputable section
open Asymptotics Complex Finset Polynomial Set
open scoped BigOperators ENNReal
namespace TauCeti
namespace ResonantLogFree
/-- An actual analytic coefficient family on a disc, together with its exact Taylor
coefficients. -/
def HasExactTaylorCoefficients {s : ℕ} (R : ℝ) (U : Fin s → ℂ → ℂ)
    (u : Fin s → ℕ → ℂ) : Prop :=
  0 < R ∧ ∀ j, DifferentiableOn ℂ (U j) (Metric.ball 0 R) ∧
    ∀ q ∈ Metric.ball (0 : ℂ) R, HasSum (fun n ↦ u j n * q ^ n) (U j q)
/-- Exact Taylor data recovers the constant coefficient of every analytic coefficient
function. -/
theorem value_zero_eq_coefficient_zero {s : ℕ} {R : ℝ} {U : Fin s → ℂ → ℂ}
    {u : Fin s → ℕ → ℂ} (hU : HasExactTaylorCoefficients R U u) (j : Fin s) :
    U j 0 = u j 0 := by
  have h0 : (0 : ℂ) ∈ Metric.ball 0 R := by
    simp [hU.1]
  have hsum := (hU.2 j).2 0 h0
  have hz : HasSum (fun n : ℕ ↦ u j n * (0 : ℂ) ^ n) (u j 0) := by
    simpa +contextual [zero_pow_eq] using hasSum_ite_eq 0 (u j 0)
  exact hsum.unique hz
/-- The actual coefficient functions supply an absolute Taylor-coefficient bound at every
strictly smaller radius; this is derived from their Taylor expansions, not assumed separately. -/
theorem coefficientSeries_summable_norm {s : ℕ} {R : ℝ} {U : Fin s → ℂ → ℂ}
    {u : Fin s → ℕ → ℂ} (hU : HasExactTaylorCoefficients R U u) (j : Fin s)
    {r : NNReal} (hr : (r : ℝ) < R) :
    Summable (fun n : ℕ ↦ ‖u j n‖ * (r : ℝ) ^ n) := by
  have hrmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, Complex.norm_real, abs_of_nonneg r.property] using hr
  let : FiniteDimensional ℝ ℂ := basisOneI.finiteDimensional_of_finite
  simpa [norm_mul, norm_pow, Complex.norm_real, abs_of_nonneg r.property] using
    ((hU.2 j).2 (r : ℂ) hrmem).summable.norm
/-- Hence every coefficient series has radius at least each nonnegative radius strictly below the
analytic disc. -/
theorem coefficientSeries_le_radius {s : ℕ} {R : ℝ} {U : Fin s → ℂ → ℂ}
    {u : Fin s → ℕ → ℂ} (hU : HasExactTaylorCoefficients R U u) (j : Fin s)
    {r : NNReal} (hr : (r : ℝ) < R) :
    (r : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ (u j)).radius := by
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  simpa [FormalMultilinearSeries.ofScalars_norm] using coefficientSeries_summable_norm hU j hr
/-- Every formal solution of an actual analytic monic Euler equation converges throughout each
strictly smaller disc.  No summability hypothesis on the solution coefficients is assumed. -/
theorem formalSolution_le_radius {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (c : FormalSolution s u ρ)
    {r : NNReal} (hr : (r : ℝ) < R) :
    (r : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ (c : ℕ → ℂ)).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun x hxr ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  obtain ⟨t, hxt_coe, htr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hxr
  have hxt : (x : ℝ) < t := ENNReal.coe_lt_coe.mp hxt_coe
  have hx : (0 : ℝ) < x := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx0)
  have ht : (0 : ℝ) < t := hx.trans hxt
  have hex (j : Fin s) : ∃ M > 0, ∀ n, ‖u j n‖ * (t : ℝ) ^ n ≤ M := by
    obtain ⟨M, hM, hbound⟩ :=
      (FormalMultilinearSeries.ofScalars ℂ (u j)).norm_mul_pow_le_of_lt_radius
        (htr.trans_le (coefficientSeries_le_radius hU j hr))
    exact ⟨M, hM, by simpa [FormalMultilinearSeries.ofScalars_norm] using hbound⟩
  let Mj : Fin s → ℝ := fun j ↦ (hex j).choose
  have hMj_pos (j : Fin s) : 0 < Mj j := (hex j).choose_spec.1
  have hMj (j : Fin s) (n : ℕ) : ‖u j n‖ * (t : ℝ) ^ n ≤ Mj j :=
    (hex j).choose_spec.2 n
  set M : ℝ := ∑ j : Fin s, Mj j
  have hM : 0 ≤ M := sum_nonneg fun j _ ↦ (hMj_pos j).le
  have hu (j : Fin s) (n : ℕ) : ‖u j n‖ * (t : ℝ) ^ n ≤ M :=
    (hMj j n).trans <| single_le_sum (fun i _ ↦ (hMj_pos i).le) (mem_univ j)
  obtain ⟨C, hC, hq_event⟩ := eventually_natPow_le_const_mul_norm_indicialPolynomial s u ρ
  rcases Filter.eventually_atTop.1 hq_event with ⟨N₀, hq₀⟩
  set N := max N₀ 1
  have hN : 1 ≤ N := le_max_right _ _
  have hq (n : ℕ) (hn : N ≤ n) : (n : ℝ) ^ s ≤
      C * ‖(indicialPolynomial s u).eval (ρ + n)‖ := hq₀ n ((le_max_left _ _).trans hn)
  obtain ⟨m, hm⟩ := exists_nat_ge (C * s * M * (‖ρ‖ + 1) ^ s)
  set B : ℝ := ∑ k ∈ range N, ‖(c : ℕ → ℂ) k‖ * (t : ℝ) ^ k
  have hB0 : 0 ≤ B := sum_nonneg fun k _ ↦ by positivity
  have hB (k : ℕ) (hk : k < N) : ‖(c : ℕ → ℂ) k‖ * (t : ℝ) ^ k ≤ B := by
    exact single_le_sum (f := fun i ↦ ‖(c : ℕ → ℂ) i‖ * (t : ℝ) ^ i)
      (fun i _ ↦ by positivity) (mem_range.mpr hk)
  have hbound := norm_mul_pow_le_mul_choose hs t.property hM hC.le hB0 hN hu hq hm hB
    (fun n _ ↦ (mem_FormalSolution.mp c.property) n)
  set q : ℝ := x / t
  have hq1 : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_lt_one ht).mpr hxt
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_choose_mul_geometric_of_norm_lt_one m hq1).mul_left B)
  rw [FormalMultilinearSeries.ofScalars_norm,
    show (x : ℝ) = t * q from (mul_div_cancel₀ _ ht.ne').symm, mul_pow, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound n) (by positivity)
/-- Polynomial Euler weights preserve absolute convergence at every point of the coefficient
disc.  This is a consequence of the larger-radius convergence proved above, rather than an
extra hypothesis on the formal solution. -/
theorem formalSolution_weighted_summable {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ q : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (hq : q ∈ Metric.ball (0 : ℂ) R)
    (c : FormalSolution s u ρ) (j : ℕ) :
    Summable fun n : ℕ ↦ ‖(ρ + n) ^ j * (c : ℕ → ℂ) n * q ^ n‖ := by
  have hqR : ‖q‖ < R := by simpa [Metric.mem_ball] using hq
  let r : NNReal := ⟨(2 * ‖q‖ + R) / 3, by nlinarith [norm_nonneg q, hU.1]⟩
  let t : NNReal := ⟨(‖q‖ + 2 * R) / 3, by nlinarith [norm_nonneg q, hU.1]⟩
  have hqr : ‖q‖ < (r : ℝ) := by
    change ‖q‖ < (2 * ‖q‖ + R) / 3
    linarith
  have hrt : r < t := by
    change (2 * ‖q‖ + R) / 3 < (‖q‖ + 2 * R) / 3
    linarith
  have htR : (t : ℝ) < R := by
    change (‖q‖ + 2 * R) / 3 < R
    linarith
  have hr0 : (0 : ℝ) < r := (norm_nonneg q).trans_lt hqr
  have hrradius : (r : ENNReal) <
      (FormalMultilinearSeries.ofScalars ℂ (c : ℕ → ℂ)).radius :=
    (ENNReal.coe_lt_coe.mpr hrt).trans_le (formalSolution_le_radius hs hU c htR)
  have hbase : Summable (fun n : ℕ ↦ ‖(c : ℕ → ℂ) n‖ * (r : ℝ) ^ n) := by
    simpa [FormalMultilinearSeries.ofScalars_norm] using
      (FormalMultilinearSeries.ofScalars ℂ (c : ℕ → ℂ)).summable_norm_mul_pow hrradius
  set a : ℝ := ‖q‖ / r
  have ha0 : 0 ≤ a := by positivity
  have ha1 : ‖a‖ < 1 := by
    rw [Real.norm_of_nonneg ha0]
    exact (div_lt_one hr0).mpr hqr
  have hgeom : Summable (fun n : ℕ ↦ a ^ n) := by
    simpa [Real.norm_of_nonneg (pow_nonneg ha0 _)] using
      (summable_norm_geometric_of_norm_lt_one (r := a) ha1)
  have hpoly : Summable (fun n : ℕ ↦ (n : ℝ) ^ j * a ^ n) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg ha0] using
      (summable_norm_pow_mul_geometric_of_norm_lt_one j (r := a) ha1)
  have hmajorant : Summable (fun n : ℕ ↦
      2 ^ (j - 1) * (‖ρ‖ ^ j * a ^ n + (n : ℝ) ^ j * a ^ n)) := by
    simpa [mul_add, mul_assoc] using
      ((hgeom.mul_left (2 ^ (j - 1) * ‖ρ‖ ^ j)).add
        (hpoly.mul_left (2 ^ (j - 1))))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (hmajorant.mul_left (∑' k : ℕ, ‖(c : ℕ → ℂ) k‖ * (r : ℝ) ^ k))
  have hbase_le : ‖(c : ℕ → ℂ) n‖ * (r : ℝ) ^ n ≤
      ∑' k : ℕ, ‖(c : ℕ → ℂ) k‖ * (r : ℝ) ^ k :=
    hbase.le_tsum n (fun k _ ↦ by positivity)
  have hρn : ‖ρ + n‖ ≤ ‖ρ‖ + (n : ℝ) := by
    simpa using norm_add_le ρ (n : ℂ)
  have hpow : (‖ρ‖ + (n : ℝ)) ^ j ≤
      2 ^ (j - 1) * (‖ρ‖ ^ j + (n : ℝ) ^ j) :=
    add_pow_le (norm_nonneg ρ) (Nat.cast_nonneg n) j
  have hqa : ‖q‖ = (r : ℝ) * a := by
    dsimp [a]
    rw [mul_div_cancel₀ _ hr0.ne']
  rw [norm_mul, norm_mul, norm_pow, norm_pow,
    hqa, mul_pow]
  calc
    ‖ρ + n‖ ^ j * ‖(c : ℕ → ℂ) n‖ * ((r : ℝ) ^ n * a ^ n) =
        (‖(c : ℕ → ℂ) n‖ * (r : ℝ) ^ n) * (‖ρ + n‖ ^ j * a ^ n) := by ring
    _ ≤ (∑' k : ℕ, ‖(c : ℕ → ℂ) k‖ * (r : ℝ) ^ k) *
        (‖ρ + n‖ ^ j * a ^ n) := by
      exact mul_le_mul_of_nonneg_right hbase_le (by positivity)
    _ ≤ (∑' k : ℕ, ‖(c : ℕ → ℂ) k‖ * (r : ℝ) ^ k) *
        ((‖ρ‖ + (n : ℝ)) ^ j * a ^ n) := by
      apply mul_le_mul_of_nonneg_left _ (tsum_nonneg fun _ ↦ by positivity)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hρn _) (pow_nonneg ha0 _)
    _ ≤ (∑' k : ℕ, ‖(c : ℕ → ℂ) k‖ * (r : ℝ) ^ k) *
        (2 ^ (j - 1) * (‖ρ‖ ^ j * a ^ n + (n : ℝ) ^ j * a ^ n)) := by
      apply mul_le_mul_of_nonneg_left _ (tsum_nonneg fun _ ↦ by positivity)
      calc
        (‖ρ‖ + (n : ℝ)) ^ j * a ^ n ≤
            (2 ^ (j - 1) * (‖ρ‖ ^ j + (n : ℝ) ^ j)) * a ^ n :=
          mul_le_mul_of_nonneg_right hpow (pow_nonneg ha0 _)
        _ = 2 ^ (j - 1) * (‖ρ‖ ^ j * a ^ n + (n : ℝ) ^ j * a ^ n) := by ring
/-- The convergent series representing the `j`-th shifted Euler power in the `ρ`-gauge. -/
def shiftedEulerValue (ρ : ℂ) (j : ℕ) (c : ℕ → ℂ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, (ρ + n) ^ j * c n * q ^ n
/-- The formal multilinear series whose sum is a shifted Euler power of the gauge series. -/
def shiftedEulerSeries (ρ : ℂ) (j : ℕ) (c : ℕ → ℂ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (ρ + n) ^ j * c n)
@[simp]
theorem shiftedEulerSeries_coeff (ρ : ℂ) (j : ℕ) (c : ℕ → ℂ) (n : ℕ) :
    (shiftedEulerSeries ρ j c).coeff n = (ρ + n) ^ j * c n := by
  simp [shiftedEulerSeries]
theorem shiftedEulerValue_eq_sum (ρ : ℂ) (j : ℕ) (c : ℕ → ℂ) (q : ℂ) :
    shiftedEulerValue ρ j c q = (shiftedEulerSeries ρ j c).sum q := by
  rw [shiftedEulerValue]
  symm
  change FormalMultilinearSeries.ofScalarsSum (fun n ↦ (ρ + n) ^ j * c n) q = _
  simpa [smul_eq_mul] using
    FormalMultilinearSeries.ofScalars_sum_eq (E := ℂ) (fun n ↦ (ρ + n) ^ j * c n) q
/-- Every shifted Euler series of a formal solution has the full coefficient-disc radius. -/
theorem shiftedEulerSeries_le_radius {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (c : FormalSolution s u ρ)
    {r : NNReal} (hr : (r : ℝ) < R) (j : ℕ) :
    (r : ENNReal) ≤ (shiftedEulerSeries ρ j c).radius := by
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  have hrmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, Complex.norm_real, abs_of_nonneg r.property] using hr
  simpa [shiftedEulerSeries, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
    Complex.norm_real, abs_of_nonneg r.property] using
      formalSolution_weighted_summable hs hU hrmem c j
/-- The convergent derivative series of a shifted Euler value. -/
def shiftedEulerDerivativeValue (ρ : ℂ) (j : ℕ) (c : ℕ → ℂ) (q : ℂ) : ℂ :=
  ∑' n, q ^ n • (n + 1) • (shiftedEulerSeries ρ j c).coeff (n + 1)
/-- Shifted Euler values are genuine analytic functions, with derivative obtained termwise from
their full-radius power series. -/
theorem shiftedEulerValue_hasDerivAt {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ q : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (c : FormalSolution s u ρ)
    {r : NNReal} (hr : (r : ℝ) < R) (hq : ‖q‖ₑ < (r : ENNReal)) (j : ℕ) :
    HasDerivAt (shiftedEulerValue ρ j c)
      (shiftedEulerDerivativeValue ρ j c q) q := by
  rw [show shiftedEulerValue ρ j (c : ℕ → ℂ) = (shiftedEulerSeries ρ j c).sum from
    funext fun z ↦ shiftedEulerValue_eq_sum ρ j c z]
  exact (shiftedEulerSeries ρ j c).hasDerivAt_sum
    (hq.trans_le (shiftedEulerSeries_le_radius hs hU c hr j))
/-- In particular, every shifted Euler value is represented by its actual power series on each
positive strict subdisc. -/
theorem shiftedEulerValue_hasFPowerSeriesOnBall {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (c : FormalSolution s u ρ)
    {r : NNReal} (hr0 : 0 < r) (hr : (r : ℝ) < R) (j : ℕ) :
    HasFPowerSeriesOnBall (shiftedEulerValue ρ j c) (shiftedEulerSeries ρ j c) 0 r := by
  rw [show shiftedEulerValue ρ j (c : ℕ → ℂ) = (shiftedEulerSeries ρ j c).sum from
    funext fun z ↦ shiftedEulerValue_eq_sum ρ j c z]
  exact ((shiftedEulerSeries ρ j c).hasFPowerSeriesOnBall
    ((ENNReal.coe_pos.mpr hr0).trans_le (shiftedEulerSeries_le_radius hs hU c hr j))).mono
      (ENNReal.coe_pos.mpr hr0) (shiftedEulerSeries_le_radius hs hU c hr j)
/-- Analytically, applying `ρ + q d/dq` once advances the shifted Euler power by one. -/
theorem shiftedEulerValue_succ {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ q : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (c : FormalSolution s u ρ)
    {r : NNReal} (hr : (r : ℝ) < R) (hq : ‖q‖ₑ < (r : ENNReal)) (j : ℕ) :
    ρ * shiftedEulerValue ρ j c q + q * shiftedEulerDerivativeValue ρ j c q =
      shiftedEulerValue ρ (j + 1) c q := by
  have hqmem : q ∈ Metric.ball (0 : ℂ) R := by
    have hqr : ‖q‖ < (r : ℝ) := by exact_mod_cast hq
    simpa [Metric.mem_ball] using hqr.trans hr
  have hj := (formalSolution_weighted_summable hs hU hqmem c j).of_norm
  have hj1 := (formalSolution_weighted_summable hs hU hqmem c (j + 1)).of_norm
  let b : ℕ → ℂ := fun n ↦ n * (ρ + n) ^ j * (c : ℕ → ℂ) n * q ^ n
  have hb : Summable b := by
    refine (hj1.sub (hj.mul_left ρ)).congr fun n ↦ ?_
    simp [b]
    ring_nf
  have htail_eq : (∑' n, b (n + 1)) = ∑' n, b n := by
    simpa [b] using hb.sum_add_tsum_nat_add 1
  have hD : q * shiftedEulerDerivativeValue ρ j c q = ∑' n, b n := by
    rw [shiftedEulerDerivativeValue, ← tsum_mul_left]
    calc
      (∑' n, q * (q ^ n • (n + 1) •
          (shiftedEulerSeries ρ j c).coeff (n + 1))) = ∑' n, b (n + 1) := by
        apply tsum_congr
        intro n
        simp [b, shiftedEulerSeries]
        ring
      _ = ∑' n, b n := htail_eq
  rw [shiftedEulerValue, shiftedEulerValue, hD, ← tsum_mul_left]
  exact (hj.mul_left ρ).tsum_add hb |>.symm.trans <| tsum_congr fun n ↦ by
    simp [b]
    ring
/-- The actual shifted Euler operator `ρ + q d/dq` on a scalar function. -/
def shiftedEulerOperator (ρ : ℂ) (f : ℂ → ℂ) (q : ℂ) : ℂ :=
  ρ * f q + q * deriv f q
/-- Local scalar specialization of termwise differentiation, kept private so the public API does
not duplicate the more general analytic construction library. -/
private theorem hasFPowerSeriesOnBall_deriv_ofScalars {f : ℂ → ℂ} {c : ℕ → ℂ}
    {r : ENNReal} (hf : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ c) 0 r) :
    HasFPowerSeriesOnBall (deriv f)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (n + 1) * c (n + 1)) 0 r := by
  have h := (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).comp_hasFPowerSeriesOnBall hf.fderiv
  convert h using 1
  · ext y
    exact fderiv_apply_one_eq_deriv.symm
  · ext n : 1
    ext
    rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
      FormalMultilinearSeries.coeff_ofScalars,
      FormalMultilinearSeries.apply_eq_prod_smul_coeff]
    congr 1
    have h1 := FormalMultilinearSeries.derivSeries_coeff_one
      (FormalMultilinearSeries.ofScalars ℂ c) n
    rw [FormalMultilinearSeries.coeff_ofScalars, nsmul_eq_mul, Nat.cast_succ] at h1
    rw [← h1, FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff,
      ContinuousLinearMap.compFormalMultilinearSeries_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.apply_apply]
/-- Applying the shifted Euler operator to an analytic scalar series multiplies its `n`-th
Taylor coefficient by `ρ + n`. -/
theorem shiftedEulerOperator_hasFPowerSeriesOnBall {ρ : ℂ} {f : ℂ → ℂ} {c : ℕ → ℂ}
    {r : ENNReal} (hf : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ c) 0 r) :
    HasFPowerSeriesOnBall (shiftedEulerOperator ρ f)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (ρ + n) * c n) 0 r := by
  have hsum {q : ℂ} (hq : ‖q‖ₑ < r) :
      HasSum (fun n : ℕ ↦ ((ρ + n) * c n) * q ^ n) (shiftedEulerOperator ρ f q) := by
    have hbase : HasSum (fun n : ℕ ↦ c n * q ^ n) (f q) := by
      simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
        hf.hasSum (mem_eball_zero_iff.mpr hq)
    have hderiv : HasSum (fun n : ℕ ↦ n * c n * q ^ n) (q * deriv f q) := by
      have h := ((hasFPowerSeriesOnBall_deriv_ofScalars hf).hasSum
        (mem_eball_zero_iff.mpr hq)).mul_left q
      refine (hasSum_nat_add_iff' 1).mp ?_
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, pow_succ, mul_comm, mul_left_comm,
        mul_assoc] using h
    have hbase' := hbase.mul_left ρ
    convert hbase'.add hderiv using 1
    · ext n
      ring
    · simp only [shiftedEulerOperator]
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun x hx ↦ ?_, hf.r_pos, ?_⟩
  · apply FormalMultilinearSeries.le_radius_of_summable_norm
    let : FiniteDimensional ℝ ℂ := basisOneI.finiteDimensional_of_finite
    have hx' : ‖(x : ℂ)‖ₑ < r := by simpa [eNorm_eq_nnNorm] using hx
    simpa [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
      abs_of_nonneg x.property] using (hsum hx').summable.norm
  intro q hq
  simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
    hsum (mem_eball_zero_iff.mp hq)

/-- The intrinsic `j`-fold shifted Euler operator, expressed using the native function iterator. -/
def shiftedEulerIterate (ρ : ℂ) (j : ℕ) (f : ℂ → ℂ) : ℂ → ℂ :=
  (shiftedEulerOperator ρ)^[j] f

/-- Every intrinsic shifted Euler iterate has the expected weighted Taylor coefficients. -/
theorem shiftedEulerIterate_hasFPowerSeriesOnBall {ρ : ℂ} {f : ℂ → ℂ} {c : ℕ → ℂ}
    {r : ENNReal} (hf : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ c) 0 r) (j : ℕ) :
    HasFPowerSeriesOnBall (shiftedEulerIterate ρ j f)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (ρ + n) ^ j * c n) 0 r := by
  induction j with
  | zero => simpa only [shiftedEulerIterate, Function.iterate_zero_apply, pow_zero, one_mul]
  | succ j ih =>
      rw [shiftedEulerIterate, Function.iterate_succ_apply']
      convert shiftedEulerOperator_hasFPowerSeriesOnBall (ρ := ρ) ih using 1
      · rfl
      · congr 1
        funext n
        rw [pow_succ]
        ring
/-- On the constructed analytic functions, the actual shifted Euler operator advances the
corresponding shifted power. -/
theorem shiftedEulerOperator_value {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ q : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (c : FormalSolution s u ρ)
    {r : NNReal} (hr : (r : ℝ) < R) (hq : ‖q‖ₑ < (r : ENNReal)) (j : ℕ) :
    shiftedEulerOperator ρ (shiftedEulerValue ρ j c) q =
      shiftedEulerValue ρ (j + 1) c q := by
  rw [shiftedEulerOperator,
    (shiftedEulerValue_hasDerivAt hs hU c hr hq j).deriv]
  exact shiftedEulerValue_succ hs hU c hr hq j
/-- Summing the complete coefficient equations gives the actual Euler equation at a point. -/
theorem shiftedEulerEquation_of_formalSolution {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ q : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (hq : q ∈ Metric.ball (0 : ℂ) R)
    (c : FormalSolution s u ρ) :
    shiftedEulerValue ρ s c q +
      ∑ j : Fin s, U j q * shiftedEulerValue ρ (j : ℕ) c q = 0 := by
  let : FiniteDimensional ℝ ℂ := basisOneI.finiteDimensional_of_finite
  have hweighted (j : ℕ) : Summable fun n : ℕ ↦
      ‖(ρ + n) ^ j * (c : ℕ → ℂ) n * q ^ n‖ :=
    formalSolution_weighted_summable hs hU hq c j
  have htop : HasSum (fun n : ℕ ↦
      (ρ + n) ^ s * (c : ℕ → ℂ) n * q ^ n) (shiftedEulerValue ρ s c q) := by
    exact (hweighted s).of_norm.hasSum
  have hu (j : Fin s) : HasSum (fun n : ℕ ↦ u j n * q ^ n) (U j q) :=
    (hU.2 j).2 q hq
  have huNorm (j : Fin s) : Summable fun n : ℕ ↦ ‖u j n * q ^ n‖ :=
    (hu j).summable.norm
  have hconv (j : Fin s) : HasSum (fun n : ℕ ↦
      (∑ k ∈ range (n + 1), u j (n - k) * (ρ + k) ^ (j : ℕ) * (c : ℕ → ℂ) k) * q ^ n)
      (shiftedEulerValue ρ (j : ℕ) c q * U j q) := by
    have hraw := hasSum_sum_range_mul_of_summable_norm
      (hweighted (j : ℕ)) (huNorm j)
    rw [show ∑' n : ℕ, (ρ + n) ^ (j : ℕ) * (c : ℕ → ℂ) n * q ^ n =
      shiftedEulerValue ρ (j : ℕ) c q by rfl, (hu j).tsum_eq] at hraw
    refine hraw.congr_fun fun n ↦ ?_
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro k hk
    rw [← pow_sub_mul_pow q (mem_range_succ_iff.mp hk)]
    ring
  have hconvSumAux (T : Finset (Fin s)) : HasSum (fun n : ℕ ↦ ∑ j ∈ T,
      (∑ k ∈ range (n + 1), u j (n - k) * (ρ + k) ^ (j : ℕ) * (c : ℕ → ℂ) k) * q ^ n)
      (∑ j ∈ T, shiftedEulerValue ρ (j : ℕ) c q * U j q) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T hj ih =>
        simpa only [sum_insert hj] using (hconv j).add ih
  have hconvSum : HasSum (fun n : ℕ ↦ ∑ j : Fin s,
      (∑ k ∈ range (n + 1), u j (n - k) * (ρ + k) ^ (j : ℕ) * (c : ℕ → ℂ) k) * q ^ n)
      (∑ j : Fin s, shiftedEulerValue ρ (j : ℕ) c q * U j q) := by
    exact hconvSumAux univ
  have htotal := htop.add hconvSum
  rw [show (∑ j : Fin s, shiftedEulerValue ρ (j : ℕ) c q * U j q) =
      ∑ j : Fin s, U j q * shiftedEulerValue ρ (j : ℕ) c q by
        apply sum_congr rfl
        intro j _hj
        ring] at htotal
  exact htotal.unique <| (hasSum_zero).congr_fun fun n ↦ by
    have hn := fullCoefficientEquation_of_coefficientEquation
      ((mem_FormalSolution.mp c.property) n)
    rw [← Finset.sum_mul]
    rw [Finset.sum_comm]
    linear_combination q ^ n * hn
/-- A compatible finite obstruction vector therefore produces an actual convergent solution of
the Euler equation, via its canonical complete tail. -/
theorem shiftedEulerEquation_of_compatibleHead {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ q : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (hq : q ∈ Metric.ball (0 : ℂ) R)
    (hρ : IsRoot (indicialPolynomial s u) ρ)
    (head : CompatibleHead s u ρ (resonanceCutoff s u ρ hρ)) :
    let c := (resonantFormalEquiv u ρ hρ).symm head
    shiftedEulerValue ρ s c q +
      ∑ j : Fin s, U j q * shiftedEulerValue ρ (j : ℕ) c q = 0 := by
  exact shiftedEulerEquation_of_formalSolution hs hU hq
    ((resonantFormalEquiv u ρ hρ).symm head)
/-- The scalar formal multilinear series attached to a coefficient sequence. -/
def gaugeSeries (c : ℕ → ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ c
/-- The analytic sum of a gauge coefficient sequence inside its radius of convergence. -/
def gaugeFunction (c : ℕ → ℂ) : ℂ → ℂ :=
  (gaugeSeries c).sum
/-- The log-cover realization of a gauge series. -/
def logarithmicSolution (ρ : ℂ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (ρ * z) * gaugeFunction c (Complex.exp z)
/-- A log-free solution has scalar monodromy on the logarithm cover. -/
theorem logarithmicSolution_add_two_pi_mul_I (ρ : ℂ) (c : ℕ → ℂ) (z : ℂ) :
    logarithmicSolution ρ c (z + 2 * (Real.pi : ℂ) * I) =
      Complex.exp (2 * (Real.pi : ℂ) * I * ρ) * logarithmicSolution ρ c z := by
  rw [logarithmicSolution, logarithmicSolution,
    show ρ * (z + 2 * (Real.pi : ℂ) * I) =
      ρ * z + 2 * (Real.pi : ℂ) * I * ρ by ring, Complex.exp_add,
    Complex.exp_periodic]
  ring
/-- The candidate for the `j`-th actual derivative on the logarithm cover. -/
def logarithmicDerivativeValue (ρ : ℂ) (j : ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (ρ * z) * shiftedEulerValue ρ j c (Complex.exp z)
/-- Successive cover values are genuine successive complex derivatives, rather than merely
formal Euler transforms. -/
theorem logarithmicDerivativeValue_hasDerivAt {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ z : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (c : FormalSolution s u ρ)
    {r : NNReal} (hr : (r : ℝ) < R) (hz : ‖Complex.exp z‖ₑ < (r : ENNReal))
    (j : ℕ) :
    HasDerivAt (logarithmicDerivativeValue ρ j (c : ℕ → ℂ))
      (logarithmicDerivativeValue ρ (j + 1) (c : ℕ → ℂ) z) z := by
  have hpref : HasDerivAt (fun w : ℂ ↦ Complex.exp (ρ * w))
      (Complex.exp (ρ * z) * ρ) z := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id z).const_mul ρ).cexp
  have hshift := (shiftedEulerValue_hasDerivAt hs hU c hr hz j).comp z
    (Complex.hasDerivAt_exp z)
  change HasDerivAt (fun w ↦ shiftedEulerValue ρ j (c : ℕ → ℂ) (Complex.exp w))
    (shiftedEulerDerivativeValue ρ j (c : ℕ → ℂ) (Complex.exp z) * Complex.exp z) z at hshift
  change HasDerivAt
    (fun w ↦ Complex.exp (ρ * w) * shiftedEulerValue ρ j (c : ℕ → ℂ) (Complex.exp w))
    (Complex.exp (ρ * z) * shiftedEulerValue ρ (j + 1) (c : ℕ → ℂ) (Complex.exp z)) z
  convert hpref.mul hshift using 1
  rw [← shiftedEulerValue_succ hs hU c hr hz j]
  ring
/-- The realized log-cover function satisfies the exact scalar equation in its actual
successive derivatives. -/
theorem logarithmicEquation_of_formalSolution {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ z : ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (hz : Complex.exp z ∈ Metric.ball (0 : ℂ) R) (c : FormalSolution s u ρ) :
    logarithmicDerivativeValue ρ s (c : ℕ → ℂ) z +
      ∑ j : Fin s, U j (Complex.exp z) *
        logarithmicDerivativeValue ρ (j : ℕ) (c : ℕ → ℂ) z = 0 := by
  have heq := shiftedEulerEquation_of_formalSolution hs hU hz c
  simp only [logarithmicDerivativeValue]
  calc
    Complex.exp (ρ * z) * shiftedEulerValue ρ s (c : ℕ → ℂ) (Complex.exp z) +
        ∑ j : Fin s, U j (Complex.exp z) *
          (Complex.exp (ρ * z) * shiftedEulerValue ρ (j : ℕ) (c : ℕ → ℂ) (Complex.exp z)) =
      Complex.exp (ρ * z) *
        (shiftedEulerValue ρ s (c : ℕ → ℂ) (Complex.exp z) +
          ∑ j : Fin s, U j (Complex.exp z) *
            shiftedEulerValue ρ (j : ℕ) (c : ℕ → ℂ) (Complex.exp z)) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _hj
      ring
    _ = 0 := by rw [heq, mul_zero]
@[simp]
theorem gaugeSeries_coeff (c : ℕ → ℂ) (n : ℕ) :
    (gaugeSeries c).coeff n = c n := by
  simp [gaugeSeries]
theorem gaugeFunction_eq_tsum (c : ℕ → ℂ) (q : ℂ) :
    gaugeFunction c q = ∑' n : ℕ, c n * q ^ n := by
  change FormalMultilinearSeries.ofScalarsSum c q = _
  simpa [smul_eq_mul] using
    FormalMultilinearSeries.ofScalars_sum_eq (E := ℂ) c q
/-- The intrinsic shifted Euler equation for a scalar analytic gauge function. -/
def IntrinsicGaugeEquation {s : ℕ} (U : Fin s → ℂ → ℂ) (ρ : ℂ)
    (f : ℂ → ℂ) (q : ℂ) : Prop :=
  shiftedEulerIterate ρ s f q +
    ∑ j : Fin s, U j q * shiftedEulerIterate ρ (j : ℕ) f q = 0

/-- An intrinsic analytic log-free gauge germ.  Its coefficients are merely the Taylor data of
the descended holomorphic germ; no formal recurrence or membership in the constructed range is
assumed. -/
structure IntrinsicGaugeGerm {s : ℕ} {R : ℝ} (U : Fin s → ℂ → ℂ) (ρ : ℂ) where
  /-- The descended holomorphic gauge germ. -/
  value : ℂ → ℂ
  /-- A positive disc radius on which the germ and its equation are represented. -/
  radius : NNReal
  radius_pos : 0 < radius
  radius_lt : (radius : ℝ) < R
  /-- The intrinsic Taylor coefficients of the descended germ at the cusp. -/
  coefficients : ℕ → ℂ
  has_series : HasFPowerSeriesOnBall value (gaugeSeries coefficients) 0 radius
  equation : ∀ q : ℂ, ‖q‖ < radius → IntrinsicGaugeEquation U ρ value q

/-- The actual intrinsic differential equation forces every Taylor coefficient of a descended
holomorphic germ to satisfy the complete Euler recurrence. -/
theorem IntrinsicGaugeGerm.coefficients_mem_formalSolution {s : ℕ}
    {R : ℝ} {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (g : IntrinsicGaugeGerm (R := R) U ρ) :
    g.coefficients ∈ FormalSolution s u ρ := by
  rw [mem_FormalSolution]
  intro n
  let : FiniteDimensional ℝ ℂ := basisOneI.finiteDimensional_of_finite
  let a : ℕ → ℂ := fun n ↦
    (ρ + n) ^ s * g.coefficients n +
      ∑ j : Fin s, ∑ k ∈ range (n + 1),
        u j (n - k) * (ρ + k) ^ (j : ℕ) * g.coefficients k
  have hsum (q : ℂ) (hq : ‖q‖ < g.radius) :
      HasSum (fun n : ℕ ↦ a n * q ^ n) 0 := by
    have hqE : ‖q‖ₑ < (g.radius : ENNReal) := by exact_mod_cast hq
    have hqR : q ∈ Metric.ball (0 : ℂ) R := by
      simpa [Metric.mem_ball] using hq.trans g.radius_lt
    have hiter (j : ℕ) : HasSum
        (fun n : ℕ ↦ (ρ + n) ^ j * g.coefficients n * q ^ n)
        (shiftedEulerIterate ρ j g.value q) := by
      simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
        (shiftedEulerIterate_hasFPowerSeriesOnBall g.has_series j).hasSum
          (mem_eball_zero_iff.mpr hqE)
    have hu (j : Fin s) : HasSum (fun n : ℕ ↦ u j n * q ^ n) (U j q) :=
      (hU.2 j).2 q hqR
    have hconv (j : Fin s) : HasSum (fun n : ℕ ↦
        (∑ k ∈ range (n + 1),
          u j (n - k) * (ρ + k) ^ (j : ℕ) * g.coefficients k) * q ^ n)
        (shiftedEulerIterate ρ (j : ℕ) g.value q * U j q) := by
      have hraw := hasSum_sum_range_mul_of_summable_norm
        (hiter (j : ℕ)).summable.norm (hu j).summable.norm
      rw [(hiter (j : ℕ)).tsum_eq, (hu j).tsum_eq] at hraw
      refine hraw.congr_fun fun n ↦ ?_
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro k hk
      rw [← pow_sub_mul_pow q (mem_range_succ_iff.mp hk)]
      ring
    have hconvSumAux (T : Finset (Fin s)) : HasSum (fun n : ℕ ↦ ∑ j ∈ T,
        (∑ k ∈ range (n + 1),
          u j (n - k) * (ρ + k) ^ (j : ℕ) * g.coefficients k) * q ^ n)
        (∑ j ∈ T, shiftedEulerIterate ρ (j : ℕ) g.value q * U j q) := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert j T hj ih => simpa only [sum_insert hj] using (hconv j).add ih
    have htotal := (hiter s).add (hconvSumAux univ)
    have htotal' : HasSum (fun n : ℕ ↦ a n * q ^ n)
        (shiftedEulerIterate ρ s g.value q +
          ∑ j : Fin s, shiftedEulerIterate ρ (j : ℕ) g.value q * U j q) := by
      refine htotal.congr_fun fun n ↦ ?_
      simp only [a, add_mul, Finset.sum_mul]
    have hvalue : shiftedEulerIterate ρ s g.value q +
        ∑ j : Fin s, shiftedEulerIterate ρ (j : ℕ) g.value q * U j q = 0 := by
      calc
        _ = shiftedEulerIterate ρ s g.value q +
            ∑ j : Fin s, U j q * shiftedEulerIterate ρ (j : ℕ) g.value q := by
          congr 1
          apply sum_congr rfl
          intro j _hj
          ring
        _ = 0 := g.equation q hq
    rw [hvalue] at htotal'
    exact htotal'
  have ha_radius : (g.radius : ENNReal) ≤
      (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    apply FormalMultilinearSeries.le_radius_of_summable_norm
    let : FiniteDimensional ℝ ℂ := basisOneI.finiteDimensional_of_finite
    have hr' : ‖(r : ℂ)‖ < g.radius := by
      simpa [Complex.norm_real, abs_of_nonneg r.property] using hr
    simpa [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
      abs_of_nonneg r.property] using (hsum (r : ℂ) hr').summable.norm
  have ha_series : HasFPowerSeriesOnBall (fun _ : ℂ ↦ 0)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 g.radius := by
    refine ⟨ha_radius, ENNReal.coe_pos.mpr g.radius_pos, ?_⟩
    intro q hq
    have hq' : ‖q‖ < g.radius := by
      exact_mod_cast (mem_eball_zero_iff.mp hq)
    simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
      hsum q hq'
  have hzero : HasFPowerSeriesOnBall (fun _ : ℂ ↦ 0)
      (0 : FormalMultilinearSeries ℂ ℂ ℂ) 0 g.radius := by
    refine ⟨by simp, ENNReal.coe_pos.mpr g.radius_pos, ?_⟩
    intro q _hq
    simp
  have hseries := ha_series.hasFPowerSeriesAt.eq_formalMultilinearSeries
    hzero.hasFPowerSeriesAt
  have ha : a = 0 :=
    (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).mp hseries
  have han : a n = 0 := congrFun ha n
  have hfull : (ρ + n) ^ s * g.coefficients n + ∑ k ∈ range (n + 1),
      ∑ j : Fin s, u j (n - k) * (ρ + k) ^ (j : ℕ) * g.coefficients k = 0 := by
    rw [← Finset.sum_comm]
    exact han
  rw [CoefficientEquation, eval_indicialPolynomial, residual]
  rw [sum_range_succ, Nat.sub_self, ← Finset.sum_mul] at hfull
  linear_combination hfull

/-- The Taylor coefficients recovered from an intrinsic germ form the canonical complete formal
solution; this conclusion is derived from the actual ODE. -/
def IntrinsicGaugeGerm.formalSolution {s : ℕ} {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (g : IntrinsicGaugeGerm (R := R) U ρ) :
    FormalSolution s u ρ :=
  ⟨g.coefficients, g.coefficients_mem_formalSolution hU⟩

/-- The canonical full-disc extension of an intrinsic germ. -/
def IntrinsicGaugeGerm.fullDiscExtension {s : ℕ} {R : ℝ} {U : Fin s → ℂ → ℂ}
    {ρ : ℂ} (g : IntrinsicGaugeGerm (R := R) U ρ) : ℂ → ℂ :=
  gaugeFunction g.coefficients

/-- The canonical full-disc extension agrees with the original intrinsic germ on its germ disc. -/
theorem IntrinsicGaugeGerm.fullDiscExtension_eq {s : ℕ} {R : ℝ}
    {U : Fin s → ℂ → ℂ} {ρ q : ℂ} (g : IntrinsicGaugeGerm (R := R) U ρ)
    (hq : ‖q‖ < g.radius) : g.fullDiscExtension q = g.value q := by
  have hqE : ‖q‖ₑ < (g.radius : ENNReal) := by exact_mod_cast hq
  have hgauge := ((gaugeSeries g.coefficients).hasFPowerSeriesOnBall
    ((ENNReal.coe_pos.mpr g.radius_pos).trans_le g.has_series.r_le)).mono
      (ENNReal.coe_pos.mpr g.radius_pos) g.has_series.r_le
  simpa [IntrinsicGaugeGerm.fullDiscExtension, gaugeFunction] using
    (hgauge.hasSum (mem_eball_zero_iff.mpr hqE)).unique
      (g.has_series.hasSum (mem_eball_zero_iff.mpr hqE))
/-- The actual coefficient disc, used as the common domain of all realized gauge functions. -/
def GaugeDisc (R : ℝ) := {q : ℂ // q ∈ Metric.ball (0 : ℂ) R}
private theorem gaugeFunction_series_summable {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (c : FormalSolution s u ρ)
    (q : GaugeDisc R) : Summable (fun n : ℕ ↦ (c : ℕ → ℂ) n * q.val ^ n) := by
  simpa using (formalSolution_weighted_summable hs hU q.property c 0).of_norm
/-- Realization of every formal solution as its actual holomorphic gauge function on the full
coefficient disc. -/
def gaugeRealizationLinearMap {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u) :
    FormalSolution s u ρ →ₗ[ℂ] (GaugeDisc R → ℂ) where
  toFun c q := gaugeFunction (c : ℕ → ℂ) q.val
  map_add' c d := by
    funext q
    simp only [Pi.add_apply]
    rw [gaugeFunction_eq_tsum, gaugeFunction_eq_tsum, gaugeFunction_eq_tsum,
      ← (gaugeFunction_series_summable hs hU c q).tsum_add
        (gaugeFunction_series_summable hs hU d q)]
    apply tsum_congr
    intro n
    change ((c : ℕ → ℂ) n + (d : ℕ → ℂ) n) * q.val ^ n =
      (c : ℕ → ℂ) n * q.val ^ n + (d : ℕ → ℂ) n * q.val ^ n
    ring
  map_smul' a c := by
    funext q
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [gaugeFunction_eq_tsum, gaugeFunction_eq_tsum]
    change (∑' n : ℕ, (a * (c : ℕ → ℂ) n) * q.val ^ n) =
      a * ∑' n : ℕ, (c : ℕ → ℂ) n * q.val ^ n
    calc
      (∑' n : ℕ, (a * (c : ℕ → ℂ) n) * q.val ^ n) =
          ∑' n : ℕ, a * ((c : ℕ → ℂ) n * q.val ^ n) := by
        apply tsum_congr
        intro n
        ring
      _ = a * ∑' n : ℕ, (c : ℕ → ℂ) n * q.val ^ n :=
        (gaugeFunction_series_summable hs hU c q).tsum_mul_left a
/-- A radius lower bound realizes the formal gauge series as one analytic function on the full
open disc. -/
theorem gaugeFunction_hasFPowerSeriesOnBall {c : ℕ → ℂ} {R : NNReal}
    (hR : (R : ENNReal) ≤ (gaugeSeries c).radius) (hR0 : 0 < R) :
    HasFPowerSeriesOnBall (gaugeFunction c) (gaugeSeries c) 0 R := by
  have hp : 0 < (gaugeSeries c).radius :=
    (ENNReal.coe_pos.mpr hR0).trans_le hR
  exact ((gaugeSeries c).hasFPowerSeriesOnBall hp).mono (ENNReal.coe_pos.mpr hR0) hR
/-- Consequently the realized gauge function is analytic throughout the full disc. -/
theorem gaugeFunction_analyticOnNhd {c : ℕ → ℂ} {R : NNReal}
    (hR : (R : ENNReal) ≤ (gaugeSeries c).radius) (hR0 : 0 < R) :
    AnalyticOnNhd ℂ (gaugeFunction c) (Metric.eball 0 R) :=
  (gaugeFunction_hasFPowerSeriesOnBall hR hR0).analyticOnNhd

/-- The first shifted Euler value of any convergent gauge is its actual shifted Euler
derivative.  No formal-solution or differential-equation hypothesis is used. -/
theorem shiftedEulerValue_one_eq_shiftedEulerOperator {c : ℕ → ℂ} {r : NNReal}
    (hrad : (r : ENNReal) ≤ (gaugeSeries c).radius) (hr0 : 0 < r)
    (ρ : ℂ) {q : ℂ} (hq : ‖q‖ₑ < (r : ENNReal)) :
    shiftedEulerValue ρ 1 c q = shiftedEulerOperator ρ (gaugeFunction c) q := by
  have hseries := shiftedEulerOperator_hasFPowerSeriesOnBall (ρ := ρ)
    (gaugeFunction_hasFPowerSeriesOnBall hrad hr0)
  have hsum : HasSum (fun n : ℕ ↦ (ρ + n) * c n * q ^ n)
      (shiftedEulerOperator ρ (gaugeFunction c) q) := by
    simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
      hseries.hasSum (mem_eball_zero_iff.mpr hq)
  simpa only [shiftedEulerValue, pow_one] using hsum.tsum_eq

/-- The logarithmic realization of any convergent gauge has the displayed first
derivative.  This supplies a nonvacuous transport datum independently of formal solutions. -/
theorem logarithmicSolution_hasDerivAt_of_radius {c : ℕ → ℂ} {r : NNReal}
    (hrad : (r : ENNReal) ≤ (gaugeSeries c).radius) (hr0 : 0 < r)
    (ρ : ℂ) {z : ℂ} (hz : ‖Complex.exp z‖ₑ < (r : ENNReal)) :
    HasDerivAt (logarithmicSolution ρ c) (logarithmicDerivativeValue ρ 1 c z) z := by
  have hbase := gaugeFunction_hasFPowerSeriesOnBall hrad hr0
  have hdiff := (hbase.analyticOnNhd (Complex.exp z)
    (mem_eball_zero_iff.mpr hz)).differentiableAt
  have hinner := hdiff.hasDerivAt.comp z (Complex.hasDerivAt_exp z)
  have hpref : HasDerivAt (fun w : ℂ ↦ Complex.exp (ρ * w))
      (Complex.exp (ρ * z) * ρ) z := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id z).const_mul ρ).cexp
  convert hpref.mul hinner using 1
  · rfl
  · rw [logarithmicDerivativeValue,
      shiftedEulerValue_one_eq_shiftedEulerOperator hrad hr0 ρ hz]
    dsimp [shiftedEulerOperator]
    ring

/-- The canonical extension of an intrinsic solution germ is analytic on the entire
coefficient disc.  The convergence bound is derived from its actual differential equation. -/
theorem IntrinsicGaugeGerm.fullDiscExtension_analyticOnNhd {s : ℕ} (hs : 1 ≤ s)
    {R : ℝ} {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (g : IntrinsicGaugeGerm (R := R) U ρ) :
    AnalyticOnNhd ℂ g.fullDiscExtension (Metric.ball (0 : ℂ) R) := by
  intro q hq
  have hqR : ‖q‖ < R := by simpa [Metric.mem_ball] using hq
  let r : NNReal := ⟨(‖q‖ + R) / 2, by linarith [norm_nonneg q, hU.1]⟩
  have hr0 : 0 < r := by
    change 0 < (‖q‖ + R) / 2
    linarith [norm_nonneg q, hU.1]
  have hrR : (r : ℝ) < R := by
    change (‖q‖ + R) / 2 < R
    linarith
  have hqr : ‖q‖ₑ < (r : ENNReal) := by
    have hqr' : ‖q‖ < (r : ℝ) := by
      change ‖q‖ < (‖q‖ + R) / 2
      linarith
    exact_mod_cast hqr'
  change AnalyticAt ℂ (gaugeFunction g.coefficients) q
  exact (gaugeFunction_analyticOnNhd
    (formalSolution_le_radius hs hU (g.formalSolution hU) hrR) hr0)
    q (mem_eball_zero_iff.mpr hqr)

/-- Any analytic function on the full coefficient disc that extends the intrinsic germ
equals its canonical extension everywhere on that disc, not merely near zero. -/
theorem IntrinsicGaugeGerm.fullDiscExtension_eqOn_of_analyticOnNhd {s : ℕ}
    (hs : 1 ≤ s) {R : ℝ} {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (g : IntrinsicGaugeGerm (R := R) U ρ)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R))
    (hfg : f =ᶠ[nhds (0 : ℂ)] g.value) :
    Set.EqOn f g.fullDiscExtension (Metric.ball (0 : ℂ) R) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simp [hU.1]
  have hcanonical : f =ᶠ[nhds (0 : ℂ)] g.fullDiscExtension := by
    filter_upwards [hfg, Metric.ball_mem_nhds (0 : ℂ) g.radius_pos] with q hfq hq
    have hqr : ‖q‖ < g.radius := by simpa [Metric.mem_ball] using hq
    exact hfq.trans (g.fullDiscExtension_eq hqr).symm
  exact hf.eqOn_of_preconnected_of_eventuallyEq
    (g.fullDiscExtension_analyticOnNhd hs hU)
    (convex_ball (0 : ℂ) R).isPreconnected h0 hcanonical

/-- On every strict subdisc, intrinsic Euler iteration of the analytic realization agrees with
the weighted coefficient series. -/
theorem shiftedEulerIterate_gaugeFunction {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ q : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (c : FormalSolution s u ρ)
    {r : NNReal} (hr0 : 0 < r) (hr : (r : ℝ) < R)
    (hq : ‖q‖ₑ < (r : ENNReal)) (j : ℕ) :
    shiftedEulerIterate ρ j (gaugeFunction (c : ℕ → ℂ)) q =
      shiftedEulerValue ρ j c q := by
  have hbase := gaugeFunction_hasFPowerSeriesOnBall
    (formalSolution_le_radius hs hU c hr) hr0
  have hleft := (shiftedEulerIterate_hasFPowerSeriesOnBall (ρ := ρ) hbase j).hasSum
    (mem_eball_zero_iff.mpr hq)
  have hright := (shiftedEulerValue_hasFPowerSeriesOnBall hs hU c hr0 hr j).hasSum
    (mem_eball_zero_iff.mpr hq)
  simpa only [zero_add, shiftedEulerSeries,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hleft.unique hright

/-- The canonical extension of an arbitrary intrinsic germ satisfies the actual differential
equation everywhere on the full coefficient disc, not merely on the original germ disc. -/
theorem IntrinsicGaugeGerm.fullDiscExtension_equation {s : ℕ} (hs : 1 ≤ s)
    {R : ℝ} {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ q : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (g : IntrinsicGaugeGerm (R := R) U ρ)
    (hq : q ∈ Metric.ball (0 : ℂ) R) :
    IntrinsicGaugeEquation U ρ g.fullDiscExtension q := by
  let r : NNReal := ⟨(‖q‖ + R) / 2, by
    have hqR : ‖q‖ < R := by simpa [Metric.mem_ball] using hq
    linarith [norm_nonneg q]⟩
  have hr0 : 0 < r := by
    change 0 < (‖q‖ + R) / 2
    have hqR : ‖q‖ < R := by simpa [Metric.mem_ball] using hq
    linarith [norm_nonneg q]
  have hrR : (r : ℝ) < R := by
    change (‖q‖ + R) / 2 < R
    have hqR : ‖q‖ < R := by simpa [Metric.mem_ball] using hq
    linarith
  have hqr : ‖q‖ₑ < (r : ENNReal) := by
    exact_mod_cast (show ‖q‖ < (r : ℝ) by
      change ‖q‖ < (‖q‖ + R) / 2
      have hqR : ‖q‖ < R := by simpa [Metric.mem_ball] using hq
      linarith)
  have heq := shiftedEulerEquation_of_formalSolution hs hU hq (g.formalSolution hU)
  have hj (j : Fin s) := shiftedEulerIterate_gaugeFunction hs hU
    (g.formalSolution hU) hr0 hrR hqr (j : ℕ)
  have hs' := shiftedEulerIterate_gaugeFunction hs hU
    (g.formalSolution hU) hr0 hrR hqr s
  change shiftedEulerValue ρ s g.coefficients q +
    ∑ j : Fin s, U j q * shiftedEulerValue ρ (j : ℕ) g.coefficients q = 0 at heq
  change ∀ j : Fin s, shiftedEulerIterate ρ (j : ℕ) (gaugeFunction g.coefficients) q =
    shiftedEulerValue ρ (j : ℕ) g.coefficients q at hj
  change shiftedEulerIterate ρ s (gaugeFunction g.coefficients) q =
    shiftedEulerValue ρ s g.coefficients q at hs'
  change shiftedEulerIterate ρ s (gaugeFunction g.coefficients) q +
    ∑ j : Fin s, U j q * shiftedEulerIterate ρ (j : ℕ)
      (gaugeFunction g.coefficients) q = 0
  calc
    _ = shiftedEulerValue ρ s g.coefficients q +
        ∑ j : Fin s, U j q * shiftedEulerValue ρ (j : ℕ) g.coefficients q := by
      rw [hs']
      congr 1
      apply Finset.sum_congr rfl
      intro j _hjmem
      rw [hj j]
    _ = 0 := heq

/-- Intrinsic germs normalized by their genuine Taylor value at the cusp. -/
def NormalizedIntrinsicGaugeGerm {s : ℕ} {R : ℝ} (U : Fin s → ℂ → ℂ) (ρ : ℂ) :=
  {g : IntrinsicGaugeGerm (R := R) U ρ // g.coefficients 0 = 1}

/-- Coefficient recovery sends every intrinsic germ to its canonical finite compatible head. -/
def IntrinsicGaugeGerm.compatibleHead {s : ℕ} {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (hρ : (indicialPolynomial s u).eval ρ = 0)
    (g : IntrinsicGaugeGerm (R := R) U ρ) :
    CompatibleHead s u ρ (resonanceCutoff s u ρ hρ) :=
  resonantFormalEquiv u ρ hρ (g.formalSolution hU)

/-- The recovered compatible head retains the actual normalized Taylor coefficient. -/
theorem IntrinsicGaugeGerm.leadingCoefficient_compatibleHead {s : ℕ}
    {R : ℝ} {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (hρ : (indicialPolynomial s u).eval ρ = 0)
    (g : IntrinsicGaugeGerm (R := R) U ρ) :
    leadingCoefficient s u ρ (resonanceCutoff s u ρ hρ)
        (g.compatibleHead hU hρ) = g.coefficients 0 := by
  rfl

/-- A normalized intrinsic actual germ supplies normalized finite obstruction data. -/
def normalizedIntrinsicGaugeGermToHead {s : ℕ} {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (hρ : (indicialPolynomial s u).eval ρ = 0) :
    NormalizedIntrinsicGaugeGerm (R := R) U ρ →
      NormalizedHead s u ρ (resonanceCutoff s u ρ hρ) := fun g ↦
  ⟨g.val.compatibleHead hU hρ, by
    rw [g.val.leadingCoefficient_compatibleHead hU hρ, g.property]⟩

/-- If the finite normalized obstruction is empty, no arbitrary intrinsic normalized analytic
solution germ of the actual ODE can exist. -/
theorem no_normalizedIntrinsicGaugeGerm {s : ℕ} {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (hρ : (indicialPolynomial s u).eval ρ = 0)
    (hobs : IsEmpty (NormalizedHead s u ρ (resonanceCutoff s u ρ hρ))) :
    IsEmpty (NormalizedIntrinsicGaugeGerm (R := R) U ρ) :=
  ⟨fun g ↦ hobs.false (normalizedIntrinsicGaugeGermToHead hU hρ g)⟩
/-- Equality of realized gauge functions on the disc forces equality of every Taylor
coefficient. -/
theorem gaugeRealizationLinearMap_injective {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u) :
    Function.Injective (gaugeRealizationLinearMap (ρ := ρ) hs hU) := by
  intro c d hcd
  let r : NNReal := ⟨R / 2, by linarith [hU.1]⟩
  have hr0 : 0 < r := by
    change 0 < R / 2
    linarith [hU.1]
  have hrR : (r : ℝ) < R := by
    change R / 2 < R
    linarith [hU.1]
  have hc := (gaugeFunction_hasFPowerSeriesOnBall
    (formalSolution_le_radius hs hU c hrR) hr0).hasFPowerSeriesAt
  have hd := (gaugeFunction_hasFPowerSeriesOnBall
    (formalSolution_le_radius hs hU d hrR) hr0).hasFPowerSeriesAt
  have hevent : ∀ᶠ q in nhds (0 : ℂ),
      gaugeFunction (c : ℕ → ℂ) q = gaugeFunction (d : ℕ → ℂ) q := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hU.1] with q hq
    simpa [gaugeRealizationLinearMap] using congrFun hcd (show GaugeDisc R from ⟨q, hq⟩)
  have hseries : gaugeSeries (c : ℕ → ℂ) = gaugeSeries (d : ℕ → ℂ) :=
    HasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hc hd hevent
  apply Subtype.ext
  funext n
  have hn := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n) hseries
  simpa using hn
/-- The realized subspace of full-disc gauge solutions.  The intrinsic converse above proves
that every analytic actual germ recovers uniquely to this canonical realization. -/
def ActualGaugeSolution {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u) : Submodule ℂ (GaugeDisc R → ℂ) :=
  LinearMap.range (gaugeRealizationLinearMap (ρ := ρ) hs hU)

/-- The realization space contains every full-disc analytic extension of an intrinsic
actual solution germ.  Membership follows from full-disc uniqueness, not an assumed range
condition on the extension. -/
theorem IntrinsicGaugeGerm.analyticExtension_mem_actualGaugeSolution {s : ℕ}
    (hs : 1 ≤ s) {R : ℝ} {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (g : IntrinsicGaugeGerm (R := R) U ρ)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R))
    (hfg : f =ᶠ[nhds (0 : ℂ)] g.value) :
    (fun q : GaugeDisc R ↦ f q.val) ∈ ActualGaugeSolution (ρ := ρ) hs hU := by
  change (fun q : GaugeDisc R ↦ f q.val) ∈
    LinearMap.range (gaugeRealizationLinearMap (ρ := ρ) hs hU)
  refine ⟨g.formalSolution hU, ?_⟩
  funext q
  change gaugeFunction g.coefficients q.val = f q.val
  exact (g.fullDiscExtension_eqOn_of_analyticOnNhd hs hU hf hfg q.val q.property).symm
/-- Formal solutions and their actual full-disc gauge realizations are complex-linearly
equivalent. -/
def formalSolutionEquivActualGaugeSolution {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u) :
    FormalSolution s u ρ ≃ₗ[ℂ] ActualGaugeSolution (ρ := ρ) hs hU :=
  LinearEquiv.ofInjective (gaugeRealizationLinearMap (ρ := ρ) hs hU)
    (gaugeRealizationLinearMap_injective (ρ := ρ) hs hU)
/-- At the final resonant cutoff, the finite obstruction kernel is therefore exactly the space
of actual full-disc gauge solutions. -/
def compatibleHeadEquivActualGaugeSolution {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (hρ : (indicialPolynomial s u).eval ρ = 0) :
    CompatibleHead s u ρ (resonanceCutoff s u ρ hρ) ≃ₗ[ℂ]
      ActualGaugeSolution (ρ := ρ) hs hU :=
  (resonantFormalEquiv u ρ hρ).symm.trans
    (formalSolutionEquivActualGaugeSolution (ρ := ρ) hs hU)
/-- The origin as a point of every nonempty coefficient disc. -/
def gaugeDiscZero {R : ℝ} (hR : 0 < R) : GaugeDisc R :=
  ⟨0, by simpa [Metric.mem_ball] using hR⟩
/-- Evaluation at the origin is the leading-coefficient functional on actual gauge solutions. -/
def actualGaugeLeadingCoefficient {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u) :
    ActualGaugeSolution (ρ := ρ) hs hU →ₗ[ℂ] ℂ where
  toFun h := (h : GaugeDisc R → ℂ) (gaugeDiscZero hU.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp]
theorem gaugeFunction_zero (c : ℕ → ℂ) : gaugeFunction c 0 = c 0 := by
  rw [gaugeFunction_eq_tsum]
  simp +contextual [zero_pow_eq]
/-- The actual leading functional recovers the zeroth coefficient of a formal solution. -/
theorem actualGaugeLeadingCoefficient_realization {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (c : FormalSolution s u ρ) :
    actualGaugeLeadingCoefficient hs hU
        (formalSolutionEquivActualGaugeSolution (ρ := ρ) hs hU c) =
      (c : ℕ → ℂ) 0 := by
  exact gaugeFunction_zero (c : ℕ → ℂ)
/-- Under the finite-kernel equivalence, actual normalization is exactly the original finite
leading-coefficient condition. -/
theorem actualGaugeLeadingCoefficient_compatibleHead {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (hρ : (indicialPolynomial s u).eval ρ = 0)
    (head : CompatibleHead s u ρ (resonanceCutoff s u ρ hρ)) :
    actualGaugeLeadingCoefficient hs hU
        (compatibleHeadEquivActualGaugeSolution hs hU hρ head) =
      leadingCoefficient s u ρ (resonanceCutoff s u ρ hρ) head := by
  rw [compatibleHeadEquivActualGaugeSolution, LinearEquiv.trans_apply,
    actualGaugeLeadingCoefficient_realization]
  change extendCoefficients s u ρ (resonanceCutoff s u ρ hρ)
      (head : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) 0 =
    (head : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) 0
  simp [extendCoefficients_of_lt]
/-- Actual full-disc gauge solutions whose leading coefficient is normalized to one. -/
def NormalizedActualGaugeSolution {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u) :=
  {f : ActualGaugeSolution (ρ := ρ) hs hU // actualGaugeLeadingCoefficient hs hU f = 1}
/-- The finite normalized obstruction problem is exactly equivalent to the normalized actual
gauge problem on the full coefficient disc. -/
def normalizedHeadEquivActualGaugeSolution {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (hρ : (indicialPolynomial s u).eval ρ = 0) :
    NormalizedHead s u ρ (resonanceCutoff s u ρ hρ) ≃
      NormalizedActualGaugeSolution (ρ := ρ) hs hU where
  toFun head := ⟨compatibleHeadEquivActualGaugeSolution hs hU hρ head.val, by
    rw [actualGaugeLeadingCoefficient_compatibleHead, head.property]⟩
  invFun f := ⟨(compatibleHeadEquivActualGaugeSolution hs hU hρ).symm f.val, by
    have h := actualGaugeLeadingCoefficient_compatibleHead hs hU hρ
      ((compatibleHeadEquivActualGaugeSolution hs hU hρ).symm f.val)
    rw [LinearEquiv.apply_symm_apply, f.property] at h
    exact h.symm⟩
  left_inv head := by
    apply Subtype.ext
    exact (compatibleHeadEquivActualGaugeSolution hs hU hρ).symm_apply_apply head.val
  right_inv f := by
    apply Subtype.ext
    exact (compatibleHeadEquivActualGaugeSolution hs hU hρ).apply_symm_apply f.val
/-- Consequently the finite obstruction is solvable precisely when an actual normalized gauge
solution exists on the full coefficient disc. -/
theorem nonempty_normalizedHead_iff_actualGaugeSolution {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (hρ : (indicialPolynomial s u).eval ρ = 0) :
    Nonempty (NormalizedHead s u ρ (resonanceCutoff s u ρ hρ)) ↔
      Nonempty (NormalizedActualGaugeSolution (ρ := ρ) hs hU) :=
  (normalizedHeadEquivActualGaugeSolution hs hU hρ).nonempty_congr

/-! ### Intrinsic log-cover interface for the complete actual space -/

/-- The part of the logarithm cover mapping into the coefficient disc. -/
def LogCover (R : ℝ) := {z : ℂ // Complex.exp z ∈ Metric.ball (0 : ℂ) R}

/-- One deck translation preserves the logarithm-cover domain. -/
def logCoverDeck {R : ℝ} (z : LogCover R) : LogCover R :=
  ⟨z.val + 2 * (Real.pi : ℂ) * I, by
    rw [Complex.exp_periodic]
    exact z.property⟩

/-- The unique complete coefficient sequence underlying an actual full-disc gauge solution. -/
def actualGaugeCoefficients {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (f : ActualGaugeSolution (ρ := ρ) hs hU) : FormalSolution s u ρ :=
  (formalSolutionEquivActualGaugeSolution (ρ := ρ) hs hU).symm f

/-- The actual logarithm-cover function attached to a member of the complete gauge-solution
space. -/
def actualLogFreeValue {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (f : ActualGaugeSolution (ρ := ρ) hs hU) (z : LogCover R) : ℂ :=
  Complex.exp (ρ * z.val) * (f : GaugeDisc R → ℂ) ⟨Complex.exp z.val, z.property⟩

/-- The intrinsic cover value is exactly the convergent logarithmic realization of its unique
coefficient sequence. -/
theorem actualLogFreeValue_eq_logarithmicSolution {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (f : ActualGaugeSolution (ρ := ρ) hs hU) (z : LogCover R) :
    actualLogFreeValue hs hU f z =
      logarithmicSolution ρ (actualGaugeCoefficients hs hU f : ℕ → ℂ) z.val := by
  let e := formalSolutionEquivActualGaugeSolution (ρ := ρ) hs hU
  let q : GaugeDisc R := ⟨Complex.exp z.val, z.property⟩
  change Complex.exp (ρ * z.val) * (f : GaugeDisc R → ℂ) q =
    Complex.exp (ρ * z.val) * ((e (e.symm f) : ActualGaugeSolution hs hU) :
      GaugeDisc R → ℂ) q
  rw [e.apply_symm_apply]

/-- Every member of the complete actual space satisfies the scalar equation on its logarithm
cover, not merely at the level of formal coefficients. -/
theorem actualLogFreeEquation {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (f : ActualGaugeSolution (ρ := ρ) hs hU) (z : LogCover R) :
    logarithmicDerivativeValue ρ s (actualGaugeCoefficients hs hU f : ℕ → ℂ) z.val +
      ∑ j : Fin s, U j (Complex.exp z.val) *
        logarithmicDerivativeValue ρ (j : ℕ)
          (actualGaugeCoefficients hs hU f : ℕ → ℂ) z.val = 0 :=
  logarithmicEquation_of_formalSolution hs hU z.property (actualGaugeCoefficients hs hU f)

/-- Every actual solution has precisely the expected scalar deck law. -/
theorem actualLogFreeValue_deck {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (f : ActualGaugeSolution (ρ := ρ) hs hU) (z : LogCover R) :
    actualLogFreeValue hs hU f (logCoverDeck z) =
      Complex.exp (2 * (Real.pi : ℂ) * I * ρ) * actualLogFreeValue hs hU f z := by
  rw [actualLogFreeValue_eq_logarithmicSolution,
    actualLogFreeValue_eq_logarithmicSolution]
  change logarithmicSolution ρ (actualGaugeCoefficients hs hU f : ℕ → ℂ)
      (z.val + 2 * (Real.pi : ℂ) * I) = _
  exact logarithmicSolution_add_two_pi_mul_I ρ
    (actualGaugeCoefficients hs hU f : ℕ → ℂ) z.val

@[simp]
theorem logarithmicDerivativeValue_zero (ρ : ℂ) (c : ℕ → ℂ) (z : ℂ) :
    logarithmicDerivativeValue ρ 0 c z = logarithmicSolution ρ c z := by
  rw [logarithmicDerivativeValue, logarithmicSolution, shiftedEulerValue,
    gaugeFunction_eq_tsum]
  simp
/-- The logarithmic realization is analytic wherever its exponential coordinate lies in a
strict subdisc of the coefficient domain. -/
theorem logarithmicSolution_analyticAt {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ z : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (c : FormalSolution s u ρ)
    {r : NNReal} (hr : (r : ℝ) < R) (hz : ‖Complex.exp z‖ₑ < (r : ENNReal)) :
    AnalyticAt ℂ (logarithmicSolution ρ (c : ℕ → ℂ)) z := by
  have hr0 : 0 < r := by
    rw [pos_iff_ne_zero]
    intro hrzero
    subst r
    simp at hz
  have hgauge : AnalyticAt ℂ (gaugeFunction (c : ℕ → ℂ)) (Complex.exp z) :=
    gaugeFunction_analyticOnNhd (formalSolution_le_radius hs hU c hr) hr0
      (Complex.exp z) (mem_eball_zero_iff.mpr hz)
  change AnalyticAt ℂ (fun z ↦ Complex.exp (ρ * z) *
    gaugeFunction (c : ℕ → ℂ) (Complex.exp z)) z
  have hpref : AnalyticAt ℂ (fun z ↦ Complex.exp (ρ * z)) z := by fun_prop
  have hcoord : AnalyticAt ℂ Complex.exp z := by fun_prop
  exact hpref.mul (hgauge.comp hcoord)
/-- The intrinsic actual cover solution is analytic at every point whose exponential lies in a
strictly smaller coefficient disc. -/
theorem actualLogFreeValue_analyticAt {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u)
    (f : ActualGaugeSolution (ρ := ρ) hs hU) (z : LogCover R)
    {r : NNReal} (hr : (r : ℝ) < R) (hz : ‖Complex.exp z.val‖ₑ < (r : ENNReal)) :
    AnalyticAt ℂ (logarithmicSolution ρ
      (actualGaugeCoefficients hs hU f : ℕ → ℂ)) z.val :=
  logarithmicSolution_analyticAt hs hU (actualGaugeCoefficients hs hU f) hr hz
/-- On every strictly smaller radius, the gauge series converges normally.  This quantitative
statement is the input for termwise differentiation of every order. -/
theorem gaugeSeries_summable_norm_on_subdisc {c : ℕ → ℂ} {r R : NNReal}
    (hr : r < R) (hR : (R : ENNReal) ≤ (gaugeSeries c).radius) :
    Summable (fun n : ℕ ↦ ‖c n‖ * (r : ℝ) ^ n) := by
  have hrr : (r : ENNReal) < (gaugeSeries c).radius :=
    (ENNReal.coe_lt_coe.mpr hr).trans_le hR
  simpa [gaugeSeries, FormalMultilinearSeries.ofScalars_norm] using
    (gaugeSeries c).summable_norm_mul_pow hrr
/-- Passing to an iterated derivative series never decreases the radius of convergence. -/
theorem radius_le_iteratedFDerivSeries
    (p : FormalMultilinearSeries ℂ ℂ ℂ) (k : ℕ) :
    p.radius ≤ (p.iteratedFDerivSeries k).radius := by
  induction k with
  | zero =>
      exact p.radius_le_radius_continuousLinearMap_comp _
  | succ k ih =>
      exact ih.trans <| (p.iteratedFDerivSeries k).radius_le_radius_derivSeries.trans <|
        ((p.iteratedFDerivSeries k).derivSeries.radius_le_radius_continuousLinearMap_comp _)
/-- Every iterated derivative series converges normally on every strictly smaller disc. -/
theorem gaugeSeries_all_derivatives_summable_norm_on_subdisc {c : ℕ → ℂ}
    {r R : NNReal} (hr : r < R)
    (hR : (R : ENNReal) ≤ (gaugeSeries c).radius) (k : ℕ) :
    Summable (fun n : ℕ ↦ ‖(gaugeSeries c).iteratedFDerivSeries k n‖ * (r : ℝ) ^ n) := by
  have hrr : (r : ENNReal) < ((gaugeSeries c).iteratedFDerivSeries k).radius :=
    (ENNReal.coe_lt_coe.mpr hr).trans_le
      (hR.trans (radius_le_iteratedFDerivSeries (gaugeSeries c) k))
  exact ((gaugeSeries c).iteratedFDerivSeries k).summable_norm_mul_pow hrr
end ResonantLogFree
end TauCeti
