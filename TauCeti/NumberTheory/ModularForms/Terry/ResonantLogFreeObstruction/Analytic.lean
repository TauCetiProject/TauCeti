/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.Analytic.OfScalars
public import TauCeti.Analysis.SpecialFunctions.Eulerian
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
    simpa [Metric.mem_ball, Complex.norm_real, abs_of_nonneg r.val_nonneg] using hr
  let : FiniteDimensional ℝ ℂ := basisOneI.finiteDimensional_of_finite
  simpa [norm_mul, norm_pow, Complex.norm_real, abs_of_nonneg r.val_nonneg] using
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
  have hbound := norm_mul_pow_le_mul_choose hs t.val_nonneg hM hC.le hB0 hN hu hq hm hB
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
/-- Applying the shifted Euler operator to an analytic scalar series multiplies its `n`-th
Taylor coefficient by `ρ + n`. -/
theorem shiftedEulerOp_hasFPowerSeriesOnBall {ρ : ℂ} {f : ℂ → ℂ} {c : ℕ → ℂ}
    {r : ENNReal} (hf : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ c) 0 r) :
    HasFPowerSeriesOnBall (shiftedEulerOp ρ f)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (ρ + n) * c n) 0 r := by
  have hsum {q : ℂ} (hq : ‖q‖ₑ < r) :
      HasSum (fun n : ℕ ↦ ((ρ + n) * c n) * q ^ n) (shiftedEulerOp ρ f q) := by
    have hbase := hf.hasSum_ofScalars hq
    have hderiv := hf.hasSum_mul_deriv_ofScalars hq
    convert (hbase.mul_left ρ).add hderiv using 1
    · ext n
      ring
    · simp only [shiftedEulerOp_apply]
      ring
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun x hx ↦ ?_, hf.r_pos, ?_⟩
  · apply FormalMultilinearSeries.le_radius_of_summable_norm
    let : FiniteDimensional ℝ ℂ := basisOneI.finiteDimensional_of_finite
    have hx' : ‖(x : ℂ)‖ₑ < r := by simpa [eNorm_eq_nnNorm] using hx
    simpa [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
      abs_of_nonneg x.val_nonneg] using (hsum hx').summable.norm
  intro q hq
  simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
    hsum (mem_eball_zero_iff.mp hq)

/-- Every intrinsic shifted Euler iterate has the expected weighted Taylor coefficients. -/
theorem shiftedEulerIterate_hasFPowerSeriesOnBall {ρ : ℂ} {f : ℂ → ℂ} {c : ℕ → ℂ}
    {r : ENNReal} (hf : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ c) 0 r) (j : ℕ) :
    HasFPowerSeriesOnBall ((shiftedEulerOp ρ)^[j] f)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (ρ + n) ^ j * c n) 0 r := by
  induction j with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      convert shiftedEulerOp_hasFPowerSeriesOnBall (ρ := ρ) ih using 1
      congr 1
      funext n
      rw [pow_succ]
      ring
/-- Polynomial Euler weights preserve absolute convergence at every point of the coefficient
disc.  This is a consequence of the larger-radius convergence proved above, rather than an
extra hypothesis on the formal solution. -/
theorem formalSolution_weighted_summable {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ q : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (hq : q ∈ Metric.ball (0 : ℂ) R)
    (c : FormalSolution s u ρ) (j : ℕ) :
    Summable fun n : ℕ ↦ ‖(ρ + n) ^ j * (c : ℕ → ℂ) n * q ^ n‖ := by
  have hqR : ‖q‖ < R := by simpa [Metric.mem_ball] using hq
  let r : NNReal := ⟨(‖q‖ + R) / 2, by nlinarith [norm_nonneg q, hU.1]⟩
  have hqr : ‖q‖ < (r : ℝ) := by
    change ‖q‖ < (‖q‖ + R) / 2
    linarith
  have hrR : (r : ℝ) < R := by
    change (‖q‖ + R) / 2 < R
    linarith
  have hr0 : 0 < r := by exact_mod_cast (norm_nonneg q).trans_lt hqr
  have hrad := formalSolution_le_radius hs hU c hrR
  have hbase := ((FormalMultilinearSeries.ofScalars ℂ (c : ℕ → ℂ)).hasFPowerSeriesOnBall
    ((ENNReal.coe_pos.mpr hr0).trans_le hrad)).mono (ENNReal.coe_pos.mpr hr0) hrad
  have hseries := shiftedEulerIterate_hasFPowerSeriesOnBall (ρ := ρ) hbase j
  have hqE : ‖q‖ₑ < (r : ENNReal) := by exact_mod_cast hqr
  let : FiniteDimensional ℝ ℂ := basisOneI.finiteDimensional_of_finite
  simpa only [norm_mul, norm_pow] using (hseries.hasSum_ofScalars hqE).summable.norm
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
    simpa [Metric.mem_ball, Complex.norm_real, abs_of_nonneg r.val_nonneg] using hr
  simpa [shiftedEulerSeries, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
    Complex.norm_real, abs_of_nonneg r.val_nonneg] using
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
/-- On the constructed analytic functions, the actual shifted Euler operator advances the
corresponding shifted power. -/
theorem shiftedEulerOp_value {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ q : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (c : FormalSolution s u ρ)
    {r : NNReal} (hr : (r : ℝ) < R) (hq : ‖q‖ₑ < (r : ENNReal)) (j : ℕ) :
    shiftedEulerOp ρ (shiftedEulerValue ρ j c) q =
      shiftedEulerValue ρ (j + 1) c q := by
  rw [shiftedEulerOp_apply, add_comm,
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
  have hconvSum : HasSum (fun n : ℕ ↦ ∑ j : Fin s,
      (∑ k ∈ range (n + 1), u j (n - k) * (ρ + k) ^ (j : ℕ) * (c : ℕ → ℂ) k) * q ^ n)
      (∑ j : Fin s, shiftedEulerValue ρ (j : ℕ) c q * U j q) := by
    exact hasSum_sum (s := univ) (fun j _ ↦ hconv j)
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
/-- The log-cover realization of a gauge series. -/
def logarithmicSolution (ρ : ℂ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (ρ * z) * FormalMultilinearSeries.ofScalarsSum c (Complex.exp z)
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
/-- The intrinsic shifted Euler equation for a scalar analytic gauge function. -/
def IntrinsicGaugeEquation {s : ℕ} (U : Fin s → ℂ → ℂ) (ρ : ℂ)
    (f : ℂ → ℂ) (q : ℂ) : Prop :=
  (shiftedEulerOp ρ)^[s] f q +
    ∑ j : Fin s, U j q * (shiftedEulerOp ρ)^[(j : ℕ)] f q = 0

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
  has_series : HasFPowerSeriesOnBall value
    (FormalMultilinearSeries.ofScalars ℂ coefficients) 0 radius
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
        ((shiftedEulerOp ρ)^[j] g.value q) := by
      exact (shiftedEulerIterate_hasFPowerSeriesOnBall g.has_series j).hasSum_ofScalars hqE
    have hu (j : Fin s) : HasSum (fun n : ℕ ↦ u j n * q ^ n) (U j q) :=
      (hU.2 j).2 q hqR
    have hconv (j : Fin s) : HasSum (fun n : ℕ ↦
        (∑ k ∈ range (n + 1),
          u j (n - k) * (ρ + k) ^ (j : ℕ) * g.coefficients k) * q ^ n)
        ((shiftedEulerOp ρ)^[(j : ℕ)] g.value q * U j q) := by
      have hraw := hasSum_sum_range_mul_of_summable_norm
        (hiter (j : ℕ)).summable.norm (hu j).summable.norm
      rw [(hiter (j : ℕ)).tsum_eq, (hu j).tsum_eq] at hraw
      refine hraw.congr_fun fun n ↦ ?_
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro k hk
      rw [← pow_sub_mul_pow q (mem_range_succ_iff.mp hk)]
      ring
    have hconvSum : HasSum (fun n : ℕ ↦ ∑ j : Fin s,
        (∑ k ∈ range (n + 1),
          u j (n - k) * (ρ + k) ^ (j : ℕ) * g.coefficients k) * q ^ n)
        (∑ j : Fin s, (shiftedEulerOp ρ)^[(j : ℕ)] g.value q * U j q) :=
      hasSum_sum (s := univ) (fun j _ ↦ hconv j)
    have htotal := (hiter s).add hconvSum
    have htotal' : HasSum (fun n : ℕ ↦ a n * q ^ n)
        ((shiftedEulerOp ρ)^[s] g.value q +
          ∑ j : Fin s, (shiftedEulerOp ρ)^[(j : ℕ)] g.value q * U j q) := by
      refine htotal.congr_fun fun n ↦ ?_
      simp only [a, add_mul, Finset.sum_mul]
    have hvalue : (shiftedEulerOp ρ)^[s] g.value q +
        ∑ j : Fin s, (shiftedEulerOp ρ)^[(j : ℕ)] g.value q * U j q = 0 := by
      calc
        _ = (shiftedEulerOp ρ)^[s] g.value q +
            ∑ j : Fin s, U j q * (shiftedEulerOp ρ)^[(j : ℕ)] g.value q := by
          congr 1
          apply sum_congr rfl
          intro j _hj
          ring
        _ = 0 := g.equation q hq
    rw [hvalue] at htotal'
    exact htotal'
  have ha : a = 0 := eq_of_forall_norm_lt_hasSum_mul_pow g.radius_pos
    (fun q hq ↦ hsum q hq) fun _ _ ↦ by simp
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
  FormalMultilinearSeries.ofScalarsSum g.coefficients

/-- The canonical full-disc extension agrees with the original intrinsic germ on its germ disc. -/
theorem IntrinsicGaugeGerm.fullDiscExtension_eq {s : ℕ} {R : ℝ}
    {U : Fin s → ℂ → ℂ} {ρ q : ℂ} (g : IntrinsicGaugeGerm (R := R) U ρ)
    (hq : ‖q‖ < g.radius) : g.fullDiscExtension q = g.value q := by
  have hq' : ‖q‖ₑ < (g.radius : ENNReal) := by exact_mod_cast hq
  simpa [IntrinsicGaugeGerm.fullDiscExtension, FormalMultilinearSeries.ofScalarsSum] using
    (g.has_series.sum (mem_eball_zero_iff.mpr hq')).symm
/-- The actual coefficient disc, used as the common domain of all realized gauge functions. -/
def GaugeDisc (R : ℝ) := {q : ℂ // q ∈ Metric.ball (0 : ℂ) R}
/-- Realization of every formal solution as its actual holomorphic gauge function on the full
coefficient disc. -/
def gaugeRealizationLinearMap {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u) :
    FormalSolution s u ρ →ₗ[ℂ] (GaugeDisc R → ℂ) where
  toFun c q := FormalMultilinearSeries.ofScalarsSum (c : ℕ → ℂ) q.val
  map_add' c d := by
    funext q
    have hc : Summable (fun n : ℕ ↦ (c : ℕ → ℂ) n * q.val ^ n) := by
      simpa using (formalSolution_weighted_summable hs hU q.property c 0).of_norm
    have hd : Summable (fun n : ℕ ↦ (d : ℕ → ℂ) n * q.val ^ n) := by
      simpa using (formalSolution_weighted_summable hs hU q.property d 0).of_norm
    simp only [Pi.add_apply]
    simp only [FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul]
    rw [← hc.tsum_add hd]
    apply tsum_congr
    intro n
    change ((c : ℕ → ℂ) n + (d : ℕ → ℂ) n) * q.val ^ n =
      (c : ℕ → ℂ) n * q.val ^ n + (d : ℕ → ℂ) n * q.val ^ n
    ring
  map_smul' a c := by
    funext q
    have hc : Summable (fun n : ℕ ↦ (c : ℕ → ℂ) n * q.val ^ n) := by
      simpa using (formalSolution_weighted_summable hs hU q.property c 0).of_norm
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp only [FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul]
    change (∑' n : ℕ, (a * (c : ℕ → ℂ) n) * q.val ^ n) =
      a * ∑' n : ℕ, (c : ℕ → ℂ) n * q.val ^ n
    calc
      (∑' n : ℕ, (a * (c : ℕ → ℂ) n) * q.val ^ n) =
          ∑' n : ℕ, a * ((c : ℕ → ℂ) n * q.val ^ n) := by
        apply tsum_congr
        intro n
        ring
      _ = a * ∑' n : ℕ, (c : ℕ → ℂ) n * q.val ^ n :=
        hc.tsum_mul_left a

/-- The first shifted Euler value of any convergent gauge is its actual shifted Euler
derivative.  No formal-solution or differential-equation hypothesis is used. -/
theorem shiftedEulerValue_one_eq_shiftedEulerOp {c : ℕ → ℂ} {r : NNReal}
    (hrad : (r : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius) (hr0 : 0 < r)
    (ρ : ℂ) {q : ℂ} (hq : ‖q‖ₑ < (r : ENNReal)) :
    shiftedEulerValue ρ 1 c q =
      shiftedEulerOp ρ (FormalMultilinearSeries.ofScalarsSum c) q := by
  have hbase := ((FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall
    ((ENNReal.coe_pos.mpr hr0).trans_le hrad)).mono (ENNReal.coe_pos.mpr hr0) hrad
  have hseries := shiftedEulerOp_hasFPowerSeriesOnBall (ρ := ρ)
    hbase
  have hsum : HasSum (fun n : ℕ ↦ (ρ + n) * c n * q ^ n)
      (shiftedEulerOp ρ (FormalMultilinearSeries.ofScalarsSum c) q) := by
    exact hseries.hasSum_ofScalars hq
  simpa only [shiftedEulerValue, pow_one] using hsum.tsum_eq

/-- The logarithmic realization of any convergent gauge has the displayed first
derivative.  This supplies a nonvacuous transport datum independently of formal solutions. -/
theorem logarithmicSolution_hasDerivAt_of_radius {c : ℕ → ℂ} {r : NNReal}
    (hrad : (r : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius) (hr0 : 0 < r)
    (ρ : ℂ) {z : ℂ} (hz : ‖Complex.exp z‖ₑ < (r : ENNReal)) :
    HasDerivAt (logarithmicSolution ρ c) (logarithmicDerivativeValue ρ 1 c z) z := by
  have hbase := ((FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall
    ((ENNReal.coe_pos.mpr hr0).trans_le hrad)).mono (ENNReal.coe_pos.mpr hr0) hrad
  have hdiff := (hbase.analyticOnNhd (Complex.exp z)
    (mem_eball_zero_iff.mpr hz)).differentiableAt
  have hinner := hdiff.hasDerivAt.comp z (Complex.hasDerivAt_exp z)
  have hpref : HasDerivAt (fun w : ℂ ↦ Complex.exp (ρ * w))
      (Complex.exp (ρ * z) * ρ) z := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id z).const_mul ρ).cexp
  convert hpref.mul hinner using 1
  · rfl
  · rw [logarithmicDerivativeValue,
      shiftedEulerValue_one_eq_shiftedEulerOp hrad hr0 ρ hz]
    rw [shiftedEulerOp_apply]
    rw [FormalMultilinearSeries.ofScalarsSum]
    simp only [Function.comp_apply]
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
  have hrad := formalSolution_le_radius hs hU (g.formalSolution hU) hrR
  have hseries := ((FormalMultilinearSeries.ofScalars ℂ g.coefficients).hasFPowerSeriesOnBall
    ((ENNReal.coe_pos.mpr hr0).trans_le hrad)).mono (ENNReal.coe_pos.mpr hr0) hrad
  change AnalyticAt ℂ (FormalMultilinearSeries.ofScalarsSum g.coefficients) q
  exact hseries.analyticOnNhd q (mem_eball_zero_iff.mpr hqr)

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
theorem iterate_shiftedEulerOp_ofScalarsSum {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ q : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (c : FormalSolution s u ρ)
    {r : NNReal} (hr0 : 0 < r) (hr : (r : ℝ) < R)
    (hq : ‖q‖ₑ < (r : ENNReal)) (j : ℕ) :
    (shiftedEulerOp ρ)^[j] (FormalMultilinearSeries.ofScalarsSum (c : ℕ → ℂ)) q =
      shiftedEulerValue ρ j c q := by
  have hrad := formalSolution_le_radius hs hU c hr
  have hbase := ((FormalMultilinearSeries.ofScalars ℂ (c : ℕ → ℂ)).hasFPowerSeriesOnBall
    ((ENNReal.coe_pos.mpr hr0).trans_le hrad)).mono (ENNReal.coe_pos.mpr hr0) hrad
  have hleft :=
    (shiftedEulerIterate_hasFPowerSeriesOnBall (ρ := ρ) hbase j).hasSum_ofScalars hq
  have hright :=
    (shiftedEulerValue_hasFPowerSeriesOnBall hs hU c hr0 hr j).hasSum_ofScalars hq
  exact hleft.unique hright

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
  have hj (j : Fin s) := iterate_shiftedEulerOp_ofScalarsSum hs hU
    (g.formalSolution hU) hr0 hrR hqr (j : ℕ)
  have hs' := iterate_shiftedEulerOp_ofScalarsSum hs hU
    (g.formalSolution hU) hr0 hrR hqr s
  change shiftedEulerValue ρ s g.coefficients q +
    ∑ j : Fin s, U j q * shiftedEulerValue ρ (j : ℕ) g.coefficients q = 0 at heq
  change ∀ j : Fin s,
    (shiftedEulerOp ρ)^[(j : ℕ)] (FormalMultilinearSeries.ofScalarsSum g.coefficients) q =
    shiftedEulerValue ρ (j : ℕ) g.coefficients q at hj
  change (shiftedEulerOp ρ)^[s] (FormalMultilinearSeries.ofScalarsSum g.coefficients) q =
    shiftedEulerValue ρ s g.coefficients q at hs'
  change (shiftedEulerOp ρ)^[s] (FormalMultilinearSeries.ofScalarsSum g.coefficients) q +
    ∑ j : Fin s, U j q * (shiftedEulerOp ρ)^[(j : ℕ)]
      (FormalMultilinearSeries.ofScalarsSum g.coefficients) q = 0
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
  have hr0 : 0 < r := by change 0 < R / 2; linarith [hU.1]
  have hrR : (r : ℝ) < R := by change R / 2 < R; linarith [hU.1]
  have hevent : ∀ᶠ q in nhds (0 : ℂ),
      FormalMultilinearSeries.ofScalarsSum (c : ℕ → ℂ) q =
        FormalMultilinearSeries.ofScalarsSum (d : ℕ → ℂ) q := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hU.1] with q hq
    simpa [gaugeRealizationLinearMap] using congrFun hcd (show GaugeDisc R from ⟨q, hq⟩)
  apply Subtype.ext
  exact FormalMultilinearSeries.ofScalars_coeff_eq_of_sum_eventuallyEq
    ((ENNReal.coe_pos.mpr hr0).trans_le (formalSolution_le_radius hs hU c hrR))
    ((ENNReal.coe_pos.mpr hr0).trans_le (formalSolution_le_radius hs hU d hrR)) hevent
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
  change FormalMultilinearSeries.ofScalarsSum g.coefficients q.val = f q.val
  exact (g.fullDiscExtension_eqOn_of_analyticOnNhd hs hU hf hfg q.property).symm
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
/-- The actual leading functional recovers the zeroth coefficient of a formal solution. -/
theorem actualGaugeLeadingCoefficient_realization {s : ℕ} (hs : 1 ≤ s) {R : ℝ}
    {U : Fin s → ℂ → ℂ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hU : HasExactTaylorCoefficients R U u) (c : FormalSolution s u ρ) :
    actualGaugeLeadingCoefficient hs hU
        (formalSolutionEquivActualGaugeSolution (ρ := ρ) hs hU c) =
      (c : ℕ → ℂ) 0 := by
  change FormalMultilinearSeries.ofScalarsSum (c : ℕ → ℂ) 0 = (c : ℕ → ℂ) 0
  simp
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
      NormalizedActualGaugeSolution (ρ := ρ) hs hU :=
  (compatibleHeadEquivActualGaugeSolution hs hU hρ).toEquiv.subtypeEquiv fun head ↦ by
    change leadingCoefficient s u ρ (resonanceCutoff s u ρ hρ) head = 1 ↔
      actualGaugeLeadingCoefficient hs hU
        (compatibleHeadEquivActualGaugeSolution hs hU hρ head) = 1
    rw [actualGaugeLeadingCoefficient_compatibleHead]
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
    FormalMultilinearSeries.ofScalarsSum_eq_tsum]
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
  have hrad := formalSolution_le_radius hs hU c hr
  have hseries := ((FormalMultilinearSeries.ofScalars ℂ (c : ℕ → ℂ)).hasFPowerSeriesOnBall
    ((ENNReal.coe_pos.mpr hr0).trans_le hrad)).mono (ENNReal.coe_pos.mpr hr0) hrad
  have hgauge : AnalyticAt ℂ (FormalMultilinearSeries.ofScalarsSum (c : ℕ → ℂ))
      (Complex.exp z) := hseries.analyticOnNhd _ (mem_eball_zero_iff.mpr hz)
  change AnalyticAt ℂ (fun z ↦ Complex.exp (ρ * z) *
    FormalMultilinearSeries.ofScalarsSum (c : ℕ → ℂ) (Complex.exp z)) z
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
theorem ofScalars_all_derivatives_summable_norm_on_subdisc {c : ℕ → ℂ}
    {r R : NNReal} (hr : r < R)
    (hR : (R : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius) (k : ℕ) :
    Summable (fun n : ℕ ↦
      ‖(FormalMultilinearSeries.ofScalars ℂ c).iteratedFDerivSeries k n‖ * (r : ℝ) ^ n) := by
  have hrr : (r : ENNReal) <
      ((FormalMultilinearSeries.ofScalars ℂ c).iteratedFDerivSeries k).radius :=
    (ENNReal.coe_lt_coe.mpr hr).trans_le
      (hR.trans (radius_le_iteratedFDerivSeries (FormalMultilinearSeries.ofScalars ℂ c) k))
  exact ((FormalMultilinearSeries.ofScalars ℂ c).iteratedFDerivSeries k).summable_norm_mul_pow hrr
end ResonantLogFree
end TauCeti
