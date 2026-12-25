/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Order.Filter.Finite
public import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
public import TauCeti.Analysis.Calculus.IteratedDeriv.Wronskian
public import TauCeti.LinearAlgebra.Vandermonde

/-!
# Adapted analytic bases and their monic scalar equations

For an analytic family on a disc whose leading Taylor orders are strictly increasing, this file
builds the monic scalar equation from Wronskian cofactors.  It defines the product polynomial
determined by those orders and proves the additive identity relating their sum to the analytic
order of the Wronskian.  The identification with the equation's coefficient polynomial, the
punctured-disc solution space, the removability criterion and the subtracted Wronskian-order
formula are in `TauCeti.Analysis.ODE.Complex.ApparentSingularity.Analytic`.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*, arXiv:1310.4458v1,
  Lemma 2.2(b), pp. 7–8, equation (16), for the analogous modular-derivative cofactor equation.
* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*, arXiv:2109.09040v4,
  proof of Theorem 7.3.3, pp. 53–54, for the motivating modular differential-equation setting.
-/

open scoped BigOperators

namespace TauCeti
namespace ApparentSingularity

public noncomputable section

open TauCeti (derivWronskian)

/-- The conditions for a family of complex functions on a disc to be adapted to a strictly
increasing sequence of finite leading Taylor orders.  The predicate can be used independently of
the convenience bundle `AdaptedBasis`. -/
structure IsAdaptedBasisOnDisc {s : ℕ} (center : ℂ) (radius : ℝ)
    (basis : Fin s → ℂ → ℂ) (order : Fin s → ℕ) : Prop where
  radius_pos : 0 < radius
  order_strictMono : StrictMono order
  analyticOnNhd_ball : ∀ i, AnalyticOnNhd ℂ (basis i) (Metric.ball center radius)
  order_eq : ∀ i, analyticOrderAt (basis i) center = order i

/-- An analytic basis together with a disc and a witness that it is adapted to distinct, finite
leading Taylor orders at the centre. -/
structure AdaptedBasis (s : ℕ) where
  /-- Centre of the analytic disc. -/
  center : ℂ
  /-- Radius of the analytic disc. -/
  radius : ℝ
  /-- The independently supplied ordered basis. -/
  basis : Fin s → ℂ → ℂ
  /-- Its strictly increasing leading Taylor orders. -/
  order : Fin s → ℕ
  isAdaptedOnDisc : IsAdaptedBasisOnDisc center radius basis order

namespace AdaptedBasis

variable {s : ℕ} (B : AdaptedBasis s)

theorem radius_pos : 0 < B.radius := B.isAdaptedOnDisc.radius_pos

theorem order_strictMono : StrictMono B.order := B.isAdaptedOnDisc.order_strictMono

theorem analyticOnNhd_ball (i : Fin s) :
    AnalyticOnNhd ℂ (B.basis i) (Metric.ball B.center B.radius) :=
  B.isAdaptedOnDisc.analyticOnNhd_ball i

theorem order_eq (i : Fin s) : analyticOrderAt (B.basis i) B.center = B.order i :=
  B.isAdaptedOnDisc.order_eq i

theorem analyticAt_center (i : Fin s) : AnalyticAt ℂ (B.basis i) B.center :=
  B.analyticOnNhd_ball i B.center (Metric.mem_ball_self B.radius_pos)

theorem lowerJet_eq_zero (i : Fin s) {k : ℕ} (hk : k < B.order i) :
    iteratedDeriv k (B.basis i) B.center = 0 :=
  ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (B.analyticAt_center i)).mp
    (B.order_eq i)).1 k hk

theorem leadingJet_ne_zero (i : Fin s) :
    iteratedDeriv (B.order i) (B.basis i) B.center ≠ 0 :=
  ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (B.analyticAt_center i)).mp
    (B.order_eq i)).2

/-- The actual nonzero leading Taylor coefficient of an adapted basis vector. -/
noncomputable def leadingCoefficient (i : Fin s) : ℂ :=
  iteratedDeriv (B.order i) (B.basis i) B.center / (B.order i).factorial

@[simp] theorem leadingCoefficient_ne_zero (i : Fin s) : B.leadingCoefficient i ≠ 0 := by
  exact div_ne_zero (B.leadingJet_ne_zero i) (by exact_mod_cast Nat.factorial_ne_zero (B.order i))

/-- The analytic unit left after removing the exact leading power of a basis vector. -/
noncomputable def leadingFactor (i : Fin s) : ℂ → ℂ :=
  Classical.choose ((B.analyticAt_center i).analyticOrderAt_eq_natCast.mp (B.order_eq i))

theorem analyticAt_leadingFactor (i : Fin s) :
    AnalyticAt ℂ (B.leadingFactor i) B.center :=
  (Classical.choose_spec
    ((B.analyticAt_center i).analyticOrderAt_eq_natCast.mp (B.order_eq i))).1

theorem leadingFactor_ne_zero (i : Fin s) : B.leadingFactor i B.center ≠ 0 :=
  (Classical.choose_spec
    ((B.analyticAt_center i).analyticOrderAt_eq_natCast.mp (B.order_eq i))).2.1

theorem eventuallyEq_pow_mul_leadingFactor (i : Fin s) :
    Filter.EventuallyEq (nhds B.center) (B.basis i)
      (fun z ↦ (z - B.center) ^ B.order i * B.leadingFactor i z) := by
  change ∀ᶠ z in nhds B.center,
    B.basis i z = (z - B.center) ^ B.order i * B.leadingFactor i z
  simpa only [leadingFactor, smul_eq_mul] using (Classical.choose_spec
    ((B.analyticAt_center i).analyticOrderAt_eq_natCast.mp (B.order_eq i))).2.2

@[simp] theorem leadingFactor_center (i : Fin s) :
    B.leadingFactor i B.center = B.leadingCoefficient i := by
  have hder := (B.eventuallyEq_pow_mul_leadingFactor i).iteratedDeriv_eq (B.order i)
  change iteratedDeriv (B.order i) (B.basis i) B.center =
    iteratedDeriv (B.order i)
      (fun z ↦ (z - B.center) ^ B.order i * B.leadingFactor i z) B.center at hder
  have hleading :
      iteratedDeriv (B.order i)
          (fun z ↦ (z - B.center) ^ B.order i * B.leadingFactor i z) B.center =
        (B.order i).factorial * B.leadingFactor i B.center := by
    simpa only [smul_eq_mul, nsmul_eq_mul] using
      TauCeti.iteratedDeriv_pow_sub_smul_self (B.analyticAt_leadingFactor i).contDiffAt
  rw [hleading] at hder
  exact (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero (B.order i))).2
    (by simpa [mul_comm] using hder.symm)

end AdaptedBasis

/-- The indicial polynomial `∏ i, (X - νᵢ)` determined by the distinct leading Taylor orders. -/
@[expose] noncomputable def indicialPolynomial {s : ℕ} (ν : Fin s → ℕ) : Polynomial ℂ :=
  Lagrange.nodal Finset.univ fun i ↦ (ν i : ℂ)

theorem indicialPolynomial_def {s : ℕ} (ν : Fin s → ℕ) :
    indicialPolynomial ν = Lagrange.nodal Finset.univ (fun i ↦ (ν i : ℂ)) :=
  rfl

/-- The exponent identity behind regularizing one Leibniz summand.  When `k > ν`, both
sides vanish through the descending factorial. -/
private theorem pow_mul_descFactorial_mul_pow_sub (ν j k : ℕ) (t x : ℂ) (hk : k ≤ j) :
    t ^ j * ((ν.descFactorial k : ℂ) * t ^ (ν - k) * x) =
      t ^ ν * ((ν.descFactorial k : ℂ) * t ^ (j - k) * x) := by
  by_cases hkν : k ≤ ν
  · have hexp : j + (ν - k) = ν + (j - k) := by omega
    calc
      t ^ j * ((ν.descFactorial k : ℂ) * t ^ (ν - k) * x) =
          (ν.descFactorial k : ℂ) * x * (t ^ j * t ^ (ν - k)) := by ring
      _ = (ν.descFactorial k : ℂ) * x * t ^ (j + (ν - k)) := by rw [pow_add]
      _ = (ν.descFactorial k : ℂ) * x * t ^ (ν + (j - k)) := by rw [hexp]
      _ = t ^ ν * ((ν.descFactorial k : ℂ) * t ^ (j - k) * x) := by
        rw [pow_add]
        ring
  · have hνk : ν < k := Nat.lt_of_not_ge hkν
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hνk]

/-- The analytic factor left after extracting the leading row power from an arbitrary
derivative order. -/
noncomputable def regularizedDerivative {s : ℕ} (B : AdaptedBasis s)
    (i : Fin s) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose k : ℂ) * ((B.order i).descFactorial k : ℂ) *
      (z - B.center) ^ (n - k) * iteratedDeriv (n - k) (B.leadingFactor i) z

theorem analyticAt_regularizedDerivative {s : ℕ} (B : AdaptedBasis s)
    (i : Fin s) (n : ℕ) :
    AnalyticAt ℂ (fun z ↦ regularizedDerivative B i n z) B.center := by
  have h : AnalyticAt ℂ (∑ k ∈ Finset.range (n + 1), fun z : ℂ ↦
      (n.choose k : ℂ) * ((B.order i).descFactorial k : ℂ) *
        (z - B.center) ^ (n - k) *
          iteratedDeriv (n - k) (B.leadingFactor i) z) B.center := by
    apply Finset.analyticAt_sum
    intro k _hk
    have hg : AnalyticAt ℂ (iteratedDeriv (n - k) (B.leadingFactor i)) B.center := by
      simpa only [iteratedDeriv_eq_iterate] using
        (B.analyticAt_leadingFactor i).iterated_deriv (n - k)
    exact (((analyticAt_const.mul analyticAt_const).mul
      ((analyticAt_id.sub analyticAt_const).pow (n - k))).mul hg)
  apply h.congr
  exact Filter.Eventually.of_forall fun z ↦ by
    simp [regularizedDerivative, Finset.sum_apply]

/-- At the centre, only the top Leibniz summand of an arbitrary regularized derivative
survives. -/
@[simp] theorem regularizedDerivative_apply_center {s : ℕ} (B : AdaptedBasis s)
    (i : Fin s) (n : ℕ) :
    regularizedDerivative B i n B.center =
      (B.order i).descFactorial n * B.leadingCoefficient i := by
  classical
  rw [regularizedDerivative, Finset.sum_eq_single n]
  · simp [B.leadingFactor_center]
  · intro k hk hkn
    have hklt : k < n :=
      Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hkn
    simp [sub_self, Nat.ne_of_gt (Nat.sub_pos_of_lt hklt)]
  · simp

/-- The analytic matrix remaining after the row and column powers have been extracted from a
Wronskian.  For `ν = B.order i` and `g = B.leadingFactor i`, its defining relation is
`(z - z₀)^j (d/dz)^j ((z - z₀)^ν g) =
  (z - z₀)^ν * regularizedWronskianMatrix B z i j`. -/
noncomputable def regularizedWronskianMatrix {s : ℕ} (B : AdaptedBasis s) (z : ℂ) :
    Matrix (Fin s) (Fin s) ℂ := fun i j ↦ regularizedDerivative B i (j : ℕ) z

/-- At the centre, only the top Leibniz summand survives. -/
@[simp] theorem regularizedWronskianMatrix_apply_center {s : ℕ} (B : AdaptedBasis s)
    (i j : Fin s) :
    regularizedWronskianMatrix B B.center i j =
      fallingFactorialMatrix B.order i j * B.leadingCoefficient i :=
  regularizedDerivative_apply_center B i (j : ℕ)

private theorem det_regularizedWronskianMatrix_center {s : ℕ} (B : AdaptedBasis s) :
    (regularizedWronskianMatrix B B.center).det =
      (∏ i, B.leadingCoefficient i) * (fallingFactorialMatrix B.order).det := by
  rw [show regularizedWronskianMatrix B B.center =
      Matrix.of (fun i j ↦ B.leadingCoefficient i * fallingFactorialMatrix B.order i j) by
    ext i j
    rw [regularizedWronskianMatrix_apply_center]
    change fallingFactorialMatrix B.order i j * B.leadingCoefficient i =
      B.leadingCoefficient i * fallingFactorialMatrix B.order i j
    exact mul_comm _ _]
  exact Matrix.det_mul_column (fun i ↦ B.leadingCoefficient i)
    (fallingFactorialMatrix B.order)

theorem det_regularizedWronskianMatrix_center_ne_zero {s : ℕ} (B : AdaptedBasis s) :
    (regularizedWronskianMatrix B B.center).det ≠ 0 := by
  rw [det_regularizedWronskianMatrix_center]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ B.leadingCoefficient_ne_zero i)
    (det_fallingFactorialMatrix_ne_zero_of_strictMono B.order B.order_strictMono)

theorem analyticAt_regularizedWronskianMatrix {s : ℕ} (B : AdaptedBasis s)
    (i j : Fin s) :
    AnalyticAt ℂ (fun z ↦ regularizedWronskianMatrix B z i j) B.center :=
  analyticAt_regularizedDerivative B i (j : ℕ)

theorem analyticAt_det_regularizedWronskianMatrix {s : ℕ} (B : AdaptedBasis s) :
    AnalyticAt ℂ (fun z ↦ (regularizedWronskianMatrix B z).det) B.center :=
  AnalyticAt.matrix_det (analyticAt_regularizedWronskianMatrix B)

/-- Local factorization after differentiating an adapted basis vector an arbitrary number of
times. -/
theorem eventually_pow_mul_iteratedDeriv_eq_regularizedDerivative {s : ℕ}
    (B : AdaptedBasis s) (i : Fin s) (n : ℕ) :
    ∀ᶠ z in nhds B.center,
      (z - B.center) ^ n * iteratedDeriv n (B.basis i) z =
        (z - B.center) ^ B.order i * regularizedDerivative B i n z := by
  filter_upwards [(B.eventuallyEq_pow_mul_leadingFactor i).iteratedDeriv n,
    (B.analyticAt_leadingFactor i).eventually_analyticAt] with z hz hgz
  rw [hz]
  change (z - B.center) ^ n * iteratedDeriv n
      ((fun w ↦ (w - B.center) ^ B.order i) * B.leadingFactor i) z = _
  rw [iteratedDeriv_mul (x := z) (n := n) (by fun_prop) hgz.contDiffAt]
  rw [regularizedDerivative, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk_le : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hpow :
      iteratedDeriv k (fun w : ℂ ↦ (w - B.center) ^ B.order i) z =
        ((B.order i).descFactorial k : ℂ) * (z - B.center) ^ (B.order i - k) := by
    rw [congrFun (iteratedDeriv_comp_sub_const (n := k)
      (f := fun w : ℂ ↦ w ^ B.order i) (s := B.center)) z]
    rw [iteratedDeriv_pow]
  rw [hpow]
  calc
    (z - B.center) ^ n *
        ((n.choose k : ℂ) *
          (((B.order i).descFactorial k : ℂ) * (z - B.center) ^ (B.order i - k)) *
            iteratedDeriv (n - k) (B.leadingFactor i) z) =
      (n.choose k : ℂ) *
        ((z - B.center) ^ n *
          (((B.order i).descFactorial k : ℂ) * (z - B.center) ^ (B.order i - k) *
            iteratedDeriv (n - k) (B.leadingFactor i) z)) := by ring
    _ = (n.choose k : ℂ) *
        ((z - B.center) ^ B.order i *
          (((B.order i).descFactorial k : ℂ) * (z - B.center) ^ (n - k) *
            iteratedDeriv (n - k) (B.leadingFactor i) z)) := by
      rw [pow_mul_descFactorial_mul_pow_sub _ _ _ _ _ hk_le]
    _ = (z - B.center) ^ B.order i *
        ((n.choose k : ℂ) * ((B.order i).descFactorial k : ℂ) *
          (z - B.center) ^ (n - k) *
            iteratedDeriv (n - k) (B.leadingFactor i) z) := by ring

/-- Entrywise local factorization of a differentiated adapted basis vector. -/
private theorem eventually_pow_mul_iteratedDeriv_eq_regularized {s : ℕ} (B : AdaptedBasis s)
    (i j : Fin s) :
    ∀ᶠ z in nhds B.center,
      (z - B.center) ^ (j : ℕ) * iteratedDeriv (j : ℕ) (B.basis i) z =
        (z - B.center) ^ B.order i * regularizedWronskianMatrix B z i j :=
  eventually_pow_mul_iteratedDeriv_eq_regularizedDerivative B i (j : ℕ)

theorem AdaptedBasis.analyticAt_wronskianMatrix_of_mem_ball {s : ℕ} (B : AdaptedBasis s)
    {z : ℂ} (hz : z ∈ Metric.ball B.center B.radius) (i j : Fin s) :
    AnalyticAt ℂ (fun w ↦ wronskianMatrix B.basis w i j) z := by
  exact TauCeti.analyticAt_wronskianMatrix (fun k ↦ B.analyticOnNhd_ball k z hz) i j

theorem AdaptedBasis.analyticAt_wronskianMatrix {s : ℕ} (B : AdaptedBasis s)
    (i j : Fin s) :
    AnalyticAt ℂ (fun z ↦ wronskianMatrix B.basis z i j) B.center :=
  B.analyticAt_wronskianMatrix_of_mem_ball (Metric.mem_ball_self B.radius_pos) i j

theorem AdaptedBasis.analyticAt_derivWronskian_of_mem_ball {s : ℕ} (B : AdaptedBasis s)
    {z : ℂ} (hz : z ∈ Metric.ball B.center B.radius) :
    AnalyticAt ℂ (derivWronskian B.basis) z := by
  exact TauCeti.analyticAt_derivWronskian (fun i ↦ B.analyticOnNhd_ball i z hz)

theorem AdaptedBasis.analyticAt_derivWronskian {s : ℕ} (B : AdaptedBasis s) :
    AnalyticAt ℂ (derivWronskian B.basis) B.center :=
  B.analyticAt_derivWronskian_of_mem_ball (Metric.mem_ball_self B.radius_pos)

/-- Entrywise row/column power identities induce the corresponding determinant identity. -/
private theorem pow_sum_mul_det_eq_pow_sum_mul_det {s : ℕ} (t : ℂ)
    (columnPower rowPower : Fin s → ℕ) (M N : Matrix (Fin s) (Fin s) ℂ)
    (h : ∀ i k, t ^ columnPower k * M i k = t ^ rowPower i * N i k) :
    t ^ (∑ k, columnPower k) * M.det = t ^ (∑ i, rowPower i) * N.det := by
  have hmatrix :
      Matrix.of (fun (i k : Fin s) ↦ t ^ columnPower k * M i k) =
        Matrix.of (fun (i k : Fin s) ↦ t ^ rowPower i * N i k) := by
    ext i k
    exact h i k
  have hdet := congrArg Matrix.det hmatrix
  rw [Matrix.det_mul_row, Matrix.det_mul_column] at hdet
  simpa only [Finset.prod_pow_eq_pow_sum] using hdet

/-- Determinant form of the entrywise regularization identity. -/
theorem eventually_derivWronskian_factorization {s : ℕ} (B : AdaptedBasis s) :
    ∀ᶠ z in nhds B.center,
      (z - B.center) ^ (∑ j : Fin s, (j : ℕ)) * derivWronskian B.basis z =
        (z - B.center) ^ (∑ i, B.order i) * (regularizedWronskianMatrix B z).det := by
  have hentries : ∀ᶠ z in nhds B.center, ∀ i j : Fin s,
      (z - B.center) ^ (j : ℕ) * wronskianMatrix B.basis z i j =
        (z - B.center) ^ B.order i * regularizedWronskianMatrix B z i j := by
    exact Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦
      eventually_pow_mul_iteratedDeriv_eq_regularized B i j
  filter_upwards [hentries] with z hz
  rw [← det_wronskianMatrix]
  exact pow_sum_mul_det_eq_pow_sum_mul_det (z - B.center) (fun j ↦ (j : ℕ)) B.order
    (wronskianMatrix B.basis z) (regularizedWronskianMatrix B z) hz

/-- Multiplication by a centered monomial adds its degree to the analytic order. -/
private theorem analyticOrderAt_centeredPow_mul {g : ℂ → ℂ} {center : ℂ} (n : ℕ)
    (hg : AnalyticAt ℂ g center) :
    analyticOrderAt (fun z ↦ (z - center) ^ n * g z) center =
      n + analyticOrderAt g center := by
  rw [analyticOrderAt_fun_mul (by fun_prop) hg]
  have hmono : analyticOrderAt (fun z : ℂ ↦ (z - center) ^ n) center = n := by
    simpa [Pi.pow_def] using analyticOrderAt_centeredMonomial (z₀ := center) (n := n)
  rw [hmono]

/-- The Wronskian order plus the universal derivative-column contribution is the sum of the
adapted orders. -/
theorem AdaptedBasis.sum_index_add_analyticOrderAt_derivWronskian {s : ℕ} (B : AdaptedBasis s) :
    (∑ j : Fin s, (j : ℕ)) + analyticOrderAt
        (derivWronskian B.basis) B.center =
      (∑ i, B.order i : ℕ) := by
  have hreg0 : analyticOrderAt (fun z ↦ (regularizedWronskianMatrix B z).det) B.center = 0 :=
    analyticOrderAt_eq_zero.mpr (.inr (det_regularizedWronskianMatrix_center_ne_zero B))
  calc
    (∑ j : Fin s, (j : ℕ)) + analyticOrderAt
          (derivWronskian B.basis) B.center =
        analyticOrderAt (fun z ↦
          (z - B.center) ^ (∑ j : Fin s, (j : ℕ)) *
            derivWronskian B.basis z) B.center := by
      exact (analyticOrderAt_centeredPow_mul _ B.analyticAt_derivWronskian).symm
    _ = analyticOrderAt (fun z ↦
          (z - B.center) ^ (∑ i, B.order i) *
            (regularizedWronskianMatrix B z).det) B.center :=
      analyticOrderAt_congr (eventually_derivWronskian_factorization B)
    _ = (∑ i, B.order i : ℕ) := by
      rw [analyticOrderAt_centeredPow_mul _ (analyticAt_det_regularizedWronskianMatrix B),
        hreg0, add_zero]

theorem analyticAt_cramerNumerator_of_mem_ball {s : ℕ} (B : AdaptedBasis s) (j : Fin s)
    {z : ℂ} (hz : z ∈ Metric.ball B.center B.radius) :
    AnalyticAt ℂ (cramerNumerator B.basis j) z := by
  exact TauCeti.analyticAt_cramerNumerator (fun i ↦ B.analyticOnNhd_ball i z hz) j

theorem analyticAt_cramerNumerator {s : ℕ} (B : AdaptedBasis s) (j : Fin s) :
    AnalyticAt ℂ (cramerNumerator B.basis j) B.center :=
  analyticAt_cramerNumerator_of_mem_ball B j (Metric.mem_ball_self B.radius_pos)

/-- The analytic Cramer numerator after all adapted row powers have been extracted. -/
@[expose] noncomputable def regularizedCramerNumerator {s : ℕ} (B : AdaptedBasis s)
    (j : Fin s) (z : ℂ) : ℂ :=
  (regularizedWronskianMatrix B z).updateCol j
    (fun i ↦ -regularizedDerivative B i s z) |>.det

theorem regularizedCramerNumerator_apply {s : ℕ} (B : AdaptedBasis s)
    (j : Fin s) (z : ℂ) :
    regularizedCramerNumerator B j z =
      ((regularizedWronskianMatrix B z).updateCol j
        (fun i ↦ -regularizedDerivative B i s z)).det :=
  rfl

/-- Sum of derivative orders in a Cramer matrix whose `j`th column has been replaced by the
order-`s` derivative. -/
def cramerColumnOrder {s : ℕ} (j : Fin s) : ℕ :=
  ∑ k : Fin s, if k = j then s else (k : ℕ)

private theorem cramerColumnOrder_add_index {s : ℕ} (j : Fin s) :
    cramerColumnOrder j + (j : ℕ) = (∑ k : Fin s, (k : ℕ)) + s := by
  classical
  rw [cramerColumnOrder]
  calc
    (∑ k : Fin s, if k = j then s else (k : ℕ)) + (j : ℕ) =
        (∑ k : Fin s, if k = j then s else (k : ℕ)) +
          ∑ k : Fin s, if k = j then (j : ℕ) else 0 := by simp
    _ = ∑ k : Fin s,
          ((if k = j then s else (k : ℕ)) + if k = j then (j : ℕ) else 0) := by
      rw [Finset.sum_add_distrib]
    _ = ∑ k : Fin s,
          ((k : ℕ) + if k = j then s else 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hkj : k = j
      · subst k
        simp [add_comm]
      · simp [hkj]
    _ = (∑ k : Fin s, (k : ℕ)) + ∑ k : Fin s, if k = j then s else 0 := by
      rw [Finset.sum_add_distrib]
    _ = (∑ k : Fin s, (k : ℕ)) + s := by simp

theorem cramerColumnOrder_eq {s : ℕ} (j : Fin s) :
    cramerColumnOrder j = (∑ k : Fin s, (k : ℕ)) + (s - (j : ℕ)) := by
  have _hj : (j : ℕ) ≤ s := Nat.le_of_lt j.isLt
  have h := cramerColumnOrder_add_index j
  omega

private theorem analyticAt_regularizedCramerMatrix {s : ℕ} (B : AdaptedBasis s)
    (j i k : Fin s) :
    AnalyticAt ℂ (fun z ↦ (regularizedWronskianMatrix B z).updateCol j
      (fun r ↦ -regularizedDerivative B r s z) i k) B.center := by
  by_cases hkj : k = j
  · subst k
    simp only [Matrix.updateCol_self]
    have hzero : AnalyticAt ℂ (fun _ : ℂ ↦ (0 : ℂ)) B.center := analyticAt_const
    apply (hzero.sub (analyticAt_regularizedDerivative B i s)).congr
    exact Filter.Eventually.of_forall fun z ↦ by simp
  · simpa [Matrix.updateCol_apply, hkj] using
      analyticAt_regularizedWronskianMatrix B i k

theorem analyticAt_regularizedCramerNumerator {s : ℕ} (B : AdaptedBasis s)
    (j : Fin s) :
    AnalyticAt ℂ (regularizedCramerNumerator B j) B.center :=
  AnalyticAt.matrix_det (analyticAt_regularizedCramerMatrix B j)

/-- Determinant factorization for the Cramer numerator. -/
theorem eventually_cramerNumerator_factorization {s : ℕ} (B : AdaptedBasis s)
    (j : Fin s) :
    ∀ᶠ z in nhds B.center,
      (z - B.center) ^ cramerColumnOrder j * cramerNumerator B.basis j z =
        (z - B.center) ^ (∑ i, B.order i) * regularizedCramerNumerator B j z := by
  have hentries : ∀ᶠ z in nhds B.center, ∀ i k : Fin s,
      (z - B.center) ^ (if k = j then s else (k : ℕ)) *
          (wronskianMatrix B.basis z).updateCol j
            (fun r ↦ -iteratedDeriv s (B.basis r) z) i k =
        (z - B.center) ^ B.order i *
          (regularizedWronskianMatrix B z).updateCol j
            (fun r ↦ -regularizedDerivative B r s z) i k := by
    apply Filter.eventually_all.2
    intro i
    apply Filter.eventually_all.2
    intro k
    by_cases hkj : k = j
    · subst k
      filter_upwards [eventually_pow_mul_iteratedDeriv_eq_regularizedDerivative B i s] with z hz
      simp only [Matrix.updateCol_self, eq_self, reduceIte]
      simpa only [mul_neg] using congrArg Neg.neg hz
    · filter_upwards [eventually_pow_mul_iteratedDeriv_eq_regularized B i k] with z hz
      simpa only [hkj, ite_false, Matrix.updateCol_ne hkj, wronskianMatrix] using hz
  filter_upwards [hentries] with z hz
  simpa only [cramerColumnOrder, cramerNumerator, regularizedCramerNumerator] using
    pow_sum_mul_det_eq_pow_sum_mul_det (z - B.center)
      (fun k ↦ if k = j then s else (k : ℕ)) B.order
      ((wronskianMatrix B.basis z).updateCol j
        (fun r ↦ -iteratedDeriv s (B.basis r) z))
      ((regularizedWronskianMatrix B z).updateCol j
        (fun r ↦ -regularizedDerivative B r s z)) hz

/-- Cramer's coefficient is analytic at every regular point of the input disc. -/
theorem analyticAt_wronskianMonicCoefficient_of_mem_ball_of_derivWronskian_ne_zero {s : ℕ}
    (B : AdaptedBasis s) (j : Fin s) {z : ℂ}
    (hz_disc : z ∈ Metric.ball B.center B.radius)
    (hz_regular : derivWronskian B.basis z ≠ 0) :
    AnalyticAt ℂ (wronskianMonicCoefficient B.basis j) z := by
  exact TauCeti.analyticAt_wronskianMonicCoefficient
    (fun i ↦ B.analyticOnNhd_ball i z hz_disc) j hz_regular

/-- The Wronskian is nonzero throughout a sufficiently small punctured neighbourhood. -/
theorem eventually_derivWronskian_ne_zero {s : ℕ} (B : AdaptedBasis s) :
    ∀ᶠ z in nhdsWithin B.center {B.center}ᶜ,
      derivWronskian B.basis z ≠ 0 := by
  have hR : ∀ᶠ z in nhds B.center, (regularizedWronskianMatrix B z).det ≠ 0 :=
    (analyticAt_det_regularizedWronskianMatrix B).continuousAt.eventually_ne
      (det_regularizedWronskianMatrix_center_ne_zero B)
  filter_upwards [(eventually_derivWronskian_factorization B).filter_mono nhdsWithin_le_nhds,
    hR.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hfactor hRz hz
  intro hzero
  have ht : z - B.center ≠ 0 := sub_ne_zero.mpr hz
  have hright :
      (z - B.center) ^ (∑ i, B.order i) * (regularizedWronskianMatrix B z).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ht) hRz
  apply hright
  rw [← hfactor, hzero, mul_zero]

/-- A concrete positive radius on which the only possible Wronskian zero is the centre. -/
theorem exists_puncturedDisc_derivWronskian_ne_zero {s : ℕ} (B : AdaptedBasis s) :
    ∃ r : ℝ, 0 < r ∧ r ≤ B.radius ∧
      ∀ z ∈ Metric.ball B.center r, z ≠ B.center →
        derivWronskian B.basis z ≠ 0 := by
  have hnhds : ∀ᶠ z in nhds B.center, z ≠ B.center →
      derivWronskian B.basis z ≠ 0 :=
    eventually_nhdsWithin_iff.mp (eventually_derivWronskian_ne_zero B)
  obtain ⟨eta, heta, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
  refine ⟨min eta B.radius, lt_min heta B.radius_pos, min_le_right _ _, ?_⟩
  intro z hz hzc
  exact hball z (Metric.ball_subset_ball (min_le_left _ _) hz) hzc

/-- The monomial basis with the prescribed order sequence. -/
@[expose] def powerBasis {s : ℕ} (ν : Fin s → ℕ) (i : Fin s) (z : ℂ) : ℂ := z ^ ν i

@[simp] theorem powerBasis_apply {s : ℕ} (ν : Fin s → ℕ) (i : Fin s) (z : ℂ) :
    powerBasis ν i z = z ^ ν i :=
  rfl

/-- Centered monomials with strictly increasing exponents form an actual adapted analytic basis.
This constructor lets downstream users instantiate the criterion without reproving analytic-order
facts for every example. -/
@[expose] def powerAdaptedBasis {s : ℕ} (ν : Fin s → ℕ) (hν : StrictMono ν)
    (radius : ℝ) (hradius : 0 < radius) : AdaptedBasis s where
  center := 0
  radius := radius
  basis := powerBasis ν
  order := ν
  isAdaptedOnDisc := by
    refine ⟨hradius, hν, ?_, ?_⟩
    · intro i
      change AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ ν i) (Metric.ball 0 radius)
      fun_prop
    · intro i
      have hpower : powerBasis ν i = (fun z : ℂ ↦ z ^ ν i) :=
        funext (powerBasis_apply ν i)
      rw [hpower]
      simpa only [Pi.pow_def, sub_zero] using
        analyticOrderAt_centeredMonomial (z₀ := (0 : ℂ)) (n := ν i)

@[simp] theorem powerAdaptedBasis_center {s : ℕ} (ν : Fin s → ℕ) (hν : StrictMono ν)
    (radius : ℝ) (hradius : 0 < radius) :
    (powerAdaptedBasis ν hν radius hradius).center = 0 :=
  rfl

@[simp] theorem powerAdaptedBasis_radius {s : ℕ} (ν : Fin s → ℕ) (hν : StrictMono ν)
    (radius : ℝ) (hradius : 0 < radius) :
    (powerAdaptedBasis ν hν radius hradius).radius = radius :=
  rfl

@[simp] theorem powerAdaptedBasis_basis_apply {s : ℕ} (ν : Fin s → ℕ) (hν : StrictMono ν)
    (radius : ℝ) (hradius : 0 < radius) (i : Fin s) (z : ℂ) :
    (powerAdaptedBasis ν hν radius hradius).basis i z = z ^ ν i :=
  rfl

@[simp] theorem powerAdaptedBasis_order {s : ℕ} (ν : Fin s → ℕ) (hν : StrictMono ν)
    (radius : ℝ) (hradius : 0 < radius) :
    (powerAdaptedBasis ν hν radius hradius).order = ν :=
  rfl

@[simp] theorem iteratedDeriv_powerBasis {s : ℕ} (ν : Fin s → ℕ) (i : Fin s)
    (k : ℕ) (z : ℂ) :
    iteratedDeriv k (powerBasis ν i) z = (ν i).descFactorial k * z ^ (ν i - k) := by
  have hfun : powerBasis ν i = fun x : ℂ ↦ x ^ ν i := by rfl
  rw [hfun]
  exact iteratedDeriv_pow (ν i) k

end
end ApparentSingularity
end TauCeti
