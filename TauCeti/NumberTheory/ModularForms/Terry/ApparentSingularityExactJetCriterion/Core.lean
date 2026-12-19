/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.Order.Filter.Finite
public import TauCeti.Analysis.ODE.Complex.LinearSystem

/-!
# Exact jet criterion for an apparent scalar singularity

This file supplies the local analytic lemma required by the apparent-singularity warning in
`ModularFormsPartII`, §7.8 (accepted TauCeti PR #2434).  Its regular-domain comparison is also the
local input anticipated by Layer 4 of
`TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md` (accepted Roadmap PR #5007, packet
`a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6`).  Layer 4 itself does not
assert existence on a punctured disc or trivial monodromy; those conclusions are proved locally
from the adapted analytic basis and ODE uniqueness here.
-/

open scoped BigOperators Manifold

namespace ModularForm
namespace ApparentSingularity

@[expose] public noncomputable section

/-- An analytic basis adapted to its distinct, finite leading Taylor orders at the centre. -/
structure AdaptedBasis (s : ℕ) where
  /-- Centre of the analytic disc. -/
  center : ℂ
  /-- Radius of the analytic disc. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The independently supplied ordered basis. -/
  basis : Fin s → ℂ → ℂ
  /-- Its strictly increasing leading Taylor orders. -/
  order : Fin s → ℕ
  order_strictMono : StrictMono order
  analyticOn_disc : ∀ i, AnalyticOnNhd ℂ (basis i) (Metric.ball center radius)
  order_eq : ∀ i, analyticOrderAt (basis i) center = order i

namespace AdaptedBasis

variable {s : ℕ} (B : AdaptedBasis s)

theorem analyticAt_center (i : Fin s) : AnalyticAt ℂ (B.basis i) B.center :=
  B.analyticOn_disc i B.center (Metric.mem_ball_self B.radius_pos)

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

theorem leadingCoefficient_ne_zero (i : Fin s) : B.leadingCoefficient i ≠ 0 := by
  exact div_ne_zero (B.leadingJet_ne_zero i) (by exact_mod_cast Nat.factorial_ne_zero (B.order i))

/-- The analytic unit left after removing the exact leading power of a basis vector. -/
noncomputable def leadingFactor (i : Fin s) : ℂ → ℂ :=
  Classical.choose ((B.analyticAt_center i).analyticOrderAt_eq_natCast.mp (B.order_eq i))

theorem leadingFactor_analyticAt (i : Fin s) :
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

theorem leadingFactor_center (i : Fin s) :
    B.leadingFactor i B.center = B.leadingCoefficient i := by
  have hder := (B.eventuallyEq_pow_mul_leadingFactor i).iteratedDeriv_eq (B.order i)
  change iteratedDeriv (B.order i) (B.basis i) B.center =
    iteratedDeriv (B.order i)
      ((fun z ↦ (z - B.center) ^ B.order i) * B.leadingFactor i) B.center at hder
  have hpow (j : ℕ) :
      iteratedDeriv j (fun z : ℂ ↦ (z - B.center) ^ B.order i) B.center =
        if j = B.order i then (B.order i).factorial else 0 := by
    rw [congrFun (iteratedDeriv_comp_sub_const (n := j)
      (f := fun z : ℂ ↦ z ^ B.order i) (s := B.center)) B.center]
    rw [iteratedDeriv_pow]
    obtain hj | rfl | hj := lt_trichotomy j (B.order i)
    · simp only [hj.ne, reduceIte]
      rw [sub_self, zero_pow (Nat.ne_of_gt (Nat.sub_pos_of_lt hj)), mul_zero]
      norm_num
    · simp [Nat.descFactorial_self]
    · simp [hj.ne', Nat.descFactorial_eq_zero_iff_lt.mpr hj]
  rw [iteratedDeriv_mul (x := B.center) (n := B.order i) (by fun_prop)
    (B.leadingFactor_analyticAt i).contDiffAt] at hder
  simp [hpow] at hder
  exact (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero (B.order i))).2
    (by simpa [mul_comm] using hder.symm)

end AdaptedBasis

/-- The falling factorial `x (x - 1) ... (x - k + 1)`, as a polynomial in `x`. -/
noncomputable def fallingFactorial (k : ℕ) : Polynomial ℂ :=
  ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℂ))

/-- The indicial polynomial determined by the distinct leading Taylor orders. -/
noncomputable def indicialPolynomial {s : ℕ} (ν : Fin s → ℕ) : Polynomial ℂ :=
  ∏ i, (Polynomial.X - Polynomial.C (ν i : ℂ))

@[simp] theorem fallingFactorial_zero : fallingFactorial 0 = 1 := by
  simp [fallingFactorial]

@[simp] theorem fallingFactorial_succ (k : ℕ) :
    fallingFactorial (k + 1) =
      fallingFactorial k * (Polynomial.X - Polynomial.C (k : ℂ)) := by
  simp [fallingFactorial, Finset.prod_range_succ]

theorem fallingFactorial_eq_descPochhammer (k : ℕ) :
    fallingFactorial k = descPochhammer ℂ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [fallingFactorial_succ, descPochhammer_succ_right, ih]
      rfl

theorem fallingFactorial_monic (k : ℕ) : (fallingFactorial k).Monic := by
  rw [fallingFactorial_eq_descPochhammer]
  exact monic_descPochhammer ℂ k

theorem fallingFactorial_natDegree (k : ℕ) : (fallingFactorial k).natDegree = k := by
  rw [fallingFactorial_eq_descPochhammer]
  exact descPochhammer_natDegree ℂ k

@[simp] theorem indicialPolynomial_zero (ν : Fin 0 → ℕ) : indicialPolynomial ν = 1 := by
  simp [indicialPolynomial]

theorem indicialPolynomial_apply_order {s : ℕ} (ν : Fin s → ℕ) (i : Fin s) :
    (indicialPolynomial ν).eval (ν i : ℂ) = 0 := by
  classical
  change (Polynomial.evalRingHom (ν i : ℂ))
      (∏ x, (Polynomial.X - Polynomial.C (ν x : ℂ))) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- The leading coefficient matrix occurring in an adapted-basis Wronskian. -/
noncomputable def fallingFactorialMatrix {s : ℕ} (ν : Fin s → ℕ) :
    Matrix (Fin s) (Fin s) ℂ := fun i j ↦ (ν i).descFactorial j

theorem fallingFactorialMatrix_eq_eval {s : ℕ} (ν : Fin s → ℕ) :
    fallingFactorialMatrix ν =
      Matrix.of (fun (i j : Fin s) ↦ (fallingFactorial j).eval (ν i : ℂ)) := by
  ext i j
  change ((ν i).descFactorial (j : ℕ) : ℂ) =
    (fallingFactorial (j : ℕ)).eval (ν i : ℂ)
  rw [fallingFactorial_eq_descPochhammer,
    descPochhammer_eval_eq_descFactorial]

theorem det_fallingFactorialMatrix_eq_vandermonde {s : ℕ} (ν : Fin s → ℕ) :
    (fallingFactorialMatrix ν).det =
      (Matrix.vandermonde (fun i ↦ (ν i : ℂ))).det := by
  rw [fallingFactorialMatrix_eq_eval]
  symm
  exact Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun i ↦ (ν i : ℂ)) (fun j ↦ fallingFactorial j)
    (fun j ↦ fallingFactorial_natDegree j) (fun j ↦ fallingFactorial_monic j)

theorem det_fallingFactorialMatrix_ne_zero_iff {s : ℕ} (ν : Fin s → ℕ) :
    (fallingFactorialMatrix ν).det ≠ 0 ↔ Function.Injective ν := by
  rw [det_fallingFactorialMatrix_eq_vandermonde,
    Matrix.det_vandermonde_ne_zero_iff]
  constructor
  · intro h i j hij
    apply h
    exact congrArg (fun n : ℕ ↦ (n : ℂ)) hij
  · intro h i j hij
    apply h
    exact Nat.cast_injective hij

theorem det_fallingFactorialMatrix_ne_zero_of_strictMono {s : ℕ} (ν : Fin s → ℕ)
    (hν : StrictMono ν) : (fallingFactorialMatrix ν).det ≠ 0 :=
  (det_fallingFactorialMatrix_ne_zero_iff ν).2 hν.injective

/-- The exponent identity behind regularizing one Leibniz summand.  When `k > ν`, both
sides vanish through the descending factorial. -/
theorem pow_mul_descFactorial_leibniz (ν j k : ℕ) (t x : ℂ) (hk : k ≤ j) :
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

theorem regularizedDerivative_analyticAt {s : ℕ} (B : AdaptedBasis s)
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
        (B.leadingFactor_analyticAt i).iterated_deriv (n - k)
    exact (((analyticAt_const.mul analyticAt_const).mul
      ((analyticAt_id.sub analyticAt_const).pow (n - k))).mul hg)
  apply h.congr
  exact Filter.Eventually.of_forall fun z ↦ by
    simp [regularizedDerivative, Finset.sum_apply]

/-- At the centre, only the top Leibniz summand of an arbitrary regularized derivative
survives. -/
theorem regularizedDerivative_apply_center {s : ℕ} (B : AdaptedBasis s)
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
Wronskian.  Its formula is the Leibniz rule for
`(z - z₀)^j (d/dz)^j ((z - z₀)^ν g)`. -/
noncomputable def regularizedWronskianMatrix {s : ℕ} (B : AdaptedBasis s) (z : ℂ) :
    Matrix (Fin s) (Fin s) ℂ := fun i j ↦
  ∑ k ∈ Finset.range ((j : ℕ) + 1),
    ((j : ℕ).choose k : ℂ) * ((B.order i).descFactorial k : ℂ) *
      (z - B.center) ^ ((j : ℕ) - k) *
        iteratedDeriv ((j : ℕ) - k) (B.leadingFactor i) z

/-- At the centre, only the top Leibniz summand survives. -/
theorem regularizedWronskianMatrix_apply_center {s : ℕ} (B : AdaptedBasis s)
    (i j : Fin s) :
    regularizedWronskianMatrix B B.center i j =
      fallingFactorialMatrix B.order i j * B.leadingCoefficient i := by
  classical
  rw [regularizedWronskianMatrix, Finset.sum_eq_single (j : ℕ)]
  · simp [fallingFactorialMatrix, B.leadingFactor_center]
  · intro k hk hkj
    have hklt : k < (j : ℕ) :=
      Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hkj
    simp [sub_self, Nat.ne_of_gt (Nat.sub_pos_of_lt hklt)]
  · simp

theorem det_regularizedWronskianMatrix_center {s : ℕ} (B : AdaptedBasis s) :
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

theorem regularizedWronskianMatrix_analyticAt {s : ℕ} (B : AdaptedBasis s)
    (i j : Fin s) :
    AnalyticAt ℂ (fun z ↦ regularizedWronskianMatrix B z i j) B.center := by
  have h : AnalyticAt ℂ (∑ k ∈ Finset.range ((j : ℕ) + 1), fun z : ℂ ↦
      ((j : ℕ).choose k : ℂ) * ((B.order i).descFactorial k : ℂ) *
        (z - B.center) ^ ((j : ℕ) - k) *
          iteratedDeriv ((j : ℕ) - k) (B.leadingFactor i) z) B.center := by
    apply Finset.analyticAt_sum
    intro k _hk
    have hg : AnalyticAt ℂ
        (iteratedDeriv ((j : ℕ) - k) (B.leadingFactor i)) B.center := by
      simpa only [iteratedDeriv_eq_iterate] using
        (B.leadingFactor_analyticAt i).iterated_deriv ((j : ℕ) - k)
    exact (((analyticAt_const.mul analyticAt_const).mul
      ((analyticAt_id.sub analyticAt_const).pow ((j : ℕ) - k))).mul
        hg)
  apply h.congr
  exact Filter.Eventually.of_forall fun z ↦ by
    simp [regularizedWronskianMatrix, Finset.sum_apply]

theorem det_regularizedWronskianMatrix_analyticAt {s : ℕ} (B : AdaptedBasis s) :
    AnalyticAt ℂ (fun z ↦ (regularizedWronskianMatrix B z).det) B.center := by
  have h : AnalyticAt ℂ (∑ σ : Equiv.Perm (Fin s), fun z : ℂ ↦
      (σ.sign : ℂ) * ∏ i, regularizedWronskianMatrix B z (σ i) i) B.center := by
    apply Finset.analyticAt_sum
    intro σ _hσ
    apply analyticAt_const.mul
    have hp : AnalyticAt ℂ (∏ i : Fin s, fun z : ℂ ↦
        regularizedWronskianMatrix B z (σ i) i) B.center := by
      apply Finset.analyticAt_prod
      intro i _hi
      exact regularizedWronskianMatrix_analyticAt B (σ i) i
    apply hp.congr
    exact Filter.Eventually.of_forall fun z ↦ by simp [Finset.prod_apply]
  apply h.congr
  exact Filter.Eventually.of_forall fun z ↦ by
    simp [Matrix.det_apply', Finset.sum_apply]

/-- Local factorization after differentiating an adapted basis vector an arbitrary number of
times. -/
theorem eventually_pow_mul_iteratedDeriv_eq_regularizedDerivative {s : ℕ}
    (B : AdaptedBasis s) (i : Fin s) (n : ℕ) :
    ∀ᶠ z in nhds B.center,
      (z - B.center) ^ n * iteratedDeriv n (B.basis i) z =
        (z - B.center) ^ B.order i * regularizedDerivative B i n z := by
  filter_upwards [(B.eventuallyEq_pow_mul_leadingFactor i).iteratedDeriv n,
    (B.leadingFactor_analyticAt i).eventually_analyticAt] with z hz hgz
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
      rw [pow_mul_descFactorial_leibniz _ _ _ _ _ hk_le]
    _ = (z - B.center) ^ B.order i *
        ((n.choose k : ℂ) * ((B.order i).descFactorial k : ℂ) *
          (z - B.center) ^ (n - k) *
            iteratedDeriv (n - k) (B.leadingFactor i) z) := by ring

/-- Entrywise local factorization of a differentiated adapted basis vector. -/
theorem eventually_pow_mul_iteratedDeriv_eq_regularized {s : ℕ} (B : AdaptedBasis s)
    (i j : Fin s) :
    ∀ᶠ z in nhds B.center,
      (z - B.center) ^ (j : ℕ) * iteratedDeriv (j : ℕ) (B.basis i) z =
        (z - B.center) ^ B.order i * regularizedWronskianMatrix B z i j := by
  simpa only [regularizedDerivative, regularizedWronskianMatrix] using
    eventually_pow_mul_iteratedDeriv_eq_regularizedDerivative B i (j : ℕ)

/-- The ordinary Wronskian matrix, with basis vectors in rows and derivative order in columns. -/
noncomputable def wronskianMatrix {s : ℕ} (f : Fin s → ℂ → ℂ) (z : ℂ) :
    Matrix (Fin s) (Fin s) ℂ :=
  fun i j ↦ iteratedDeriv j (f i) z

theorem AdaptedBasis.wronskianMatrix_analyticAt_of_mem_disc {s : ℕ} (B : AdaptedBasis s)
    {z : ℂ} (hz : z ∈ Metric.ball B.center B.radius) (i j : Fin s) :
    AnalyticAt ℂ (fun w ↦ wronskianMatrix B.basis w i j) z := by
  change AnalyticAt ℂ (iteratedDeriv (j : ℕ) (B.basis i)) z
  simpa only [iteratedDeriv_eq_iterate] using
    (B.analyticOn_disc i z hz).iterated_deriv (j : ℕ)

theorem AdaptedBasis.wronskianMatrix_analyticAt {s : ℕ} (B : AdaptedBasis s)
    (i j : Fin s) :
    AnalyticAt ℂ (fun z ↦ wronskianMatrix B.basis z i j) B.center :=
  B.wronskianMatrix_analyticAt_of_mem_disc (Metric.mem_ball_self B.radius_pos) i j

theorem AdaptedBasis.wronskian_det_analyticAt_of_mem_disc {s : ℕ} (B : AdaptedBasis s)
    {z : ℂ} (hz : z ∈ Metric.ball B.center B.radius) :
    AnalyticAt ℂ (fun w ↦ (wronskianMatrix B.basis w).det) z := by
  have h : AnalyticAt ℂ (∑ σ : Equiv.Perm (Fin s), fun w : ℂ ↦
      (σ.sign : ℂ) * ∏ i, wronskianMatrix B.basis w (σ i) i) z := by
    apply Finset.analyticAt_sum
    intro σ _hσ
    apply analyticAt_const.mul
    have hp : AnalyticAt ℂ (∏ i : Fin s, fun w : ℂ ↦
        wronskianMatrix B.basis w (σ i) i) z := by
      apply Finset.analyticAt_prod
      intro i _hi
      exact B.wronskianMatrix_analyticAt_of_mem_disc hz (σ i) i
    apply hp.congr
    exact Filter.Eventually.of_forall fun w ↦ by simp [Finset.prod_apply]
  apply h.congr
  exact Filter.Eventually.of_forall fun w ↦ by
    simp [Matrix.det_apply', Finset.sum_apply]

theorem AdaptedBasis.wronskian_det_analyticAt {s : ℕ} (B : AdaptedBasis s) :
    AnalyticAt ℂ (fun z ↦ (wronskianMatrix B.basis z).det) B.center :=
  B.wronskian_det_analyticAt_of_mem_disc (Metric.mem_ball_self B.radius_pos)

/-- Determinant form of the entrywise regularization identity. -/
theorem eventually_wronskian_det_factorization {s : ℕ} (B : AdaptedBasis s) :
    ∀ᶠ z in nhds B.center,
      (z - B.center) ^ (∑ j : Fin s, (j : ℕ)) * (wronskianMatrix B.basis z).det =
        (z - B.center) ^ (∑ i, B.order i) * (regularizedWronskianMatrix B z).det := by
  have hentries : ∀ᶠ z in nhds B.center, ∀ i j : Fin s,
      (z - B.center) ^ (j : ℕ) * wronskianMatrix B.basis z i j =
        (z - B.center) ^ B.order i * regularizedWronskianMatrix B z i j := by
    exact Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦
      eventually_pow_mul_iteratedDeriv_eq_regularized B i j
  filter_upwards [hentries] with z hz
  have hmatrix :
      Matrix.of (fun (i j : Fin s) ↦
        (z - B.center) ^ (j : ℕ) * wronskianMatrix B.basis z i j) =
        Matrix.of (fun (i j : Fin s) ↦
          (z - B.center) ^ B.order i * regularizedWronskianMatrix B z i j) := by
    ext i j
    exact hz i j
  have hdet := congrArg Matrix.det hmatrix
  rw [Matrix.det_mul_row, Matrix.det_mul_column] at hdet
  simpa only [Finset.prod_pow_eq_pow_sum] using hdet

/-- The Wronskian order plus the universal derivative-column contribution is the sum of the
adapted orders. -/
theorem AdaptedBasis.wronskian_order_add_index_sum {s : ℕ} (B : AdaptedBasis s) :
    (∑ j : Fin s, (j : ℕ)) + analyticOrderAt
        (fun z ↦ (wronskianMatrix B.basis z).det) B.center =
      (∑ i, B.order i : ℕ) := by
  have hreg0 : analyticOrderAt (fun z ↦ (regularizedWronskianMatrix B z).det) B.center = 0 :=
    analyticOrderAt_eq_zero.mpr (.inr (det_regularizedWronskianMatrix_center_ne_zero B))
  calc
    (∑ j : Fin s, (j : ℕ)) + analyticOrderAt
          (fun z ↦ (wronskianMatrix B.basis z).det) B.center =
        analyticOrderAt (fun z ↦
          (z - B.center) ^ (∑ j : Fin s, (j : ℕ)) *
            (wronskianMatrix B.basis z).det) B.center := by
      have hmul := analyticOrderAt_mul
        (show AnalyticAt ℂ (fun z : ℂ ↦
          (z - B.center) ^ (∑ j : Fin s, (j : ℕ))) B.center by fun_prop)
        B.wronskian_det_analyticAt
      have hmono : analyticOrderAt (fun z : ℂ ↦
          (z - B.center) ^ (∑ j : Fin s, (j : ℕ))) B.center =
          (∑ j : Fin s, (j : ℕ)) := by
        calc
          _ = analyticOrderAt
              ((fun z : ℂ ↦ z - B.center) ^ (∑ j : Fin s, (j : ℕ))) B.center :=
            analyticOrderAt_congr (Filter.Eventually.of_forall fun _ ↦ rfl)
          _ = _ := analyticOrderAt_centeredMonomial
      rw [hmono] at hmul
      change analyticOrderAt (fun z ↦
        (z - B.center) ^ (∑ j : Fin s, (j : ℕ)) *
          (wronskianMatrix B.basis z).det) B.center = _ at hmul
      exact hmul.symm
    _ = analyticOrderAt (fun z ↦
          (z - B.center) ^ (∑ i, B.order i) *
            (regularizedWronskianMatrix B z).det) B.center :=
      analyticOrderAt_congr (eventually_wronskian_det_factorization B)
    _ = (∑ i, B.order i : ℕ) := by
      have hmul := analyticOrderAt_mul
        (show AnalyticAt ℂ (fun z : ℂ ↦
          (z - B.center) ^ (∑ i, B.order i)) B.center by fun_prop)
        (det_regularizedWronskianMatrix_analyticAt B)
      have hmono : analyticOrderAt (fun z : ℂ ↦
          (z - B.center) ^ (∑ i, B.order i)) B.center =
          (∑ i, B.order i : ℕ) := by
        calc
          _ = analyticOrderAt
              ((fun z : ℂ ↦ z - B.center) ^ (∑ i, B.order i)) B.center :=
            analyticOrderAt_congr (Filter.Eventually.of_forall fun _ ↦ rfl)
          _ = _ := analyticOrderAt_centeredMonomial
      rw [hmono, hreg0, add_zero] at hmul
      change analyticOrderAt (fun z ↦
        (z - B.center) ^ (∑ i, B.order i) *
          (regularizedWronskianMatrix B z).det) B.center = _ at hmul
      exact hmul

/-- The last-column Cramer numerator for the coefficient of the `j`th derivative. -/
noncomputable def cramerNumerator {s : ℕ} (f : Fin s → ℂ → ℂ) (j : Fin s) (z : ℂ) : ℂ :=
  (wronskianMatrix f z).updateCol j (fun i ↦ -iteratedDeriv s (f i) z) |>.det

theorem cramerNumerator_analyticAt_of_mem_disc {s : ℕ} (B : AdaptedBasis s) (j : Fin s)
    {z : ℂ} (hz : z ∈ Metric.ball B.center B.radius) :
    AnalyticAt ℂ (cramerNumerator B.basis j) z := by
  have h : AnalyticAt ℂ (∑ σ : Equiv.Perm (Fin s), fun w : ℂ ↦
      (σ.sign : ℂ) * ∏ i, (wronskianMatrix B.basis w).updateCol j
        (fun r ↦ -iteratedDeriv s (B.basis r) w) (σ i) i) z := by
    apply Finset.analyticAt_sum
    intro σ _hσ
    apply analyticAt_const.mul
    have hp : AnalyticAt ℂ (∏ i : Fin s, fun w : ℂ ↦
        (wronskianMatrix B.basis w).updateCol j
          (fun r ↦ -iteratedDeriv s (B.basis r) w) (σ i) i) z := by
      apply Finset.analyticAt_prod
      intro i hi
      by_cases hij : i = j
      · subst i
        simp only [Matrix.updateCol_self]
        have hd : AnalyticAt ℂ (iteratedDeriv s (B.basis (σ j))) z := by
          simpa only [iteratedDeriv_eq_iterate] using
            (B.analyticOn_disc (σ j) z hz).iterated_deriv s
        have hzero : AnalyticAt ℂ (fun _ : ℂ ↦ (0 : ℂ)) z := analyticAt_const
        apply (hzero.sub hd).congr
        exact Filter.Eventually.of_forall fun w ↦ by simp
      · simpa only [Matrix.updateCol_apply, hij, ↓reduceIte] using
          B.wronskianMatrix_analyticAt_of_mem_disc hz (σ i) i
    apply hp.congr
    exact Filter.Eventually.of_forall fun w ↦ by simp [Finset.prod_apply]
  apply h.congr
  exact Filter.Eventually.of_forall fun w ↦ by
    simp [cramerNumerator, Matrix.det_apply', Finset.sum_apply]

theorem cramerNumerator_analyticAt {s : ℕ} (B : AdaptedBasis s) (j : Fin s) :
    AnalyticAt ℂ (cramerNumerator B.basis j) B.center :=
  cramerNumerator_analyticAt_of_mem_disc B j (Metric.mem_ball_self B.radius_pos)

/-- The analytic Cramer numerator after all adapted row powers have been extracted. -/
noncomputable def regularizedCramerNumerator {s : ℕ} (B : AdaptedBasis s)
    (j : Fin s) (z : ℂ) : ℂ :=
  (regularizedWronskianMatrix B z).updateCol j
    (fun i ↦ -regularizedDerivative B i s z) |>.det

/-- Sum of derivative orders in a Cramer matrix whose `j`th column has been replaced by the
order-`s` derivative. -/
def cramerColumnOrder {s : ℕ} (j : Fin s) : ℕ :=
  ∑ k : Fin s, if k = j then s else (k : ℕ)

theorem cramerColumnOrder_add_index {s : ℕ} (j : Fin s) :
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

theorem regularizedCramerMatrix_analyticAt {s : ℕ} (B : AdaptedBasis s)
    (j i k : Fin s) :
    AnalyticAt ℂ (fun z ↦ (regularizedWronskianMatrix B z).updateCol j
      (fun r ↦ -regularizedDerivative B r s z) i k) B.center := by
  by_cases hkj : k = j
  · subst k
    simp only [Matrix.updateCol_self]
    have hzero : AnalyticAt ℂ (fun _ : ℂ ↦ (0 : ℂ)) B.center := analyticAt_const
    apply (hzero.sub (regularizedDerivative_analyticAt B i s)).congr
    exact Filter.Eventually.of_forall fun z ↦ by simp
  · simpa [Matrix.updateCol_apply, hkj] using
      regularizedWronskianMatrix_analyticAt B i k

theorem regularizedCramerNumerator_analyticAt {s : ℕ} (B : AdaptedBasis s)
    (j : Fin s) :
    AnalyticAt ℂ (regularizedCramerNumerator B j) B.center := by
  have h : AnalyticAt ℂ (∑ σ : Equiv.Perm (Fin s), fun z : ℂ ↦
      (σ.sign : ℂ) * ∏ i, (regularizedWronskianMatrix B z).updateCol j
        (fun r ↦ -regularizedDerivative B r s z) (σ i) i) B.center := by
    apply Finset.analyticAt_sum
    intro σ _hσ
    apply analyticAt_const.mul
    have hp : AnalyticAt ℂ (∏ i : Fin s, fun z : ℂ ↦
        (regularizedWronskianMatrix B z).updateCol j
          (fun r ↦ -regularizedDerivative B r s z) (σ i) i) B.center := by
      apply Finset.analyticAt_prod
      intro i _hi
      exact regularizedCramerMatrix_analyticAt B j (σ i) i
    apply hp.congr
    exact Filter.Eventually.of_forall fun z ↦ by simp [Finset.prod_apply]
  apply h.congr
  exact Filter.Eventually.of_forall fun z ↦ by
    simp [regularizedCramerNumerator, Matrix.det_apply', Finset.sum_apply]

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
  have hmatrix :
      Matrix.of (fun (i k : Fin s) ↦
        (z - B.center) ^ (if k = j then s else (k : ℕ)) *
          (wronskianMatrix B.basis z).updateCol j
            (fun r ↦ -iteratedDeriv s (B.basis r) z) i k) =
        Matrix.of (fun (i k : Fin s) ↦
          (z - B.center) ^ B.order i *
            (regularizedWronskianMatrix B z).updateCol j
              (fun r ↦ -regularizedDerivative B r s z) i k) := by
    ext i k
    exact hz i k
  have hdet := congrArg Matrix.det hmatrix
  rw [Matrix.det_mul_row, Matrix.det_mul_column] at hdet
  simpa only [cramerColumnOrder, cramerNumerator, regularizedCramerNumerator,
    Finset.prod_pow_eq_pow_sum] using hdet

/-- The monic scalar coefficient obtained from the ordinary-derivative last-column convention. -/
noncomputable def monicCoefficient {s : ℕ} (f : Fin s → ℂ → ℂ) (j : Fin s) (z : ℂ) : ℂ :=
  cramerNumerator f j z / (wronskianMatrix f z).det

/-- Cramer's coefficient is analytic at every regular point of the input disc. -/
theorem monicCoefficient_analyticAt_of_mem_disc_of_det_ne_zero {s : ℕ}
    (B : AdaptedBasis s) (j : Fin s) {z : ℂ}
    (hz_disc : z ∈ Metric.ball B.center B.radius)
    (hz_regular : (wronskianMatrix B.basis z).det ≠ 0) :
    AnalyticAt ℂ (monicCoefficient B.basis j) z := by
  exact (cramerNumerator_analyticAt_of_mem_disc B j hz_disc).div
    (B.wronskian_det_analyticAt_of_mem_disc hz_disc) hz_regular

/-- At every regular point, each basis vector satisfies the monic scalar equation produced by
Cramer's rule. -/
theorem basis_satisfies_monicEquation_of_det_ne_zero {s : ℕ} (B : AdaptedBasis s)
    (z : ℂ) (hz : (wronskianMatrix B.basis z).det ≠ 0) (i : Fin s) :
    iteratedDeriv s (B.basis i) z +
      ∑ j, monicCoefficient B.basis j z * iteratedDeriv (j : ℕ) (B.basis i) z = 0 := by
  let W := wronskianMatrix B.basis z
  let b : Fin s → ℂ := fun r ↦ -iteratedDeriv s (B.basis r) z
  have hcramer := congrFun (Matrix.mulVec_cramer W b) i
  have hdiv : (∑ j, W i j * Matrix.cramer W b j) / W.det = b i := by
    apply (div_eq_iff hz).2
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hcramer
  have hsum :
      ∑ j, monicCoefficient B.basis j z * iteratedDeriv (j : ℕ) (B.basis i) z = b i := by
    rw [← hdiv, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _hj
    rw [monicCoefficient, cramerNumerator]
    change ((W.updateCol j b).det / W.det) * W i j =
      (W i j * Matrix.cramer W b j) / W.det
    rw [Matrix.cramer_apply]
    ring
  rw [hsum]
  simp [b]

/-- Cramer's monic coefficients are independent of the chosen basis of the same solution
space.  It suffices that the second basis satisfies the first equation at the regular point. -/
theorem monicCoefficient_eq_of_common_solution_basis {s : ℕ} (B C : AdaptedBasis s)
    (z : ℂ) (hzC : (wronskianMatrix C.basis z).det ≠ 0)
    (hcommon : ∀ i,
      iteratedDeriv s (C.basis i) z +
        ∑ j, monicCoefficient B.basis j z *
          iteratedDeriv (j : ℕ) (C.basis i) z = 0) (j : Fin s) :
    monicCoefficient C.basis j z = monicCoefficient B.basis j z := by
  let W := wronskianMatrix C.basis z
  let cC : Fin s → ℂ := fun k ↦ monicCoefficient C.basis k z
  let cB : Fin s → ℂ := fun k ↦ monicCoefficient B.basis k z
  let b : Fin s → ℂ := fun i ↦ -iteratedDeriv s (C.basis i) z
  have hC : W.mulVec cC = b := by
    funext i
    have hi := basis_satisfies_monicEquation_of_det_ne_zero C z hzC i
    have hi' := eq_neg_of_add_eq_zero_right hi
    simpa [W, cC, b, Matrix.mulVec, dotProduct, wronskianMatrix, mul_comm] using hi'
  have hB : W.mulVec cB = b := by
    funext i
    have hi := hcommon i
    have hi' := eq_neg_of_add_eq_zero_right hi
    simpa [W, cB, b, Matrix.mulVec, dotProduct, wronskianMatrix, mul_comm] using hi'
  have hc : cC = cB := Matrix.mulVec_injective_of_det_ne_zero hzC (hC.trans hB.symm)
  exact congrFun hc j

/-- The Wronskian is nonzero throughout a sufficiently small punctured neighbourhood. -/
theorem eventually_wronskian_det_ne_zero {s : ℕ} (B : AdaptedBasis s) :
    ∀ᶠ z in nhdsWithin B.center {B.center}ᶜ,
      (wronskianMatrix B.basis z).det ≠ 0 := by
  have hR : ∀ᶠ z in nhds B.center, (regularizedWronskianMatrix B z).det ≠ 0 :=
    (det_regularizedWronskianMatrix_analyticAt B).continuousAt.eventually_ne
      (det_regularizedWronskianMatrix_center_ne_zero B)
  filter_upwards [(eventually_wronskian_det_factorization B).filter_mono nhdsWithin_le_nhds,
    hR.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hfactor hRz hz
  intro hzero
  have ht : z - B.center ≠ 0 := sub_ne_zero.mpr hz
  have hright :
      (z - B.center) ^ (∑ i, B.order i) * (regularizedWronskianMatrix B z).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ht) hRz
  apply hright
  rw [← hfactor, hzero, mul_zero]

/-- A concrete positive radius on which the only possible Wronskian zero is the centre. -/
theorem exists_puncturedDisc_wronskian_det_ne_zero {s : ℕ} (B : AdaptedBasis s) :
    ∃ r : ℝ, 0 < r ∧ r ≤ B.radius ∧
      ∀ z ∈ Metric.ball B.center r, z ≠ B.center →
        (wronskianMatrix B.basis z).det ≠ 0 := by
  have hnhds : ∀ᶠ z in nhds B.center, z ≠ B.center →
      (wronskianMatrix B.basis z).det ≠ 0 :=
    eventually_nhdsWithin_iff.mp (eventually_wronskian_det_ne_zero B)
  obtain ⟨eta, heta, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
  refine ⟨min eta B.radius, lt_min heta B.radius_pos, min_le_right _ _, ?_⟩
  intro z hz hzc
  exact hball z (Metric.ball_subset_ball (min_le_left _ _) hz) hzc

/-- The monomial basis with the prescribed order sequence. -/
def powerBasis {s : ℕ} (ν : Fin s → ℕ) (i : Fin s) (z : ℂ) : ℂ := z ^ ν i

/-- Centered monomials with strictly increasing exponents form an actual adapted analytic basis.
This constructor lets downstream users instantiate the criterion without reproving analytic-order
facts for every example. -/
def powerAdaptedBasis {s : ℕ} (ν : Fin s → ℕ) (hν : StrictMono ν)
    (radius : ℝ) (hradius : 0 < radius) : AdaptedBasis s where
  center := 0
  radius := radius
  radius_pos := hradius
  basis := powerBasis ν
  order := ν
  order_strictMono := hν
  analyticOn_disc := by
    intro i
    change AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ ν i) (Metric.ball 0 radius)
    fun_prop
  order_eq := by
    intro i
    change analyticOrderAt (fun z : ℂ ↦ z ^ ν i) 0 = ν i
    have hfun : (fun z : ℂ ↦ z ^ ν i) = (fun z : ℂ ↦ z) ^ ν i := by
      funext z
      rfl
    have hf : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := by fun_prop
    have hid : analyticOrderAt (fun z : ℂ ↦ z) 0 = 1 := by
      change analyticOrderAt (id : ℂ → ℂ) 0 = 1
      exact analyticOrderAt_id
    rw [hfun, analyticOrderAt_pow hf, hid]
    simp

/-- Rescaling every adapted basis vector by a nonzero constant preserves all adapted orders. -/
def AdaptedBasis.constScale {s : ℕ} (B : AdaptedBasis s) (c : Fin s → ℂ)
    (hc : ∀ i, c i ≠ 0) : AdaptedBasis s where
  center := B.center
  radius := B.radius
  radius_pos := B.radius_pos
  basis := fun i z ↦ c i * B.basis i z
  order := B.order
  order_strictMono := B.order_strictMono
  analyticOn_disc := by
    intro i z hz
    exact analyticAt_const.mul (B.analyticOn_disc i z hz)
  order_eq := by
    intro i
    change analyticOrderAt ((fun _ : ℂ ↦ c i) * B.basis i) B.center = B.order i
    rw [analyticOrderAt_const_mul (B.analyticAt_center i)]
    simp [hc i, B.order_eq]

@[simp] theorem iteratedDeriv_powerBasis {s : ℕ} (ν : Fin s → ℕ) (i : Fin s)
    (k : ℕ) (z : ℂ) :
    iteratedDeriv k (powerBasis ν i) z = (ν i).descFactorial k * z ^ (ν i - k) := by
  have hfun : powerBasis ν i = fun x : ℂ ↦ x ^ ν i := by rfl
  rw [hfun]
  exact iteratedDeriv_pow (ν i) k

theorem orderTwo_wronskian (z : ℂ) :
    (wronskianMatrix (powerBasis ![0, 2]) z).det = 2 * z := by
  simp [wronskianMatrix, Matrix.det_fin_two]

theorem orderTwo_coefficient_zero (z : ℂ) :
    monicCoefficient (powerBasis ![0, 2]) 0 z = 0 := by
  simp [monicCoefficient, cramerNumerator, wronskianMatrix,
    Matrix.det_fin_two]

theorem orderTwo_coefficient_one {z : ℂ} (hz : z ≠ 0) :
    monicCoefficient (powerBasis ![0, 2]) 1 z = -1 / z := by
  simp [monicCoefficient, cramerNumerator, wronskianMatrix,
    Matrix.det_fin_two]
  field_simp

theorem orderThree_wronskian (z : ℂ) :
    (wronskianMatrix (powerBasis ![0, 1, 3]) z).det = 6 * z := by
  simp [wronskianMatrix, Matrix.det_fin_three]

theorem removableOrderThree_wronskian (z : ℂ) :
    (wronskianMatrix (powerBasis ![0, 1, 2]) z).det = 2 := by
  simp [wronskianMatrix, Matrix.det_fin_three]

/-- The order-two model `span(1,z²)`: its indicial polynomial is `X(X-2)`. -/
theorem indicial_orderTwo :
    indicialPolynomial ![0, 2] = Polynomial.X * (Polynomial.X - 2) := by
  norm_num [indicialPolynomial, Fin.prod_univ_succ]

/-- The order-three model `span(1,z,z³)`: its indicial polynomial is `X(X-1)(X-3)`. -/
theorem indicial_orderThree :
    indicialPolynomial ![0, 1, 3] =
      Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 3) := by
  norm_num [indicialPolynomial, Fin.prod_univ_succ, mul_assoc]

/-- The removable order-three model `span(1,z,z²)`. -/
theorem indicial_orderThree_removable :
    indicialPolynomial ![0, 1, 2] =
      Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) := by
  norm_num [indicialPolynomial, Fin.prod_univ_succ, mul_assoc]

/-- The rank-one model has the expected indicial polynomial `X-m`. -/
theorem indicial_rankOne (m : ℕ) :
    indicialPolynomial ![m] = Polynomial.X - Polynomial.C (m : ℂ) := by
  simp [indicialPolynomial]

end
end ApparentSingularity
end ModularForm
