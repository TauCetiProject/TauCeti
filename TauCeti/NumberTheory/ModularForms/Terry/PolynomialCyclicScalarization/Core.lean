/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.ODE.Complex.LinearSystem
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# Polynomial cyclic covectors for analytic matrix systems

This file implements the local scalarization extension described in
`TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, accepted in
TauCetiRoadmap PR #5007.  The frozen accepted-files packet has SHA256
`a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6`.

The construction starts with a finite jet recursion.  It does not assume a cyclic vector or a
fundamental matrix.  Analytic realization and the two inverse maps between solution spaces are
built from that recursion below.
-/

@[expose] public noncomputable section

open Complex Finset Matrix UpperHalfPlane
open scoped BigOperators ContDiff ENNReal Manifold ModularForm Topology

namespace TauCeti.PolynomialCyclicScalarization

/-- A row of length `d`.  Keeping rows as functions avoids transposes in the scalarization
recursion. -/
abbrev Row (d : ℕ) := Fin d → ℂ

/-- The row operator `r ↦ r' + r B` attached to a first-order system `X' = B X`. -/
def nextRow {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (r : ℂ → Row d) : ℂ → Row d :=
  fun z i ↦ deriv (fun w ↦ r w i) z + (r z ᵥ* B z) i

/-- The recursively generated rows `R₀ = ℓ`, `R_(j+1) = R_j' + R_j B`. -/
def rowIter {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (ℓ : ℂ → Row d) : ℕ → ℂ → Row d
  | 0 => ℓ
  | n + 1 => nextRow B (rowIter B ℓ n)

@[simp]
theorem rowIter_zero {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (ℓ : ℂ → Row d) :
    rowIter B ℓ 0 = ℓ := rfl

@[simp]
theorem rowIter_succ {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (ℓ : ℂ → Row d)
    (n : ℕ) : rowIter B ℓ (n + 1) = nextRow B (rowIter B ℓ n) := rfl

/-- The cyclic matrix whose `j`-th row is `R_j`. -/
def cyclicMatrix {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (ℓ : ℂ → Row d)
    (z : ℂ) : Matrix (Fin d) (Fin d) ℂ := fun j ↦ rowIter B ℓ j z

@[simp]
theorem cyclicMatrix_apply {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : ℂ → Row d) (z : ℂ) (i j : Fin d) :
    cyclicMatrix B ℓ z i j = rowIter B ℓ i z j := rfl

/-- The Taylor jet of a matrix-valued function, taken componentwise. -/
def matrixJetAt {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (z₀ : ℂ) (n : ℕ) :
    Matrix (Fin d) (Fin d) ℂ := fun i j ↦ iteratedDeriv n (fun z ↦ B z i j) z₀

/-- The Taylor jet of a row-valued function, taken componentwise. -/
def rowJetAt {d : ℕ} (ℓ : ℂ → Row d) (z₀ : ℂ) (n : ℕ) : Row d :=
  fun i ↦ iteratedDeriv n (fun z ↦ ℓ z i) z₀

/-- Formal derivatives of `R_j`.  `L n` represents `ℓ⁽ⁿ⁾(z₀)` and `A n` represents
`B⁽ⁿ⁾(z₀)`.  The second clause is exactly the Leibniz rule for
`R_(j+1) = R_j' + R_j B`. -/
def formalRowJet {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (L : ℕ → Row d) :
    ℕ → ℕ → Row d
  | 0, n => L n
  | j + 1, n =>
      formalRowJet A L j (n + 1) +
        ∑ k ∈ range (n + 1), (n.choose k : ℂ) • (formalRowJet A L j k ᵥ* A (n - k))

@[simp]
theorem formalRowJet_zero {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (L : ℕ → Row d)
    (n : ℕ) : formalRowJet A L 0 n = L n := rfl

theorem formalRowJet_succ {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (L : ℕ → Row d)
    (j n : ℕ) :
    formalRowJet A L (j + 1) n =
      formalRowJet A L j (n + 1) +
        ∑ k ∈ range (n + 1), (n.choose k : ℂ) • (formalRowJet A L j k ᵥ* A (n - k)) :=
  rfl

/-- `R_j⁽ⁿ⁾(z₀)` only uses the derivatives `ℓ⁽ᵏ⁾(z₀)` with `k ≤ n + j`.
This finite dependence is the triangularity behind the polynomial construction. -/
theorem formalRowJet_congr {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (L K : ℕ → Row d)
    (j n : ℕ) (h : ∀ k, k ≤ n + j → L k = K k) :
    formalRowJet A L j n = formalRowJet A K j n := by
  induction j generalizing n with
  | zero =>
      simpa using h n (by omega)
  | succ j ih =>
      rw [formalRowJet_succ, formalRowJet_succ]
      congr 1
      · apply ih
        intro k hk
        apply h k
        omega
      · apply sum_congr rfl
        intro k hk
        simp only [mem_range] at hk
        exact congrArg (fun r ↦ (n.choose k : ℂ) • (r ᵥ* A (n - k))) (ih k (by
          intro t ht
          apply h t
          omega))

/-- Everything in `R_j⁽ⁿ⁾(z₀)` except its leading covector derivative
`ℓ⁽ⁿ⁺j⁾(z₀)`. -/
def formalRowRemainder {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (L : ℕ → Row d) :
    ℕ → ℕ → Row d
  | 0, _ => 0
  | j + 1, n =>
      formalRowRemainder A L j (n + 1) +
        ∑ k ∈ range (n + 1), (n.choose k : ℂ) • (formalRowJet A L j k ᵥ* A (n - k))

/-- The highest derivative in `R_j⁽ⁿ⁾` is exactly `ℓ⁽ⁿ⁺j⁾`, with coefficient one. -/
theorem formalRowJet_eq_leading_add_remainder {d : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (L : ℕ → Row d) (j n : ℕ) :
    formalRowJet A L j n = L (n + j) + formalRowRemainder A L j n := by
  induction j generalizing n with
  | zero => simp [formalRowRemainder]
  | succ j ih =>
      rw [formalRowJet_succ, ih, formalRowRemainder]
      rw [show n + 1 + j = n + (j + 1) by omega, add_assoc]

/-- The remainder is strictly triangular: it only uses covector derivatives of order
strictly below `n + j`. -/
theorem formalRowRemainder_congr {d : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (L K : ℕ → Row d) (j n : ℕ)
    (h : ∀ k, k < n + j → L k = K k) :
    formalRowRemainder A L j n = formalRowRemainder A K j n := by
  induction j generalizing n with
  | zero => simp [formalRowRemainder]
  | succ j ih =>
      rw [formalRowRemainder, formalRowRemainder]
      congr 1
      · apply ih
        intro k hk
        apply h k
        omega
      · apply sum_congr rfl
        intro k hk
        simp only [mem_range] at hk
        exact congrArg (fun r ↦ (n.choose k : ℂ) • (r ᵥ* A (n - k)))
          (formalRowJet_congr A L K j k (by
            intro t ht
            apply h t
            omega))

/-- The `n`-th row of the ordered standard basis, extended by zero when `d ≤ n`. -/
def basisRow (d n : ℕ) : Row d := fun i ↦ if i.val = n then 1 else 0

/-- The finite triangular recursion for the Taylor derivatives of the cyclic covector.
Only earlier values are passed to the strict remainder, so this is an actual construction rather
than an assumed cyclic vector. -/
def cyclicCovectorJet (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) : Row d :=
  basisRow d n -
    formalRowRemainder A (fun k ↦ if _hk : k < n then cyclicCovectorJet A k else 0) n 0
termination_by n

/-- The triangularly constructed jet normalizes every formal cyclic row. -/
theorem formalRowJet_cyclicCovectorJet (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    formalRowJet A (cyclicCovectorJet A) n 0 = basisRow d n := by
  let K : ℕ → Row d := fun k ↦ if _hk : k < n then cyclicCovectorJet A k else 0
  have hrem : formalRowRemainder A (cyclicCovectorJet A) n 0 =
      formalRowRemainder A K n 0 := by
    apply formalRowRemainder_congr
    intro k hk
    dsimp only [K]
    split <;> simp_all
  rw [formalRowJet_eq_leading_add_remainder, zero_add, hrem]
  rw [cyclicCovectorJet]
  change basisRow d n - formalRowRemainder A K n 0 + formalRowRemainder A K n 0 = _
  abel

/-- The component polynomial whose Taylor coefficients are the constructed cyclic jet. -/
def covectorPolynomial (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (i : Fin d) : Polynomial ℂ :=
  ∑ n ∈ range d, Polynomial.monomial n ((n.factorial : ℂ)⁻¹ * cyclicCovectorJet A n i)

/-- Every component has degree at most `d - 1`. -/
theorem covectorPolynomial_natDegree_le (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (i : Fin d)
    (hd : 0 < d) : (covectorPolynomial A i).natDegree ≤ d - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro n hn
  simp only [mem_range] at hn
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

/-- The explicit polynomial cyclic covector, centered at `z₀`. -/
def polynomialCovector (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (z₀ z : ℂ) : Row d :=
  fun i ↦ (covectorPolynomial A i).eval (z - z₀)

theorem polynomialCovector_apply (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (z₀ z : ℂ)
    (i : Fin d) :
    polynomialCovector A z₀ z i =
      ∑ n ∈ range d, ((n.factorial : ℂ)⁻¹ * cyclicCovectorJet A n i) * (z - z₀) ^ n := by
  rw [polynomialCovector, covectorPolynomial, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]

/-- Derivatives of a shifted monomial at its center. -/
@[simp]
theorem iteratedDeriv_sub_pow_at_center (z₀ : ℂ) (n m : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ (z - z₀) ^ m) z₀ =
      if n = m then (m.factorial : ℂ) else 0 := by
  calc
    _ = iteratedDeriv n (fun z : ℂ ↦ z ^ m) (z₀ - z₀) :=
      congrFun (iteratedDeriv_comp_sub_const n (fun z : ℂ ↦ z ^ m) z₀) z₀
    _ = iteratedDeriv n (fun z : ℂ ↦ z ^ m) 0 := by rw [sub_self]
    _ = _ := by
      rw [iteratedDeriv_fun_pow_zero]
      split <;> simp_all

/-- The polynomial realizes the constructed Taylor jet through order `d - 1`. -/
theorem iteratedDeriv_polynomialCovector (A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (z₀ : ℂ) (i : Fin d) {n : ℕ} (hn : n < d) :
    iteratedDeriv n (fun z ↦ polynomialCovector A z₀ z i) z₀ = cyclicCovectorJet A n i := by
  rw [show (fun z ↦ polynomialCovector A z₀ z i) = fun z ↦
      ∑ m ∈ range d, ((m.factorial : ℂ)⁻¹ * cyclicCovectorJet A m i) * (z - z₀) ^ m by
    funext z
    exact polynomialCovector_apply A z₀ z i]
  rw [iteratedDeriv_fun_sum]
  · simp only [iteratedDeriv_const_mul_field, iteratedDeriv_sub_pow_at_center]
    rw [sum_eq_single n]
    · simp only [ite_true]
      have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      calc
        _ = (n.factorial : ℂ)⁻¹ * (n.factorial : ℂ) * cyclicCovectorJet A n i := by ring
        _ = _ := by rw [inv_mul_cancel₀ hfac, one_mul]
    · intro m _hm hmn
      simp [Ne.symm hmn]
    · intro hnot
      exact (hnot (mem_range.mpr hn)).elim
  · intro m _hm
    fun_prop

@[simp]
theorem formalRowJet_succ_at_zero {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (L : ℕ → Row d) (j : ℕ) :
    formalRowJet A L (j + 1) 0 =
      formalRowJet A L j 1 + (formalRowJet A L j 0 ᵥ* A 0) := by
  simp [formalRowJet_succ]

/-- The cyclic rows are smooth at a point where `B` and `ℓ` are; only the germs there matter. -/
theorem rowIter_contDiffAt {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : ℂ → Row d) (z : ℂ)
    (hB : ∀ i j, ContDiffAt ℂ ∞ (fun w ↦ B w i j) z)
    (hℓ : ∀ i, ContDiffAt ℂ ∞ (fun w ↦ ℓ w i) z) (m : ℕ) (i : Fin d) :
    ContDiffAt ℂ ∞ (fun w ↦ rowIter B ℓ m w i) z := by
  induction m generalizing i with
  | zero => simpa using hℓ i
  | succ m ih =>
      change ContDiffAt ℂ ∞ (fun w ↦
        deriv (fun u ↦ rowIter B ℓ m u i) w + ∑ k, rowIter B ℓ m w k * B w k i) z
      exact ((ih i).derivWithin (by simp)).add
        (ContDiffAt.sum fun k _ ↦ (ih k).mul (hB k i))

/-- On an open domain, the cyclic rows inherit precisely the local regularity of the data. -/
theorem rowIter_contDiffOn {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : ℂ → Row d) (U : Set ℂ) (hU : IsOpen U)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) U)
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun z ↦ ℓ z i) U) (m : ℕ) (i : Fin d) :
    ContDiffOn ℂ ∞ (fun z ↦ rowIter B ℓ m z i) U := by
  intro z hz
  exact (rowIter_contDiffAt B ℓ z
    (fun p q ↦ (hB p q z hz).contDiffAt (hU.mem_nhds hz))
    (fun p ↦ (hℓ p z hz).contDiffAt (hU.mem_nhds hz)) m i).contDiffWithinAt

/-- Differentiation commutes with right multiplication by a constant matrix. -/
theorem deriv_vecMul_const {d : ℕ} (r : ℂ → Row d)
    (P : Matrix (Fin d) (Fin d) ℂ) (z : ℂ)
    (hr : ∀ i, DifferentiableAt ℂ (fun w ↦ r w i) z) (j : Fin d) :
    deriv (fun w ↦ (r w ᵥ* P) j) z =
      ((fun i ↦ deriv (fun w ↦ r w i) z) ᵥ* P) j := by
  simp only [Matrix.vecMul, dotProduct]
  rw [deriv_fun_sum]
  · simp only [deriv_mul_const_field]
  · intro i _
    exact (hr i).mul_const _

/-- Smooth complex germs remain smooth nearby by local analyticity. -/
private theorem contDiffAt_eventually_contDiffAt {f : ℂ → ℂ} {z : ℂ}
    (h : ContDiffAt ℂ ∞ f z) : ∀ᶠ w in 𝓝 z, ContDiffAt ℂ ∞ f w := by
  have h1 : ContDiffAt ℂ 1 f z := h.of_le (by simp)
  rcases h1.contDiffOn' le_rfl (by simp) with ⟨U, hU, hz, hDiff⟩
  have ha : AnalyticAt ℂ f z :=
    (hDiff.differentiableOn (by simp)).analyticAt (by simpa using hU.mem_nhds hz)
  exact ha.eventually_analyticAt.mono fun w hw ↦ hw.contDiffAt

/-- The cyclic-row recursion is equivariant using only the germs at the evaluation point. -/
theorem rowIter_const_coordinate_change {d : ℕ}
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (ℓ : ℂ → Row d)
    (P Q : Matrix (Fin d) (Fin d) ℂ) (hQP : Q * P = 1) (z : ℂ)
    (hB : ∀ i j, ContDiffAt ℂ ∞ (fun w ↦ B w i j) z)
    (hℓ : ∀ i, ContDiffAt ℂ ∞ (fun w ↦ ℓ w i) z) (n : ℕ) :
    rowIter (fun w ↦ P * B w * Q) (fun w ↦ ℓ w ᵥ* Q) n z =
      rowIter B ℓ n z ᵥ* Q := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
      rw [rowIter_succ, rowIter_succ]
      funext j
      simp only [nextRow]
      have hBnear : ∀ᶠ w in 𝓝 z, ∀ p q,
          ContDiffAt ℂ ∞ (fun u ↦ B u p q) w := by
        exact Filter.eventually_all.mpr fun p ↦ Filter.eventually_all.mpr fun q ↦
          contDiffAt_eventually_contDiffAt (hB p q)
      have hℓnear : ∀ᶠ w in 𝓝 z, ∀ p, ContDiffAt ℂ ∞ (fun u ↦ ℓ u p) w :=
        Filter.eventually_all.mpr fun p ↦ contDiffAt_eventually_contDiffAt (hℓ p)
      have heq :
          (fun w ↦ rowIter (fun u ↦ P * B u * Q) (fun u ↦ ℓ u ᵥ* Q) n w j)
            =ᶠ[𝓝 z] (fun w ↦ (rowIter B ℓ n w ᵥ* Q) j) := by
        filter_upwards [hBnear, hℓnear] with w hwB hwℓ
        exact congrFun (ih w hwB hwℓ) j
      rw [heq.deriv_eq, ih z hB hℓ]
      rw [deriv_vecMul_const (rowIter B ℓ n) Q z
        (fun i ↦ (rowIter_contDiffAt B ℓ z hB hℓ n i).differentiableAt (by simp))]
      rw [Matrix.vecMul_vecMul]
      change _ = (((fun i ↦ deriv (fun w ↦ rowIter B ℓ n w i) z) +
        (rowIter B ℓ n z ᵥ* B z)) ᵥ* Q) j
      rw [Matrix.add_vecMul, Matrix.vecMul_vecMul]
      rw [← Matrix.mul_assoc Q (P * B z) Q, ← Matrix.mul_assoc Q P (B z), hQP,
        Matrix.one_mul]
      rfl

/-- Under the same coordinate change, the cyclic matrix is right-multiplied by the inverse
coordinate matrix. -/
theorem cyclicMatrix_const_coordinate_change {d : ℕ}
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (ℓ : ℂ → Row d)
    (P Q : Matrix (Fin d) (Fin d) ℂ) (hQP : Q * P = 1) (z : ℂ)
    (hB : ∀ i j, ContDiffAt ℂ ∞ (fun w ↦ B w i j) z)
    (hℓ : ∀ i, ContDiffAt ℂ ∞ (fun w ↦ ℓ w i) z) :
    cyclicMatrix (fun w ↦ P * B w * Q) (fun w ↦ ℓ w ᵥ* Q) z =
      cyclicMatrix B ℓ z * Q := by
  ext i j
  rw [cyclicMatrix_apply, rowIter_const_coordinate_change B ℓ P Q hQP z hB hℓ]
  rfl

/-- Componentwise Leibniz rule for right multiplication of a varying row and matrix. -/
theorem iteratedDeriv_vecMul {d : ℕ} (r : ℂ → Row d)
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (z₀ : ℂ)
    (hr : ∀ i, ContDiffAt ℂ ∞ (fun z ↦ r z i) z₀)
    (hB : ∀ i j, ContDiffAt ℂ ∞ (fun z ↦ B z i j) z₀) (n : ℕ) (j : Fin d) :
    iteratedDeriv n (fun z ↦ (r z ᵥ* B z) j) z₀ =
      ∑ k ∈ range (n + 1), (n.choose k : ℂ) •
        ((fun i ↦ iteratedDeriv k (fun z ↦ r z i) z₀) ᵥ*
          (fun i t ↦ iteratedDeriv (n - k) (fun z ↦ B z i t) z₀)) j := by
  rw [show (fun z ↦ (r z ᵥ* B z) j) =
      fun z ↦ ∑ i, r z i * B z i j by rfl]
  rw [iteratedDeriv_fun_sum]
  · simp_rw [iteratedDeriv_fun_mul
      ((hr _).of_le (by simp)) ((hB _ _).of_le (by simp))]
    simp only [Matrix.vecMul, dotProduct, smul_eq_mul, mul_sum]
    rw [sum_comm]
    simp only [mul_assoc]
  · intro i _
    exact ((hr i).mul (hB i j)).of_le (by simp)

/-- The formal row recursion is exactly the Taylor jet of the analytic row recursion. -/
theorem iteratedDeriv_rowIter_eq_formalRowJet {d : ℕ}
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (ℓ : ℂ → Row d) (z₀ : ℂ)
    (hB : ∀ i j, ContDiffAt ℂ ∞ (fun z ↦ B z i j) z₀)
    (hℓ : ∀ i, ContDiffAt ℂ ∞ (fun z ↦ ℓ z i) z₀) (m n : ℕ) (i : Fin d) :
    iteratedDeriv n (fun z ↦ rowIter B ℓ m z i) z₀ =
      formalRowJet (matrixJetAt B z₀) (rowJetAt ℓ z₀) m n i := by
  induction m generalizing n i with
  | zero => rfl
  | succ m ih =>
      change iteratedDeriv n (fun z ↦
        deriv (fun w ↦ rowIter B ℓ m w i) z + (rowIter B ℓ m z ᵥ* B z) i) z₀ = _
      have hd : ContDiffAt ℂ n (fun z ↦ deriv (fun w ↦ rowIter B ℓ m w i) z) z₀ :=
        (rowIter_contDiffAt B ℓ z₀ hB hℓ m i).derivWithin (by simp)
      have hmul : ContDiffAt ℂ ∞ (fun z ↦ (rowIter B ℓ m z ᵥ* B z) i) z₀ := by
        simp only [Matrix.vecMul, dotProduct]
        exact ContDiffAt.sum fun k _ ↦ (rowIter_contDiffAt B ℓ z₀ hB hℓ m k).mul (hB k i)
      rw [iteratedDeriv_fun_add hd (hmul.of_le (by simp))]
      rw [← congrFun (iteratedDeriv_succ' (n := n)
        (f := fun z ↦ rowIter B ℓ m z i)) z₀]
      rw [iteratedDeriv_vecMul (rowIter B ℓ m) B z₀
        (rowIter_contDiffAt B ℓ z₀ hB hℓ m) hB]
      simp_rw [ih]
      rw [formalRowJet_succ]
      simp [matrixJetAt, Matrix.vecMul, dotProduct]

/-- The centered polynomial covector is smooth in every component. -/
theorem polynomialCovector_contDiff {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (z₀ : ℂ) (i : Fin d) : ContDiff ℂ ∞ (fun z ↦ polynomialCovector A z₀ z i) := by
  rw [show (fun z ↦ polynomialCovector A z₀ z i) = fun z ↦
      ∑ n ∈ range d, ((n.factorial : ℂ)⁻¹ * cyclicCovectorJet A n i) * (z - z₀) ^ n by
    funext z
    exact polynomialCovector_apply A z₀ z i]
  fun_prop

/-- Substituting the centered polynomial jet into the analytic recursion gives the standard
basis rows at the center. -/
theorem rowIter_polynomialCovector_at_center {d : ℕ}
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (z₀ : ℂ)
    (hB : ∀ i j, ContDiffAt ℂ ∞ (fun z ↦ B z i j) z₀) (m : Fin d) :
    rowIter B (polynomialCovector (matrixJetAt B z₀) z₀) m z₀ = basisRow d m := by
  let A := matrixJetAt B z₀
  let ℓ := polynomialCovector A z₀
  have hℓ : ∀ i, ContDiffAt ℂ ∞ (fun z ↦ ℓ z i) z₀ :=
    fun i ↦ (polynomialCovector_contDiff A z₀ i).contDiffAt
  have hbridge : rowIter B ℓ m z₀ = formalRowJet A (rowJetAt ℓ z₀) m 0 := by
    funext i
    simpa only [iteratedDeriv_zero] using
      iteratedDeriv_rowIter_eq_formalRowJet B ℓ z₀ hB hℓ m 0 i
  rw [hbridge]
  rw [formalRowJet_congr A (rowJetAt ℓ z₀) (cyclicCovectorJet A) m 0 (by
    intro k hk
    funext i
    exact iteratedDeriv_polynomialCovector A z₀ i (by omega))]
  exact formalRowJet_cyclicCovectorJet A m

/-- The explicit polynomial covector makes the cyclic matrix the identity at its center. -/
theorem cyclicMatrix_polynomialCovector_at_center {d : ℕ}
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (z₀ : ℂ)
    (hB : ∀ i j, ContDiffAt ℂ ∞ (fun z ↦ B z i j) z₀) :
    cyclicMatrix B (polynomialCovector (matrixJetAt B z₀) z₀) z₀ = 1 := by
  ext i j
  rw [cyclicMatrix_apply, rowIter_polynomialCovector_at_center B z₀ hB i]
  by_cases hij : i = j
  · subst j
    simp [basisRow]
  · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    simp [basisRow, hij, Ne.symm hval]

/-- The normalized cyclic matrix is nonsingular on a connected open neighborhood of the
center, and that neighborhood can be chosen inside any prescribed open domain. -/
theorem exists_cyclicNeighborhood {d : ℕ} (U : Set ℂ)
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (z₀ : ℂ) (hU : IsOpen U) (hz₀ : z₀ ∈ U)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) U) :
    ∃ V : Set ℂ, IsOpen V ∧ IsConnected V ∧ z₀ ∈ V ∧ V ⊆ U ∧
      ∀ z ∈ V, (cyclicMatrix B (polynomialCovector (matrixJetAt B z₀) z₀) z).det ≠ 0 := by
  let A := matrixJetAt B z₀
  let ℓ := polynomialCovector A z₀
  have hℓ : ∀ i, ContDiff ℂ ∞ (fun z ↦ ℓ z i) :=
    fun i ↦ polynomialCovector_contDiff A z₀ i
  have hB₀ : ∀ i j, ContDiffAt ℂ ∞ (fun z ↦ B z i j) z₀ :=
    fun i j ↦ (hB i j z₀ hz₀).contDiffAt (hU.mem_nhds hz₀)
  have hC : ContinuousAt (cyclicMatrix B ℓ) z₀ := by
    exact continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
      (rowIter_contDiffAt B ℓ z₀ hB₀ (fun k ↦ (hℓ k).contDiffAt) i j).continuousAt
  have hdet : ContinuousAt (fun z ↦ (cyclicMatrix B ℓ z).det) z₀ :=
    continuous_id.matrix_det.continuousAt.comp hC
  have hdet₀ : (cyclicMatrix B ℓ z₀).det ≠ 0 := by
    rw [cyclicMatrix_polynomialCovector_at_center B z₀ hB₀]
    simp
  have hnear : {z | (cyclicMatrix B ℓ z).det ≠ 0} ∈ 𝓝 z₀ :=
    hdet.eventually_ne hdet₀
  have hboth : U ∩ {z | (cyclicMatrix B ℓ z).det ≠ 0} ∈ 𝓝 z₀ :=
    Filter.inter_mem (hU.mem_nhds hz₀) hnear
  rcases Metric.mem_nhds_iff.mp hboth with ⟨ε, hε, hball⟩
  refine ⟨Metric.ball z₀ ε, Metric.isOpen_ball, Metric.isConnected_ball hε,
    Metric.mem_ball_self hε, ?_, ?_⟩
  · exact fun z hz ↦ (hball hz).1
  · exact fun z hz ↦ (hball hz).2

/-- The ordinary scalar-equation coefficients `a = -R_d C⁻¹`. -/
def scalarEquationCoeff {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : ℂ → Row d) (z : ℂ) : Row d :=
  -(rowIter B ℓ d z ᵥ* (cyclicMatrix B ℓ z)⁻¹)

/-- The scalar-equation coefficients are invariant under a constant invertible coordinate
transport. -/
theorem scalarEquationCoeff_const_coordinate_change {d : ℕ}
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (ℓ : ℂ → Row d)
    (P Q : Matrix (Fin d) (Fin d) ℂ) (hQP : Q * P = 1) (hPQ : P * Q = 1) (z : ℂ)
    (hB : ∀ i j, ContDiffAt ℂ ∞ (fun w ↦ B w i j) z)
    (hℓ : ∀ i, ContDiffAt ℂ ∞ (fun w ↦ ℓ w i) z) :
    scalarEquationCoeff (fun w ↦ P * B w * Q) (fun w ↦ ℓ w ᵥ* Q) z =
      scalarEquationCoeff B ℓ z := by
  simp only [scalarEquationCoeff]
  rw [rowIter_const_coordinate_change B ℓ P Q hQP z hB hℓ,
    cyclicMatrix_const_coordinate_change B ℓ P Q hQP z hB hℓ,
    Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hPQ]
  rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc Q P, hQP, Matrix.one_mul]

/-- Companion matrix with superdiagonal ones and last row `-a`.  Writing the positive
dimension as `d + 1` makes the last-row decomposition canonical. -/
def companionMatrix {d : ℕ} (a : Row (d + 1)) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Fin.lastCases (-a) (fun i ↦ basisRow (d + 1) (i + 1))

/-- The trace of the companion matrix is its unique nonzero diagonal coefficient. -/
theorem trace_companionMatrix {d : ℕ} (a : Row (d + 1)) :
    Matrix.trace (companionMatrix a) = -a (Fin.last d) := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [companionMatrix, Fin.lastCases_last, Fin.lastCases_castSucc, basisRow]
  simp

/-- The matrix whose rows are the successors `R₁, ..., R_d`. -/
def successorMatrix {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : ℂ → Row d) (z : ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i ↦ rowIter B ℓ (i + 1) z

/-- Differentiation of the cyclic matrix, component by component. -/
def cyclicMatrixDeriv {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : ℂ → Row d) (z : ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j ↦ deriv (fun w ↦ cyclicMatrix B ℓ w i j) z

/-- The recursive definition of the cyclic rows in matrix form. -/
theorem cyclicMatrixDeriv_add_mul {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : ℂ → Row d) (z : ℂ) :
    cyclicMatrixDeriv B ℓ z + cyclicMatrix B ℓ z * B z = successorMatrix B ℓ z := by
  ext i j
  simp [cyclicMatrixDeriv, cyclicMatrix, successorMatrix, rowIter, nextRow,
    Matrix.vecMul, dotProduct, Matrix.mul_apply]

/-- Multiplication by the companion matrix produces precisely the successor rows wherever
the cyclic matrix is nonsingular. -/
theorem companionMatrix_mul_cyclicMatrix {d : ℕ}
    (B : ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (ℓ : ℂ → Row (d + 1)) (z : ℂ)
    (hdet : (cyclicMatrix B ℓ z).det ≠ 0) :
    companionMatrix (scalarEquationCoeff B ℓ z) * cyclicMatrix B ℓ z =
      successorMatrix B ℓ z := by
  classical
  let C := cyclicMatrix B ℓ z
  have hunit : IsUnit C.det := isUnit_iff_ne_zero.mpr hdet
  ext i j
  induction i using Fin.lastCases with
  | last =>
      simp only [companionMatrix, successorMatrix, Matrix.mul_apply, Fin.lastCases_last]
      change (-scalarEquationCoeff B ℓ z ᵥ* C) j = rowIter B ℓ (d + 1) z j
      rw [scalarEquationCoeff, neg_neg, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul C hunit]
      simp [Matrix.vecMul, dotProduct, Matrix.one_apply]
  | cast i =>
      simp only [companionMatrix, successorMatrix, Matrix.mul_apply, Fin.lastCases_castSucc]
      change (basisRow (d + 1) (i + 1) ᵥ* C) j = rowIter B ℓ (i + 1) z j
      have hrow : basisRow (d + 1) (i + 1) = Pi.single i.succ 1 := by
        funext k
        simp [basisRow, Pi.single_apply, Fin.ext_iff]
      rw [hrow, Matrix.single_one_vecMul]
      rfl

/-- Exact companion gauge identity `C′ + C B = A_companion C`. -/
theorem cyclicMatrix_gauge_identity {d : ℕ}
    (B : ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (ℓ : ℂ → Row (d + 1)) (z : ℂ)
    (hdet : (cyclicMatrix B ℓ z).det ≠ 0) :
    cyclicMatrixDeriv B ℓ z + cyclicMatrix B ℓ z * B z =
      companionMatrix (scalarEquationCoeff B ℓ z) * cyclicMatrix B ℓ z := by
  rw [cyclicMatrixDeriv_add_mul, companionMatrix_mul_cyclicMatrix B ℓ z hdet]

/-- Trace form of the companion gauge identity.  This is the algebraic core of Abel's
identity; the only remaining analytic input is Jacobi's formula for the derivative of a
determinant. -/
theorem cyclicMatrix_logarithmicTrace_identity {d : ℕ}
    (B : ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (ℓ : ℂ → Row (d + 1)) (z : ℂ)
    (hdet : (cyclicMatrix B ℓ z).det ≠ 0) :
    Matrix.trace (cyclicMatrixDeriv B ℓ z * (cyclicMatrix B ℓ z)⁻¹) +
        Matrix.trace (B z) =
      -(scalarEquationCoeff B ℓ z) (Fin.last d) := by
  let C := cyclicMatrix B ℓ z
  let C' := cyclicMatrixDeriv B ℓ z
  let A := companionMatrix (scalarEquationCoeff B ℓ z)
  have hunit : IsUnit C.det := isUnit_iff_ne_zero.mpr hdet
  have hgauge : C' + C * B z = A * C := by
    exact cyclicMatrix_gauge_identity B ℓ z hdet
  have hright : C' * C⁻¹ + C * B z * C⁻¹ = A := by
    calc
      C' * C⁻¹ + C * B z * C⁻¹ = (C' + C * B z) * C⁻¹ := by
        rw [Matrix.add_mul]
      _ = A * C * C⁻¹ := by rw [hgauge]
      _ = A := Matrix.mul_nonsing_inv_cancel_right (A := C) A hunit
  have htrace := congrArg Matrix.trace hright
  rw [Matrix.trace_add, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul C hunit,
    Matrix.one_mul, trace_companionMatrix] at htrace
  exact htrace

/-- Exact Abel identity for the cyclic gauge. -/
theorem cyclicMatrix_abel_identity {d : ℕ}
    (B : ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (ℓ : ℂ → Row (d + 1)) (z : ℂ)
    (hB : ∀ i j, ContDiffAt ℂ ∞ (fun w ↦ B w i j) z)
    (hℓ : ∀ i, ContDiffAt ℂ ∞ (fun w ↦ ℓ w i) z)
    (hdet : (cyclicMatrix B ℓ z).det ≠ 0) :
    Matrix.trace (B z) =
      -deriv (fun w ↦ (cyclicMatrix B ℓ w).det) z / (cyclicMatrix B ℓ z).det -
        (scalarEquationCoeff B ℓ z) (Fin.last d) := by
  have hdiff : ∀ i j, DifferentiableAt ℂ (fun w ↦ cyclicMatrix B ℓ w i j) z := by
    intro i j
    exact (rowIter_contDiffAt B ℓ z hB hℓ i j).differentiableAt (by simp)
  have hj : deriv (fun w ↦ (cyclicMatrix B ℓ w).det) z / (cyclicMatrix B ℓ z).det =
      Matrix.trace (cyclicMatrixDeriv B ℓ z * (cyclicMatrix B ℓ z)⁻¹) := by
    rw [(Matrix.hasDerivAt_det_of_entries (fun i j ↦ (hdiff i j).hasDerivAt)
      (isUnit_iff_ne_zero.mpr hdet)).deriv, Matrix.trace_mul_comm]
    field_simp
    rfl
  have ht := cyclicMatrix_logarithmicTrace_identity B ℓ z hdet
  linear_combination ht + hj

/-- The scalar function obtained by applying the chosen covector to a vector solution. -/
def scalarize {d : ℕ} (ℓ : ℂ → Row d) (X : ℂ → Fin d → ℂ) (z : ℂ) : ℂ :=
  ∑ i, ℓ z i * X z i

/-- Scalarization itself is unchanged by a constant invertible coordinate transport. -/
theorem scalarize_const_coordinate_change {d : ℕ} (ℓ : ℂ → Row d)
    (X : ℂ → Fin d → ℂ) (P Q : Matrix (Fin d) (Fin d) ℂ) (hQP : Q * P = 1)
    (z : ℂ) :
    scalarize (fun w ↦ ℓ w ᵥ* Q) (fun w ↦ (P.mulVec (X w))) z = scalarize ℓ X z := by
  change (ℓ z ᵥ* Q) ⬝ᵥ (P *ᵥ X z) = ℓ z ⬝ᵥ X z
  rw [Matrix.dotProduct_mulVec]
  change (ℓ z ᵥ* Q ᵥ* P) ⬝ᵥ X z = ℓ z ⬝ᵥ X z
  rw [Matrix.vecMul_vecMul, hQP]
  rw [Matrix.vecMul_one]

/-- Differentiating a scalarized system solution advances the cyclic row recursion once. -/
theorem deriv_scalarize {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (r : ℂ → Row d) (X : ℂ → Fin d → ℂ) (z : ℂ)
    (hr : ∀ i, DifferentiableAt ℂ (fun w ↦ r w i) z)
    (hXdiff : ∀ i, DifferentiableAt ℂ (fun w ↦ X w i) z)
    (hX : ∀ i, deriv (fun w ↦ X w i) z = ∑ k, B z i k * X z k) :
    deriv (scalarize r X) z = scalarize (nextRow B r) X z := by
  rw [show scalarize r X = fun w ↦ ∑ i, r w i * X w i by rfl]
  rw [deriv_fun_sum]
  · simp_rw [deriv_fun_mul (hr _) (hXdiff _), hX]
    simp only [scalarize, nextRow, Matrix.vecMul, dotProduct, sum_add_distrib, add_mul, sum_mul,
      mul_sum]
    rw [sum_comm]
    ring_nf
  · intro i _
    exact (hr i).mul (hXdiff i)

/-- The iterated derivatives of a scalarized solution are the scalarizations by the cyclic rows;
the system equation is needed only on an open neighborhood of the evaluation point. -/
theorem iteratedDeriv_scalarize_on {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : ℂ → Row d) (X : ℂ → Fin d → ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) V)
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun z ↦ ℓ z i) V)
    (hXdiff : ∀ z ∈ V, ∀ i, DifferentiableAt ℂ (fun w ↦ X w i) z)
    (hX : ∀ z ∈ V, ∀ i, deriv (fun w ↦ X w i) z = (B z).mulVec (X z) i)
    (n : ℕ) (z : ℂ) (hz : z ∈ V) :
    iteratedDeriv n (scalarize ℓ X) z = scalarize (rowIter B ℓ n) X z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
      rw [congrFun (iteratedDeriv_succ (n := n) (f := scalarize ℓ X)) z]
      have heq : iteratedDeriv n (scalarize ℓ X) =ᶠ[𝓝 z]
          scalarize (rowIter B ℓ n) X := by
        filter_upwards [hV.mem_nhds hz] with w hw
        exact ih w hw
      rw [heq.deriv_eq]
      exact deriv_scalarize B (rowIter B ℓ n) X z
        (fun i ↦ (((rowIter_contDiffOn B ℓ V hV hB hℓ n i) z hz).contDiffAt
          (hV.mem_nhds hz)).differentiableAt (by simp))
        (hXdiff z hz) (hX z hz)

/-- Every local system solution scalarizes to the monic scalar equation on the nonsingular open
set. -/
theorem scalarize_satisfies_equation_on {d : ℕ}
    (B : ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (ℓ : ℂ → Row (d + 1)) (X : ℂ → Fin (d + 1) → ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) V)
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun z ↦ ℓ z i) V)
    (hXdiff : ∀ z ∈ V, ∀ i, DifferentiableAt ℂ (fun w ↦ X w i) z)
    (hX : ∀ z ∈ V, ∀ i, deriv (fun w ↦ X w i) z = (B z).mulVec (X z) i)
    (z : ℂ) (hz : z ∈ V) (hdet : (cyclicMatrix B ℓ z).det ≠ 0) :
    iteratedDeriv (d + 1) (scalarize ℓ X) z +
      ∑ j, scalarEquationCoeff B ℓ z j * iteratedDeriv j (scalarize ℓ X) z = 0 := by
  let C := cyclicMatrix B ℓ z
  have hunit : IsUnit C.det := isUnit_iff_ne_zero.mpr hdet
  simp_rw [iteratedDeriv_scalarize_on B ℓ X V hV hB hℓ hXdiff hX _ z hz]
  change (∑ i, rowIter B ℓ (d + 1) z i * X z i) +
      ∑ j, scalarEquationCoeff B ℓ z j * (∑ i, C j i * X z i) = 0
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc, ← sum_mul]
  change (∑ i, rowIter B ℓ (d + 1) z i * X z i) +
      ∑ i, (scalarEquationCoeff B ℓ z ᵥ* C) i * X z i = 0
  rw [scalarEquationCoeff]
  change (∑ i, rowIter B ℓ (d + 1) z i * X z i) +
      ∑ i, (-(rowIter B ℓ (d + 1) z ᵥ* C⁻¹) ᵥ* C) i * X z i = 0
  have hneg : -(rowIter B ℓ (d + 1) z ᵥ* C⁻¹) =
      (-rowIter B ℓ (d + 1) z ᵥ* C⁻¹) := by
    funext i
    simp [Matrix.vecMul, dotProduct]
  rw [hneg, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul C hunit]
  simp [Matrix.vecMul, dotProduct, Matrix.one_apply]

/-- The jet column `(y, y', ..., y⁽ᵈ⁻¹⁾)`. -/
def scalarJet (d : ℕ) (y : ℂ → ℂ) (z : ℂ) : Fin d → ℂ :=
  fun j ↦ iteratedDeriv j y z

/-- A scalar solution jet satisfies the first-order companion system. -/
theorem scalarJet_deriv_eq_companion_mulVec {d : ℕ} (a : ℂ → Row (d + 1))
    (y : ℂ → ℂ) (z : ℂ)
    (hy : iteratedDeriv (d + 1) y z + ∑ j, a z j * iteratedDeriv j y z = 0)
    (i : Fin (d + 1)) :
    deriv (fun w ↦ scalarJet (d + 1) y w i) z =
      (companionMatrix (a z)).mulVec (scalarJet (d + 1) y z) i := by
  classical
  induction i using Fin.lastCases with
  | last =>
      simp only [scalarJet, companionMatrix, Fin.lastCases_last, Matrix.mulVec, dotProduct]
      change deriv (iteratedDeriv d y) z = ∑ i, (-a z) i * iteratedDeriv i y z
      rw [← congrFun (iteratedDeriv_succ (n := d) (f := y)) z]
      have hsolve := eq_neg_of_add_eq_zero_left hy
      simpa only [Pi.neg_apply, neg_mul, sum_neg_distrib] using hsolve
  | cast i =>
      simp only [scalarJet, companionMatrix, Fin.lastCases_castSucc, Matrix.mulVec, dotProduct]
      change deriv (iteratedDeriv i y) z =
        ∑ j, basisRow (d + 1) (i + 1) j * iteratedDeriv j y z
      rw [← congrFun (iteratedDeriv_succ (n := i) (f := y)) z]
      simp only [basisRow]
      rw [Finset.sum_eq_single ⟨i + 1, by omega⟩]
      · simp
      · intro j _ hji
        have hval : j.val ≠ i.val + 1 := fun h ↦ hji (Fin.ext h)
        simp [hval]
      · simp

/-- Reconstruction of a vector from a scalar jet wherever the cyclic matrix is invertible. -/
def reconstruct {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (ℓ : ℂ → Row d)
    (y : ℂ → ℂ) (z : ℂ) : Fin d → ℂ :=
  (cyclicMatrix B ℓ z)⁻¹.mulVec (scalarJet d y z)

/-- Reconstruction has precisely the prescribed scalar jet. -/
theorem cyclicMatrix_mulVec_reconstruct {d : ℕ}
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (ℓ : ℂ → Row d) (y : ℂ → ℂ) (z : ℂ)
    (hdet : (cyclicMatrix B ℓ z).det ≠ 0) :
    (cyclicMatrix B ℓ z).mulVec (reconstruct B ℓ y z) = scalarJet d y z := by
  have hunit : IsUnit (cyclicMatrix B ℓ z).det := isUnit_iff_ne_zero.mpr hdet
  rw [reconstruct, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit]
  simp

/-- The zeroth cyclic row shows that reconstruction recovers the original scalar function. -/
theorem scalarize_reconstruct {d : ℕ} (B : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : ℂ → Row d) (y : ℂ → ℂ) (z : ℂ) (hdet : (cyclicMatrix B ℓ z).det ≠ 0)
    (hd : 0 < d) : scalarize ℓ (reconstruct B ℓ y) z = y z := by
  have h := congrFun (cyclicMatrix_mulVec_reconstruct B ℓ y z hdet) ⟨0, hd⟩
  simpa [cyclicMatrix, scalarize, scalarJet, Matrix.mulVec, dotProduct] using h

/-- Reconstruction is differentiable at every point where the cyclic matrix is nonsingular,
provided the scalar jet has the expected regularity. -/
theorem reconstruct_differentiableAt {d : ℕ}
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (ℓ : ℂ → Row d) (y : ℂ → ℂ) (z : ℂ)
    (hB : ∀ i j, ContDiffAt ℂ ∞ (fun w ↦ B w i j) z)
    (hℓ : ∀ i, ContDiffAt ℂ ∞ (fun w ↦ ℓ w i) z)
    (hy : ∀ j : Fin d, DifferentiableAt ℂ (iteratedDeriv j y) z)
    (hdet : (cyclicMatrix B ℓ z).det ≠ 0) (i : Fin d) :
    DifferentiableAt ℂ (fun w ↦ reconstruct B ℓ y w i) z := by
  have hC : ∀ j k, ContDiffAt ℂ ∞ (fun w ↦ cyclicMatrix B ℓ w j k) z :=
    fun j k ↦ rowIter_contDiffAt B ℓ z hB hℓ j k
  have hdetDiff : DifferentiableAt ℂ (fun w ↦ (cyclicMatrix B ℓ w).det) z :=
    (ContDiffAt.matrix_det hC).differentiableAt (by simp)
  have hCinv : ∀ j k, DifferentiableAt ℂ
      (fun w ↦ (cyclicMatrix B ℓ w)⁻¹ j k) z := by
    intro j k
    rw [show (fun w ↦ (cyclicMatrix B ℓ w)⁻¹ j k) = fun w ↦
        (cyclicMatrix B ℓ w).det⁻¹ * (cyclicMatrix B ℓ w).adjugate j k by
      funext w
      simp [Matrix.inv_def, Ring.inverse_eq_inv]]
    exact (hdetDiff.inv hdet).mul
      ((ContDiffAt.matrix_adjugate hC j k).differentiableAt (by simp))
  change DifferentiableAt ℂ (fun w ↦
    ∑ j, (cyclicMatrix B ℓ w)⁻¹ i j * iteratedDeriv j y w) z
  exact DifferentiableAt.fun_sum fun j _ ↦ (hCinv i j).mul (hy j)

/-- Conversely, a regular scalar solution reconstructs to a solution of the original
first-order system wherever the cyclic matrix is nonsingular. -/
theorem reconstruct_satisfies_system {d : ℕ}
    (B : ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (ℓ : ℂ → Row (d + 1)) (y : ℂ → ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) V)
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun z ↦ ℓ z i) V)
    (hyDiff : ∀ z ∈ V, ∀ j : Fin (d + 1), DifferentiableAt ℂ (iteratedDeriv j y) z)
    (hyEq : ∀ z ∈ V, iteratedDeriv (d + 1) y z +
      ∑ j, scalarEquationCoeff B ℓ z j * iteratedDeriv j y z = 0)
    (hdet : ∀ z ∈ V, (cyclicMatrix B ℓ z).det ≠ 0)
    (z : ℂ) (hz : z ∈ V) (i : Fin (d + 1)) :
    deriv (fun w ↦ reconstruct B ℓ y w i) z =
      (B z).mulVec (reconstruct B ℓ y z) i := by
  let C : ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := cyclicMatrix B ℓ
  let X : ℂ → Fin (d + 1) → ℂ := reconstruct B ℓ y
  let Y : ℂ → Fin (d + 1) → ℂ := scalarJet (d + 1) y
  let C' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
    fun p q ↦ deriv (fun w ↦ C w p q) z
  let X' : Fin (d + 1) → ℂ := fun j ↦ deriv (fun w ↦ X w j) z
  let A := companionMatrix (scalarEquationCoeff B ℓ z)
  have hBz : ∀ p q, ContDiffAt ℂ ∞ (fun w ↦ B w p q) z :=
    fun p q ↦ (hB p q z hz).contDiffAt (hV.mem_nhds hz)
  have hℓz : ∀ p, ContDiffAt ℂ ∞ (fun w ↦ ℓ w p) z :=
    fun p ↦ (hℓ p z hz).contDiffAt (hV.mem_nhds hz)
  have hCdiff : ∀ p q, DifferentiableAt ℂ (fun w ↦ C w p q) z := fun p q ↦
    (rowIter_contDiffAt B ℓ z hBz hℓz p q).differentiableAt (by simp)
  have hXdiff : ∀ j, DifferentiableAt ℂ (fun w ↦ X w j) z := fun j ↦
    reconstruct_differentiableAt B ℓ y z hBz hℓz (hyDiff z hz) (hdet z hz) j
  have hCX : ∀ w ∈ V, (C w).mulVec (X w) = Y w := fun w hw ↦
    cyclicMatrix_mulVec_reconstruct B ℓ y w (hdet w hw)
  have hproduct (p : Fin (d + 1)) :
      deriv (fun w ↦ (C w).mulVec (X w) p) z =
        C'.mulVec (X z) p + (C z).mulVec X' p := by
    have h := hasDerivAt_mulVec_of_entries (fun p q ↦ (hCdiff p q).hasDerivAt)
      (hasDerivAt_pi.2 fun j ↦ (hXdiff j).hasDerivAt)
    exact (hasDerivAt_pi.1 h p).deriv
  have hjet (p : Fin (d + 1)) :
      deriv (fun w ↦ Y w p) z = A.mulVec (Y z) p := by
    exact scalarJet_deriv_eq_companion_mulVec
      (fun w ↦ scalarEquationCoeff B ℓ w) y z (hyEq z hz) p
  have hgauge : C' + C z * B z = A * C z := by
    change cyclicMatrixDeriv B ℓ z + cyclicMatrix B ℓ z * B z =
      companionMatrix (scalarEquationCoeff B ℓ z) * cyclicMatrix B ℓ z
    exact cyclicMatrix_gauge_identity B ℓ z (hdet z hz)
  have hgaugeVec : C'.mulVec (X z) + (C z).mulVec ((B z).mulVec (X z)) =
      A.mulVec ((C z).mulVec (X z)) := by
    have h := congrArg (fun M ↦ M.mulVec (X z)) hgauge
    simpa only [add_mulVec, Matrix.mulVec_mulVec] using h
  have hcancel : (C z).mulVec X' = (C z).mulVec ((B z).mulVec (X z)) := by
    funext p
    have hp := hproduct p
    have hfun : (fun w ↦ (C w).mulVec (X w) p) =ᶠ[𝓝 z] fun w ↦ Y w p := by
      filter_upwards [hV.mem_nhds hz] with w hw
      exact congrFun (hCX w hw) p
    rw [hfun.deriv_eq, hjet p] at hp
    have hcomp : A.mulVec (Y z) p =
        C'.mulVec (X z) p + (C z).mulVec ((B z).mulVec (X z)) p := by
      rw [← hCX z hz]
      exact congrFun hgaugeVec.symm p
    rw [hcomp] at hp
    exact add_left_cancel hp.symm
  have hunit : IsUnit (C z).det := isUnit_iff_ne_zero.mpr (hdet z hz)
  have hinv := congrArg (fun v ↦ (C z)⁻¹.mulVec v) hcancel
  simp only [Matrix.mulVec_mulVec] at hinv
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (C z) hunit, one_mul] at hinv
  simp only [one_mulVec] at hinv
  simpa [X, X'] using congrFun hinv i

/-- Reconstruction inverts scalarization where the cyclic matrix is nonsingular, requiring the
system equation only on the open set. -/
theorem reconstruct_scalarize_on {d : ℕ}
    (B : ℂ → Matrix (Fin d) (Fin d) ℂ) (ℓ : ℂ → Row d)
    (X : ℂ → Fin d → ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hB : ∀ i j, ContDiffOn ℂ ∞ (fun z ↦ B z i j) V)
    (hℓ : ∀ i, ContDiffOn ℂ ∞ (fun z ↦ ℓ z i) V)
    (hXdiff : ∀ z ∈ V, ∀ i, DifferentiableAt ℂ (fun w ↦ X w i) z)
    (hX : ∀ z ∈ V, ∀ i, deriv (fun w ↦ X w i) z = (B z).mulVec (X z) i)
    (z : ℂ) (hz : z ∈ V) (hdet : (cyclicMatrix B ℓ z).det ≠ 0) :
    reconstruct B ℓ (scalarize ℓ X) z = X z := by
  have hjet : scalarJet d (scalarize ℓ X) z =
      (cyclicMatrix B ℓ z).mulVec (X z) := by
    funext j
    rw [scalarJet, iteratedDeriv_scalarize_on B ℓ X V hV hB hℓ hXdiff hX j z hz]
    rfl
  have hunit : IsUnit (cyclicMatrix B ℓ z).det := isUnit_iff_ne_zero.mpr hdet
  rw [reconstruct, hjet, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul (cyclicMatrix B ℓ z) hunit, one_mulVec]


end TauCeti.PolynomialCyclicScalarization
