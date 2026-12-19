/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Polynomial.Roots
/-!
# Symmetric-power Serre operators
This file develops arbitrary-degree symmetric powers of a second-order Serre equation, from the
exact band recursion through the canonical operator, polarized solutions, determinant,
representation, modular coefficients, and indicial roots.
-/

public section

open Complex UpperHalfPlane Derivative
open scoped Manifold MatrixGroups
namespace ModularForm
open scoped UpperHalfPlane
noncomputable section
/-- The second-order Serre differential equation with coefficients `b₁` and `b₀`. -/
def IsSerreSecondOrderSolution (k : ℤ) (b₁ b₀ y : ℍ → ℂ) : Prop :=
  serreDerivative (k + 2) (serreDerivative k y) + b₁ * serreDerivative k y + b₀ * y = 0
/-- The `j`-th monomial in the degree-`n` symmetric power of `(y, ∂ₖy)`. -/
@[expose]
def symmetricPowerMonomial (n : ℕ) (k : ℤ) (y : ℍ → ℂ) (j : ℕ) : ℍ → ℂ :=
  y ^ (n - j) * serreDerivative k y ^ j
private theorem serreDerivative_pow (r : ℕ) (k : ℂ) {f : ℍ → ℂ} (hf : MDiff f) :
    serreDerivative (r * k) (f ^ r) =
      fun z ↦ (r : ℂ) * f z ^ (r - 1) * serreDerivative k f z := by
  induction r with
  | zero =>
      rw [show f ^ 0 = fun _ ↦ (1 : ℂ) by ext; simp, serreDerivative_eq,
        normalizedDerivOfComplex_const]
      ext z
      simp
  | succ r ih =>
      rw [pow_succ, show ((r + 1 : ℕ) : ℂ) * k = (r : ℂ) * k + k by push_cast; ring]
      rw [serreDerivative_mul _ _ (hf.pow r) hf, ih]
      ext z
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Nat.succ_sub_one,
        serreDerivative_apply]
      cases r with
      | zero => simp
      | succ r =>
          simp only [Nat.succ_sub_one, pow_succ]
          push_cast
          ring
/-- Every symmetric-power monomial is holomorphic when the original solution is. -/
theorem symmetricPowerMonomial_mdifferentiable {n j : ℕ} {k : ℤ} {y : ℍ → ℂ}
    (hy : MDiff y) : MDiff (symmetricPowerMonomial n k y j) := by
  exact (hy.pow (n - j)).mul ((serreDerivative_mdifferentiable k hy).pow j)
/-- The exact three-band recursion. The factors `n - j` and `j` make the boundary terms vanish
at `j = n` and `j = 0`, respectively. -/
theorem serreDerivative_symmetricPowerMonomial {n j : ℕ} {k : ℤ} {b₁ b₀ y : ℍ → ℂ}
    (hjn : j ≤ n) (hy : MDiff y) (hsol : IsSerreSecondOrderSolution k b₁ b₀ y) :
    serreDerivative ((n : ℂ) * k + 2 * j) (symmetricPowerMonomial n k y j) =
      fun z ↦ ((n - j : ℕ) : ℂ) * symmetricPowerMonomial n k y (j + 1) z -
        (j : ℂ) * b₁ z * symmetricPowerMonomial n k y j z -
          (j : ℂ) * b₀ z * symmetricPowerMonomial n k y (j - 1) z := by
  have hdy : MDiff (serreDerivative k y) := serreDerivative_mdifferentiable k hy
  have hw : ((n - j : ℕ) : ℂ) * k + (j : ℂ) * (k + 2) = (n : ℂ) * k + 2 * j := by
    rw [Nat.cast_sub hjn]
    ring
  rw [← hw, symmetricPowerMonomial, serreDerivative_mul _ _ (hy.pow (n - j)) (hdy.pow j)]
  rw [serreDerivative_pow (n - j) k hy, serreDerivative_pow j (k + 2) hdy]
  have hsol' : serreDerivative (k + 2) (serreDerivative k y) =
      -(b₁ * serreDerivative k y) - b₀ * y := by
    ext z
    have hz := congrFun hsol z
    simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at hz
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]
    linear_combination hz
  rw [hsol']
  ext z
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.pow_apply,
    symmetricPowerMonomial]
  by_cases hj : j = 0
  · subst j
    simp
    ring
  · have hjpos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    by_cases hjn' : j = n
    · subst n
      have he : j - (j - 1) = 1 := by omega
      have hv : serreDerivative k y z ^ j =
          serreDerivative k y z ^ (j - 1) * serreDerivative k y z := by
        calc
          _ = serreDerivative k y z ^ ((j - 1) + 1) := by congr 1; omega
          _ = _ := pow_succ _ _
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_zero, he, pow_one]
      rw [hv]
      push_cast
      ring
    · have hjlt : j < n := lt_of_le_of_ne hjn hjn'
      have he₁ : n - j - 1 = n - (j + 1) := by omega
      have he₂ : n - (j - 1) = n - j + 1 := by omega
      have hv : serreDerivative k y z ^ j =
          serreDerivative k y z ^ (j - 1) * serreDerivative k y z := by
        calc
          _ = serreDerivative k y z ^ ((j - 1) + 1) := by congr 1; omega
          _ = _ := pow_succ _ _
      have hv' : serreDerivative k y z ^ (j + 1) =
          serreDerivative k y z ^ j * serreDerivative k y z := pow_succ _ _
      have hy' : y z ^ (n - (j - 1)) = y z ^ (n - j) * y z := by
        rw [he₂, pow_succ]
      rw [he₁, hv', hv, hy']
      ring_nf
/-- The changing-weight Serre iterate, whose `r`-th term has weight `k + 2r`. -/
@[expose]
def serreDerivativeIterate (k : ℂ) : ℕ → (ℍ → ℂ) → (ℍ → ℂ)
  | 0, f => f
  | r + 1, f => serreDerivative (k + 2 * r) (serreDerivativeIterate k r f)
@[simp]
theorem serreDerivativeIterate_zero (k : ℂ) (f : ℍ → ℂ) :
    serreDerivativeIterate k 0 f = f := rfl
theorem serreDerivativeIterate_succ (k : ℂ) (r : ℕ) (f : ℍ → ℂ) :
    serreDerivativeIterate k (r + 1) f =
      serreDerivative (k + 2 * r) (serreDerivativeIterate k r f) := rfl
/-- Changing-weight Serre iteration preserves holomorphy. -/
theorem serreDerivativeIterate_mdifferentiable {k : ℂ} {f : ℍ → ℂ} (hf : MDiff f) (r : ℕ) :
    MDiff (serreDerivativeIterate k r f) := by
  induction r with
  | zero => exact hf
  | succ r ih => exact serreDerivative_mdifferentiable _ ih
/-- Coefficients of a changing-weight scalar Serre operator of order `s`. -/
abbrev ChangingSerreOperator (s : ℕ) := Fin (s + 1) → (ℍ → ℂ)
/-- Evaluation of a changing-weight scalar Serre operator. -/
@[expose]
def ChangingSerreOperator.apply {s : ℕ} (L : ChangingSerreOperator s) (k : ℂ)
    (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ l : Fin (s + 1), L l * serreDerivativeIterate k l f
/-- A changing-weight operator is monic when its top coefficient is identically one. -/
def ChangingSerreOperator.IsMonic {s : ℕ} (L : ChangingSerreOperator s) : Prop :=
  L ⟨s, Nat.lt_add_one s⟩ = 1
/--
The universal coefficient array obtained by repeatedly applying the symmetric-power three-band
recursion. Its `(r,j)` entry is the coefficient of the monomial `m_j` after `r` derivatives.
-/
@[expose]
def symmetricPowerRecursionCoeff (n : ℕ) (b₁ b₀ : ℍ → ℂ) : ℕ → ℕ → (ℍ → ℂ)
  | 0, j => if j = 0 then 1 else 0
  | r + 1, j =>
      serreDerivative (2 * ((r : ℤ) - j)) (symmetricPowerRecursionCoeff n b₁ b₀ r j) +
        (if 0 < j then
          ((n - (j - 1) : ℕ) : ℂ) • symmetricPowerRecursionCoeff n b₁ b₀ r (j - 1)
        else 0) -
        (j : ℂ) • (b₁ * symmetricPowerRecursionCoeff n b₁ b₀ r j) -
        (j + 1 : ℂ) • (b₀ * symmetricPowerRecursionCoeff n b₁ b₀ r (j + 1))
@[simp]
theorem symmetricPowerRecursionCoeff_zero_zero (n : ℕ) (b₁ b₀ : ℍ → ℂ) :
    symmetricPowerRecursionCoeff n b₁ b₀ 0 0 = 1 := by
  simp [symmetricPowerRecursionCoeff]
@[simp]
theorem symmetricPowerRecursionCoeff_zero_succ (n j : ℕ) (b₁ b₀ : ℍ → ℂ) :
    symmetricPowerRecursionCoeff n b₁ b₀ 0 (j + 1) = 0 := by
  simp [symmetricPowerRecursionCoeff]
/-- Every weighted Serre derivative sends the zero function to zero. -/
theorem serreDerivative_zero (k : ℂ) : serreDerivative k (0 : ℍ → ℂ) = 0 := by
  rw [show (0 : ℍ → ℂ) = fun _ ↦ (0 : ℂ) by rfl, serreDerivative_eq,
    normalizedDerivOfComplex_const]
  ext z
  simp
private theorem serreDerivative_zero_const : serreDerivative 0 (1 : ℍ → ℂ) = 0 := by
  rw [show (1 : ℍ → ℂ) = fun _ ↦ (1 : ℂ) by rfl, serreDerivative_eq,
    normalizedDerivOfComplex_const]
  ext z
  simp
private theorem normalizedDerivOfComplex_zero : D (0 : ℍ → ℂ) = 0 := by
  change D (fun _ : ℍ ↦ (0 : ℂ)) = 0
  exact normalizedDerivOfComplex_const 0
private theorem normalizedDerivOfComplex_one : D (1 : ℍ → ℂ) = 0 := by
  change D (fun _ : ℍ ↦ (1 : ℂ)) = 0
  exact normalizedDerivOfComplex_const 1
private theorem normalizedDerivOfComplex_two : D (2 : ℍ → ℂ) = 0 := by
  change D (fun _ : ℍ ↦ (2 : ℂ)) = 0
  exact normalizedDerivOfComplex_const 2
private theorem normalizedDerivOfComplex_zero_add_one :
    D ((fun _ : ℍ ↦ (0 : ℂ)) + 1) = 0 := by
  rw [show (fun _ : ℍ ↦ (0 : ℂ)) + 1 = (1 : ℍ → ℂ) by ext; simp,
    normalizedDerivOfComplex_one]
/-- Every universal recursion coefficient is holomorphic when `b₁` and `b₀` are. -/
theorem symmetricPowerRecursionCoeff_mdifferentiable {n r j : ℕ} {b₁ b₀ : ℍ → ℂ}
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) :
    MDiff (symmetricPowerRecursionCoeff n b₁ b₀ r j) := by
  induction r generalizing j with
  | zero =>
      simp only [symmetricPowerRecursionCoeff]
      split
      · exact mdifferentiable_const
      · exact mdifferentiable_const
  | succ r ih =>
      rw [symmetricPowerRecursionCoeff]
      apply MDifferentiable.sub
      · apply MDifferentiable.sub
        · apply MDifferentiable.add
          · exact serreDerivative_mdifferentiable _ (ih (j := j))
          · split
            · exact MDifferentiable.const_smul _ (ih (j := j - 1))
            · exact mdifferentiable_const
        · exact MDifferentiable.const_smul _ (hb₁.mul (ih (j := j)))
      · exact MDifferentiable.const_smul _ (hb₀.mul (ih (j := j + 1)))
/-- A function is a weak modular coefficient when it is represented by a modular form; this
bundles holomorphy, the stated weight, and bounded (hence weak) growth at every cusp. -/
@[expose]
def IsWeakModularCoefficient (Γ : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)
    (f : ℍ → ℂ) : Prop := ∃ F : ModularForm Γ k, (F : ℍ → ℂ) = f
/-- Every universal recursion coefficient has its predicted modular weight and weak cusp growth. -/
theorem symmetricPowerRecursionCoeff_isWeakModularCoefficient
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (hΓ : Γ ≤ 𝒮ℒ)
    (n r j : ℕ) {b₁ b₀ : ℍ → ℂ}
    (hb₁ : IsWeakModularCoefficient Γ 2 b₁)
    (hb₀ : IsWeakModularCoefficient Γ 4 b₀) :
    IsWeakModularCoefficient Γ (2 * ((r : ℤ) - j))
      (symmetricPowerRecursionCoeff n b₁ b₀ r j) := by
  obtain ⟨B₁, rfl⟩ := hb₁
  obtain ⟨B₀, rfl⟩ := hb₀
  induction r generalizing j with
  | zero =>
      rcases j with _ | j
      · exact ⟨ModularForm.const 1, by simp [symmetricPowerRecursionCoeff]⟩
      · exact ⟨0, by simp [symmetricPowerRecursionCoeff]⟩
  | succ r ih =>
      obtain ⟨C, hC⟩ := ih j
      obtain ⟨Cprev, hCprev⟩ := ih (j - 1)
      obtain ⟨Cnext, hCnext⟩ := ih (j + 1)
      let d : ModularForm Γ (2 * (((r + 1 : ℕ) : ℤ) - j)) :=
        ModularForm.mcast (by push_cast; ring)
          (serreDerivativeMF (2 * ((r : ℤ) - j)) C hΓ)
      let p : ModularForm Γ (2 * (((r + 1 : ℕ) : ℤ) - j)) :=
        if hj : 0 < j then ModularForm.mcast (by
          rw [Int.ofNat_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hj))]
          push_cast
          ring)
          (((n - (j - 1) : ℕ) : ℂ) • Cprev) else 0
      let q : ModularForm Γ (2 * (((r + 1 : ℕ) : ℤ) - j)) :=
        ModularForm.mcast (by push_cast; ring) ((j : ℂ) • B₁.mul C)
      let s : ModularForm Γ (2 * (((r + 1 : ℕ) : ℤ) - j)) :=
        ModularForm.mcast (by push_cast; ring)
          ((j + 1 : ℂ) • B₀.mul Cnext)
      refine ⟨d + p - q - s, ?_⟩
      ext z
      by_cases hj : 0 < j
      · simp [d, p, q, s, hj, hC, hCprev, hCnext, symmetricPowerRecursionCoeff]
      · simp [d, p, q, s, hj, hC, hCnext, symmetricPowerRecursionCoeff]
/-- The coefficient array is lower triangular: no `m_j` occurs before the `j`-th iterate. -/
theorem symmetricPowerRecursionCoeff_eq_zero_of_lt {n r j : ℕ} {b₁ b₀ : ℍ → ℂ}
    (hrj : r < j) : symmetricPowerRecursionCoeff n b₁ b₀ r j = 0 := by
  induction r generalizing j with
  | zero =>
      have hj : j ≠ 0 := by omega
      simp [symmetricPowerRecursionCoeff, hj]
  | succ r ih =>
      have hj : 0 < j := by omega
      have hrj' : r < j := by omega
      have hrjprev : r < j - 1 := by omega
      have hrjnext : r < j + 1 := by omega
      rw [symmetricPowerRecursionCoeff, ih hrj', ih hrjprev, ih hrjnext]
      rw [serreDerivative_zero]
      simp [hj]
/-- The diagonal recursion coefficient is the descending factorial `n(n-1)…(n-r+1)`. -/
theorem symmetricPowerRecursionCoeff_diagonal {n r : ℕ} {b₁ b₀ : ℍ → ℂ} (hrn : r ≤ n) :
    symmetricPowerRecursionCoeff n b₁ b₀ r r = fun _ ↦ (n.descFactorial r : ℂ) := by
  induction r with
  | zero =>
      ext z
      simp [symmetricPowerRecursionCoeff]
  | succ r ih =>
      have hrn' : r ≤ n := le_trans (Nat.le_succ r) hrn
      have hz₁ : symmetricPowerRecursionCoeff n b₁ b₀ r (r + 1) = 0 :=
        symmetricPowerRecursionCoeff_eq_zero_of_lt (Nat.lt_succ_self r)
      have hz₂ : symmetricPowerRecursionCoeff n b₁ b₀ r (r + 1 + 1) = 0 :=
        symmetricPowerRecursionCoeff_eq_zero_of_lt (by omega)
      rw [symmetricPowerRecursionCoeff, hz₁, hz₂, show r + 1 - 1 = r by omega, ih hrn']
      rw [serreDerivative_zero]
      ext z
      simp [Nat.descFactorial_succ]
/-- The finite triangular coefficient matrix of the first `n + 1` symmetric-power iterates. -/
def symmetricPowerRecursionMatrix (n : ℕ) (b₁ b₀ : ℍ → ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (ℍ → ℂ) :=
  fun r j ↦ symmetricPowerRecursionCoeff n b₁ b₀ r j
/-- The recursion matrix is lower triangular. -/
theorem symmetricPowerRecursionMatrix_isLowerTriangular (n : ℕ) (b₁ b₀ : ℍ → ℂ) :
    (symmetricPowerRecursionMatrix n b₁ b₀).IsLowerTriangular := by
  intro i j hij
  exact symmetricPowerRecursionCoeff_eq_zero_of_lt (by simpa using hij)
/-- Exact determinant of the triangular recursion matrix. -/
theorem symmetricPowerRecursionMatrix_det (n : ℕ) (b₁ b₀ : ℍ → ℂ) :
    (symmetricPowerRecursionMatrix n b₁ b₀).det =
      fun _ ↦ ∏ r : Fin (n + 1), (n.descFactorial r : ℂ) := by
  rw [Matrix.det_of_isLowerTriangular _
    (symmetricPowerRecursionMatrix_isLowerTriangular n b₁ b₀)]
  ext z
  simp only [symmetricPowerRecursionMatrix, Finset.prod_apply]
  apply Finset.prod_congr rfl
  intro r _
  simpa using congrFun
    (symmetricPowerRecursionCoeff_diagonal (Nat.lt_succ_iff.mp r.isLt)) z
/-- The determinant is a unit, so triangular elimination is canonical over holomorphic functions. -/
theorem symmetricPowerRecursionMatrix_isUnit_det (n : ℕ) (b₁ b₀ : ℍ → ℂ) :
    IsUnit (symmetricPowerRecursionMatrix n b₁ b₀).det := by
  rw [symmetricPowerRecursionMatrix_det]
  apply Pi.isUnit_iff.mpr
  intro _
  apply isUnit_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro r _
  exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.lt_succ_iff.mp r.isLt)).ne'
/-- The unique lower-order coefficients eliminating the `(n + 1)`-st recursion row. -/
def symmetricPowerEliminationCoeff (n : ℕ) (b₁ b₀ : ℍ → ℂ) :
    Fin (n + 1) → (ℍ → ℂ) :=
  -Matrix.mulVec ((symmetricPowerRecursionMatrix n b₁ b₀).transpose)⁻¹
    (fun j ↦ symmetricPowerRecursionCoeff n b₁ b₀ (n + 1) j)
/-- The elimination coefficients solve the canonical transposed triangular system. -/
theorem symmetricPowerRecursionMatrix_transpose_mulVec_elimination (n : ℕ)
    (b₁ b₀ : ℍ → ℂ) :
    Matrix.mulVec (symmetricPowerRecursionMatrix n b₁ b₀).transpose
      (symmetricPowerEliminationCoeff n b₁ b₀) =
        -(fun j : Fin (n + 1) ↦ symmetricPowerRecursionCoeff n b₁ b₀ (n + 1) j) := by
  let A := symmetricPowerRecursionMatrix n b₁ b₀
  have hdet : IsUnit A.transpose.det :=
    Matrix.isUnit_det_transpose A (symmetricPowerRecursionMatrix_isUnit_det n b₁ b₀)
  rw [symmetricPowerEliminationCoeff, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
/-- Row-wise form of the canonical elimination identity. -/
theorem symmetricPowerEliminationCoeff_row (n : ℕ) (b₁ b₀ : ℍ → ℂ)
    (j : Fin (n + 1)) :
    (∑ r : Fin (n + 1), symmetricPowerEliminationCoeff n b₁ b₀ r *
      symmetricPowerRecursionCoeff n b₁ b₀ r j) +
        symmetricPowerRecursionCoeff n b₁ b₀ (n + 1) j = 0 := by
  have h := congrFun (symmetricPowerRecursionMatrix_transpose_mulVec_elimination n b₁ b₀) j
  have hsum : (∑ r : Fin (n + 1), symmetricPowerEliminationCoeff n b₁ b₀ r *
      symmetricPowerRecursionCoeff n b₁ b₀ r j) =
        -symmetricPowerRecursionCoeff n b₁ b₀ (n + 1) j := by
    simpa [Matrix.mulVec, dotProduct, symmetricPowerRecursionMatrix, mul_comm] using h
  rw [hsum, neg_add_cancel]

/-- The canonical elimination coefficients are holomorphic whenever the two original
second-order coefficients are holomorphic. -/
theorem symmetricPowerEliminationCoeff_mdifferentiable
    {n : ℕ} {b₁ b₀ : ℍ → ℂ} (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (l : Fin (n + 1)) : MDiff (symmetricPowerEliminationCoeff n b₁ b₀ l) := by
  classical
  have solve (i : Fin (n + 1))
      (higher : ∀ r : Fin (n + 1), i < r →
        MDiff (symmetricPowerEliminationCoeff n b₁ b₀ r)) :
      MDiff (symmetricPowerEliminationCoeff n b₁ b₀ i) := by
    have htop : MDiff (symmetricPowerRecursionCoeff n b₁ b₀ (n + 1) i) :=
      symmetricPowerRecursionCoeff_mdifferentiable hb₁ hb₀
    have hterm (r : Fin (n + 1)) (hri : r ≠ i) :
        MDiff (symmetricPowerEliminationCoeff n b₁ b₀ r *
          symmetricPowerRecursionCoeff n b₁ b₀ r i) := by
      by_cases hrlt : r < i
      · rw [symmetricPowerRecursionCoeff_eq_zero_of_lt hrlt]
        rw [show symmetricPowerEliminationCoeff n b₁ b₀ r * (0 : ℍ → ℂ) =
          (fun _ ↦ (0 : ℂ)) by ext; simp]
        exact mdifferentiable_const
      · have hilt : i < r := lt_of_le_of_ne (le_of_not_gt hrlt) hri.symm
        exact (higher r hilt).mul
          (symmetricPowerRecursionCoeff_mdifferentiable hb₁ hb₀)
    have htail : MDiff (∑ r ∈ Finset.univ.erase i,
        symmetricPowerEliminationCoeff n b₁ b₀ r *
          symmetricPowerRecursionCoeff n b₁ b₀ r i) :=
      MDifferentiable.sum fun r hr ↦ hterm r (Finset.ne_of_mem_erase hr)
    have hfac : (n.descFactorial (i : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.lt_succ_iff.mp i.isLt)).ne'
    have heq : symmetricPowerEliminationCoeff n b₁ b₀ i =
        (-((n.descFactorial (i : ℕ) : ℂ)⁻¹) •
          (symmetricPowerRecursionCoeff n b₁ b₀ (n + 1) i +
            ∑ r ∈ Finset.univ.erase i,
              symmetricPowerEliminationCoeff n b₁ b₀ r *
                symmetricPowerRecursionCoeff n b₁ b₀ r i)) := by
      funext z
      have hrow := symmetricPowerEliminationCoeff_row n b₁ b₀ i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
      rw [symmetricPowerRecursionCoeff_diagonal (Nat.lt_succ_iff.mp i.isLt)] at hrow
      have hrowz := congrFun hrow z
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply] at hrowz ⊢
      simp only [Pi.zero_apply] at hrowz
      field_simp [hfac]
      ring_nf at hrowz ⊢
      linear_combination hrowz
    rw [heq]
    exact MDifferentiable.const_smul _ (htop.add htail)
  generalize hd : n - (l : ℕ) = d
  induction d using Nat.strong_induction_on generalizing l with
  | ind d ih =>
      apply solve l
      intro r hlr
      apply ih (n - (r : ℕ))
      · omega
      · rfl
/-- Every lower-order coefficient of the canonical operator has weight `2(n + 1 - l)` and weak
growth at every cusp. -/
theorem symmetricPowerEliminationCoeff_isWeakModularCoefficient
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (hΓ : Γ ≤ 𝒮ℒ)
    (n : ℕ) {b₁ b₀ : ℍ → ℂ}
    (hb₁ : IsWeakModularCoefficient Γ 2 b₁)
    (hb₀ : IsWeakModularCoefficient Γ 4 b₀) (l : Fin (n + 1)) :
    IsWeakModularCoefficient Γ (2 * (((n + 1 : ℕ) : ℤ) - l))
      (symmetricPowerEliminationCoeff n b₁ b₀ l) := by
  classical
  have solve (i : Fin (n + 1))
      (higher : ∀ r : Fin (n + 1), i < r →
        IsWeakModularCoefficient Γ (2 * (((n + 1 : ℕ) : ℤ) - r))
          (symmetricPowerEliminationCoeff n b₁ b₀ r)) :
      IsWeakModularCoefficient Γ (2 * (((n + 1 : ℕ) : ℤ) - i))
        (symmetricPowerEliminationCoeff n b₁ b₀ i) := by
    obtain ⟨top, htop⟩ :=
      symmetricPowerRecursionCoeff_isWeakModularCoefficient hΓ n (n + 1) i hb₁ hb₀
    let eForm (r : Fin (n + 1)) (hir : i < r) := Classical.choose (higher r hir)
    have heForm (r : Fin (n + 1)) (hir : i < r) :
        (eForm r hir : ℍ → ℂ) = symmetricPowerEliminationCoeff n b₁ b₀ r :=
      Classical.choose_spec (higher r hir)
    let cForm (r : Fin (n + 1)) := Classical.choose
      (symmetricPowerRecursionCoeff_isWeakModularCoefficient hΓ n r i hb₁ hb₀)
    have hcForm (r : Fin (n + 1)) :
        (cForm r : ℍ → ℂ) = symmetricPowerRecursionCoeff n b₁ b₀ r i :=
      Classical.choose_spec
        (symmetricPowerRecursionCoeff_isWeakModularCoefficient hΓ n r i hb₁ hb₀)
    let term (r : Fin (n + 1)) : ModularForm Γ (2 * (((n + 1 : ℕ) : ℤ) - i)) :=
      if _hri : r < i then 0 else if hir : i < r then
        ModularForm.mcast (by push_cast; ring) ((eForm r hir).mul (cForm r)) else 0
    let tail : ModularForm Γ (2 * (((n + 1 : ℕ) : ℤ) - i)) :=
      ∑ r ∈ Finset.univ.erase i, term r
    refine ⟨(-((n.descFactorial (i : ℕ) : ℂ)⁻¹)) • (top + tail), ?_⟩
    funext z
    have hterm (r : Fin (n + 1)) (hri : r ≠ i) :
        term r z = symmetricPowerEliminationCoeff n b₁ b₀ r z *
          symmetricPowerRecursionCoeff n b₁ b₀ r i z := by
      by_cases hrlt : r < i
      · rw [symmetricPowerRecursionCoeff_eq_zero_of_lt hrlt]
        simp [term, hrlt]
      · have hilt : i < r := lt_of_le_of_ne (le_of_not_gt hrlt) hri.symm
        simp [term, hrlt, hilt, heForm, hcForm]
    have htail : tail z = ∑ r ∈ Finset.univ.erase i,
        symmetricPowerEliminationCoeff n b₁ b₀ r z *
          symmetricPowerRecursionCoeff n b₁ b₀ r i z := by
      simp only [tail, FunLike.coe_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro r hr
      exact hterm r (Finset.ne_of_mem_erase hr)
    have hrow := symmetricPowerEliminationCoeff_row n b₁ b₀ i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
    rw [symmetricPowerRecursionCoeff_diagonal (Nat.lt_succ_iff.mp i.isLt)] at hrow
    have hrowz := congrFun hrow z
    simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply, Finset.sum_apply] at hrowz
    change -((n.descFactorial (i : ℕ) : ℂ)⁻¹) * (top z + tail z) = _
    rw [congrFun htop z, htail]
    have hfac : (n.descFactorial (i : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.lt_succ_iff.mp i.isLt)).ne'
    field_simp [hfac]
    ring_nf at hrowz ⊢
    linear_combination -hrowz
  generalize hd : n - (l : ℕ) = d
  induction d using Nat.strong_induction_on generalizing l with
  | ind d ih =>
      apply solve l
      intro r hlr
      apply ih (n - (r : ℕ))
      · omega
      · rfl
/-- The canonical monic order-`n + 1` changing-weight symmetric-power operator. -/
@[expose]
def canonicalSymmetricPowerOperator (n : ℕ) (b₁ b₀ : ℍ → ℂ) :
    ChangingSerreOperator (n + 1) :=
  fun l ↦ if h : l < n + 1 then symmetricPowerEliminationCoeff n b₁ b₀ ⟨l, h⟩ else 1
/-- The canonical symmetric-power operator is monic. -/
theorem canonicalSymmetricPowerOperator_isMonic (n : ℕ) (b₁ b₀ : ℍ → ℂ) :
    (canonicalSymmetricPowerOperator n b₁ b₀).IsMonic := by
  simp [ChangingSerreOperator.IsMonic, canonicalSymmetricPowerOperator]

/-- Every coefficient of the canonical operator is holomorphic when `b₁` and `b₀` are. -/
theorem canonicalSymmetricPowerOperator_mdifferentiable
    {n : ℕ} {b₁ b₀ : ℍ → ℂ} (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (l : Fin (n + 2)) : MDiff (canonicalSymmetricPowerOperator n b₁ b₀ l) := by
  by_cases hl : (l : ℕ) < n + 1
  · simpa [canonicalSymmetricPowerOperator, hl] using
      symmetricPowerEliminationCoeff_mdifferentiable hb₁ hb₀ ⟨l, hl⟩
  · simp only [canonicalSymmetricPowerOperator, hl, ↓reduceDIte]
    exact mdifferentiable_const
/-- Every coefficient of the full monic operator has the prescribed weight and weak cusp growth. -/
theorem canonicalSymmetricPowerOperator_isWeakModularCoefficient
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (hΓ : Γ ≤ 𝒮ℒ)
    (n : ℕ) {b₁ b₀ : ℍ → ℂ}
    (hb₁ : IsWeakModularCoefficient Γ 2 b₁)
    (hb₀ : IsWeakModularCoefficient Γ 4 b₀) (l : Fin (n + 2)) :
    IsWeakModularCoefficient Γ (2 * (((n + 1 : ℕ) : ℤ) - l))
      (canonicalSymmetricPowerOperator n b₁ b₀ l) := by
  by_cases hl : (l : ℕ) < n + 1
  · simpa [canonicalSymmetricPowerOperator, hl] using
      symmetricPowerEliminationCoeff_isWeakModularCoefficient hΓ n hb₁ hb₀ ⟨l, hl⟩
  · have hl' : (l : ℕ) = n + 1 := by omega
    refine ⟨ModularForm.mcast (by rw [hl']; push_cast; ring) (ModularForm.const 1), ?_⟩
    ext z
    simp [canonicalSymmetricPowerOperator, hl]

private theorem serreDerivative_finset_sum {ι : Type*} (s : Finset ι) (k : ℂ)
    (f : ι → ℍ → ℂ) (hf : ∀ i ∈ s, MDiff (f i)) :
    serreDerivative k (∑ i ∈ s, f i) = ∑ i ∈ s, serreDerivative k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using serreDerivative_zero k
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, serreDerivative_add k (hf a (by simp))]
      · rw [Finset.sum_insert ha, ih]
        intro i hi
        exact hf i (by simp [hi])
      · exact MDifferentiable.sum fun i hi ↦ hf i (by simp [hi])
/-- The finite monomial expansion encoded by the universal recursion coefficients. -/
@[expose]
def symmetricPowerExpansion (n r : ℕ) (k : ℤ) (b₁ b₀ y : ℍ → ℂ) : ℍ → ℂ :=
  ∑ j : Fin (n + 1), symmetricPowerRecursionCoeff n b₁ b₀ r j *
    symmetricPowerMonomial n k y j
/-- The universal finite expansion is holomorphic. -/
theorem symmetricPowerExpansion_mdifferentiable {n r : ℕ} {k : ℤ} {b₁ b₀ y : ℍ → ℂ}
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (hy : MDiff y) :
    MDiff (symmetricPowerExpansion n r k b₁ b₀ y) := by
  apply MDifferentiable.sum
  intro j _
  exact (symmetricPowerRecursionCoeff_mdifferentiable hb₁ hb₀).mul
    (symmetricPowerMonomial_mdifferentiable hy)
/-- Differentiating the universal expansion applies the exact three-band rule termwise. -/
theorem serreDerivative_symmetricPowerExpansion {n r : ℕ} {k : ℤ} {b₁ b₀ y : ℍ → ℂ}
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (hy : MDiff y)
    (hsol : IsSerreSecondOrderSolution k b₁ b₀ y) :
    serreDerivative ((n : ℂ) * k + 2 * r) (symmetricPowerExpansion n r k b₁ b₀ y) =
      ∑ j : Fin (n + 1),
        (serreDerivative (2 * ((r : ℤ) - (j : ℤ)))
            (symmetricPowerRecursionCoeff n b₁ b₀ r j) *
              symmetricPowerMonomial n k y j +
          symmetricPowerRecursionCoeff n b₁ b₀ r j *
            (fun z ↦ ((n - (j : ℕ) : ℕ) : ℂ) * symmetricPowerMonomial n k y (j + 1) z -
              (j : ℂ) * b₁ z * symmetricPowerMonomial n k y j z -
                (j : ℂ) * b₀ z * symmetricPowerMonomial n k y (j - 1) z)) := by
  rw [symmetricPowerExpansion, serreDerivative_finset_sum Finset.univ]
  · apply Finset.sum_congr rfl
    intro j _
    have hw : 2 * ((r : ℤ) - (j : ℤ)) + ((n : ℂ) * k + 2 * j) =
        (n : ℂ) * k + 2 * r := by
      push_cast
      ring
    rw [← hw, serreDerivative_mul]
    · rw [serreDerivative_symmetricPowerMonomial (Nat.lt_succ_iff.mp j.isLt) hy hsol]
    · exact symmetricPowerRecursionCoeff_mdifferentiable hb₁ hb₀
    · exact symmetricPowerMonomial_mdifferentiable hy
  · intro j _
    exact (symmetricPowerRecursionCoeff_mdifferentiable hb₁ hb₀).mul
      (symmetricPowerMonomial_mdifferentiable hy)
private theorem fin_sum_shift_up (n : ℕ) (c m : ℕ → ℂ) :
    (∑ j : Fin (n + 1),
      (if 0 < (j : ℕ) then ((n - ((j : ℕ) - 1) : ℕ) : ℂ) * c (j - 1) else 0) *
        m j) =
      ∑ j : Fin (n + 1), c j * ((n - (j : ℕ) : ℕ) : ℂ) * m (j + 1) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_mul, zero_add, Fin.val_succ,
    Nat.succ_sub_one, Fin.val_castSucc, Fin.val_last, Nat.sub_self, Nat.cast_zero, mul_zero,
    add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [ite_eq_left (by omega)]
  ring
private theorem fin_sum_shift_down (n : ℕ) (c m : ℕ → ℂ) (hlast : c (n + 1) = 0) :
    (∑ j : Fin (n + 1), ((j + 1 : ℕ) : ℂ) * c (j + 1) * m j) =
      ∑ j : Fin (n + 1), (j : ℂ) * c j * m (j - 1) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.val_castSucc, Fin.val_last, hlast, mul_zero, zero_mul, add_zero, Fin.val_zero,
    Nat.cast_zero, Fin.val_succ, Nat.succ_sub_one, zero_add]
private theorem fin_sum_shift_down_mul (n : ℕ) (c m : ℕ → ℂ) (b : ℂ)
    (hlast : c (n + 1) = 0) :
    (∑ j : Fin (n + 1), c j * (j : ℂ) * b * m (j - 1)) =
      ∑ j : Fin (n + 1), ((j + 1 : ℕ) : ℂ) * (b * c (j + 1)) * m j := by
  calc
    _ = b * ∑ j : Fin (n + 1), (j : ℂ) * c j * m (j - 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = b * ∑ j : Fin (n + 1), ((j + 1 : ℕ) : ℂ) * c (j + 1) * m j := by
      rw [fin_sum_shift_down n c m hlast]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
private theorem fin_sum_shift_down_expand (n : ℕ) (c m : ℕ → ℂ) (b : ℂ)
    (hlast : c (n + 1) = 0) :
    (∑ j : Fin (n + 1), b * c j * (j : ℂ) * m (j - 1)) =
      ∑ j : Fin (n + 1),
        (b * (j : ℂ) * c (j + 1) * m j + b * c (j + 1) * m j) := by
  calc
    _ = ∑ j : Fin (n + 1), c j * (j : ℂ) * b * m (j - 1) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [fin_sum_shift_down_mul n c m b hlast]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
private theorem fin_sum_add_shifted (n : ℕ) (d c m : ℕ → ℂ) :
    (∑ j : Fin (n + 1), d j * m j) +
        (∑ j : Fin (n + 1),
          (if 0 < (j : ℕ) then ((n - ((j : ℕ) - 1) : ℕ) : ℂ) * c (j - 1) else 0) *
            m j) =
      ∑ j : Fin (n + 1),
        (if 0 < (j : ℕ) then
            d j + ((n - ((j : ℕ) - 1) : ℕ) : ℂ) * c (j - 1)
          else d j) * m j := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring
private theorem fin_sum_reorder_middle (n : ℕ) (c m : ℕ → ℂ) (b : ℂ) :
    (∑ j : Fin (n + 1), c j * (j : ℂ) * b * m j) =
      ∑ j : Fin (n + 1), b * (j : ℂ) * c j * m j := by
  apply Finset.sum_congr rfl
  intro j _
  ring
/-- One Serre derivative advances the universal finite expansion by one recursion row. -/
theorem serreDerivative_symmetricPowerExpansion_eq_succ {n r : ℕ} {k : ℤ}
    {b₁ b₀ y : ℍ → ℂ} (hrn : r ≤ n) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (hy : MDiff y)
    (hsol : IsSerreSecondOrderSolution k b₁ b₀ y) :
    serreDerivative ((n : ℂ) * k + 2 * r) (symmetricPowerExpansion n r k b₁ b₀ y) =
      symmetricPowerExpansion n (r + 1) k b₁ b₀ y := by
  rw [serreDerivative_symmetricPowerExpansion hb₁ hb₀ hy hsol]
  ext z
  have hlast : symmetricPowerRecursionCoeff n b₁ b₀ r (n + 1) z = 0 :=
    congrFun (symmetricPowerRecursionCoeff_eq_zero_of_lt (by omega : r < n + 1)) z
  have hup := fin_sum_shift_up n
    (fun j ↦ symmetricPowerRecursionCoeff n b₁ b₀ r j z)
    (fun j ↦ symmetricPowerMonomial n k y j z)
  have hdownB' := fin_sum_shift_down_expand n
    (fun j ↦ symmetricPowerRecursionCoeff n b₁ b₀ r j z)
    (fun j ↦ symmetricPowerMonomial n k y j z) (b₀ z) hlast
  simp only [symmetricPowerExpansion, Finset.sum_apply, symmetricPowerRecursionCoeff,
    Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.zero_apply, ite_apply, apply_ite,
    smul_eq_mul]
  simp_rw [add_mul, sub_mul, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring_nf at hup hdownB' ⊢
  rw [← hup, hdownB']
  have hfirst := fin_sum_add_shifted n
    (fun j ↦ serreDerivative (2 * ((r : ℤ) - (j : ℤ)))
      (symmetricPowerRecursionCoeff n b₁ b₀ r j) z)
    (fun j ↦ symmetricPowerRecursionCoeff n b₁ b₀ r j z)
    (fun j ↦ symmetricPowerMonomial n k y j z)
  have hmiddle := fin_sum_reorder_middle n
    (fun j ↦ symmetricPowerRecursionCoeff n b₁ b₀ r j z)
    (fun j ↦ symmetricPowerMonomial n k y j z) (b₁ z)
  ring_nf at hfirst hmiddle
  rw [hfirst, hmiddle]
  push_cast
  rfl
/-- The zeroth universal expansion is the initial power `yⁿ`. -/
theorem symmetricPowerExpansion_zero (n : ℕ) (k : ℤ) (b₁ b₀ y : ℍ → ℂ) :
    symmetricPowerExpansion n 0 k b₁ b₀ y = y ^ n := by
  rw [symmetricPowerExpansion, Fin.sum_univ_succ]
  simp [symmetricPowerRecursionCoeff, symmetricPowerMonomial]
/-- Every changing-weight iterate through order `n + 1` has the universal finite expansion. -/
theorem serreDerivativeIterate_pow_eq_symmetricPowerExpansion {n r : ℕ} {k : ℤ}
    {b₁ b₀ y : ℍ → ℂ} (hr : r ≤ n + 1) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hy : MDiff y) (hsol : IsSerreSecondOrderSolution k b₁ b₀ y) :
    serreDerivativeIterate ((n : ℂ) * k) r (y ^ n) =
      symmetricPowerExpansion n r k b₁ b₀ y := by
  induction r with
  | zero => exact (symmetricPowerExpansion_zero n k b₁ b₀ y).symm
  | succ r ih =>
      have hrn : r ≤ n := by omega
      rw [serreDerivativeIterate_succ, ih (by omega)]
      exact serreDerivative_symmetricPowerExpansion_eq_succ hrn hb₁ hb₀ hy hsol
@[simp]
theorem canonicalSymmetricPowerOperator_castSucc (n : ℕ) (b₁ b₀ : ℍ → ℂ)
    (r : Fin (n + 1)) :
    canonicalSymmetricPowerOperator n b₁ b₀ r.castSucc =
      symmetricPowerEliminationCoeff n b₁ b₀ r := by
  simp [canonicalSymmetricPowerOperator, r.isLt]
@[simp]
theorem canonicalSymmetricPowerOperator_last (n : ℕ) (b₁ b₀ : ℍ → ℂ) :
    canonicalSymmetricPowerOperator n b₁ b₀ (Fin.last (n + 1)) = 1 := by
  simp [canonicalSymmetricPowerOperator]

/-- At degree one the lower two canonical coefficients are exactly the original `b₀,b₁`. -/
theorem symmetricPowerEliminationCoeff_one (b₁ b₀ : ℍ → ℂ) :
    symmetricPowerEliminationCoeff 1 b₁ b₀ = ![b₀, b₁] := by
  funext i z
  fin_cases i
  · have h := congrFun (symmetricPowerEliminationCoeff_row 1 b₁ b₀ (0 : Fin 2)) z
    simp [Fin.sum_univ_succ, symmetricPowerRecursionCoeff,
      serreDerivative_eq, normalizedDerivOfComplex_zero,
      normalizedDerivOfComplex_one] at h ⊢
    linear_combination h
  · have h := congrFun (symmetricPowerEliminationCoeff_row 1 b₁ b₀ (1 : Fin 2)) z
    simp [Fin.sum_univ_succ, symmetricPowerRecursionCoeff,
      serreDerivative_eq, normalizedDerivOfComplex_zero,
      normalizedDerivOfComplex_one, normalizedDerivOfComplex_zero_add_one] at h ⊢
    linear_combination h

/-- Degree two recovers the published symmetric-square normalization. -/
private theorem symmetricPowerRecursionCoeff_two_one_zero (b₁ b₀ : ℍ → ℂ) :
    symmetricPowerRecursionCoeff 2 b₁ b₀ 1 0 = 0 := by
  ext z
  simp [symmetricPowerRecursionCoeff, serreDerivative_eq,
    normalizedDerivOfComplex_one]
private theorem symmetricPowerRecursionCoeff_two_one_one (b₁ b₀ : ℍ → ℂ) :
    symmetricPowerRecursionCoeff 2 b₁ b₀ 1 1 = 2 := by
  ext z
  simp [symmetricPowerRecursionCoeff, serreDerivative_eq,
    normalizedDerivOfComplex_zero]
private theorem symmetricPowerRecursionCoeff_two_one_two (b₁ b₀ : ℍ → ℂ) :
    symmetricPowerRecursionCoeff 2 b₁ b₀ 1 2 = 0 := by
  ext z
  simp [symmetricPowerRecursionCoeff, serreDerivative_eq,
    normalizedDerivOfComplex_zero]
private theorem symmetricPowerRecursionCoeff_two_two_zero (b₁ b₀ : ℍ → ℂ) :
    symmetricPowerRecursionCoeff 2 b₁ b₀ 2 0 = -2 • b₀ := by
  rw [symmetricPowerRecursionCoeff, symmetricPowerRecursionCoeff_two_one_zero,
    symmetricPowerRecursionCoeff_two_one_one, serreDerivative_zero]
  ext z
  simp
  ring
private theorem symmetricPowerRecursionCoeff_two_two_one (b₁ b₀ : ℍ → ℂ) :
    symmetricPowerRecursionCoeff 2 b₁ b₀ 2 1 = -2 • b₁ := by
  rw [symmetricPowerRecursionCoeff, symmetricPowerRecursionCoeff_two_one_zero,
    symmetricPowerRecursionCoeff_two_one_one, symmetricPowerRecursionCoeff_two_one_two]
  ext z
  simp [serreDerivative_eq, normalizedDerivOfComplex_two]
  ring
private theorem symmetricPowerRecursionCoeff_two_two_two (b₁ b₀ : ℍ → ℂ) :
    symmetricPowerRecursionCoeff 2 b₁ b₀ 2 2 = 2 := by
  have hz : symmetricPowerRecursionCoeff 2 b₁ b₀ 1 3 = 0 :=
    symmetricPowerRecursionCoeff_eq_zero_of_lt (by omega)
  rw [symmetricPowerRecursionCoeff, symmetricPowerRecursionCoeff_two_one_one,
    symmetricPowerRecursionCoeff_two_one_two, hz]
  ext z
  simp [serreDerivative_eq, normalizedDerivOfComplex_zero]
private theorem symmetricPowerRecursionCoeff_two_three_zero {b₁ b₀ : ℍ → ℂ}
    (hb₀ : MDiff b₀) :
    symmetricPowerRecursionCoeff 2 b₁ b₀ 3 0 =
      -2 • serreDerivative 4 b₀ + 2 • (b₀ * b₁) := by
  rw [symmetricPowerRecursionCoeff, symmetricPowerRecursionCoeff_two_two_zero,
    symmetricPowerRecursionCoeff_two_two_one]
  rw [show (2 * (((2 : ℕ) : ℤ) - (0 : ℕ)) : ℂ) = 4 by norm_num]
  conv_lhs =>
    lhs
    lhs
    lhs
    rw [show (-(2 : ℤ)) • b₀ = (-(2 : ℂ)) • b₀ by ext; simp]
    rw [serreDerivative_smul 4 (-2) hb₀]
  ext z
  simp
  ring
private theorem symmetricPowerRecursionCoeff_two_three_one {b₁ b₀ : ℍ → ℂ}
    (hb₁ : MDiff b₁) :
    symmetricPowerRecursionCoeff 2 b₁ b₀ 3 1 =
      -2 • serreDerivative 2 b₁ + 2 • (b₁ * b₁) - 8 • b₀ := by
  rw [symmetricPowerRecursionCoeff, symmetricPowerRecursionCoeff_two_two_zero,
    symmetricPowerRecursionCoeff_two_two_one, symmetricPowerRecursionCoeff_two_two_two]
  rw [show (2 * (((2 : ℕ) : ℤ) - (1 : ℕ)) : ℂ) = 2 by norm_num]
  conv_lhs =>
    lhs
    lhs
    lhs
    rw [show (-(2 : ℤ)) • b₁ = (-(2 : ℂ)) • b₁ by ext; simp]
    rw [serreDerivative_smul 2 (-2) hb₁]
  ext z
  simp
  ring
private theorem symmetricPowerRecursionCoeff_two_three_two (b₁ b₀ : ℍ → ℂ) :
    symmetricPowerRecursionCoeff 2 b₁ b₀ 3 2 = -6 • b₁ := by
  rw [symmetricPowerRecursionCoeff, symmetricPowerRecursionCoeff_two_two_one,
    symmetricPowerRecursionCoeff_two_two_two]
  have hz : symmetricPowerRecursionCoeff 2 b₁ b₀ 2 3 = 0 :=
    symmetricPowerRecursionCoeff_eq_zero_of_lt (by omega)
  rw [hz]
  ext z
  simp [serreDerivative_eq, normalizedDerivOfComplex_two]
  ring
theorem symmetricPowerEliminationCoeff_two {b₁ b₀ : ℍ → ℂ}
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) :
    symmetricPowerEliminationCoeff 2 b₁ b₀ =
      ![2 • serreDerivative 4 b₀ + 4 • (b₀ * b₁),
        serreDerivative 2 b₁ + 4 • b₀ + 2 • (b₁ * b₁),
        3 • b₁] := by
  funext i z
  fin_cases i
  · have h := congrFun (symmetricPowerEliminationCoeff_row 2 b₁ b₀ (0 : Fin 3)) z
    have htop := congrFun (symmetricPowerEliminationCoeff_row 2 b₁ b₀ (2 : Fin 3)) z
    simp [Fin.sum_univ_succ, symmetricPowerRecursionCoeff_two_one_zero,
      symmetricPowerRecursionCoeff_two_one_two, symmetricPowerRecursionCoeff_two_two_zero,
      symmetricPowerRecursionCoeff_two_two_two,
      symmetricPowerRecursionCoeff_two_three_zero hb₀,
      symmetricPowerRecursionCoeff_two_three_two] at h htop ⊢
    linear_combination h + b₀ z * htop
  · have h := congrFun (symmetricPowerEliminationCoeff_row 2 b₁ b₀ (1 : Fin 3)) z
    have htop := congrFun (symmetricPowerEliminationCoeff_row 2 b₁ b₀ (2 : Fin 3)) z
    simp [Fin.sum_univ_succ, symmetricPowerRecursionCoeff_two_one_one,
      symmetricPowerRecursionCoeff_two_one_two, symmetricPowerRecursionCoeff_two_two_one,
      symmetricPowerRecursionCoeff_two_two_two,
      symmetricPowerRecursionCoeff_two_three_one hb₁,
      symmetricPowerRecursionCoeff_two_three_two] at h htop ⊢
    linear_combination (h + b₁ z * htop) / 2
  · have h := congrFun (symmetricPowerEliminationCoeff_row 2 b₁ b₀ (2 : Fin 3)) z
    simp [Fin.sum_univ_succ, symmetricPowerRecursionCoeff_two_one_two,
      symmetricPowerRecursionCoeff_two_two_two,
      symmetricPowerRecursionCoeff_two_three_two] at h ⊢
    linear_combination h / 2
/-- The canonical monic order-`n + 1` operator annihilates the initial power `yⁿ`. -/
theorem canonicalSymmetricPowerOperator_annihilates_pow {n : ℕ} {k : ℤ}
    {b₁ b₀ y : ℍ → ℂ} (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (hy : MDiff y)
    (hsol : IsSerreSecondOrderSolution k b₁ b₀ y) :
    (canonicalSymmetricPowerOperator n b₁ b₀).apply ((n : ℂ) * k) (y ^ n) = 0 := by
  rw [ChangingSerreOperator.apply]
  have hit (l : Fin (n + 2)) :
      serreDerivativeIterate ((n : ℂ) * k) l (y ^ n) =
        symmetricPowerExpansion n l k b₁ b₀ y :=
    serreDerivativeIterate_pow_eq_symmetricPowerExpansion
      (Nat.le_of_lt_succ l.isLt) hb₁ hb₀ hy hsol
  simp_rw [hit]
  rw [Fin.sum_univ_castSucc]
  simp only [canonicalSymmetricPowerOperator_castSucc,
    canonicalSymmetricPowerOperator_last, one_mul]
  ext z
  simp only [symmetricPowerExpansion, Finset.sum_apply, Pi.add_apply, Pi.mul_apply,
    Pi.zero_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  have hj := congrFun (symmetricPowerEliminationCoeff_row n b₁ b₀ j) z
  simp only [Finset.sum_apply, Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at hj
  simp only [Fin.val_castSucc, Fin.val_last]
  have hsum :
      (∑ r : Fin (n + 1), symmetricPowerEliminationCoeff n b₁ b₀ r z *
        (symmetricPowerRecursionCoeff n b₁ b₀ r j z *
          symmetricPowerMonomial n k y j z)) =
        (∑ r : Fin (n + 1), symmetricPowerEliminationCoeff n b₁ b₀ r z *
          symmetricPowerRecursionCoeff n b₁ b₀ r j z) *
            symmetricPowerMonomial n k y j z := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hsum, ← add_mul, hj, zero_mul]
/-- Changing-weight Serre iteration is additive on holomorphic functions. -/
theorem serreDerivativeIterate_add {k : ℂ} {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    (r : ℕ) :
    serreDerivativeIterate k r (f + g) =
      serreDerivativeIterate k r f + serreDerivativeIterate k r g := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [serreDerivativeIterate_succ, serreDerivativeIterate_succ,
        serreDerivativeIterate_succ, ih]
      exact serreDerivative_add _ (serreDerivativeIterate_mdifferentiable hf r)
        (serreDerivativeIterate_mdifferentiable hg r)
/-- Changing-weight Serre iteration commutes with constant scalar multiplication. -/
theorem serreDerivativeIterate_smul {k c : ℂ} {f : ℍ → ℂ} (hf : MDiff f) (r : ℕ) :
    serreDerivativeIterate k r (c • f) = c • serreDerivativeIterate k r f := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [serreDerivativeIterate_succ, serreDerivativeIterate_succ, ih]
      exact serreDerivative_smul _ _ (serreDerivativeIterate_mdifferentiable hf r)
/-- A changing-weight Serre operator is additive on holomorphic inputs. -/
theorem ChangingSerreOperator.apply_add {s : ℕ} (L : ChangingSerreOperator s) {k : ℂ}
    {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) :
    L.apply k (f + g) = L.apply k f + L.apply k g := by
  simp only [ChangingSerreOperator.apply, serreDerivativeIterate_add hf hg, mul_add,
    Finset.sum_add_distrib]
/-- A changing-weight Serre operator commutes with constant scalar multiplication. -/
theorem ChangingSerreOperator.apply_smul {s : ℕ} (L : ChangingSerreOperator s) {k c : ℂ}
    {f : ℍ → ℂ} (hf : MDiff f) : L.apply k (c • f) = c • L.apply k f := by
  ext z
  simp only [ChangingSerreOperator.apply, serreDerivativeIterate_smul hf, Finset.sum_apply,
    Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring
/-- Sums of solutions of the same second-order Serre equation are again solutions. -/
theorem IsSerreSecondOrderSolution.add {k : ℤ} {b₁ b₀ f g : ℍ → ℂ}
    (hfhol : MDiff f) (hghol : MDiff g) (hf : IsSerreSecondOrderSolution k b₁ b₀ f)
    (hg : IsSerreSecondOrderSolution k b₁ b₀ g) :
    IsSerreSecondOrderSolution k b₁ b₀ (f + g) := by
  rw [IsSerreSecondOrderSolution, serreDerivative_add k hfhol hghol,
    serreDerivative_add (k + 2) (serreDerivative_mdifferentiable k hfhol)
      (serreDerivative_mdifferentiable k hghol)]
  ext z
  have hfz := congrFun hf z
  have hgz := congrFun hg z
  simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at hfz hgz ⊢
  linear_combination hfz + hgz
/-- Constant scalar multiples of a solution remain solutions. -/
theorem IsSerreSecondOrderSolution.smul {k : ℤ} {b₁ b₀ f : ℍ → ℂ} (c : ℂ)
    (hfhol : MDiff f) (hf : IsSerreSecondOrderSolution k b₁ b₀ f) :
    IsSerreSecondOrderSolution k b₁ b₀ (c • f) := by
  rw [IsSerreSecondOrderSolution, serreDerivative_smul k c hfhol,
    serreDerivative_smul (k + 2) c (serreDerivative_mdifferentiable k hfhol)]
  ext z
  have hfz := congrFun hf z
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hfz ⊢
  linear_combination c * hfz
/-- The zero function solves every homogeneous second-order Serre equation. -/
theorem isSerreSecondOrderSolution_zero (k : ℤ) (b₁ b₀ : ℍ → ℂ) :
    IsSerreSecondOrderSolution k b₁ b₀ 0 := by
  rw [IsSerreSecondOrderSolution, serreDerivative_zero, serreDerivative_zero]
  simp
/-- A finite sum of holomorphic solutions is again a solution. -/
theorem isSerreSecondOrderSolution_finset_sum {ι : Type*} (s : Finset ι) {k : ℤ}
    {b₁ b₀ : ℍ → ℂ} {f : ι → ℍ → ℂ} (hfhol : ∀ i ∈ s, MDiff (f i))
    (hf : ∀ i ∈ s, IsSerreSecondOrderSolution k b₁ b₀ (f i)) :
    IsSerreSecondOrderSolution k b₁ b₀ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSerreSecondOrderSolution_zero k b₁ b₀
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      apply IsSerreSecondOrderSolution.add (hfhol a (by simp))
        (MDifferentiable.sum fun i hi ↦ hfhol i (by simp [hi])) (hf a (by simp))
      apply ih
      · intro i hi
        exact hfhol i (by simp [hi])
      · intro i hi
        exact hf i (by simp [hi])
/-- Every changing-weight Serre iterate sends the zero function to zero. -/
theorem serreDerivativeIterate_zero_function (k : ℂ) (r : ℕ) :
    serreDerivativeIterate k r (0 : ℍ → ℂ) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [serreDerivativeIterate_succ, ih, serreDerivative_zero]
/-- A changing-weight operator distributes over a finite sum of holomorphic inputs. -/
theorem ChangingSerreOperator.apply_finset_sum {ι : Type*} {s : ℕ}
    (L : ChangingSerreOperator s) (t : Finset ι) {k : ℂ} {f : ι → ℍ → ℂ}
    (hf : ∀ i ∈ t, MDiff (f i)) :
    L.apply k (∑ i ∈ t, f i) = ∑ i ∈ t, L.apply k (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rw [ChangingSerreOperator.apply]
      apply Finset.sum_eq_zero
      intro l _
      rw [serreDerivativeIterate_zero_function]
      simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, L.apply_add (hf a (by simp))]
      · rw [Finset.sum_insert ha, ih]
        intro i hi
        exact hf i (by simp [hi])
      · exact MDifferentiable.sum fun i hi ↦ hf i (by simp [hi])
private theorem sum_Icc_neg_one_pow_card {α : Type*} [DecidableEq α]
    {a u : Finset α} (hau : a ⊆ u) :
    (∑ s ∈ Finset.Icc a u, (-1 : ℂ) ^ (u.card - s.card)) =
      if a = u then 1 else 0 := by
  classical
  rw [Finset.Icc_eq_image_powerset hau, Finset.sum_image]
  · have hcard (s : Finset α) (hs : s ∈ (u \ a).powerset) :
        u.card - (a ∪ s).card = (u \ a).card - s.card := by
      have hsa : Disjoint a s :=
        Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hs)
          Finset.disjoint_sdiff
      rw [Finset.card_union_of_disjoint hsa, Finset.card_sdiff_of_subset hau]
      omega
    have hsum :
        (∑ s ∈ (u \ a).powerset, (-1 : ℂ) ^ (u.card - (a ∪ s).card)) =
          ∑ s ∈ (u \ a).powerset, (-1 : ℂ) ^ ((u \ a).card - s.card) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [hcard s hs]
    rw [hsum]
    have hsign (s : Finset α) (hs : s ∈ (u \ a).powerset) :
        (-1 : ℂ) ^ ((u \ a).card - s.card) =
          (-1 : ℂ) ^ (u \ a).card * (-1 : ℂ) ^ s.card := by
      have hle := Finset.card_le_card (Finset.mem_powerset.mp hs)
      have hmul :
          (-1 : ℂ) ^ ((u \ a).card - s.card) * (-1 : ℂ) ^ s.card =
            (-1 : ℂ) ^ (u \ a).card := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have hsquare : ((-1 : ℂ) ^ s.card) * ((-1 : ℂ) ^ s.card) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc
        _ = (-1 : ℂ) ^ ((u \ a).card - s.card) * 1 := by rw [mul_one]
        _ = (-1 : ℂ) ^ ((u \ a).card - s.card) *
            (((-1 : ℂ) ^ s.card) * ((-1 : ℂ) ^ s.card)) := by rw [hsquare]
        _ = ((-1 : ℂ) ^ ((u \ a).card - s.card) * (-1 : ℂ) ^ s.card) *
            (-1 : ℂ) ^ s.card := by ring
        _ = _ := by rw [hmul]
    have hsum' :
        (∑ s ∈ (u \ a).powerset, (-1 : ℂ) ^ ((u \ a).card - s.card)) =
          ∑ s ∈ (u \ a).powerset,
            (-1 : ℂ) ^ (u \ a).card * (-1 : ℂ) ^ s.card := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [hsign s hs]
    rw [hsum']
    rw [← Finset.mul_sum]
    have hcast := congrArg (fun z : ℤ ↦ (z : ℂ))
      (Finset.sum_powerset_neg_one_pow_card (x := u \ a))
    simp only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one] at hcast
    rw [hcast]
    by_cases hau' : a = u
    · subst u
      simp
    · have hne : u \ a ≠ ∅ := by
        intro he
        apply hau'
        apply Finset.Subset.antisymm hau
        intro x hxu
        by_contra hxa
        have hx : x ∈ u \ a := Finset.mem_sdiff.mpr ⟨hxu, hxa⟩
        rw [he] at hx
        simp at hx
      simp [hau', hne]
  · intro s hs t ht hst
    have hsa : Disjoint a s :=
      Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hs)
        Finset.disjoint_sdiff
    have hta : Disjoint a t :=
      Finset.disjoint_of_subset_right (Finset.mem_powerset.mp ht)
        Finset.disjoint_sdiff
    apply (Finset.union_left_inj hsa hta).mp
    simpa [Finset.union_comm] using hst
private theorem sum_powerset_neg_one_pow_card_mul_indicator {α : Type*} [DecidableEq α]
    {a u : Finset α} (hau : a ⊆ u) (c : ℂ) :
    (∑ s ∈ u.powerset,
      (-1 : ℂ) ^ (u.card - s.card) * if a ⊆ s then c else 0) =
        if a = u then c else 0 := by
  classical
  simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
  rw [← Finset.Icc_eq_filter_powerset]
  rw [← Finset.sum_mul, sum_Icc_neg_one_pow_card hau]
  split_ifs <;> simp
private theorem finset_sum_pow_eq_sum_maps (n : ℕ) (s : Finset (Fin n)) (x : Fin n → ℂ) :
    (∑ i ∈ s, x i) ^ n =
      ∑ p : Fin n → Fin n, ∏ j, if p j ∈ s then x (p j) else 0 := by
  calc
    _ = (∑ i, if i ∈ s then x i else 0) ^ n := by simp
    _ = ∑ p : Fin n → Fin n, ∏ j, (if p j ∈ s then x (p j) else 0) :=
      Fintype.sum_pow _ n
private theorem prod_ite_mem_eq_indicator_image_subset (n : ℕ) (p : Fin n → Fin n)
    (s : Finset (Fin n)) (x : Fin n → ℂ) :
    (∏ j, if p j ∈ s then x (p j) else 0) =
      if Finset.univ.image p ⊆ s then ∏ j, x (p j) else 0 := by
  classical
  by_cases h : ∀ j, p j ∈ s
  · have himage : Finset.univ.image p ⊆ s := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact h j
    simp [h, himage]
  · have himage : ¬Finset.univ.image p ⊆ s := by
      intro himage
      apply h
      intro j
      exact himage (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    rw [ite_eq_right himage]
    obtain ⟨j, hj⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hj]
/-- The standard subset-sum polarization of a family of `n` functions. -/
def symmetricPowerPolarization (n : ℕ) (y : Fin n → ℍ → ℂ) : ℍ → ℂ :=
  ∑ s ∈ Finset.univ.powerset,
    ((-1 : ℂ) ^ (n - s.card)) • (∑ i ∈ s, y i) ^ n
/-- Pointwise expansion of polarization: inclusion-exclusion retains exactly the maps whose image
is the whole indexing set. -/
theorem symmetricPowerPolarization_apply_eq_sum_range (n : ℕ) (y : Fin n → ℍ → ℂ) (z : ℍ) :
    symmetricPowerPolarization n y z =
      ∑ p : Fin n → Fin n,
        if Finset.univ.image p = Finset.univ then ∏ j, y (p j) z else 0 := by
  classical
  rw [symmetricPowerPolarization]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
  simp_rw [finset_sum_pow_eq_sum_maps]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  change (∑ s ∈ Finset.univ.powerset,
    (-1 : ℂ) ^ (n - s.card) *
      ∏ j, if p j ∈ s then y (p j) z else 0) = _
  have hsum :
      (∑ s ∈ Finset.univ.powerset,
        (-1 : ℂ) ^ (n - s.card) *
          ∏ j, if p j ∈ s then y (p j) z else 0) =
        ∑ s ∈ Finset.univ.powerset,
          (-1 : ℂ) ^ (n - s.card) *
            if Finset.univ.image p ⊆ s then ∏ j, y (p j) z else 0 := by
    apply Finset.sum_congr rfl
    intro s _
    exact congrArg (fun w : ℂ ↦ (-1 : ℂ) ^ (n - s.card) * w)
      (prod_ite_mem_eq_indicator_image_subset n p s (fun i ↦ y i z))
  rw [hsum]
  simpa using sum_powerset_neg_one_pow_card_mul_indicator
    (a := Finset.univ.image p) (u := Finset.univ) (by simp) (∏ j, y (p j) z)
private theorem surjective_of_image_univ_eq_univ {n : ℕ} {p : Fin n → Fin n}
    (hp : Finset.univ.image p = Finset.univ) : Function.Surjective p := by
  intro i
  have hi : i ∈ Finset.univ.image p := hp.symm ▸ Finset.mem_univ i
  obtain ⟨j, _, hji⟩ := Finset.mem_image.mp hi
  exact ⟨j, hji⟩
private theorem prod_comp_eq_prod_of_image_univ_eq_univ {n : ℕ} {p : Fin n → Fin n}
    (hp : Finset.univ.image p = Finset.univ) (x : Fin n → ℂ) :
    (∏ j, x (p j)) = ∏ j, x j := by
  exact (Finite.surjective_iff_bijective.mp
    (surjective_of_image_univ_eq_univ hp)).prod_comp x
private def fullImageMapEquivPerm (n : ℕ) :
    {p : Fin n → Fin n // Finset.univ.image p = Finset.univ} ≃ Equiv.Perm (Fin n) where
  toFun p := Equiv.ofBijective p.val
    (Finite.surjective_iff_bijective.mp (surjective_of_image_univ_eq_univ p.property))
  invFun e := ⟨e, by ext i; simp⟩
  left_inv p := Subtype.ext (by rfl)
  right_inv e := Equiv.ext fun _ ↦ rfl
private theorem card_full_image_maps (n : ℕ) :
    (Finset.univ.filter fun p : Fin n → Fin n ↦
      Finset.univ.image p = Finset.univ).card = n.factorial := by
  have hcard := Fintype.card_congr (fullImageMapEquivPerm n)
  rw [Fintype.card_perm, Fintype.card_fin] at hcard
  simpa only [Fintype.card_subtype] using hcard
/-- The standard subset polarization is exactly `n!` times the product. -/
theorem symmetricPowerPolarization_eq_factorial_smul_prod (n : ℕ) (y : Fin n → ℍ → ℂ) :
    symmetricPowerPolarization n y = (n.factorial : ℂ) • ∏ i, y i := by
  ext z
  rw [symmetricPowerPolarization_apply_eq_sum_range]
  simp only [Pi.smul_apply, Finset.prod_apply, smul_eq_mul, ← Finset.sum_filter]
  have hprod :
      (∑ p ∈ Finset.univ.filter fun p : Fin n → Fin n ↦
          Finset.univ.image p = Finset.univ, ∏ j, y (p j) z) =
        ∑ _p ∈ Finset.univ.filter fun p : Fin n → Fin n ↦
          Finset.univ.image p = Finset.univ, ∏ j, y j z := by
    apply Finset.sum_congr rfl
    intro p hp
    exact prod_comp_eq_prod_of_image_univ_eq_univ
      (Finset.mem_filter.mp hp).2 (x := fun i ↦ y i z)
  rw [hprod, Finset.sum_const, card_full_image_maps]
  simp [nsmul_eq_mul]
/-- The canonical operator annihilates the complete subset-sum polarization. -/
theorem canonicalSymmetricPowerOperator_annihilates_polarization {n : ℕ} {k : ℤ}
    {b₁ b₀ : ℍ → ℂ} {y : Fin n → ℍ → ℂ} (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hy : ∀ i, MDiff (y i)) (hsol : ∀ i, IsSerreSecondOrderSolution k b₁ b₀ (y i)) :
    (canonicalSymmetricPowerOperator n b₁ b₀).apply ((n : ℂ) * k)
      (symmetricPowerPolarization n y) = 0 := by
  let L := canonicalSymmetricPowerOperator n b₁ b₀
  change L.apply ((n : ℂ) * k) (symmetricPowerPolarization n y) = 0
  have hsumHol (s : Finset (Fin n)) : MDiff (∑ i ∈ s, y i) :=
    MDifferentiable.sum fun i _ ↦ hy i
  have hsumSol (s : Finset (Fin n)) :
      IsSerreSecondOrderSolution k b₁ b₀ (∑ i ∈ s, y i) :=
    isSerreSecondOrderSolution_finset_sum s (fun i _ ↦ hy i) (fun i _ ↦ hsol i)
  rw [symmetricPowerPolarization,
    L.apply_finset_sum Finset.univ.powerset (fun s _ ↦
      MDifferentiable.const_smul _ ((hsumHol s).pow n))]
  apply Finset.sum_eq_zero
  intro s _
  rw [L.apply_smul ((hsumHol s).pow n),
    canonicalSymmetricPowerOperator_annihilates_pow hb₁ hb₀ (hsumHol s) (hsumSol s)]
  simp
/-- The canonical operator annihilates every product of independently supplied solutions. -/
theorem canonicalSymmetricPowerOperator_annihilates_product_of_polarization {n : ℕ} {k : ℤ}
    {b₁ b₀ : ℍ → ℂ} {y : Fin n → ℍ → ℂ} (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hy : ∀ i, MDiff (y i)) (hsol : ∀ i, IsSerreSecondOrderSolution k b₁ b₀ (y i)) :
    (canonicalSymmetricPowerOperator n b₁ b₀).apply ((n : ℂ) * k) (∏ i, y i) = 0 := by
  let L := canonicalSymmetricPowerOperator n b₁ b₀
  have hprod : MDiff (∏ i, y i) := MDifferentiable.prod fun i _ ↦ hy i
  have hp := canonicalSymmetricPowerOperator_annihilates_polarization hb₁ hb₀ hy hsol
  rw [symmetricPowerPolarization_eq_factorial_smul_prod, L.apply_smul hprod] at hp
  ext z
  have hz := congrFun hp z
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hz ⊢
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast Nat.factorial_ne_zero n)
/-- The `j`-th standard product in the symmetric power of the ordered pair `(f,g)`. -/
@[expose]
def symmetricPowerBasisProduct (n : ℕ) (f g : ℍ → ℂ) (j : Fin (n + 1)) : ℍ → ℂ :=
  ∏ i : Fin n, if (i : ℕ) < n - (j : ℕ) then f else g
/-- The standard product has the expected monomial form. -/
theorem symmetricPowerBasisProduct_eq (n : ℕ) (f g : ℍ → ℂ) (j : Fin (n + 1)) :
    symmetricPowerBasisProduct n f g j = f ^ (n - (j : ℕ)) * g ^ (j : ℕ) := by
  ext z
  rw [symmetricPowerBasisProduct]
  simp only [Finset.prod_apply, Pi.pow_apply, Pi.mul_apply, ite_apply]
  rw [Fin.prod_univ_eq_prod_range
    (fun i ↦ if i < n - (j : ℕ) then f z else g z) n, Finset.prod_ite]
  have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
  have hleft : (Finset.range n).filter (fun i ↦ i < n - (j : ℕ)) =
      Finset.range (n - (j : ℕ)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hright : (Finset.range n).filter (fun i ↦ ¬i < n - (j : ℕ)) =
      Finset.Ico (n - (j : ℕ)) n := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hleft, hright]
  simp [Nat.sub_sub_self hj]
/-- Binomial expansion in the ordered symmetric-power product basis. -/
theorem add_smul_pow_eq_sum_symmetricPowerBasisProduct (n : ℕ) (c : ℂ)
    (f g : ℍ → ℂ) :
    (f + c • g) ^ n = ∑ j ∈ Finset.range (n + 1),
      ((n.choose j : ℂ) * c ^ j) • (f ^ (n - j) * g ^ j) := by
  ext z
  simp only [Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul,
    Finset.sum_apply, Pi.mul_apply]
  rw [add_comm, add_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow]
  ring

end

end ModularForm
