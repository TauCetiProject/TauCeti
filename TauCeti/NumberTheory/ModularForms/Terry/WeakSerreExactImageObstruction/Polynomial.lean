/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
/-!
# Core calculations for the exact image of the level-one Serre derivative
This file determines the image of the Serre derivative on scalar weakly holomorphic level-one
modular forms in every integral weight.  The first step is the polynomial calculation underlying
the six even residue classes.  In residues `2` and `10`, its two adjacent coefficients give the
recurrence defining the one-dimensional cokernel obstruction.
This contributes to `TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, §§1.2 and
2.1, accepted in TauCetiRoadmap PR #5007.  The accepted-file packet has SHA-256
`a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6`.
-/
public section
open Polynomial
open Complex Real
open scoped Manifold ModularForm
namespace TauCeti.ModularForm.WeakSerre
noncomputable section
/-! ### Polynomial operators for the six residue classes -/
/-- The polynomial operator in residue class `0`. -/
@[expose] def operatorZero (P : ℂ[X]) : ℂ[X] := -P.derivative
/-- The common polynomial linear operator for residue classes `2` and `10`.
For parameters `a` and `b`, this is
`-X(X - 1728)P' + (b - aX)P`.
-/
def obstructionOperatorₗ (a b : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  -(LinearMap.mulLeft ℂ (X * (X - C 1728))).comp derivative +
    LinearMap.mulLeft ℂ (C b - C a * X)
/-- The polynomial underlying `obstructionOperatorₗ`. -/
@[expose] def obstructionOperator (a b : ℂ) (P : ℂ[X]) : ℂ[X] :=
  obstructionOperatorₗ a b P
/-- The common triangular operator for residue classes `4`, `6`, and `8`.
For parameters `d` and `a`, this is `-(X - d)P' - aP`.
-/
def triangularOperatorₗ (d a : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  -(LinearMap.mulLeft ℂ (X - C d)).comp derivative - LinearMap.mulLeft ℂ (C a)
/-- The polynomial underlying `triangularOperatorₗ`. -/
@[expose] def triangularOperator (d a : ℂ) (P : ℂ[X]) : ℂ[X] := triangularOperatorₗ d a P
/-- The residue-`2` polynomial operator. -/
@[expose] def operatorTwo : ℂ[X] → ℂ[X] := obstructionOperator (7 / 6) 1152
/-- The residue-`4` polynomial operator. -/
@[expose] def operatorFour : ℂ[X] → ℂ[X] := triangularOperator 0 (1 / 3)
/-- The residue-`6` polynomial operator. -/
@[expose] def operatorSix : ℂ[X] → ℂ[X] := triangularOperator 1728 (1 / 2)
/-- The residue-`8` polynomial operator. -/
@[expose] def operatorEight : ℂ[X] → ℂ[X] := triangularOperator 0 (2 / 3)
/-- The residue-`10` polynomial operator. -/
@[expose] def operatorTen : ℂ[X] → ℂ[X] := obstructionOperator (5 / 6) 576
@[simp]
theorem eval_triangularOperator (d a x : ℂ) (P : ℂ[X]) :
    (triangularOperator d a P).eval x =
      -(x - d) * P.derivative.eval x - a * P.eval x := by
  simp [triangularOperator, triangularOperatorₗ]
  ring
@[simp]
theorem eval_obstructionOperator (a b x : ℂ) (P : ℂ[X]) :
    (obstructionOperator a b P).eval x =
      -x * (x - 1728) * P.derivative.eval x +
        (b - a * x) * P.eval x := by
  simp [obstructionOperator, obstructionOperatorₗ]
  ring
/-- The zero-constant polynomial antiderivative, defined coefficientwise. -/
noncomputable def polynomialAntiderivative : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  Polynomial.lsum fun n =>
    { toFun := fun c => monomial (n + 1) (c / (n + 1))
      map_add' := fun x y => by simp [add_div]
      map_smul' := fun x y => by
        rw [smul_monomial]
        congr 1
        simp [mul_div_assoc] }
@[simp]
theorem polynomialAntiderivative_monomial (n : ℕ) (c : ℂ) :
    polynomialAntiderivative (monomial n c) = monomial (n + 1) (c / (n + 1)) := by
  simp [polynomialAntiderivative, Polynomial.lsum_apply]
@[simp]
theorem derivative_polynomialAntiderivative (P : ℂ[X]) :
    (polynomialAntiderivative P).derivative = P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial n c =>
      rw [polynomialAntiderivative_monomial, derivative_monomial_succ]
      apply congrArg (monomial n)
      field_simp
/-- Explicit preimage for the residue-`0` operator. -/
noncomputable def operatorZeroPreimage (P : ℂ[X]) : ℂ[X] := polynomialAntiderivative (-P)
@[simp]
theorem operatorZero_preimage (P : ℂ[X]) : operatorZero (operatorZeroPreimage P) = P := by
  simp [operatorZero, operatorZeroPreimage]
@[simp] theorem operatorZero_neg_X : operatorZero (-X) = 1 := by simp [operatorZero]
@[simp] theorem operatorFour_neg_three : operatorFour (-C 3) = 1 := by
  change triangularOperator 0 (1 / 3) (-C 3) = 1
  apply Polynomial.funext; intro x; rw [eval_triangularOperator]; norm_num
@[simp] theorem operatorSix_neg_two : operatorSix (-C 2) = 1 := by
  change triangularOperator 1728 (1 / 2) (-C 2) = 1
  apply Polynomial.funext; intro x; rw [eval_triangularOperator]; norm_num
theorem operatorZero_eq_zero_iff (P : ℂ[X]) :
    operatorZero P = 0 ↔ P = C (P.coeff 0) := by
  constructor
  · intro hP
    apply eq_C_of_derivative_eq_zero
    simpa [operatorZero] using hP
  · intro hP
    rw [hP]
    simp [operatorZero]
@[simp]
theorem obstructionOperator_add (a b : ℂ) (P Q : ℂ[X]) :
    obstructionOperator a b (P + Q) =
      obstructionOperator a b P + obstructionOperator a b Q := by
  exact (obstructionOperatorₗ a b).map_add P Q
@[simp]
theorem obstructionOperator_smul (a b c : ℂ) (P : ℂ[X]) :
    obstructionOperator a b (c • P) = c • obstructionOperator a b P :=
  (obstructionOperatorₗ a b).map_smul c P
@[simp]
theorem triangularOperator_add (d a : ℂ) (P Q : ℂ[X]) :
    triangularOperator d a (P + Q) =
      triangularOperator d a P + triangularOperator d a Q := by
  exact (triangularOperatorₗ d a).map_add P Q
@[simp]
theorem triangularOperator_smul (d a c : ℂ) (P : ℂ[X]) :
    triangularOperator d a (c • P) = c • triangularOperator d a P :=
  (triangularOperatorₗ d a).map_smul c P
@[simp]
theorem obstructionOperator_one (a b : ℂ) :
    obstructionOperator a b 1 = C b - C a * X := by
  simp [obstructionOperator, obstructionOperatorₗ]
theorem operatorTwo_one : operatorTwo 1 = C 1152 - C (7 / 6) * X :=
  obstructionOperator_one _ _
theorem operatorTen_one : operatorTen 1 = C 576 - C (5 / 6) * X :=
  obstructionOperator_one _ _
theorem obstructionOperator_monomial (a b c : ℂ) (n : ℕ) :
    obstructionOperator a b (monomial n c) =
      monomial n ((1728 * n + b) * c) - monomial (n + 1) ((n + a) * c) := by
  cases n with
  | zero =>
      ext k
      by_cases hk : k = 1
      · subst k
        simp [obstructionOperator, obstructionOperatorₗ, coeff_monomial]
      · simp [obstructionOperator, obstructionOperatorₗ, coeff_monomial,
          coeff_X, hk]
  | succ n =>
      ext k
      simp only [obstructionOperator, obstructionOperatorₗ, mul_sub, X_mul_C,
        LinearMap.add_apply, LinearMap.neg_apply, LinearMap.coe_comp, Function.comp_apply,
        derivative_monomial_succ, LinearMap.mulLeft_apply, sub_mul, mul_assoc,
        X_mul_monomial, C_mul_monomial, neg_sub, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_sub, coeff_monomial, FunLike.coe_add, FunLike.coe_sub,
        Pi.add_apply, Pi.sub_apply, Finsupp.single_apply, Nat.cast_add, Nat.cast_one]
      split_ifs <;> subst_vars <;> simp_all <;> ring
theorem coeff_obstructionOperator_succ (a b : ℂ) (P : ℂ[X]) (n : ℕ) :
    (obstructionOperator a b P).coeff (n + 1) =
      (1728 * (n + 1) + b) * P.coeff (n + 1) - (n + a) * P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]; ring
  | monomial m c =>
      rw [obstructionOperator_monomial]
      simp only [AddMonoidAlgebra.coeff_sub, coeff_monomial, FunLike.coe_sub,
        Pi.sub_apply, Finsupp.single_apply]
      split_ifs <;> subst_vars <;> simp_all
theorem obstructionOperator_injective (a b : ℂ) (hdiag : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    Function.Injective (obstructionOperator a b) := by
  intro P Q hPQ
  apply sub_eq_zero.mp
  have hzero : obstructionOperator a b (P - Q) = 0 := by
    rw [obstructionOperator, map_sub]
    exact sub_eq_zero.mpr hPQ
  by_contra hsub
  let R := P - Q
  have hc := congrArg (fun S : ℂ[X] => S.coeff (R.natDegree + 1)) hzero
  rw [coeff_obstructionOperator_succ] at hc
  have hnext : R.coeff (R.natDegree + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
  rw [hnext] at hc
  simp only [coeff_zero, mul_zero, zero_sub] at hc
  have hcoeff : R.coeff R.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hsub
  exact hcoeff ((mul_eq_zero.mp (neg_eq_zero.mp hc)).resolve_left (hdiag R.natDegree))
theorem triangularOperator_monomial (d a c : ℂ) (n : ℕ) :
    triangularOperator d a (monomial n c) =
      monomial n (-(n + a) * c) + monomial (n - 1) (d * n * c) := by
  cases n with
  | zero => simp [triangularOperator, triangularOperatorₗ]
  | succ n =>
      simp only [triangularOperator, triangularOperatorₗ, LinearMap.sub_apply,
        LinearMap.neg_apply, LinearMap.coe_comp, Function.comp_apply,
        derivative_monomial_succ, LinearMap.mulLeft_apply, sub_mul, X_mul_monomial,
        C_mul_monomial, neg_sub, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right,
        mul_assoc]
      ext k
      simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
        coeff_monomial, FunLike.coe_add, FunLike.coe_sub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs <;>
        simp_all only [sub_zero, zero_add, mul_eq_mul_left_iff, zero_sub, neg_add_rev, add_zero]
      all_goals first | (apply Or.inl; ring) | ring
theorem coeff_triangularOperator (d a : ℂ) (P : ℂ[X]) (n : ℕ) :
    (triangularOperator d a P).coeff n =
      d * (n + 1) * P.coeff (n + 1) - (n + a) * P.coeff n := by
  cases n with
  | zero => simp [triangularOperator, triangularOperatorₗ, sub_mul, coeff_derivative]
  | succ n =>
      simp only [triangularOperator, triangularOperatorₗ, LinearMap.sub_apply,
        LinearMap.neg_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.mulLeft_apply, sub_mul, AddMonoidAlgebra.coeff_sub,
        AddMonoidAlgebra.coeff_neg, coeff_X_mul, coeff_C_mul, coeff_derivative,
        FunLike.coe_sub, FunLike.coe_neg, Pi.sub_apply, Pi.neg_apply, Nat.cast_add,
        Nat.cast_one]
      ring
theorem triangularOperator_eq_zero (d a : ℂ) (hdiag : ∀ n : ℕ, (n : ℂ) + a ≠ 0)
    (P : ℂ[X]) (hzero : triangularOperator d a P = 0) : P = 0 := by
  by_contra hP
  have hc := congrArg (fun Q : ℂ[X] => Q.coeff P.natDegree) hzero
  rw [coeff_triangularOperator] at hc
  have hnext : P.coeff (P.natDegree + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
  rw [hnext] at hc
  simp only [coeff_zero, mul_zero, zero_sub] at hc
  have hcoeff : P.coeff P.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hP
  have hc' : ((P.natDegree : ℂ) + a) * P.coeff P.natDegree = 0 := neg_eq_zero.mp hc
  exact hcoeff ((mul_eq_zero.mp hc').resolve_left (hdiag P.natDegree))
theorem triangularOperator_injective (d a : ℂ) (hdiag : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    Function.Injective (triangularOperator d a) := by
  intro P Q hPQ
  apply sub_eq_zero.mp
  apply triangularOperator_eq_zero d a hdiag
  rw [triangularOperator, map_sub]
  exact sub_eq_zero.mpr hPQ

/-- The coefficient recurrence solving the triangular operator on one monomial. -/
noncomputable def triangularMonomialPreimage (d a : ℂ) : ℕ → ℂ → ℂ[X]
  | 0, c => monomial 0 (-c / a)
  | n + 1, c =>
      let x := -c / ((n + 1 : ℕ) + a)
      monomial (n + 1) x - triangularMonomialPreimage d a n (d * (n + 1) * x)

@[simp]
theorem triangularOperator_triangularMonomialPreimage (d a : ℂ)
    (hdiag : ∀ n : ℕ, (n : ℂ) + a ≠ 0) (n : ℕ) (c : ℂ) :
    triangularOperator d a (triangularMonomialPreimage d a n c) = monomial n c := by
  induction n generalizing c with
  | zero =>
      rw [triangularMonomialPreimage, triangularOperator_monomial]
      simp only [CharP.cast_eq_zero, zero_add, neg_mul, monomial_neg, monomial_zero_left,
        map_mul, zero_tsub, mul_zero, zero_mul, monomial_zero_right, add_zero]
      rw [← C_mul, ← C_neg]
      have ha : a ≠ 0 := by simpa using hdiag 0
      congr 1
      field_simp [ha]
  | succ n ih =>
      rw [triangularMonomialPreimage]
      let x : ℂ := -c / ((n + 1 : ℕ) + a)
      change triangularOperator d a
        (monomial (n + 1) x - triangularMonomialPreimage d a n (d * (n + 1) * x)) = _
      rw [triangularOperator, map_sub]
      change triangularOperator d a (monomial (n + 1) x) -
        triangularOperator d a (triangularMonomialPreimage d a n (d * (n + 1) * x)) = _
      rw [triangularOperator_monomial, ih]
      simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
      rw [add_sub_cancel_right]
      dsimp [x]
      have hden := hdiag (n + 1)
      apply congrArg (monomial (n + 1))
      field_simp [hden]
      rw [Nat.cast_add, Nat.cast_one]
      ring

/-- The explicit coefficient-recursive inverse of the triangular operator. -/
noncomputable def triangularPreimage (d a : ℂ) (Q : ℂ[X]) : ℂ[X] :=
  ∑ n ∈ Finset.range (Q.natDegree + 1), triangularMonomialPreimage d a n (Q.coeff n)

@[simp]
theorem triangularOperator_preimage (d a : ℂ)
    (hdiag : ∀ n : ℕ, (n : ℂ) + a ≠ 0) (Q : ℂ[X]) :
    triangularOperator d a (triangularPreimage d a Q) = Q := by
  rw [triangularPreimage]
  change (triangularOperatorₗ d a) (∑ n ∈ Finset.range (Q.natDegree + 1),
    triangularMonomialPreimage d a n (Q.coeff n)) = Q
  rw [map_sum]
  change (∑ n ∈ Finset.range (Q.natDegree + 1),
    triangularOperator d a (triangularMonomialPreimage d a n (Q.coeff n))) = Q
  simp_rw [triangularOperator_triangularMonomialPreimage d a hdiag]
  exact Q.as_sum_range.symm

theorem triangularOperator_monomial_mem_range (d a : ℂ)
    (hdiag : ∀ n : ℕ, (n : ℂ) + a ≠ 0) (n : ℕ) (c : ℂ) :
    ∃ P : ℂ[X], triangularOperator d a P = monomial n c := by
  exact ⟨triangularMonomialPreimage d a n c,
    triangularOperator_triangularMonomialPreimage d a hdiag n c⟩
theorem triangularOperator_surjective (d a : ℂ) (hdiag : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    Function.Surjective (triangularOperator d a) := by
  intro Q
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ =>
      obtain ⟨A, hA⟩ := hP
      obtain ⟨B, hB⟩ := hQ
      exact ⟨A + B, by rw [triangularOperator_add, hA, hB]⟩
  | monomial n c => exact triangularOperator_monomial_mem_range d a hdiag n c

private theorem natCast_add_positive_real_ne_zero (a : ℝ) (ha : 0 < a) (n : ℕ) :
    (n : ℂ) + (a : ℂ) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num at hr
  exact (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) ha).ne' hr

/-- The finite triangular inverse as a linear equivalence. -/
noncomputable def triangularEquiv (d a : ℂ) (hdiag : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    ℂ[X] ≃ₗ[ℂ] ℂ[X] :=
  LinearEquiv.ofBijective (triangularOperatorₗ d a)
    ⟨triangularOperator_injective d a hdiag, triangularOperator_surjective d a hdiag⟩
theorem operatorFour_injective : Function.Injective operatorFour := by
  apply triangularOperator_injective
  intro n
  simpa using natCast_add_positive_real_ne_zero (1 / 3) (by norm_num) n
theorem operatorSix_injective : Function.Injective operatorSix := by
  apply triangularOperator_injective
  intro n
  simpa using natCast_add_positive_real_ne_zero (1 / 2) (by norm_num) n
theorem operatorEight_injective : Function.Injective operatorEight := by
  apply triangularOperator_injective
  intro n
  simpa using natCast_add_positive_real_ne_zero (2 / 3) (by norm_num) n
theorem operatorFour_surjective : Function.Surjective operatorFour := by
  apply triangularOperator_surjective
  intro n
  simpa using natCast_add_positive_real_ne_zero (1 / 3) (by norm_num) n
theorem operatorSix_surjective : Function.Surjective operatorSix := by
  apply triangularOperator_surjective
  intro n
  simpa using natCast_add_positive_real_ne_zero (1 / 2) (by norm_num) n
theorem operatorEight_surjective : Function.Surjective operatorEight := by
  apply triangularOperator_surjective
  intro n
  simpa using natCast_add_positive_real_ne_zero (2 / 3) (by norm_num) n

/-- The explicit inverse in residue `4`. -/
noncomputable def operatorFourPreimage : ℂ[X] → ℂ[X] := triangularPreimage 0 (1 / 3)

@[simp] theorem operatorFour_preimage (Q : ℂ[X]) :
    operatorFour (operatorFourPreimage Q) = Q := by
  apply triangularOperator_preimage
  intro n
  simpa using natCast_add_positive_real_ne_zero (1 / 3) (by norm_num) n

/-- The explicit inverse in residue `6`. -/
noncomputable def operatorSixPreimage : ℂ[X] → ℂ[X] := triangularPreimage 1728 (1 / 2)

@[simp] theorem operatorSix_preimage (Q : ℂ[X]) :
    operatorSix (operatorSixPreimage Q) = Q := by
  apply triangularOperator_preimage
  intro n
  simpa using natCast_add_positive_real_ne_zero (1 / 2) (by norm_num) n

/-- The explicit inverse in residue `8`. -/
noncomputable def operatorEightPreimage : ℂ[X] → ℂ[X] := triangularPreimage 0 (2 / 3)

@[simp] theorem operatorEight_preimage (Q : ℂ[X]) :
    operatorEight (operatorEightPreimage Q) = Q := by
  apply triangularOperator_preimage
  intro n
  simpa using natCast_add_positive_real_ne_zero (2 / 3) (by norm_num) n
theorem operatorTwo_injective : Function.Injective operatorTwo := by
  apply obstructionOperator_injective
  intro n
  simpa using natCast_add_positive_real_ne_zero (7 / 6) (by norm_num) n
theorem operatorTen_injective : Function.Injective operatorTen := by
  apply obstructionOperator_injective
  intro n
  simpa using natCast_add_positive_real_ne_zero (5 / 6) (by norm_num) n
/-- The monomial weights of the residue-`2`/`10` obstruction. -/
def obstructionWeight (a b : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => ((1728 * n + b) / (n + a)) * obstructionWeight a b n
@[simp]
theorem obstructionWeight_zero (a b : ℂ) : obstructionWeight a b 0 = 1 := by
  simp [obstructionWeight]
@[simp]
theorem obstructionWeight_succ (a b : ℂ) (n : ℕ) :
    obstructionWeight a b (n + 1) =
      ((1728 * n + b) / (n + a)) * obstructionWeight a b n := by
  simp [obstructionWeight]
/-- The finite linear functional whose kernel is the exact image in residues `2` and `10`. -/
def obstructionFunctional (a b : ℂ) : ℂ[X] →ₗ[ℂ] ℂ :=
  Polynomial.lsum fun n =>
    { toFun := fun c => c * obstructionWeight a b n
      map_add' := fun x y => by simp [add_mul]
      map_smul' := fun x y => by simp [mul_assoc] }
@[simp]
theorem obstructionFunctional_monomial (a b c : ℂ) (n : ℕ) :
    obstructionFunctional a b (monomial n c) = c * obstructionWeight a b n := by
  simp [obstructionFunctional, Polynomial.lsum_apply]
@[simp]
theorem obstructionFunctional_one (a b : ℂ) : obstructionFunctional a b 1 = 1 := by
  rw [← C_1, ← monomial_zero_left, obstructionFunctional_monomial]
  simp
theorem obstructionFunctional_obstructionOperator_monomial (a b c : ℂ) (n : ℕ)
    (h : (n : ℂ) + a ≠ 0) :
    obstructionFunctional a b (obstructionOperator a b (monomial n c)) = 0 := by
  rw [obstructionOperator_monomial]
  simp only [map_sub, obstructionFunctional_monomial, obstructionWeight_succ]
  field_simp
  ring
theorem obstructionFunctional_obstructionOperator (a b : ℂ)
    (h : ∀ n : ℕ, (n : ℂ) + a ≠ 0) (P : ℂ[X]) :
    obstructionFunctional a b (obstructionOperator a b P) = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial n c => exact obstructionFunctional_obstructionOperator_monomial a b c n (h n)

/-- The coefficient recurrence producing the exact-image part of one monomial. -/
noncomputable def obstructionMonomialPreimage (a b : ℂ) : ℕ → ℂ → ℂ[X]
  | 0, _ => 0
  | n + 1, c =>
      let x := -c / ((n : ℂ) + a)
      let y := -((1728 * n + b) * x)
      monomial n x + obstructionMonomialPreimage a b n y

theorem obstructionOperator_obstructionMonomialPreimage (a b : ℂ)
    (hdiag : ∀ n : ℕ, (n : ℂ) + a ≠ 0) (n : ℕ) (c : ℂ) :
    monomial n c = obstructionOperator a b (obstructionMonomialPreimage a b n c) +
      C (obstructionFunctional a b (monomial n c)) := by
  induction n generalizing c with
  | zero =>
      rw [obstructionMonomialPreimage, obstructionOperator, map_zero, zero_add]
      apply congrArg C
      rw [obstructionFunctional_monomial]
      simp
  | succ n ih =>
      rw [obstructionMonomialPreimage, obstructionOperator_add, obstructionOperator_monomial]
      let x : ℂ := -c / ((n : ℂ) + a)
      let y : ℂ := -((1728 * n + b) * x)
      have hR' : obstructionOperator a b (obstructionMonomialPreimage a b n y) =
          monomial n y - C (obstructionFunctional a b (monomial n y)) := by
        exact eq_sub_of_add_eq (ih y).symm
      rw [hR']
      simp only [obstructionFunctional_monomial, obstructionWeight_succ]
      have hx : -(((n : ℂ) + a) * x) = c := by
        dsimp [x]
        field_simp [hdiag n]
      have hw : y * obstructionWeight a b n =
          c * ((1728 * n + b) / (n + a) * obstructionWeight a b n) := by
        dsimp [x, y]
        field_simp [hdiag n]
      rw [sub_eq_add_neg, ← monomial_neg, hx, hw]
      dsimp [y]
      rw [monomial_neg]
      ring

/-- The explicit coefficient-recursive exact-image part of a polynomial. -/
noncomputable def obstructionPreimage (a b : ℂ) (Q : ℂ[X]) : ℂ[X] :=
  ∑ n ∈ Finset.range (Q.natDegree + 1), obstructionMonomialPreimage a b n (Q.coeff n)

theorem obstructionOperator_preimage_decomposition (a b : ℂ)
    (hdiag : ∀ n : ℕ, (n : ℂ) + a ≠ 0) (Q : ℂ[X]) :
    Q = obstructionOperator a b (obstructionPreimage a b Q) +
      C (obstructionFunctional a b Q) := by
  rw [obstructionPreimage]
  change Q = (obstructionOperatorₗ a b)
    (∑ n ∈ Finset.range (Q.natDegree + 1), obstructionMonomialPreimage a b n (Q.coeff n)) +
      C (obstructionFunctional a b Q)
  rw [map_sum]
  conv_lhs => rw [Q.as_sum_range]
  rw [show obstructionFunctional a b Q =
      ∑ n ∈ Finset.range (Q.natDegree + 1),
        obstructionFunctional a b (monomial n (Q.coeff n)) by
    rw [← map_sum, ← Q.as_sum_range]]
  rw [map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  exact obstructionOperator_obstructionMonomialPreimage a b hdiag n (Q.coeff n)

theorem obstructionOperator_monomial_decomposition (a b : ℂ)
    (hdiag : ∀ n : ℕ, (n : ℂ) + a ≠ 0) (n : ℕ) (c : ℂ) :
    ∃ P : ℂ[X], monomial n c = obstructionOperator a b P +
      C (obstructionFunctional a b (monomial n c)) := by
  exact ⟨obstructionMonomialPreimage a b n c,
    obstructionOperator_obstructionMonomialPreimage a b hdiag n c⟩
theorem obstructionOperator_decomposition (a b : ℂ)
    (hdiag : ∀ n : ℕ, (n : ℂ) + a ≠ 0) (Q : ℂ[X]) :
    ∃ P : ℂ[X], Q = obstructionOperator a b P + C (obstructionFunctional a b Q) := by
  exact ⟨obstructionPreimage a b Q, obstructionOperator_preimage_decomposition a b hdiag Q⟩
theorem mem_range_obstructionOperator_iff (a b : ℂ)
    (hdiag : ∀ n : ℕ, (n : ℂ) + a ≠ 0) (Q : ℂ[X]) :
    Q ∈ LinearMap.range (obstructionOperatorₗ a b) ↔ obstructionFunctional a b Q = 0 := by
  constructor
  · rintro ⟨P, rfl⟩
    exact obstructionFunctional_obstructionOperator a b hdiag P
  · intro hQ
    obtain ⟨P, hP⟩ := obstructionOperator_decomposition a b hdiag Q
    refine ⟨P, ?_⟩
    simpa [hQ, obstructionOperator] using hP.symm
/-- The residue-`2` obstruction functional. -/
@[expose] def obstructionTwo : ℂ[X] →ₗ[ℂ] ℂ := obstructionFunctional (7 / 6) 1152
/-- The residue-`10` obstruction functional. -/
@[expose] def obstructionTen : ℂ[X] →ₗ[ℂ] ℂ := obstructionFunctional (5 / 6) 576
theorem obstructionTwo_apply (P : ℂ[X]) :
    obstructionTwo P = obstructionFunctional (7 / 6) 1152 P := rfl
theorem obstructionTen_apply (P : ℂ[X]) :
    obstructionTen P = obstructionFunctional (5 / 6) 576 P := rfl
@[simp]
theorem obstructionTwo_one : obstructionTwo 1 = 1 := obstructionFunctional_one _ _
@[simp]
theorem obstructionTen_one : obstructionTen 1 = 1 := obstructionFunctional_one _ _
theorem obstructionTwo_operatorTwo (P : ℂ[X]) : obstructionTwo (operatorTwo P) = 0 := by
  apply obstructionFunctional_obstructionOperator
  intro n
  simpa using natCast_add_positive_real_ne_zero (7 / 6) (by norm_num) n
theorem obstructionTen_operatorTen (P : ℂ[X]) : obstructionTen (operatorTen P) = 0 := by
  apply obstructionFunctional_obstructionOperator
  intro n
  simpa using natCast_add_positive_real_ne_zero (5 / 6) (by norm_num) n

/-- The explicit exact-image preimage in residue `2`. -/
noncomputable def operatorTwoPreimage : ℂ[X] → ℂ[X] := obstructionPreimage (7 / 6) 1152

theorem operatorTwo_preimage (Q : ℂ[X]) (hQ : obstructionTwo Q = 0) :
    operatorTwo (operatorTwoPreimage Q) = Q := by
  have hdiag : ∀ n : ℕ, (n : ℂ) + 7 / 6 ≠ 0 := by
    intro n
    simpa using natCast_add_positive_real_ne_zero (7 / 6) (by norm_num) n
  have h := obstructionOperator_preimage_decomposition (7 / 6) 1152 hdiag Q
  have hQ' : obstructionFunctional (7 / 6) 1152 Q = 0 := hQ
  simpa only [operatorTwo, operatorTwoPreimage, hQ', map_zero, add_zero] using h.symm

/-- The explicit exact-image preimage in residue `10`. -/
noncomputable def operatorTenPreimage : ℂ[X] → ℂ[X] := obstructionPreimage (5 / 6) 576

theorem operatorTen_preimage (Q : ℂ[X]) (hQ : obstructionTen Q = 0) :
    operatorTen (operatorTenPreimage Q) = Q := by
  have hdiag : ∀ n : ℕ, (n : ℂ) + 5 / 6 ≠ 0 := by
    intro n
    simpa using natCast_add_positive_real_ne_zero (5 / 6) (by norm_num) n
  have h := obstructionOperator_preimage_decomposition (5 / 6) 576 hdiag Q
  have hQ' : obstructionFunctional (5 / 6) 576 Q = 0 := hQ
  simpa only [operatorTen, operatorTenPreimage, hQ', map_zero, add_zero] using h.symm

theorem mem_range_operatorTwo_iff (Q : ℂ[X]) :
    Q ∈ LinearMap.range (obstructionOperatorₗ (7 / 6) 1152) ↔ obstructionTwo Q = 0 := by
  apply mem_range_obstructionOperator_iff
  intro n
  simpa using natCast_add_positive_real_ne_zero (7 / 6) (by norm_num) n
theorem mem_range_operatorTen_iff (Q : ℂ[X]) :
    Q ∈ LinearMap.range (obstructionOperatorₗ (5 / 6) 576) ↔ obstructionTen Q = 0 := by
  apply mem_range_obstructionOperator_iff
  intro n
  simpa using natCast_add_positive_real_ne_zero (5 / 6) (by norm_num) n
theorem one_not_mem_range_operatorTwo :
    1 ∉ LinearMap.range (obstructionOperatorₗ (7 / 6) 1152) := by
  rw [mem_range_operatorTwo_iff]
  simp
theorem one_not_mem_range_operatorTen :
    1 ∉ LinearMap.range (obstructionOperatorₗ (5 / 6) 576) := by
  rw [mem_range_operatorTen_iff]
  simp
theorem existsUnique_operatorTwo_iff (Q : ℂ[X]) :
    (∃! P, operatorTwo P = Q) ↔ obstructionTwo Q = 0 := by
  constructor
  · rintro ⟨P, hP, _⟩
    rw [← hP]
    exact obstructionTwo_operatorTwo P
  · intro hQ
    refine ⟨operatorTwoPreimage Q, operatorTwo_preimage Q hQ, ?_⟩
    intro R hR
    exact operatorTwo_injective (hR.trans (operatorTwo_preimage Q hQ).symm)
theorem existsUnique_operatorTen_iff (Q : ℂ[X]) :
    (∃! P, operatorTen P = Q) ↔ obstructionTen Q = 0 := by
  constructor
  · rintro ⟨P, hP, _⟩
    rw [← hP]
    exact obstructionTen_operatorTen P
  · intro hQ
    refine ⟨operatorTenPreimage Q, operatorTen_preimage Q hQ, ?_⟩
    intro R hR
    exact operatorTen_injective (hR.trans (operatorTen_preimage Q hQ).symm)
end
end TauCeti.ModularForm.WeakSerre
