/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Norm.Basic
import Mathlib.FieldTheory.Finite.Extension

/-!
# The norm form of a field extension

For a basis `b` of a finite field extension `L/K` indexed by `Fin n`, the norm form is the
determinant of the matrix of multiplication by the generic element `∑ Xᵢ bᵢ`, a polynomial in
`n` variables over `K`. It is homogeneous of degree `n` and evaluates at `x` to the norm of
`∑ xᵢ bᵢ`. Since the norm of a nonzero element of a field is nonzero, its only zero is `0`.

Over a finite field `𝔽_q`, the norm form of the extension of degree `n` is a form of degree `n` in
`n` variables whose only zero is `0`. Its number of zeros is `1`, which the characteristic does not
divide: Warning's first theorem (Mathlib's `char_dvd_card_solutions_of_sum_lt`) fails for forms
of degree `d = n`, and Warning's second theorem gives only `N ≥ 1` there.

## Main definitions

* `MvPolynomial.normForm b`: the norm form of a basis `b` of `L/K`.

## Main results

* `MvPolynomial.eval_normForm`: the norm form evaluates to the norm of `∑ xᵢ bᵢ`.
* `MvPolynomial.isHomogeneous_normForm`: the norm form is homogeneous of degree `n`.
* `MvPolynomial.exists_isHomogeneous_eval_eq_zero_iff`: over a finite field, for every `n` there
  is a form of degree `n` in `n` variables whose only zero is `0` (Lidl–Niederreiter,
  Example 6.7).

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1997,
  Example 6.7, pp. 272–273.
* The definitions and proofs are adapted from B. Braams, `lean-POLY`, file
  `POLY/FiniteField/ChevalleyWarning.lean`, <https://github.com/bjbraams/lean-POLY>.
-/

public section

namespace MvPolynomial

section NormForm

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The **norm form** of a basis `b` of `L/K`: the determinant of the matrix of multiplication by
the generic element `∑ Xᵢ bᵢ`, a polynomial in `n` variables over `K`. -/
noncomputable def normForm {n : ℕ} (b : Module.Basis (Fin n) K L) : MvPolynomial (Fin n) K :=
  (Matrix.of fun j k ↦ ∑ i, C (Algebra.leftMulMatrix b (b i) j k) * X i).det

/-- The norm form is the determinant of the matrix of multiplication by `∑ Xᵢ bᵢ`. -/
theorem normForm_def {n : ℕ} (b : Module.Basis (Fin n) K L) :
    normForm b = (Matrix.of fun j k ↦ ∑ i, C (Algebra.leftMulMatrix b (b i) j k) * X i).det :=
  (rfl)

/-- The norm form evaluates to the norm of `∑ xᵢ bᵢ`. -/
theorem eval_normForm {n : ℕ} (b : Module.Basis (Fin n) K L) (x : Fin n → K) :
    eval x (normForm b) = Algebra.norm K (∑ i, x i • b i) := by
  rw [normForm_def, RingHom.map_det, Algebra.norm_apply, ← LinearMap.det_toMatrix b]
  congr 1
  ext j k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
    eval_C, eval_X, Algebra.leftMulMatrix_apply]
  simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- The norm form is homogeneous of degree `n`. -/
theorem isHomogeneous_normForm {n : ℕ} (b : Module.Basis (Fin n) K L) :
    (normForm b).IsHomogeneous n := by
  rw [normForm_def, Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun τ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C (σ := Fin n) (R := K))]
  have h := (IsHomogeneous.prod Finset.univ
    (fun i ↦ ∑ k, C (Algebra.leftMulMatrix b (b k) (τ i) i) * X k) (fun _ ↦ 1) fun i _ ↦
    IsHomogeneous.sum Finset.univ _ _ fun k _ ↦ isHomogeneous_C_mul_X
      (Algebra.leftMulMatrix b (b k) (τ i) i) k).C_mul (((Equiv.Perm.sign τ : ℤ)) : K)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    Matrix.of_apply] using h

/-- The only zero of the norm form is `0`: the norm of a nonzero element of a field is nonzero,
and `∑ xᵢ bᵢ = 0` only for `x = 0`. -/
theorem eval_normForm_eq_zero_iff {n : ℕ} (b : Module.Basis (Fin n) K L) (x : Fin n → K) :
    eval x (normForm b) = 0 ↔ x = 0 := by
  have := b.finiteDimensional_of_finite
  rw [eval_normForm, Algebra.norm_eq_zero_iff]
  refine ⟨fun h ↦ funext (Fintype.linearIndependent_iff.mp b.linearIndependent x h), ?_⟩
  rintro rfl
  simp

end NormForm

/-- **Sharpness of `d < n` in Warning's first theorem** (Lidl–Niederreiter, Example 6.7): over a
finite field, for every `n` there is a form of degree `n` in `n` variables whose only zero is
`0`, the norm form of the extension of degree `n`. For `n = 0` it is the zero polynomial on the
one-point space. -/
theorem exists_isHomogeneous_eval_eq_zero_iff {K : Type*} [Field K] [Finite K] (n : ℕ) :
    ∃ f : MvPolynomial (Fin n) K,
      f.IsHomogeneous n ∧ ∀ x : Fin n → K, eval x f = 0 ↔ x = 0 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨0, isHomogeneous_zero _ _ _, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  have := Fact.mk (CharP.char_is_prime K (ringChar K))
  have : NeZero n := ⟨hn.ne'⟩
  let b : Module.Basis (Fin n) K (FiniteField.Extension K (ringChar K) n) :=
    Module.finBasisOfFinrankEq K _ (FiniteField.finrank_extension K (ringChar K) n)
  exact ⟨normForm b, isHomogeneous_normForm b, eval_normForm_eq_zero_iff b⟩

end MvPolynomial
