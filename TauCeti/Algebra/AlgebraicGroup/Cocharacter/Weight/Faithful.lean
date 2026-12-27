/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Torus
public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel

/-!
# Cocharacters with prescribed weight vectors in a faithful representation

Let `G` be an affine group with commutative coordinate ring `H` over a commutative ring `R`, let `V`
be a representation of `G` with a finite basis `e`, and let `w` be a family of integers indexed by
the basis. We ask when `G` has a cocharacter `l` for which each `e i` has weight `w i`.

Such an `l` followed by `G → GLₙ` is the diagonal cocharacter `t ↦ diag(t ^ w i)`. So if `V` is
faithful, that is, if `O(GLₙ) → H` is surjective, there is at most one such `l`, and there is one
exactly when the diagonal cocharacter factors through the closed subgroup `G` of `GLₙ`. As the
determinant is invertible on `GLₙ`, it is enough to test the polynomial relations between the matrix
entries: `l` exists if and only if every polynomial which vanishes at the coefficient matrix of `e`
vanishes at the matrix `diag(T ^ w i)` over `R[T, T⁻¹]`.

## Main results

* `Module.Basis.mem_cocharacterWeightSpace_iff_matrixCoefficient`: weight vectors in terms of the
  matrix coefficients of the coordinate functionals of a basis.
* `Module.Basis.mem_cocharacterWeightSpace_iff_coefficientMatrix`: `e i` has weight `m` if and only
  if `l` sends the `i`-th column of the coefficient matrix to `T ^ m` times the `i`-th unit vector.
* `Module.Basis.forall_mem_cocharacterWeightSpace_iff_comp_coordinateBialgHom`: each `e i` has
  weight `w i` if and only if `l`, composed with `O(GLₙ) → H`, is the diagonal cocharacter.
* `Module.Basis.eq_of_forall_mem_cocharacterWeightSpace`: in a faithful representation, `l` is
  determined by the weights of a basis of weight vectors.
* `Module.Basis.exists_isUnit_mul_aeval_coefficientMatrix_eq`: in a faithful representation, every
  function on `G` is a quotient of two polynomials in the matrix entries.
* `Module.Basis.exists_forall_mem_cocharacterWeightSpace_iff`: the criterion for the existence of a
  cocharacter with prescribed weights in a basis of a faithful representation.

## References

* J. S. Milne, *Algebraic Groups* (2017), Remark 4.1 (faithful representations and closed
  immersions into `GLₙ`) and §12.c (weights of representations of diagonalizable groups).
-/

public section

open TauCeti TauCeti.Comodule LaurentPolynomial
open scoped TensorProduct

namespace Module.Basis

section Semiring

variable {R H V ι : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [AddCommMonoid V]
  [Module R V] [Comodule R H V]

/-- A vector `v` has weight `m` for the cocharacter `l` if and only if `l` sends the matrix
coefficient of `v` and each coordinate functional of a basis to the corresponding coordinate of `v`
times `T ^ m`. -/
theorem mem_cocharacterWeightSpace_iff_matrixCoefficient (e : Basis ι R V)
    (l : H →ₐc[R] R[T;T⁻¹]) {v : V} {m : ℤ} :
    v ∈ l.cocharacterWeightSpace V m ↔
      ∀ k, l (matrixCoefficient (C := H) (e.coord k) v) = e.repr v k • T m := by
  classical
  -- Read both sides of the weight equation in the coordinates of `V ⊗ R[T;T⁻¹] = ι →₀ R[T;T⁻¹]`.
  rw [BialgHom.mem_cocharacterWeightSpace,
    ← (TensorProduct.equivFinsuppOfBasisLeft e).injective.eq_iff, Finsupp.ext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, matrixCoefficient_def]
  congr! 1
  induction coact (R := R) (C := H) v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]
  | tmul x h => simp

/-- A basis vector `e i` has weight `m` for the cocharacter `l` if and only if `l` sends the `i`-th
column of the coefficient matrix of `e` to `T ^ m` times the `i`-th unit vector. -/
theorem mem_cocharacterWeightSpace_iff_coefficientMatrix [DecidableEq ι] (e : Basis ι R V)
    (l : H →ₐc[R] R[T;T⁻¹]) {i : ι} {m : ℤ} :
    e i ∈ l.cocharacterWeightSpace V m ↔
      ∀ k, l (coefficientMatrix (C := H) e k i) = if k = i then T m else 0 := by
  rw [e.mem_cocharacterWeightSpace_iff_matrixCoefficient]
  refine forall_congr' fun k ↦ ?_
  rw [coefficientMatrix_apply, e.repr_self_apply, ite_smul, one_smul, zero_smul]
  simp only [eq_comm (a := i)]

end Semiring

section CommRing

variable {R H V : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [AddCommMonoid V]
  [Module R V] [Comodule R H V] {n : ℕ} (e : Basis (Fin n) R V)

/-- The basis vectors `e i` have weights `w i` for the cocharacter `l` if and only if `l`, followed
by the map from the group to `GLₙ` given by `e`, is the diagonal cocharacter
`t ↦ diag(t ^ w i)`. -/
theorem forall_mem_cocharacterWeightSpace_iff_comp_coordinateBialgHom (l : H →ₐc[R] R[T;T⁻¹])
    (w : Fin n → ℤ) :
    (∀ i, e i ∈ l.cocharacterWeightSpace V (w i)) ↔
      l.comp (coordinateBialgHom e) = GeneralLinear.weightCocharacter w := by
  have hX (i j : Fin n) : l.comp (coordinateBialgHom e)
      (GeneralLinear.coordinateHopfAlgebraAlgEquiv R n
        (GeneralLinear.coordinateRingMap R n (MvPolynomial.X (i, j)))) =
      l (coefficientMatrix (C := H) e i j) := by
    rw [BialgHom.comp_apply, coordinateBialgHom_X]
  simp only [e.mem_cocharacterWeightSpace_iff_coefficientMatrix]
  refine ⟨fun h ↦ GeneralLinear.coordinateHopfAlgebra_bialgHom_ext R n fun i j ↦ ?_,
    fun h j i ↦ ?_⟩
  · rw [hX, h, GeneralLinear.weightCocharacter_apply_X]
    split_ifs with hij <;> simp [hij]
  · rw [← hX, h, GeneralLinear.weightCocharacter_apply_X]
    split_ifs with hij <;> simp [hij]

/-- **A cocharacter is determined by a basis of weight vectors in a faithful representation**: if
`O(GLₙ) → H` is surjective and each `e i` has the same weight for `l` and `l'`, then `l = l'`. -/
theorem eq_of_forall_mem_cocharacterWeightSpace
    (he : Function.Surjective (coordinateBialgHom (H := H) e)) {l l' : H →ₐc[R] R[T;T⁻¹]}
    {w : Fin n → ℤ} (hl : ∀ i, e i ∈ l.cocharacterWeightSpace V (w i))
    (hl' : ∀ i, e i ∈ l'.cocharacterWeightSpace V (w i)) : l = l' := by
  rw [forall_mem_cocharacterWeightSpace_iff_comp_coordinateBialgHom] at hl hl'
  exact BialgHom.ext fun x ↦ by
    obtain ⟨z, rfl⟩ := he x
    exact BialgHom.congr_fun (hl.trans hl'.symm) z

variable (R n) in
/-- The polynomial functions in the matrix entries, as functions on `GLₙ`. -/
private noncomputable abbrev polynomialFunction :
    MvPolynomial (Fin n × Fin n) R →ₐ[R] GeneralLinear.coordinateHopfAlgebra R n :=
  (GeneralLinear.coordinateHopfAlgebraAlgEquiv R n).toAlgHom.comp
    (GeneralLinear.coordinateRingMap R n)

/-- Every element of `O(GLₙ)` is a quotient of two polynomials in the matrix entries, whose
denominator is a unit. -/
private theorem exists_isUnit_mul_polynomialFunction_eq
    (z : GeneralLinear.coordinateHopfAlgebra R n) :
    ∃ F D : MvPolynomial (Fin n × Fin n) R, IsUnit (polynomialFunction R n D) ∧
      z * polynomialFunction R n D = polynomialFunction R n F := by
  -- `O(GLₙ)` is the localization of the polynomial ring at the determinant.
  obtain ⟨⟨F, D⟩, hF⟩ := IsLocalization.surj
    (Submonoid.powers (Matrix.mvPolynomialX (Fin n) (Fin n) R).det)
    ((GeneralLinear.coordinateHopfAlgebraAlgEquiv R n).symm z)
  refine ⟨F, D, ?_, ?_⟩
  · simpa using (IsLocalization.map_units (GeneralLinear.CoordinateRing R n) D).map
      (GeneralLinear.coordinateHopfAlgebraAlgEquiv R n)
  · simpa using congrArg (GeneralLinear.coordinateHopfAlgebraAlgEquiv R n) hF

/-- Evaluation at the coefficient matrix factors through `O(GLₙ) → H`. -/
private theorem aeval_coefficientMatrix_eq (F : MvPolynomial (Fin n × Fin n) R) :
    MvPolynomial.aeval (fun q ↦ coefficientMatrix (C := H) e q.1 q.2) F =
      coordinateBialgHom (H := H) e (polynomialFunction R n F) :=
  DFunLike.congr_fun (MvPolynomial.algHom_ext
    (g := (coordinateBialgHom (H := H) e).toAlgHom.comp (polynomialFunction R n)) fun q ↦
      (MvPolynomial.aeval_X _ _).trans (coordinateBialgHom_X e q.1 q.2).symm) F

/-- Evaluation at a diagonal matrix of powers of `T` factors through the diagonal cocharacter of
`GLₙ`. -/
private theorem aeval_diagonal_T_eq (w : Fin n → ℤ) (F : MvPolynomial (Fin n × Fin n) R) :
    MvPolynomial.aeval (fun q ↦ Matrix.diagonal (fun i ↦ (T (w i) : R[T;T⁻¹])) q.1 q.2) F =
      GeneralLinear.weightCocharacter w (polynomialFunction R n F) :=
  DFunLike.congr_fun (MvPolynomial.algHom_ext
    (g := (GeneralLinear.weightCocharacter (R := R) w).toAlgHom.comp (polynomialFunction R n))
      fun q ↦ (MvPolynomial.aeval_X _ _).trans
        (GeneralLinear.weightCocharacter_apply_X w q.1 q.2).symm) F

/-- **Functions on a closed subgroup of `GLₙ`.** If `O(GLₙ) → H` is surjective, every `x : H` is a
quotient of two polynomials in the entries of the coefficient matrix, whose denominator is a
unit. -/
theorem exists_isUnit_mul_aeval_coefficientMatrix_eq
    (he : Function.Surjective (coordinateBialgHom (H := H) e)) (x : H) :
    ∃ F D : MvPolynomial (Fin n × Fin n) R,
      IsUnit (MvPolynomial.aeval (fun q ↦ coefficientMatrix (C := H) e q.1 q.2) D) ∧
        x * MvPolynomial.aeval (fun q ↦ coefficientMatrix (C := H) e q.1 q.2) D =
          MvPolynomial.aeval (fun q ↦ coefficientMatrix (C := H) e q.1 q.2) F := by
  obtain ⟨z, rfl⟩ := he x
  obtain ⟨F, D, hD, h⟩ := exists_isUnit_mul_polynomialFunction_eq z
  simp only [aeval_coefficientMatrix_eq]
  exact ⟨F, D, hD.map (coordinateBialgHom (H := H) e), by rw [← map_mul, h]⟩

/-- **Existence of a cocharacter with prescribed weights.** Let `e` be a basis of a faithful
representation: `O(GLₙ) → H` is surjective. There is a cocharacter for which each `e i` has weight
`w i` if and only if every polynomial which vanishes at the coefficient matrix of `e` vanishes at
the diagonal matrix `diag(T ^ w i)`. -/
theorem exists_forall_mem_cocharacterWeightSpace_iff
    (he : Function.Surjective (coordinateBialgHom (H := H) e)) {w : Fin n → ℤ} :
    (∃ l : H →ₐc[R] R[T;T⁻¹], ∀ i, e i ∈ l.cocharacterWeightSpace V (w i)) ↔
      ∀ F : MvPolynomial (Fin n × Fin n) R,
        MvPolynomial.aeval (fun q ↦ coefficientMatrix (C := H) e q.1 q.2) F = 0 →
          MvPolynomial.aeval (fun q ↦ Matrix.diagonal (fun i ↦ (T (w i) : R[T;T⁻¹])) q.1 q.2) F =
            0 := by
  simp only [forall_mem_cocharacterWeightSpace_iff_comp_coordinateBialgHom,
    aeval_coefficientMatrix_eq, aeval_diagonal_T_eq]
  refine ⟨fun ⟨l, hl⟩ F hF ↦ by rw [← hl, BialgHom.comp_apply, hF, map_zero], fun h ↦ ?_⟩
  -- The diagonal cocharacter kills the ideal of `G` in `O(GLₙ)`, so it descends to `H`.
  have hker : (HopfIdeal.kerOfSurjective (coordinateBialgHom (H := H) e) he).toIdeal ≤
      RingHom.ker (GeneralLinear.weightCocharacter (R := R) w).toAlgHom.toRingHom := by
    intro z hz
    rw [HopfIdeal.mem_toIdeal, HopfIdeal.mem_kerOfSurjective] at hz
    obtain ⟨F, D, hD, hF⟩ := exists_isUnit_mul_polynomialFunction_eq z
    have hzD : GeneralLinear.weightCocharacter w (z * polynomialFunction R n D) = 0 :=
      hF ▸ h F (hF ▸ by rw [map_mul, hz, zero_mul])
    rw [map_mul] at hzD
    exact (hD.map (GeneralLinear.weightCocharacter (R := R) w)).mul_left_eq_zero.mp hzD
  refine ⟨(Bialgebra.Quotient.liftBialgHom _ _ hker).comp
    (HopfIdeal.kerLiftBialgEquiv _ he).symm.toBialgHom, BialgHom.ext fun z ↦ ?_⟩
  exact (congrArg _ (HopfIdeal.kerLiftBialgEquiv_symm_apply _ he z)).trans
    (Bialgebra.Quotient.liftBialgHom_mk _ _ hker z)

end CommRing

end Module.Basis
