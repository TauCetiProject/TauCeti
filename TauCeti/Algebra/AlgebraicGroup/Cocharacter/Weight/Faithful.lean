/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Torus
public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Basis
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Polynomial
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential
import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate.Polynomial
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

* `Module.Basis.forall_mem_cocharacterWeightSpace_iff_comp_coordinateBialgHom`: each `e i` has
  weight `w i` if and only if `l`, composed with `O(GLₙ) → H`, is the diagonal cocharacter.
* `Module.Basis.eq_of_forall_mem_cocharacterWeightSpace`: in a faithful representation, `l` is
  determined by the weights of a basis of weight vectors.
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

/-- Evaluation at a diagonal matrix of powers of `T` factors through the diagonal cocharacter of
`GLₙ`. -/
private theorem aeval_diagonal_T_eq (w : Fin n → ℤ) (F : MvPolynomial (Fin n × Fin n) R) :
    MvPolynomial.aeval (fun q ↦ Matrix.diagonal (fun i ↦ (T (w i) : R[T;T⁻¹])) q.1 q.2) F =
      GeneralLinear.weightCocharacter w (GeneralLinear.coordinateHopfAlgebraAlgEquiv R n
        (GeneralLinear.coordinateRingMap R n F)) := by
  simpa only [Matrix.map_apply, GeneralLinear.genericMatrix_apply, BialgHom.coe_toAlgHom,
    GeneralLinear.weightCocharacter_apply_X, Matrix.diagonal_apply] using
      GeneralLinear.aeval_map_genericMatrix R n
        (GeneralLinear.weightCocharacter (R := R) w).toAlgHom F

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
    aeval_coefficientMatrix, aeval_diagonal_T_eq]
  refine ⟨fun ⟨l, hl⟩ F hF ↦ by rw [← hl, BialgHom.comp_apply, hF, map_zero], fun h ↦ ?_⟩
  -- The diagonal cocharacter kills the ideal of `G` in `O(GLₙ)`, so it descends to `H`.
  have hker : (HopfIdeal.kerOfSurjective (coordinateBialgHom (H := H) e) he).toIdeal ≤
      RingHom.ker (GeneralLinear.weightCocharacter (R := R) w).toAlgHom.toRingHom := by
    intro z hz
    rw [HopfIdeal.mem_toIdeal, HopfIdeal.mem_kerOfSurjective] at hz
    -- Multiplying `z` by a power of the determinant, which is a unit, makes it a polynomial.
    obtain ⟨m, F, hF⟩ := GeneralLinear.exists_mul_det_genericMatrix_pow_eq R n z
    have hzD : GeneralLinear.weightCocharacter w
        (z * (GeneralLinear.genericMatrix R n).det ^ m) = 0 :=
      hF ▸ h F (hF ▸ by rw [map_mul, hz, zero_mul])
    rw [map_mul] at hzD
    exact (((GeneralLinear.isUnit_det_genericMatrix R n).pow m).map
      (GeneralLinear.weightCocharacter (R := R) w)).mul_left_eq_zero.mp hzD
  refine ⟨(Bialgebra.Quotient.liftBialgHom _ _ hker).comp
    (HopfIdeal.kerLiftBialgEquiv _ he).symm.toBialgHom, BialgHom.ext fun z ↦ ?_⟩
  exact (congrArg _ (HopfIdeal.kerLiftBialgEquiv_symm_apply _ he z)).trans
    (Bialgebra.Quotient.liftBialgHom_mk _ _ hker z)

end Module.Basis
