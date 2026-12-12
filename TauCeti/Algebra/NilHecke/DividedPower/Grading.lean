/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.DividedPower.Basic
public import TauCeti.Algebra.NilHecke.Polynomial.DividedPower
public import TauCeti.Algebra.Category.GradedModuleCat.Abelian

/-!
# The graded regular nilHecke module

The regular nilHecke module decomposes into shifts of the normalized divided-power projective
`Pₙ`. The summand indexed by an Artin exponent `a` has shift
`choose n 2 - 2 * ∑ r, a r`. In particular, the two shifts for two strands are `1` and `-1`.
The decomposition holds over every commutative ring, including the zero ring.

The forward map evaluates an operator on each Artin monomial and lifts the resulting polynomial
through staircase evaluation. The inverse reconstructs the operator from those values. This
refines the ungraded decomposition without choosing a new decomposition or new idempotents.
These graded summands give the multiplicities of divided powers in iterated induction.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the regular-module decomposition into shifts of the divided-power projective.
* R. Rouquier, *2-Kac–Moody algebras*, §4.1.1, for divided powers.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial CategoryTheory

variable {R : Type*} [CommRing R] {n : ℕ}

private abbrev summand (R : Type*) [CommRing R] (n : ℕ) (a : ArtinExponent n) :
    GradedModuleCat (gradedPiece R n) :=
  (dividedPowerModule R n).shiftObj
    ((n.choose 2 : ℤ) - 2 * ∑ r : Fin n, (a r : ℤ))

private def regularEquivSum (R : Type*) [CommRing R] (n : ℕ) :
    NilHeckeAlgebra R n ≃ₗ[NilHeckeAlgebra R n]
      GradedModuleCat.directSumObj (summand R n) :=
  (regularModuleEquivDividedPower R n).trans
    (DirectSum.linearEquivFunOnFintype (NilHeckeAlgebra R n) (ArtinExponent n)
      (fun a ↦ summand R n a)).symm

private theorem regularEquivSum_homogeneous :
    LinearMap.IsHomogeneous (regularEquivSum R n).toLinearMap
      (GradedModuleCat.regular (𝒜 := gradedPiece R n)).grading.piece
      (GradedModuleCat.directSumObj (summand R n)).grading.piece 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [GradedModuleCat.regular_grading_piece] at hx
  rw [add_zero, InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff]
  intro a
  rw [GradedModuleCat.mem_shiftObj_piece_iff, mem_dividedPowerModule_piece_iff]
  have ha : (artinMonomialBasis R n a).IsWeightedHomogeneous (fun _ ↦ (2 : ℤ))
      (2 * ∑ r : Fin n, (a r : ℤ)) := by
    rw [artinMonomialBasis_apply, Finset.mul_sum]
    apply IsWeightedHomogeneous.prod
    intro r _
    simpa [nsmul_eq_mul, mul_comm] using
      (isWeightedHomogeneous_X R (fun _ : Fin n ↦ (2 : ℤ)) r).pow (a r : ℕ)
  have h := polynomialRepresentation_isWeightedHomogeneous hx ha
  rw [← mem_weightedHomogeneousSubmodule, ← smul_eq_polynomialRepresentation] at h
  have he := (dividedPowerModuleEquiv_mem_iff
    ((dividedPowerModuleEquiv R n).symm (x • artinMonomialBasis R n a))
    (p + 2 * ∑ r : Fin n, (a r : ℤ) - 2 * (n.choose 2 : ℤ))).mp
      (by simpa only [sub_add_cancel, LinearEquiv.apply_symm_apply] using h)
  have hcoord : regularEquivSum R n x a =
      (dividedPowerModuleEquiv R n).symm (x • artinMonomialBasis R n a) := by
    rw [← regularModuleEquivDividedPower_apply]
    exact congrFun ((DirectSum.linearEquivFunOnFintype (NilHeckeAlgebra R n)
      (ArtinExponent n) (fun a ↦ summand R n a)).apply_symm_apply
        (regularModuleEquivDividedPower R n x)) a
  rw [LinearEquiv.coe_toLinearMap, hcoord]
  convert he using 1
  congr 1
  ring

variable (R n) in
/-- The regular nilHecke module is the direct sum of normalized divided-power projectives,
with the summand indexed by `a` shifted by `choose n 2 - 2|a|`. -/
def regularModuleIsoDividedPower :
    GradedModuleCat.regular (𝒜 := gradedPiece R n) ≅
      GradedModuleCat.directSumObj (fun a : ArtinExponent n ↦
        (dividedPowerModule R n).shiftObj
          ((n.choose 2 : ℤ) - 2 * ∑ r : Fin n, (a r : ℤ))) :=
  GradedModuleCat.isoMk (regularEquivSum R n) fun p x ↦
    (regularEquivSum_homogeneous.linearEquiv_mem_piece_iff p x).symm

/-- A component of the graded decomposition is the same staircase lift as in the ungraded
regular-module decomposition. -/
@[simp]
theorem regularModuleIsoDividedPower_hom_apply (x : NilHeckeAlgebra R n) (a : ArtinExponent n) :
    (regularModuleIsoDividedPower R n).hom.hom x a =
      (dividedPowerModuleEquiv R n).symm (x • artinMonomialBasis R n a) := by
  rw [← regularModuleEquivDividedPower_apply]
  exact congrFun ((DirectSum.linearEquivFunOnFintype (NilHeckeAlgebra R n)
    (ArtinExponent n) (fun a ↦ summand R n a)).apply_symm_apply
      (regularModuleEquivDividedPower R n x)) a

/-- The inverse graded decomposition reconstructs the polynomial operator by evaluating its
left-ideal components at the staircase monomial. -/
@[simp]
theorem polynomialRepresentation_regularModuleIsoDividedPower_inv
    (z : GradedModuleCat.directSumObj (fun a : ArtinExponent n ↦
      (dividedPowerModule R n).shiftObj
        ((n.choose 2 : ℤ) - 2 * ∑ r : Fin n, (a r : ℤ)))) :
    polynomialRepresentation R n ((regularModuleIsoDividedPower R n).inv.hom z) =
      (artinMonomialBasis R n).constr (symmetricSubalgebra (Fin n) R)
        (fun a ↦ dividedPowerModuleEquiv R n (z a)) := by
  simp only [regularModuleIsoDividedPower, GradedModuleCat.isoMk_inv_hom,
    LinearEquiv.coe_toLinearMap, regularEquivSum, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm]
  exact polynomialRepresentation_regularModuleEquivDividedPower_symm _

end TauCeti.NilHeckeAlgebra
