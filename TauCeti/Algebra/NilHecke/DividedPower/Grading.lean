/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.DividedPower.Basic
public import TauCeti.Algebra.NilHecke.Polynomial.DividedPower
public import TauCeti.Algebra.Category.GradedModuleCat.Abelian

import TauCeti.Algebra.DirectSum.Module
import TauCeti.RingTheory.Idempotents.DirectPower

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

In elements, the decomposition is a splitting `1 = ∑ₐ gₐ tₐ` with `tₐ g_b = δ_(ab) eₙ`, where
`gₐ ∈ NHₙeₙ` and `tₐ` are homogeneous of opposite degrees
(`TauCeti.NilHeckeAlgebra.exists_mul_eq_ite_and_sum_mul_eq_one`). Elements transport along
algebra maps out of `NHₙ`, which is how the graded decomposition reaches the constant-colour
blocks of quiver Hecke algebras.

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

/-- The `a`-th coordinate of `regularEquivSum` is that of the ungraded decomposition. -/
private theorem coe_regularEquivSum_apply (x : NilHeckeAlgebra R n) (a : ArtinExponent n) :
    (regularEquivSum R n x a : NilHeckeAlgebra R n) = regularModuleEquivDividedPower R n x a :=
  congrArg Subtype.val (DirectSum.linearEquivFunOnFintype_symm_apply
    (M := fun a ↦ summand R n a) (NilHeckeAlgebra R n) (ArtinExponent n)
    (regularModuleEquivDividedPower R n x) a)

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
  rw [LinearEquiv.coe_toLinearMap, coe_regularEquivSum_apply,
    regularModuleEquivDividedPower_apply]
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
  exact Subtype.ext (coe_regularEquivSum_apply x a)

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

/-- An operator has degree `p` exactly when, for each Artin exponent `a`, its divided-power
component indexed by `a` has degree `p + 2|a| - 2 choose n 2` in `NHₙ`. -/
theorem mem_gradedPiece_iff_forall_regularModuleEquivDividedPower_mem
    {x : NilHeckeAlgebra R n} {p : ℤ} :
    x ∈ gradedPiece R n p ↔ ∀ a : ArtinExponent n,
      (regularModuleEquivDividedPower R n x a : NilHeckeAlgebra R n) ∈
        gradedPiece R n (p + 2 * ∑ r : Fin n, (a r : ℤ) - 2 * n.choose 2) := by
  rw [← GradedModuleCat.regular_grading_piece (𝒜 := gradedPiece R n) p,
    ← regularEquivSum_homogeneous.linearEquiv_mem_piece_iff p x, InternalGrading.directSum_piece,
    InternalGrading.mem_directSumPiece_iff]
  refine forall_congr' fun a ↦ ?_
  rw [GradedModuleCat.mem_shiftObj_piece_iff, mem_dividedPowerModule_piece_iff]
  rw [coe_regularEquivSum_apply]
  congr! 2
  ring

variable (R n) in
/-- **The graded divided-power decomposition, in elements.** There are `gₐ ∈ NHₙeₙ` and
`tₐ ∈ NHₙ`, indexed by the Artin exponents, with `tₐ g_b = δ_(ab) eₙ` and `∑ₐ gₐ tₐ = 1`, where
`gₐ` is homogeneous of degree `2|a| - 2 choose n 2` and `tₐ` of the opposite degree. They
transport the graded decomposition of the regular module along homomorphisms out of `NHₙ`. -/
theorem exists_mul_eq_ite_and_sum_mul_eq_one :
    ∃ g t : ArtinExponent n → NilHeckeAlgebra R n,
      (∀ a, g a * dividedPowerIdempotent R n = g a) ∧
      (∀ a b, t a * g b = if a = b then dividedPowerIdempotent R n else 0) ∧
      ∑ a, g a * t a = 1 ∧
      (∀ a, g a ∈ gradedPiece R n (2 * ∑ r : Fin n, (a r : ℤ) - 2 * n.choose 2)) ∧
      (∀ a, t a ∈ gradedPiece R n (2 * n.choose 2 - 2 * ∑ r : Fin n, (a r : ℤ))) := by
  classical
  set Φ := regularModuleEquivDividedPower R n
  have hf := isIdempotentElem_dividedPowerIdempotent R n
  -- The regular module, read as the left ideal generated by `1`, so that `gₐ` is the `a`-th
  -- component of the image of `1`, and `tₐ` the preimage of `eₙ` at `a`.
  let Ψ := (LinearEquiv.ofTop _ Ideal.span_singleton_one).trans Φ
  refine ⟨fun a ↦ Φ 1 a, fun a ↦ Φ.symm (Pi.single a (spanSingletonGenerator _)), fun a ↦ ?_,
    fun a b ↦ ?_, ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · exact (mem_span_singleton_iff_mul_eq_self hf).1 (Φ 1 a).property
  · simpa only [Ψ, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
      LinearEquiv.ofTop_apply, LinearEquiv.coe_ofTop_symm_apply,
      coe_spanSingletonGenerator] using
      coe_symm_single_mul_coe_apply_eq_ite Ψ IsIdempotentElem.one a b
  · simpa only [Ψ, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
      LinearEquiv.ofTop_apply, LinearEquiv.coe_ofTop_symm_apply,
      coe_spanSingletonGenerator] using sum_coe_apply_mul_coe_symm_single_eq Ψ hf
  · simpa only [zero_add] using (mem_gradedPiece_iff_forall_regularModuleEquivDividedPower_mem
      (x := (1 : NilHeckeAlgebra R n)) (p := 0)).1 (SetLike.one_mem_graded _) a
  · rw [mem_gradedPiece_iff_forall_regularModuleEquivDividedPower_mem]
    intro b
    simp only [Φ, LinearEquiv.apply_symm_apply, Pi.single_apply]
    split_ifs with hba
    · subst hba
      convert dividedPowerIdempotent_mem_gradedPiece (R := R) (n := n) using 2
      · ring
      · exact coe_spanSingletonGenerator _
    · exact zero_mem _

end TauCeti.NilHeckeAlgebra
