/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Grading
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Action

/-!
# Gradings are actions of diagonalizable group schemes

Let `ι` be an additive commutative group and `D(ι) = Spec R[ι]` the diagonalizable group scheme
over `Spec R` with character group `ι`. An action of `D(ι)` on an affine scheme `Spec A` over
`Spec R` is the same as an `ι`-grading of the `R`-algebra `A`. For `ι = ℤ` these are the actions
of the multiplicative group `𝔾ₘ`.

The bijection is the composite of `TauCeti.ComoduleAlgebra.specModObjEquiv`, by which actions are
coactions, and `TauCeti.ComoduleAlgebra.addMonoidAlgebraEquiv`, by which coactions of `R[ι]` are
gradings. The action is a left action, `g • x = x · g⁻¹`, so on points with values in an algebra a
function of degree `i` is multiplied by the inverse of the value of the character `i`.

## Main declarations

* `TauCeti.ComoduleAlgebra.gradingEquivSpecModObj`: gradings of `A` are actions of `D(ι)` on
  `Spec A`.
* `TauCeti.GradedAlgebra.gradingEquivSpecModObj_apply`: the action of a graded algebra is the action
  of its comodule algebra `TauCeti.GradedAlgebra.comoduleAlgebra`.
* `TauCeti.GradedAlgebra.isModHom_specModObj_iff`: a morphism of affine schemes is equivariant if
  and only if the algebra homomorphism preserves degrees.

## References

* M. Demazure, A. Grothendieck et al., *Schémas en groupes* (SGA 3), Exp. I, 4.7.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti

noncomputable section

variable (R ι A : Type u) [CommRing R] [AddCommGroup ι] [DecidableEq ι] [CommRing A] [Algebra R A]

/-- **Gradings are actions of diagonalizable group schemes.** The `ι`-gradings of a commutative
`R`-algebra `A` are the actions of `Spec R[ι]` on `Spec A` over `Spec R`. -/
def ComoduleAlgebra.gradingEquivSpecModObj :
    {𝒜 : ι → Submodule R A // DirectSum.IsInternal 𝒜 ∧ SetLike.GradedMonoid 𝒜} ≃
      ModObj ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
          (op (CommHopfAlgCat.of R (AddMonoidAlgebra R ι)))).X
        ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) :=
  (addMonoidAlgebraEquiv R ι A).symm.trans (specModObjEquiv R (AddMonoidAlgebra R ι) A)

variable {R ι A}

/-- The action attached to the grading of a graded algebra is the action of its comodule algebra
`TauCeti.GradedAlgebra.comoduleAlgebra`. -/
theorem GradedAlgebra.gradingEquivSpecModObj_apply (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] :
    ComoduleAlgebra.gradingEquivSpecModObj R ι A
        ⟨𝒜, DirectSum.Decomposition.isInternal 𝒜, inferInstance⟩ =
      letI := comoduleAlgebra 𝒜
      ComoduleAlgebra.specModObj R (AddMonoidAlgebra R ι) A := by
  rw [ComoduleAlgebra.gradingEquivSpecModObj, Equiv.trans_apply,
    addMonoidAlgebraEquiv_symm_eq_comoduleAlgebra, ComoduleAlgebra.specModObjEquiv_apply]

/-- The weight submodules of the coaction of an action of `Spec R[ι]` on `Spec A` are the grading
of `A` attached to this action. -/
theorem ComoduleAlgebra.coe_gradingEquivSpecModObj_symm_specModObj
    [ComoduleAlgebra R (AddMonoidAlgebra R ι) A] :
    ((gradingEquivSpecModObj R ι A).symm (specModObj R (AddMonoidAlgebra R ι) A) :
      ι → Submodule R A) = Comodule.addWeightSpace R ι A := by
  rw [gradingEquivSpecModObj, Equiv.symm_trans_apply, Equiv.symm_symm,
    (specModObjEquiv R (AddMonoidAlgebra R ι) A).symm_apply_eq.mpr
      (specModObjEquiv_apply R (AddMonoidAlgebra R ι) A inferInstance).symm,
    coe_addMonoidAlgebraEquiv_apply]

variable {B : Type u} [CommRing B] [Algebra R B]

/-- **Equivariant morphisms are graded homomorphisms.** Let `A` and `B` be graded `R`-algebras. The
morphism `Spec B ⟶ Spec A` of an algebra homomorphism `f` is equivariant for the actions of
`Spec R[ι]` given by the gradings if and only if `f` maps elements of degree `i` to elements of
degree `i`. -/
theorem GradedAlgebra.isModHom_specModObj_iff (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ι → Submodule R B) [GradedAlgebra ℬ] (f : A →ₐ[R] B) :
    letI := comoduleAlgebra 𝒜
    letI := comoduleAlgebra ℬ
    letI := ComoduleAlgebra.specModObj R (AddMonoidAlgebra R ι) A
    letI := ComoduleAlgebra.specModObj R (AddMonoidAlgebra R ι) B
    IsModHom ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (op (CommHopfAlgCat.of R (AddMonoidAlgebra R ι)))).X
        ((AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op) ↔
      ∀ i, ∀ a ∈ 𝒜 i, f a ∈ ℬ i := by
  let := comoduleAlgebra 𝒜
  let := comoduleAlgebra ℬ
  rw [ComoduleAlgebra.specModObj_isModHom_iff]
  refine ⟨fun h i a ha ↦ ?_, fun h ↦ AlgHom.ext fun a ↦ ?_⟩
  · have h := AlgHom.congr_fun h a
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ComoduleAlgebra.coactAlgHom_apply,
      ComoduleAlgebra.coactAlgHom_apply, coact_comoduleAlgebra_of_mem 𝒜 ha,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at h
    rw [← addWeightSpace_comoduleAlgebra ℬ i, Comodule.mem_addWeightSpace, h]
  · induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | @homogeneous i a =>
      rw [AlgHom.comp_apply, AlgHom.comp_apply, ComoduleAlgebra.coactAlgHom_apply,
        ComoduleAlgebra.coactAlgHom_apply, coact_comoduleAlgebra_of_mem 𝒜 a.property,
        coact_comoduleAlgebra_of_mem ℬ (h i a a.property), Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply]

end

end TauCeti
