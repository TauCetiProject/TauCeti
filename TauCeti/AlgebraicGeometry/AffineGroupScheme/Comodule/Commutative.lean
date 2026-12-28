/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict.Antipode
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Action

/-!
# Actions of commutative affine group schemes from comodule algebras

A right comodule algebra `A` over a commutative Hopf algebra `H` represents a right action of
`G = Spec H` on `Spec A`. If `G` is commutative, that is, if `H` is cocommutative, then
`g • x = x · g` is a left action, and no inverse is needed. This is the convention for gradings: for
`H = R[ι]`, a function `a` of degree `i` satisfies `a (g • x) = χ^i(g) a(x)`.

This action is `TauCeti.ComoduleAlgebra.specModObj`, whose action is `g • x = x · g⁻¹`, for the
corestriction of the coaction along the antipode. The bijection
`TauCeti.ComoduleAlgebra.specModObjOfIsCocommEquiv` between coactions and actions is the
composite of
`TauCeti.ComoduleAlgebra.corestrictAntipodeEquiv` and `TauCeti.ComoduleAlgebra.specModObjEquiv`.

## Main declarations

* `TauCeti.ComoduleAlgebra.specModObjOfIsCocomm`: the action `g • x = x · g` of `Spec H` on
  `Spec A`.
* `TauCeti.ComoduleAlgebra.specModObjOfIsCocomm_smul`: its action morphism in terms of the flipped
  coaction.
* `TauCeti.ComoduleAlgebra.specModObjOfIsCocomm_smul_map`: this action on points with values in an
  algebra.
* `AlgHom.specModObjOfIsCocomm_isModHom_iff`: a morphism of affine schemes is
  equivariant if and only if the algebra homomorphism is colinear.
* `TauCeti.ComoduleAlgebra.specModObjOfIsCocommEquiv`: every action arises in this way from exactly
  one comodule algebra structure.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj

namespace TauCeti.ComoduleAlgebra

universe u

noncomputable section

attribute [local instance] algSpecBraided

variable (R H A : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H] [Coalgebra.IsCocomm R H]
  [CommRing A] [Algebra R A]

/-- **The action `g • x = x · g` of a commutative affine group scheme.** For a comodule algebra `A`
over a commutative and cocommutative Hopf algebra `H`, this is the action of `Spec H` on `Spec A`
that evaluates the coaction at the point of the group, without an inverse. -/
@[instance_reducible]
def specModObjOfIsCocomm [ComoduleAlgebra R H A] :
    ModObj ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))).X
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) :=
  letI := Corestrict (A := A) (HopfAlgebra.antipodeBialgHom (R := R) (A := H))
  specModObj R H A

/-- The action `specModObjOfIsCocomm` of a coaction is the action `specModObj` of its corestriction
along the antipode. -/
theorem specModObjOfIsCocomm_def [ComoduleAlgebra R H A] :
    specModObjOfIsCocomm R H A =
      letI := Corestrict (A := A) (HopfAlgebra.antipodeBialgHom (R := R) (A := H))
      specModObj R H A :=
  (rfl)

/-- The action `specModObjOfIsCocomm` is the spectrum of the coaction after flipping its two
factors. -/
theorem specModObjOfIsCocomm_smul [ComoduleAlgebra R H A] :
    letI : ModObj
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R H)))
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) :=
        specModObjOfIsCocomm R H A
    ModObj.smul
      (M := (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R H)))
      (X := (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) =
      Functor.LaxMonoidal.μ (AlgebraicGeometry.algSpec (CommRingCat.of R))
        (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A)) ≫
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
        ((β_ (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A))).hom ≫
          (CommAlgCat.ofHom (coactAlgHom R H A)).op) := by
  have h := letI := Corestrict (A := A) (HopfAlgebra.antipodeBialgHom (R := R) (A := H))
    specModObj_smul R H A
  refine h.trans (congrArg (fun f ↦ _ ≫ (AlgebraicGeometry.algSpec (CommRingCat.of R)).map f) ?_)
  rw [corestrict_coactAlgHom, ← lift_snd_fst]
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  simp only [unop_comp, Quiver.Hom.unop_op, CommAlgCat.hom_comp, CommAlgCat.lift_unop_hom,
    Hom.inv_def, CommAlgCat.inv_op_of_unop_hom, CommAlgCat.hom_ofHom, ← AlgHom.comp_assoc]
  refine congrArg (AlgHom.comp · _) (Algebra.TensorProduct.ext' fun a k ↦ ?_)
  simp

/-- The action `specModObjOfIsCocomm` on algebra-valued points evaluates the coaction at the group
point. -/
theorem specModObjOfIsCocomm_smul_map [ComoduleAlgebra R H A] (T : Type u) [CommRing T]
    [Algebra R T] (g : H →ₐ[R] T) (x : A →ₐ[R] T) :
    letI : ModObj
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R H)))
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) :=
        specModObjOfIsCocomm R H A
    (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom g).op •
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom x).op =
    (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
      (CommAlgCat.ofHom ((Algebra.TensorProduct.lift x g (fun _ _ ↦ Commute.all _ _)).comp
        (coactAlgHom R H A))).op := by
  have h := letI := Corestrict (A := A) (HopfAlgebra.antipodeBialgHom (R := R) (A := H))
    specModObj_smul_map R H A T g x
  refine h.trans (congrArg (fun f ↦ (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
    (CommAlgCat.ofHom f).op) ?_)
  rw [corestrict_coactAlgHom, ← AlgHom.comp_assoc]
  refine congrArg (AlgHom.comp · _) (Algebra.TensorProduct.ext' fun a k ↦ ?_)
  simp

/-- **Equivariant morphisms are colinear algebra homomorphisms**, for the action
`specModObjOfIsCocomm`. -/
theorem _root_.AlgHom.specModObjOfIsCocomm_isModHom_iff {R H A} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [Coalgebra.IsCocomm R H] [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
    {B : Type u} [CommRing B] [Algebra R B] [ComoduleAlgebra R H B] (f : A →ₐ[R] B) :
    letI := specModObjOfIsCocomm R H A
    letI := specModObjOfIsCocomm R H B
    IsModHom ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (op (CommHopfAlgCat.of R H))).X
        ((AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op) ↔
      (coactAlgHom R H B).comp f =
        (Algebra.TensorProduct.map f (AlgHom.id R H)).comp (coactAlgHom R H A) := by
  let σ := HopfAlgebra.antipodeBialgHom (R := R) (A := H)
  have h := letI := Corestrict (A := A) σ
    letI := Corestrict (A := B) σ
    AlgHom.specModObj_isModHom_iff (H := H) f
  refine h.trans ?_
  have hσ : (Algebra.TensorProduct.map f (AlgHom.id R H)).comp
      (Algebra.TensorProduct.map (AlgHom.id R A) σ.toAlgHom) =
      (Algebra.TensorProduct.map (AlgHom.id R B) σ.toAlgHom).comp
        (Algebra.TensorProduct.map f (AlgHom.id R H)) := by
    simp only [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
  rw [corestrict_coactAlgHom, corestrict_coactAlgHom, ← AlgHom.comp_assoc, hσ, AlgHom.comp_assoc,
    AlgHom.comp_assoc]
  have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id R B)
      (HopfAlgebra.antipodeBialgHom (R := R) (A := H)).toAlgHom) := by
    rw [HopfAlgebra.antipodeBialgHom_toAlgHom]
    exact Function.LeftInverse.injective TensorProduct.map_antipode_map_antipode
  exact AlgHom.cancel_left hinj

/-- **Actions of a commutative affine group scheme are coactions.** Every action of `Spec H` on
`Spec A` over `Spec R` is `g • x = x · g` for exactly one comodule algebra structure on `A`. -/
def specModObjOfIsCocommEquiv :
    ComoduleAlgebra R H A ≃
      ModObj ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))).X
        ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) :=
  (corestrictAntipodeEquiv R H A).trans (specModObjEquiv R H A)

/-- The action attached to a coaction by `specModObjOfIsCocommEquiv` is `specModObjOfIsCocomm`. -/
theorem specModObjOfIsCocommEquiv_apply (c : ComoduleAlgebra R H A) :
    specModObjOfIsCocommEquiv R H A c = letI := c; specModObjOfIsCocomm R H A :=
  (congrArg (specModObjEquiv R H A) (corestrictAntipodeEquiv_apply c)).trans
    (specModObjEquiv_apply R H A _)

/-- The coaction attached to the action `specModObjOfIsCocomm` is the original one. -/
theorem specModObjOfIsCocommEquiv_symm_specModObjOfIsCocomm [c : ComoduleAlgebra R H A] :
    (specModObjOfIsCocommEquiv R H A).symm (specModObjOfIsCocomm R H A) = c :=
  (Equiv.symm_apply_eq _).mpr (specModObjOfIsCocommEquiv_apply R H A c).symm

end

end TauCeti.ComoduleAlgebra
