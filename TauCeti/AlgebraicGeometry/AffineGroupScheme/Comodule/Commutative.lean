/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Action
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Actions of commutative affine group schemes from comodule algebras

A right comodule algebra `A` over a commutative Hopf algebra `H` represents a right action of
`G = Spec H` on `Spec A`. If `G` is commutative, that is, if `H` is cocommutative, then
`g • x = x · g` is a left action, and no inverse is needed. This is the convention for gradings: for
`H = R[ι]`, a function `a` of degree `i` satisfies `a (g • x) = χ^i(g) a(x)`.

This action is `TauCeti.ComoduleAlgebra.specModObj`, whose action is `g • x = x · g⁻¹`, for the
corestriction of the coaction along the antipode.

## Main declarations

* `TauCeti.ComoduleAlgebra.specModObjOfIsCocomm`: the action `g • x = x · g` of `Spec H` on
  `Spec A`.
* `TauCeti.ComoduleAlgebra.specModObjOfIsCocomm_smul_map`: this action on points with values in an
  algebra.
* `TauCeti.ComoduleAlgebra.specModObjOfIsCocomm_isModHom_iff`: a morphism of affine schemes is
  equivariant if and only if the algebra homomorphism is colinear.
* `TauCeti.ComoduleAlgebra.specModObjOfIsCocommEquiv`: every action arises in this way from exactly
  one comodule algebra structure.
-/

public section

open CategoryTheory Opposite
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj

namespace TauCeti.ComoduleAlgebra

universe u

noncomputable section

attribute [local instance] algSpecBraided

variable (R H A : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H] [Coalgebra.IsCocomm R H]
  [CommRing A] [Algebra R A]

variable {R H A} in
private theorem map_antipode_map_antipode (t : A ⊗[R] H) :
    Algebra.TensorProduct.map (AlgHom.id R A) (HopfAlgebra.antipodeBialgHom (R := R)).toAlgHom
      (Algebra.TensorProduct.map (AlgHom.id R A)
        (HopfAlgebra.antipodeBialgHom (R := R)).toAlgHom t) = t := by
  induction t with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a h => simp

private theorem corestrict_antipode_corestrict (c : ComoduleAlgebra R H A) :
    (letI := c
     letI := Corestrict (A := A) (HopfAlgebra.antipodeBialgHom (R := R) (A := H))
     Corestrict (A := A) (HopfAlgebra.antipodeBialgHom (R := R) (A := H))) = c := by
  let c' : ComoduleAlgebra R H A :=
    letI := c
    Corestrict (HopfAlgebra.antipodeBialgHom (R := R) (A := H))
  refine ComoduleAlgebra.ext <| Comodule.ext <| LinearMap.ext fun a ↦ ?_
  have h := letI := c; corestrict_coact_apply (HopfAlgebra.antipodeBialgHom (R := R) (A := H)) a
  have h' := letI := c'; corestrict_coact_apply (HopfAlgebra.antipodeBialgHom (R := R) (A := H)) a
  exact h'.trans ((congrArg _ h).trans (map_antipode_map_antipode _))

/-- Corestriction along the antipode is an involution on the coactions of a commutative group. -/
private def corestrictAntipodeEquiv : ComoduleAlgebra R H A ≃ ComoduleAlgebra R H A where
  toFun _ := Corestrict (HopfAlgebra.antipodeBialgHom (R := R) (A := H))
  invFun _ := Corestrict (HopfAlgebra.antipodeBialgHom (R := R) (A := H))
  left_inv c := corestrict_antipode_corestrict R H A c
  right_inv c := corestrict_antipode_corestrict R H A c

/-- **The action `g • x = x · g` of a commutative affine group scheme.** For a comodule algebra `A`
over a commutative and cocommutative Hopf algebra `H`, this is the action of `Spec H` on `Spec A`
that evaluates the coaction at the point of the group, without an inverse. -/
@[instance_reducible]
def specModObjOfIsCocomm [ComoduleAlgebra R H A] :
    ModObj ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))).X
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) :=
  letI := Corestrict (A := A) (HopfAlgebra.antipodeBialgHom (R := R) (A := H))
  specModObj R H A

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
theorem specModObjOfIsCocomm_isModHom_iff {R H A} [CommRing R] [CommRing H] [HopfAlgebra R H]
    [Coalgebra.IsCocomm R H] [CommRing A] [Algebra R A] [ComoduleAlgebra R H A] {B : Type u}
    [CommRing B] [Algebra R B] [ComoduleAlgebra R H B] (f : A →ₐ[R] B) :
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
    specModObj_isModHom_iff (H := H) f
  refine h.trans ?_
  have hσ : (Algebra.TensorProduct.map f (AlgHom.id R H)).comp
      (Algebra.TensorProduct.map (AlgHom.id R A) σ.toAlgHom) =
      (Algebra.TensorProduct.map (AlgHom.id R B) σ.toAlgHom).comp
        (Algebra.TensorProduct.map f (AlgHom.id R H)) :=
    Algebra.TensorProduct.ext' fun a k ↦ by
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rw [corestrict_coactAlgHom, corestrict_coactAlgHom, ← AlgHom.comp_assoc, hσ, AlgHom.comp_assoc,
    AlgHom.comp_assoc]
  exact AlgHom.cancel_left (Function.LeftInverse.injective map_antipode_map_antipode)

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
  specModObjEquiv_apply R H A (corestrictAntipodeEquiv R H A c)

end

end TauCeti.ComoduleAlgebra
