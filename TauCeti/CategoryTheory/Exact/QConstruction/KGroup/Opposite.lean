/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.QConstruction.KGroup.DirectSum
public import TauCeti.CategoryTheory.Exact.QConstruction.Opposite
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.FundamentalGroupoid
import TauCeti.CategoryTheory.Groupoid.Basic

/-!
# K-groups of the opposite exact category

The Q-constructions of an exact category `E` and of its opposite `E.op` are isomorphic, by a functor
`Q(E) ⥤ Q(E.op)` that is the identity on objects and exchanges the Q-morphisms of inflations with
those of deflations. So `E` and `E.op` have the same K-groups.

The functor reverses the loop of every object: the loop of `X` runs along the inflation `0 ↣ X` and
back along the deflation `X ↠ 0`, and the functor exchanges the two. The isomorphism
`K_n(E) ≃* K_n(E.op)` of this file is therefore the homomorphism induced by the functor followed by
inversion, which is a homomorphism because the K-groups are commutative. With this sign the
isomorphism sends the loop class of `X` in `K₀(E)` to the loop class of `op X` in `K₀(E.op)`.

## Main definitions

* `TauCeti.ExactStructure.KGroup.opEquiv`: the isomorphism `K_n(E) ≃* K_n(E.op)`.

## Main results

* `TauCeti.ExactStructure.KGroup.opEquiv_loopClass`: on `K₀` the isomorphism sends the loop class of
  `X` to that of `op X`.
* `TauCeti.ExactStructure.KGroup.opEquiv_map`: the isomorphism is natural in conflation-exact
  functors.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §2, pp. 99--104.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter IV,
  Elementary properties 6.4, pp. IV.55--IV.56.
-/

public section

open CategoryTheory Limits ZeroObject TauCeti.CategoryTheory
open TauCeti.CategoryTheory.classifyingSpace
open scoped IsMulCommutative

universe v u

namespace TauCeti.ExactStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C) (n : ℕ)

/-- The Q-isomorphism from the image of `0` under `Q(E) ⥤ Q(E.op)` to the zero object. -/
private noncomputable def opZeroIso :
    (QConstruction.opFunctor E).obj (QConstruction.mk E 0) ≅ QConstruction.mk E.op 0 :=
  QConstruction.ofIso (isZero_zero C).op.isoZero

/-- **The K-groups of the opposite exact category** are those of `E`. The isomorphism is the
homomorphism induced by the functor `Q(E) ⥤ Q(E.op)`, followed by inversion, so that on `K₀` it
sends the loop class of `X` to that of `op X`
(`TauCeti.ExactStructure.KGroup.opEquiv_loopClass`). -/
noncomputable def KGroup.opEquiv : E.KGroup n ≃* E.op.KGroup n :=
  have : (QConstruction.opFunctor E).IsEquivalence :=
    (QConstruction.opEquiv E).isEquivalence_functor
  (MulEquiv.ofBijective ((QConstruction.opFunctor E).classifyingSpaceHomotopyGroupHom
      E.opZeroIso.hom) (Functor.classifyingSpaceHomotopyGroupHom_bijective _ _)).trans
    (MulEquiv.inv (E.op.KGroup n))

/-- The isomorphism `KGroup.opEquiv` sends `a` to the inverse, in the group `K_n(E.op)`, of the
image of `a` under the homomorphism induced by the functor `Q(E) ⥤ Q(E.op)`, for any Q-morphism `f`
used to move the base point. -/
theorem KGroup.opEquiv_apply (f : (QConstruction.opFunctor E).obj (QConstruction.mk E 0) ⟶
      QConstruction.mk E.op 0) (a : E.KGroup n) :
    KGroup.opEquiv E n a =
      ((QConstruction.opFunctor E).classifyingSpaceHomotopyGroupHom f a)⁻¹ := by
  rw [(QConstruction.subsingleton_hom_of_isZero (E := E.op) (Opposite.op (0 : C))
    (isZero_zero Cᵒᵖ)).elim f E.opZeroIso.hom]
  -- This is the definition of `KGroup.opEquiv`.
  rfl

/-- The inverse isomorphism `(KGroup.opEquiv E n).symm` sends `b` to the inverse, in the group
`K_n(E)`, of the image of `b` under the homomorphism induced by the functor `Q(E.op) ⥤ Q(E)`, for
any Q-morphism `f` used to move the base point. -/
theorem KGroup.opEquiv_symm_apply (f : (QConstruction.unopFunctor E).obj (QConstruction.mk E.op 0) ⟶
      QConstruction.mk E 0) (b : E.op.KGroup n) :
    (KGroup.opEquiv E n).symm b =
      ((QConstruction.unopFunctor E).classifyingSpaceHomotopyGroupHom f b)⁻¹ := by
  rw [MulEquiv.symm_apply_eq, map_inv, KGroup.opEquiv_apply E n E.opZeroIso.hom, inv_inv,
    ← MonoidHom.comp_apply, ← Functor.classifyingSpaceHomotopyGroupHom_comp,
    QConstruction.classifyingSpaceHomotopyGroupHom_eq_of_natTrans
      (eqToHom (QConstruction.unopFunctor_comp_opFunctor E)) _ (𝟙 (QConstruction.mk E.op 0)),
    Functor.classifyingSpaceHomotopyGroupHom_id, MonoidHom.id_apply]

variable {E}

/-- **Opposite duality on `K₀`** sends the loop class of `X` to the loop class of `op X`. -/
@[simp]
theorem KGroup.opEquiv_loopClass (X : C) :
    KGroup.opEquiv E 0 (E.loopClass X) = E.op.loopClass (Opposite.op X) := by
  -- The functor `Q(E) ⥤ Q(E.op)` exchanges the two arrows of the loop, so it reverses the loop.
  have h := pi1MulEquivFundamentalGroup_classifyingSpaceHomotopyGroupHom
    (QConstruction.opFunctor E) E.opZeroIso.hom
    ((QConstruction.comp_ofDeflation_zero _ _).trans
      (QConstruction.opFunctor_map_ofInflation _ (E.isInflation_zero X)).symm)
    ((QConstruction.comp_ofInflation_zero _ _).trans
      (QConstruction.opFunctor_map_ofDeflation _ (E.isDeflation_zero X)).symm)
    (E.pi1MulEquivFundamentalGroup_loopClass_eq_map_comp_inv X)
  apply HomotopyGroup.pi1MulEquivFundamentalGroup.injective
  rw [KGroup.opEquiv_apply E 0 E.opZeroIso.hom, map_inv,
    pi1MulEquivFundamentalGroup_loopClass_eq_map_comp_inv]
  -- In `h` the loop passes through `(QConstruction.opFunctor E).obj (mk E X)`, which reduces to
  -- `mk E.op (op X)` only by unfolding.
  exact (congrArg _ h).trans (Groupoid.inv_endOf_comp_inv _ _)

/-- The inverse of opposite duality on `K₀` sends the loop class of an object `X` of the opposite
category to the loop class of `X.unop`. -/
@[simp]
theorem KGroup.opEquiv_symm_loopClass (X : Cᵒᵖ) :
    (KGroup.opEquiv E 0).symm (E.op.loopClass X) = E.loopClass X.unop :=
  (MulEquiv.symm_apply_eq _).2 (KGroup.opEquiv_loopClass X.unop).symm

/-- **Naturality of opposite duality.** The isomorphisms `K_n(E) ≃* K_n(E.op)` commute with the maps
induced by a conflation-exact functor `F` and by its opposite. -/
@[simp]
theorem KGroup.opEquiv_map {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D]
    [HasBinaryBiproducts D] {E' : ExactStructure D} {F : C ⥤ D} [F.Additive]
    (hF : E.IsConflationExact E' F) (n : ℕ) (a : E.KGroup n) :
    KGroup.opEquiv E' n (KGroup.map hF n a) = KGroup.map hF.op n (KGroup.opEquiv E n a) := by
  rw [KGroup.opEquiv_apply E' n E'.opZeroIso.hom, KGroup.opEquiv_apply E n E.opZeroIso.hom, map_inv,
    KGroup.map_def, KGroup.map_def, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply,
    ← Functor.classifyingSpaceHomotopyGroupHom_comp,
    ← Functor.classifyingSpaceHomotopyGroupHom_comp,
    QConstruction.classifyingSpaceHomotopyGroupHom_eq_of_natTrans
      (eqToHom (QConstruction.opFunctor_comp_map hF).symm)]

end TauCeti.ExactStructure
