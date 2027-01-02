/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
public import TauCeti.AlgebraicGeometry.Stack.QCoh.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Colimits
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Preadditive

/-!
# Quasi-coherent modules on a stack form an additive category with colimits

Let `X` be a stack in groupoids over schemes. Morphisms of quasi-coherent modules on `X` are added
value by value, and the colimit of a small diagram of quasi-coherent modules on `X` has as value at
an object `x` of `X(T)` the colimit of the values at `x`. Both hold for every stack in groupoids,
without an atlas, because pullback along an arbitrary morphism of schemes is additive and preserves
colimits. So `QCoh X` is an additive category with small colimits. Its zero object, its biproducts
and its cokernels are computed by every evaluation `F ↦ F_x`, and a morphism is an epimorphism if
and only if all its values are.

Evaluation does not preserve kernels: on the stack of a scheme, the value of a morphism at
`f : T ⟶ U` is its pullback along `f`, which need not be flat.

Quasi-coherent modules on `X` are also a full subcategory of all modules on the fppf site of `X`.
The inclusion, which is not formalized here, is right exact but in general not left exact, for the
same reason.

The Stacks Project proves that `QCoh X` is an abelian category for an algebraic stack `X`
(Lemma 96.15.1 (06WV)). The results here are the part of this statement which does not need an
atlas.

## Main declarations

In the namespace `TauCeti.AlgebraicGeometry.Stacks.QCoh`:

* `valueMap_zero`, `valueMap_add`, `valueMap_neg`, `valueMap_sub`: the values of the operations on
  morphisms. The preadditive structure is
  `CategoryTheory.Pseudofunctor.StrongTrans.instPreadditive`.
* `additive_evaluation` and `additive_pullback`.
* `hasColimitsOfShape`, `preservesColimitsOfShape_evaluation` and
  `preservesColimitsOfShape_pullback`: small colimits exist, and are preserved by evaluation and by
  pullback along morphisms of stacks.
* `hasZeroObject` and `hasFiniteBiproducts`.
* `cokernelValueIso`: the value of a cokernel is the cokernel of the values.
* `epi_iff_forall_epi_valueMap_app`: epimorphisms are detected on values.

## References

* [Stacks Project, Lemma 96.15.1](https://stacks.math.columbia.edu/tag/06WV)
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

universe w w' u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

namespace Descent

variable {J : Type w} [Category.{w'} J] [EssentiallySmall.{u} J]

/-- The fibres of the pseudofunctor of quasi-coherent modules have small colimits. -/
instance hasColimitsOfShape_qcohPseudofunctor_obj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    HasColimitsOfShape J (qcohPseudofunctor.obj T) :=
  inferInstanceAs (HasColimitsOfShape J (QuasicoherentSheaf T.as.unop))

/-- The transition functors of the pseudofunctor of quasi-coherent modules preserve small
colimits. -/
instance preservesColimitsOfShape_qcohPseudofunctor_map {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : T ⟶ T') : PreservesColimitsOfShape J (qcohPseudofunctor.map f).toFunctor := by
  rw [qcohPseudofunctor_map_toFunctor]
  exact QuasicoherentSheaf.preservesColimitsOfShape_pullback _

end Descent

namespace Stacks.QCoh

open StackInGroupoids
open TauCeti.AlgebraicGeometry.Descent (qcohPseudofunctor)

variable {X Y : StackInGroupoids.{u}} {T : Scheme.{u}}

section Additive

/-- The values of the zero morphism are zero. -/
@[simp]
lemma valueMap_zero (F G : QCoh X) (T : Scheme.{u}) : valueMap (0 : F ⟶ G) T = 0 :=
  -- defeq: `valueMap` is the component of a modification, by definition.
  Pseudofunctor.StrongTrans.zero_as_app_toNatTrans _

variable {F G : QCoh X} (φ ψ : F ⟶ G)

/-- The values of a sum of morphisms are the sums of the values. -/
@[simp]
lemma valueMap_add : valueMap (φ + ψ) T = valueMap φ T + valueMap ψ T :=
  -- defeq: `valueMap` is the component of a modification, by definition.
  Pseudofunctor.StrongTrans.add_as_app_toNatTrans φ ψ _

/-- The values of the negative of a morphism are the negatives of the values. -/
@[simp]
lemma valueMap_neg : valueMap (-φ) T = -valueMap φ T :=
  -- defeq: `valueMap` is the component of a modification, by definition.
  Pseudofunctor.StrongTrans.neg_as_app_toNatTrans φ _

/-- The values of a difference of morphisms are the differences of the values. -/
@[simp]
lemma valueMap_sub : valueMap (φ - ψ) T = valueMap φ T - valueMap ψ T :=
  -- defeq: `valueMap` is the component of a modification, by definition.
  Pseudofunctor.StrongTrans.sub_as_app_toNatTrans φ ψ _

/-- Evaluation at an object of a stack is additive. -/
instance additive_evaluation (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    (evaluation x).Additive :=
  Pseudofunctor.StrongTrans.additive_evaluation x

/-- Pullback of quasi-coherent modules along a morphism of stacks is additive. -/
instance additive_pullback (f : Hom X Y) : (pullback f).Additive :=
  Pseudofunctor.StrongTrans.additive_precomp (G := qcohPseudofunctor.{u}) f

/-- The equivalence between the quasi-coherent modules on the stack of a scheme and on the scheme is
additive. -/
instance additive_ofSchemeEquiv_functor (U : Scheme.{u}) : (ofSchemeEquiv U).functor.Additive := by
  rw [ofSchemeEquiv_functor]
  infer_instance

end Additive

section Colimits

variable {J : Type w} [Category.{w'} J] [EssentiallySmall.{u} J]

/-- **Quasi-coherent modules on a stack have small colimits.** -/
instance hasColimitsOfShape : HasColimitsOfShape J (QCoh X) :=
  Pseudofunctor.StrongTrans.hasColimitsOfShape

/-- Small colimits of quasi-coherent modules on a stack are computed on values. -/
instance preservesColimitsOfShape_evaluation (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    PreservesColimitsOfShape J (evaluation x) :=
  Pseudofunctor.StrongTrans.preservesColimitsOfShape_evaluation x

/-- Pullback along a morphism of stacks preserves small colimits; in particular it is right
exact. -/
instance preservesColimitsOfShape_pullback (f : Hom X Y) :
    PreservesColimitsOfShape J (pullback f) :=
  Pseudofunctor.StrongTrans.preservesColimitsOfShape_precomp (G := qcohPseudofunctor.{u}) f

/-- Evaluation at an object of a stack is right exact. -/
instance preservesFiniteColimits_evaluation (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    PreservesFiniteColimits (evaluation x) where
  preservesFiniteColimits _ _ _ := inferInstance

/-- Pullback along a morphism of stacks is right exact. -/
instance preservesFiniteColimits_pullback (f : Hom X Y) :
    PreservesFiniteColimits (pullback f) where
  preservesFiniteColimits _ _ _ := inferInstance

/-- Quasi-coherent modules on a stack have finite colimits. -/
instance hasFiniteColimits : HasFiniteColimits (QCoh X) where
  out _ _ _ := inferInstance

/-- The zero quasi-coherent module on a stack. Its values are zero because evaluation is
additive. -/
instance hasZeroObject : HasZeroObject (QCoh X) :=
  hasZeroObject_of_hasInitial_object

/-- Quasi-coherent modules on a stack have finite biproducts. They are computed on values because
evaluation is additive. -/
instance hasFiniteBiproducts : HasFiniteBiproducts (QCoh X) :=
  HasFiniteBiproducts.of_hasFiniteCoproducts

variable {F G : QCoh X} (φ : F ⟶ G)

/-- **Cokernels on a stack are computed on values**: the value at `x` of the cokernel of a morphism
of quasi-coherent modules is the cokernel of its value at `x`. -/
noncomputable def cokernelValueIso (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    ((cokernel φ).value T).obj x ≅ cokernel ((valueMap φ T).app x) :=
  PreservesCokernel.iso (evaluation x) φ

/-- The isomorphism `cokernelValueIso` identifies the value of the projection to the cokernel with
the projection to the cokernel of the values. -/
@[reassoc (attr := simp)]
lemma valueMap_cokernel_π_app_comp_cokernelValueIso_hom
    (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    (valueMap (cokernel.π φ) T).app x ≫ (cokernelValueIso φ x).hom =
      cokernel.π ((valueMap φ T).app x) :=
  PreservesCokernel.π_iso_hom (evaluation x) φ

/-- The inverse of `cokernelValueIso` identifies the projection to the cokernel of the values with
the value of the projection to the cokernel. -/
@[reassoc (attr := simp)]
lemma cokernel_π_comp_cokernelValueIso_inv (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    cokernel.π ((valueMap φ T).app x) ≫ (cokernelValueIso φ x).inv =
      (valueMap (cokernel.π φ) T).app x := by
  rw [Iso.comp_inv_eq, valueMap_cokernel_π_app_comp_cokernelValueIso_hom]

/-- A morphism of quasi-coherent modules on a stack is an epimorphism if and only if its values
are. -/
theorem epi_iff_forall_epi_valueMap_app :
    Epi φ ↔ ∀ (T : Scheme.{u}) (x : X.toSchPseudofunctor.obj (.mk (op T))),
      Epi ((valueMap φ T).app x) := by
  refine (Pseudofunctor.StrongTrans.epi_iff_forall_epi_app φ).trans
    ⟨fun h T x ↦ ?_, fun h T x ↦ ?_⟩
  -- defeq: `valueMap φ T` is the component of `φ` at `T`, by definition.
  · exact h (.mk (op T)) x
  · exact h T.as.unop x

end Colimits

end Stacks.QCoh

end TauCeti.AlgebraicGeometry
