/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.OfSheaf
public import TauCeti.CategoryTheory.Sites.Descent.Yoneda

/-!
# The 2-Yoneda lemma for stacks in groupoids

A scheme `T` defines the stack in setoids `h_T = StackInGroupoids.ofScheme T` of its functor of
points, which is an fppf sheaf because the fppf topology is subcanonical. The 2-Yoneda lemma
identifies morphisms of stacks `h_T → 𝒳` with objects of the fibre `𝒳(T)`: evaluating a morphism at
`𝟙 T` is an equivalence between the groupoid of morphisms `h_T → 𝒳` (with invertible modifications
as arrows) and the groupoid `𝒳(T)`, whose inverse sends `x` to the morphism `f ↦ f^* x`. In
particular the automorphisms of the morphism `h_T → 𝒳` attached to `x` are the automorphisms of `x`.
This is how an object `x ∈ 𝒳(T)` is regarded as a morphism `T → 𝒳`, for instance to form 2-fibre
products `T ×_𝒳 𝒴`.

## Main declarations

* `TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv`: the equivalence of groupoids
  `Hom(h_T, 𝒳) ≌ 𝒳(T)`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquivObjCompIso`: under this equivalence,
  precomposition with a morphism of schemes is pullback of objects.

## References

* [Stacks Project, Lemma 004B](https://stacks.math.columbia.edu/tag/004B)
-/

@[expose] public section

open CategoryTheory Opposite Bicategory Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry

universe u

/-- The 2-Yoneda lemma for stacks in groupoids (Stacks, Lemma 004B): evaluation at `𝟙 T` is an
equivalence between the groupoid of morphisms `h_T → 𝒳` (with invertible modifications as
morphisms) and the fibre `𝒳(T)`. Its inverse sends `x` to the morphism whose component at
`f : T' ⟶ T` is `f^* x`. -/
@[stacks 004B]
def yonedaEquiv (T : Scheme.{u}) (𝒳 : StackInGroupoids.{u}) :
    ((ofScheme T).toSchPseudofunctor ⟶ 𝒳.toSchPseudofunctor) ≌
      𝒳.toSchPseudofunctor.obj (.mk (op T)) :=
  Pseudofunctor.yonedaEquiv.{u + 1} 𝒳.toSchPseudofunctor T

@[simp]
lemma yonedaEquiv_functor (T : Scheme.{u}) (𝒳 : StackInGroupoids.{u}) :
    (yonedaEquiv T 𝒳).functor = Pseudofunctor.yonedaEvaluation.{u + 1} 𝒳.toSchPseudofunctor T :=
  rfl

@[simp]
lemma yonedaEquiv_inverse (T : Scheme.{u}) (𝒳 : StackInGroupoids.{u}) :
    (yonedaEquiv T 𝒳).inverse = Pseudofunctor.yonedaPullback.{u + 1} 𝒳.toSchPseudofunctor T :=
  rfl

@[simp]
lemma yonedaEquiv_counitIso (T : Scheme.{u}) (𝒳 : StackInGroupoids.{u}) :
    (yonedaEquiv T 𝒳).counitIso = Pseudofunctor.yonedaCounitIso.{u + 1} 𝒳.toSchPseudofunctor T :=
  rfl

/-- The morphism `h_U ⟶ h_T` of a morphism of schemes `v : U ⟶ T` sends the object `𝟙 U` to the
pullback along `v` of the object `𝟙 T`. -/
lemma ofSheafMap_yoneda_map_app_toFunctor_obj_objEquiv_symm_id {T U : Scheme.{u}} (v : U ⟶ T) :
    ((ofSheafMap (Scheme.fppfTopology.yoneda.map v)).app (.mk (op U))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj U) (op U)).symm (𝟙 U)) =
      ((ofScheme T).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)) := by
  rw [ofSheafMap_def]
  -- The stacks of `T` and `U` are by definition the discrete pseudofunctors of the presheaves `h_T`
  -- and `h_U` (`ofScheme_toSchPseudofunctor`).
  refine (Pseudofunctor.ofPresheafMap_app_toFunctor_obj_objEquiv_symm.{u + 1} (yoneda.map v)
    (𝟙 U)).trans ((Pseudofunctor.eq_map_obj_ofPresheaf_objEquiv_symm_id T _).trans ?_)
  rw [Equiv.apply_symm_apply]
  exact congrArg (fun f : U ⟶ T ↦ ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map
    f.op.toLoc).toFunctor.obj ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (op T)).symm (𝟙 T)))
      (Category.id_comp v)

/-- **Precomposition is pullback under the 2-Yoneda equivalence.** For a morphism `y : h_T ⟶ Y` from
a scheme to a stack in groupoids and a morphism of schemes `v : U ⟶ T`, the object of the composite
of `v` and `y` is isomorphic to the pullback along `v` of the object of `y`. -/
noncomputable def yonedaEquivObjCompIso {Y : StackInGroupoids.{u}} {T U : Scheme.{u}}
    (y : (ofScheme T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor) (v : U ⟶ T) :
    (yonedaEquiv U Y).functor.obj ((ofSheafMap (Scheme.fppfTopology.yoneda.map v) :
        (ofScheme U).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) ≫ y) ≅
      (Y.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj ((yonedaEquiv T Y).functor.obj y) :=
  (y.app (.mk (op U))).toFunctor.mapIso
      (eqToIso (ofSheafMap_yoneda_map_app_toFunctor_obj_objEquiv_symm_id v)) ≪≫
    Pseudofunctor.StrongTrans.naturalityObjIso y v.op.toLoc _

/-- The isomorphism `yonedaEquivObjCompIso` is the naturality isomorphism of `y` along `v`, up to
the identification of the pullback of `𝟙 T` with `v`. -/
lemma yonedaEquivObjCompIso_hom {Y : StackInGroupoids.{u}} {T U : Scheme.{u}}
    (y : (ofScheme T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor) (v : U ⟶ T) :
    (yonedaEquivObjCompIso y v).hom =
      (y.app (.mk (op U))).toFunctor.map
          (eqToHom (ofSheafMap_yoneda_map_app_toFunctor_obj_objEquiv_symm_id v)) ≫
        (Pseudofunctor.StrongTrans.naturalityObjIso y v.op.toLoc _).hom :=
  rfl

end TauCeti.AlgebraicGeometry.StackInGroupoids
