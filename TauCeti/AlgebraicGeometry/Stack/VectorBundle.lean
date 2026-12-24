/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.FixedRank
public import TauCeti.AlgebraicGeometry.LineBundle.PicardGroupoid.Pseudofunctor
public import TauCeti.CategoryTheory.Core
public import TauCeti.CategoryTheory.Sites.Descent.Mapping.Basic
import TauCeti.CategoryTheory.Sites.Descent.Core

/-!
# The stack of vector bundles of rank `n` on a scheme over a base

Let `X` be a scheme over `B`. The pseudofunctor `TauCeti.AlgebraicGeometry.vectorBundleStack n X`
sends a scheme `T` over `B` to the groupoid of vector bundles of rank `n` on `T ×_B X` and their
isomorphisms. It is usually denoted `Bun_n(X/B)`, or `Bun_n` if `X` is a fixed curve over a
field `B`, and it is the mapping stack from `X` to the stack of vector bundles of rank `n`. It is a
stack in groupoids for the fpqc and fppf topologies on schemes over `B`; nothing is assumed about
`X`. Algebraicity, which needs `X` to be proper and flat over `B`, is not treated here.

## Main declarations

* `TauCeti.AlgebraicGeometry.vectorBundleStack n X`: the stack of vector bundles of rank `n` on `X`.
* `TauCeti.AlgebraicGeometry.vectorBundleStack.isStack_fpqcTopology`,
  `TauCeti.AlgebraicGeometry.vectorBundleStack.isStack_fppfTopology`: it is a stack.
* `TauCeti.AlgebraicGeometry.vectorBundleStack.objEquiv`: its fibre over `T` is the groupoid of
  finite locally free sheaves of rank `n` on `T ×_B X`. Base change in `T` is pullback of sheaves
  (`TauCeti.AlgebraicGeometry.vectorBundleStack.mapObjEquivIso`), and so is restriction along a
  morphism `N ⟶ X` (`TauCeti.AlgebraicGeometry.vectorBundleStack.mappingRestrictObjEquivIso`).
* `TauCeti.AlgebraicGeometry.vectorBundleStack.autMulEquiv`: the automorphism group of a point is
  the automorphism group of the vector bundle.
* `TauCeti.AlgebraicGeometry.vectorBundleStack_one`: for `n = 1` it is the Picard stack of `X`. The
  automorphism group of a point over `T` is then the group of global units of `T ×_B X`
  (`TauCeti.AlgebraicGeometry.vectorBundleStack.unitsMulEquivAut`).

## References

* Jochen Heinloth, *Uniformization of 𝒢-bundles*, Math. Ann. 347 (2010), 499–528, for `Bun_𝒢` on a
  curve.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable (n : ℕ) {B : Scheme.{u}}

/-- The stack `Bun_n(X/B)` of vector bundles of rank `n` on a scheme `X` over `B`. Its fibre over a
scheme `T` over `B` is the groupoid of vector bundles of rank `n` on `T ×_B X` and their
isomorphisms. It abbreviates a mapping stack, so the API of `CategoryTheory.Pseudofunctor.mapping`
applies. In particular a morphism `i : N ⟶ X` over `B` gives the restriction morphism
`Pseudofunctor.mappingRestrict _ i : vectorBundleStack n X ⟶ vectorBundleStack n N`. -/
noncomputable abbrev vectorBundleStack (X : Over B) :
    LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  Pseudofunctor.mapping (Descent.vectorBundlePseudofunctor n).core X

/-- For vector bundles of rank one, `vectorBundleStack 1 X` is the Picard stack of `X`: its fibre
over `T` is the groupoid of line bundles on `T ×_B X`. -/
theorem vectorBundleStack_one (X : Over B) :
    vectorBundleStack 1 X = Pseudofunctor.mapping picardGroupoidPseudofunctor X := by
  rw [vectorBundleStack, Descent.vectorBundlePseudofunctor_one, picardGroupoidPseudofunctor_def]

namespace vectorBundleStack

/-- The fibres of the stack of vector bundles of rank `n` on `X` are groupoids. This is not an
instance, because instance search already finds it. -/
theorem isGroupoid_obj (X : Over B) (T : LocallyDiscrete (Over B)ᵒᵖ) :
    IsGroupoid ((vectorBundleStack n X).obj T) :=
  inferInstance

/-- **Vector bundles of rank `n` on `X` form an fpqc stack over `B`.** This is not an instance,
because instance search already finds it. -/
theorem isStack_fpqcTopology (X : Over B) :
    (vectorBundleStack n X).IsStack (Scheme.fpqcTopology.over B) :=
  inferInstance

/-- **Vector bundles of rank `n` on `X` form an fppf stack over `B`.** This is not an instance,
because instance search already finds it. -/
theorem isStack_fppfTopology (X : Over B) :
    (vectorBundleStack n X).IsStack (Scheme.fppfTopology.over B) :=
  inferInstance

/-- The fibre of the stack of vector bundles of rank `n` on `X` over `T` is the groupoid of finite
locally free sheaves of rank `n` on `T ×_B X`. -/
noncomputable def objEquiv (X T : Over B) :
    (vectorBundleStack n X).obj (.mk (op T)) ≌
      Core (FiniteLocallyFreeSheaf.FixedRank (pullback T.hom X.hom) n) :=
  (Descent.vectorBundlePseudofunctorEquiv n _).core

/-- The fibre equivalence does not change the underlying module. -/
@[simp]
lemma objEquiv_functor_obj_of_obj_obj (X T : Over B)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    ((objEquiv n X T).functor.obj E).of.obj.obj = E.of.obj.obj :=
  Descent.vectorBundlePseudofunctorEquiv_functor_obj_obj_obj n _ E.of

/-- The fibre equivalence does not change the underlying morphism of modules. -/
@[simp]
lemma objEquiv_functor_map_iso_hom_hom_hom (X T : Over B)
    {E E' : (vectorBundleStack n X).obj (.mk (op T))} (φ : E ⟶ E') :
    ((objEquiv n X T).functor.map φ).iso.hom.hom.hom =
      eqToHom (objEquiv_functor_obj_of_obj_obj n X T E) ≫ φ.iso.hom.hom.hom ≫
        eqToHom (objEquiv_functor_obj_of_obj_obj n X T E').symm :=
  Descent.vectorBundlePseudofunctorEquiv_functor_map_hom_hom n _ φ.iso.hom

/-- The inverse fibre equivalence does not change the underlying module. -/
@[simp]
lemma objEquiv_inverse_obj_of_obj_obj (X T : Over B)
    (E : Core (FiniteLocallyFreeSheaf.FixedRank (pullback T.hom X.hom) n)) :
    ((objEquiv n X T).inverse.obj E).of.obj.obj = E.of.obj.obj :=
  Descent.vectorBundlePseudofunctorEquiv_inverse_obj_obj_obj n _ E.of

/-- The inverse fibre equivalence does not change the underlying morphism of modules. -/
@[simp]
lemma objEquiv_inverse_map_iso_hom_hom_hom (X T : Over B)
    {E E' : Core (FiniteLocallyFreeSheaf.FixedRank (pullback T.hom X.hom) n)} (φ : E ⟶ E') :
    ((objEquiv n X T).inverse.map φ).iso.hom.hom.hom =
      eqToHom (objEquiv_inverse_obj_of_obj_obj n X T E) ≫ φ.iso.hom.hom.hom ≫
        eqToHom (objEquiv_inverse_obj_of_obj_obj n X T E').symm :=
  Descent.vectorBundlePseudofunctorEquiv_inverse_map_hom_hom n _ φ.iso.hom

/-- The fibre equivalences take base change of points along `g : T' ⟶ T` to pullback of vector
bundles along `T' ×_B X ⟶ T ×_B X`, on objects. -/
lemma objEquiv_functor_obj_map_obj (X : Over B) {T T' : Over B} (g : T' ⟶ T)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    (objEquiv n X T').functor.obj (((vectorBundleStack n X).map g.op.toLoc).toFunctor.obj E) =
      (FiniteLocallyFreeSheaf.FixedRank.pullback
        (((Over.fiberProduct B).obj X).map g)).core.obj ((objEquiv n X T).functor.obj E) :=
  congrArg Core.mk (Descent.vectorBundlePseudofunctorEquiv_pullback_obj n _ E.of)

/-- Base change of points along `g : T' ⟶ T` is pullback of vector bundles along
`T' ×_B X ⟶ T ×_B X`. -/
noncomputable def mapObjEquivIso (X : Over B) {T T' : Over B} (g : T' ⟶ T) :
    ((vectorBundleStack n X).map g.op.toLoc).toFunctor ⋙ (objEquiv n X T').functor ≅
      (objEquiv n X T).functor ⋙
        (FiniteLocallyFreeSheaf.FixedRank.pullback
          (((Over.fiberProduct B).obj X).map g)).core :=
  Iso.core (Descent.vectorBundlePseudofunctorEquivPullbackIso n _)

/-- The base change comparison is an equality of underlying modules. -/
@[simp]
lemma mapObjEquivIso_hom_app (X : Over B) {T T' : Over B} (g : T' ⟶ T)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    (mapObjEquivIso n X g).hom.app E = eqToHom (objEquiv_functor_obj_map_obj n X g E) :=
  Core.hom_ext <| by
    rw [Core.eqToHom_iso, eqToIso.hom]
    exact Descent.vectorBundlePseudofunctorEquivPullbackIso_hom_app n _ E.of

/-- The inverse base change comparison is an equality of underlying modules. -/
@[simp]
lemma mapObjEquivIso_inv_app (X : Over B) {T T' : Over B} (g : T' ⟶ T)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    (mapObjEquivIso n X g).inv.app E = eqToHom (objEquiv_functor_obj_map_obj n X g E).symm :=
  Core.hom_ext <| by
    rw [Core.eqToHom_iso, eqToIso.hom]
    exact Descent.vectorBundlePseudofunctorEquivPullbackIso_inv_app n _ E.of

/-- Over `T`, the fibre equivalences take restriction along `i : N ⟶ X` to pullback of vector
bundles along `T ×_B N ⟶ T ×_B X`, on objects. -/
lemma objEquiv_functor_obj_mappingRestrict_obj {N X : Over B} (i : N ⟶ X) (T : Over B)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    (objEquiv n N T).functor.obj
        (((Pseudofunctor.mappingRestrict (Descent.vectorBundlePseudofunctor n).core i).app
          (.mk (op T))).toFunctor.obj E) =
      (FiniteLocallyFreeSheaf.FixedRank.pullback
        (((Over.fiberProduct B).map i).app T)).core.obj ((objEquiv n X T).functor.obj E) :=
  congrArg Core.mk (Descent.vectorBundlePseudofunctorEquiv_pullback_obj n _ E.of)

/-- Over `T`, restriction along a morphism `i : N ⟶ X` over `B` is pullback of vector bundles along
`T ×_B N ⟶ T ×_B X`. -/
noncomputable def mappingRestrictObjEquivIso {N X : Over B} (i : N ⟶ X) (T : Over B) :
    ((Pseudofunctor.mappingRestrict (Descent.vectorBundlePseudofunctor n).core i).app
        (.mk (op T))).toFunctor ⋙ (objEquiv n N T).functor ≅
      (objEquiv n X T).functor ⋙
        (FiniteLocallyFreeSheaf.FixedRank.pullback (((Over.fiberProduct B).map i).app T)).core :=
  Iso.core (Descent.vectorBundlePseudofunctorEquivPullbackIso n _)

/-- The restriction comparison is an equality of underlying modules. -/
@[simp]
lemma mappingRestrictObjEquivIso_hom_app {N X : Over B} (i : N ⟶ X) (T : Over B)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    (mappingRestrictObjEquivIso n i T).hom.app E =
      eqToHom (objEquiv_functor_obj_mappingRestrict_obj n i T E) :=
  Core.hom_ext <| by
    rw [Core.eqToHom_iso, eqToIso.hom]
    exact Descent.vectorBundlePseudofunctorEquivPullbackIso_hom_app n _ E.of

/-- The inverse restriction comparison is an equality of underlying modules. -/
@[simp]
lemma mappingRestrictObjEquivIso_inv_app {N X : Over B} (i : N ⟶ X) (T : Over B)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    (mappingRestrictObjEquivIso n i T).inv.app E =
      eqToHom (objEquiv_functor_obj_mappingRestrict_obj n i T E).symm :=
  Core.hom_ext <| by
    rw [Core.eqToHom_iso, eqToIso.hom]
    exact Descent.vectorBundlePseudofunctorEquivPullbackIso_inv_app n _ E.of

section Aut

variable {X T : Over B}

/-- The automorphism group of a point of the stack of vector bundles of rank `n` on `X` over `T` is
the automorphism group of the corresponding vector bundle on `T ×_B X`. -/
noncomputable def autMulEquiv (E : (vectorBundleStack n X).obj (.mk (op T))) :
    Aut E ≃* Aut ((objEquiv n X T).functor.obj E).of :=
  ((objEquiv n X T).fullyFaithfulFunctor.autMulEquivOfFullyFaithful E).trans (Core.autMulEquiv _)

/-- The automorphism of the vector bundle corresponding to an automorphism of a point is its image
under the fibre equivalence. -/
@[simp]
lemma autMulEquiv_apply_asIso (E : (vectorBundleStack n X).obj (.mk (op T))) (g : Aut E) :
    (autMulEquiv n E g).asIso = ((objEquiv n X T).functor.map g.asIso.hom).iso := by
  rw [autMulEquiv, MulEquiv.trans_apply, Core.autMulEquiv_apply_asIso,
    Functor.FullyFaithful.autMulEquivOfFullyFaithful_apply_asIso_hom]

/-- The automorphism group of a point of the stack of vector bundles of rank `n` on `X` over `T` is
the automorphism group of the module underlying the corresponding vector bundle on `T ×_B X`. -/
private noncomputable def autModuleMulEquiv (E : (vectorBundleStack n X).obj (.mk (op T))) :
    Aut E ≃* Aut ((objEquiv n X T).functor.obj E).of.obj.obj :=
  (autMulEquiv n E).trans (((ObjectProperty.fullyFaithfulι _).comp
    (ObjectProperty.fullyFaithfulι _)).autMulEquivOfFullyFaithful _)

/-- Up to the equality of underlying modules, an automorphism of a point and its image under
`autModuleMulEquiv` are the same morphism of modules. -/
private lemma autModuleMulEquiv_apply_asIso_hom (E : (vectorBundleStack n X).obj (.mk (op T)))
    (g : Aut E) :
    (autModuleMulEquiv n E g).asIso.hom =
      eqToHom (objEquiv_functor_obj_of_obj_obj n X T E) ≫ g.asIso.hom.iso.hom.hom.hom ≫
        eqToHom (objEquiv_functor_obj_of_obj_obj n X T E).symm := by
  rw [← objEquiv_functor_map_iso_hom_hom_hom, ← autMulEquiv_apply_asIso]
  exact Functor.FullyFaithful.autMulEquivOfFullyFaithful_apply_asIso_hom _ _ _

/-- **Automorphisms of points of the Picard stack.** The automorphism group of a point of
`vectorBundleStack 1 X` over `T` is the group of global units of `T ×_B X`, acting by
multiplication. -/
noncomputable def unitsMulEquivAut (E : (vectorBundleStack 1 X).obj (.mk (op T))) :
    Γ(pullback T.hom X.hom, ⊤)ˣ ≃* Aut E :=
  have : SheafOfModules.isInvertible _ ((objEquiv 1 X T).functor.obj E).of.obj.obj :=
    isVectorBundleOfRank_one (X := pullback T.hom X.hom) ▸
      ((objEquiv 1 X T).functor.obj E).of.isVectorBundleOfRank_obj_obj
  (Scheme.Modules.unitsGlobalSectionsMulEquivAut _).trans (autModuleMulEquiv 1 E).symm

/-- The automorphism of a line bundle given by a global unit is multiplication by that unit. -/
@[simp]
lemma unitsMulEquivAut_apply_asIso_hom_iso_hom_hom_hom
    (E : (vectorBundleStack 1 X).obj (.mk (op T))) (r : Γ(pullback T.hom X.hom, ⊤)ˣ) :
    (unitsMulEquivAut E r).asIso.hom.iso.hom.hom.hom =
      Scheme.Modules.globalSectionsSmul (X := pullback T.hom X.hom) E.of.obj.obj r := by
  have h : (autModuleMulEquiv 1 E (unitsMulEquivAut E r)).asIso.hom =
      Scheme.Modules.globalSectionsSmul _ r := by
    rw [unitsMulEquivAut, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
      Scheme.Modules.unitsGlobalSectionsMulEquivAut_apply_hom]
  -- Multiplication by `r` is compatible with the equality of underlying modules.
  have key {M N : (pullback T.hom X.hom).Modules} (e : M = N) (φ : N ⟶ N)
      (hφ : eqToHom e ≫ φ ≫ eqToHom e.symm = Scheme.Modules.globalSectionsSmul M r) :
      φ = Scheme.Modules.globalSectionsSmul N r := by
    subst e
    simpa using hφ
  exact key _ _ ((autModuleMulEquiv_apply_asIso_hom 1 E _).symm.trans h)

end Aut

end vectorBundleStack

end TauCeti.AlgebraicGeometry
