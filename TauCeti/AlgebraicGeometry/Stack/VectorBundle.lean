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
isomorphisms. It abbreviates a mapping stack, so the API of `TauCeti.Stack.mapping` applies. In
particular a morphism `i : N ⟶ X` over `B` gives the restriction morphism
`TauCeti.Stack.mappingRestrict _ i : vectorBundleStack n X ⟶ vectorBundleStack n N`. -/
noncomputable abbrev vectorBundleStack (X : Over B) :
    LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  Stack.mapping (Descent.vectorBundlePseudofunctor n).core X

/-- For vector bundles of rank one, `vectorBundleStack 1 X` is the Picard stack of `X`: its fibre
over `T` is the groupoid of line bundles on `T ×_B X`. -/
theorem vectorBundleStack_one (X : Over B) :
    vectorBundleStack 1 X = Stack.mapping picardGroupoidPseudofunctor X := by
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
@[expose]
noncomputable def objEquiv (X T : Over B) :
    (vectorBundleStack n X).obj (.mk (op T)) ≌
      Core (FiniteLocallyFreeSheaf.FixedRank (pullback T.hom X.hom) n) :=
  (Descent.vectorBundlePseudofunctorEquiv n _).core

/-- The fibre equivalence does not change the underlying module. -/
@[simp]
lemma objEquiv_functor_obj_of_obj_obj (X T : Over B)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    ((objEquiv n X T).functor.obj E).of.obj.obj = E.of.obj.obj :=
  (rfl)

/-- The fibre equivalence does not change the underlying morphism of modules. -/
@[simp]
lemma objEquiv_functor_map_iso_hom_hom_hom (X T : Over B)
    {E E' : (vectorBundleStack n X).obj (.mk (op T))} (φ : E ⟶ E') :
    ((objEquiv n X T).functor.map φ).iso.hom.hom.hom = φ.iso.hom.hom.hom :=
  (rfl)

/-- The inverse fibre equivalence does not change the underlying module. -/
@[simp]
lemma objEquiv_inverse_obj_of_obj_obj (X T : Over B)
    (E : Core (FiniteLocallyFreeSheaf.FixedRank (pullback T.hom X.hom) n)) :
    ((objEquiv n X T).inverse.obj E).of.obj.obj = E.of.obj.obj :=
  (rfl)

/-- The inverse fibre equivalence does not change the underlying morphism of modules. -/
@[simp]
lemma objEquiv_inverse_map_iso_hom_hom_hom (X T : Over B)
    {E E' : Core (FiniteLocallyFreeSheaf.FixedRank (pullback T.hom X.hom) n)} (φ : E ⟶ E') :
    ((objEquiv n X T).inverse.map φ).iso.hom.hom.hom = φ.iso.hom.hom.hom :=
  (rfl)

/-- Base change of points along `g : T' ⟶ T` is pullback of vector bundles along
`T' ×_B X ⟶ T ×_B X`. -/
noncomputable def mapObjEquivIso (X : Over B) {T T' : Over B} (g : T' ⟶ T) :
    ((vectorBundleStack n X).map g.op.toLoc).toFunctor ⋙ (objEquiv n X T').functor ≅
      (objEquiv n X T).functor ⋙
        (FiniteLocallyFreeSheaf.FixedRank.pullback
          (((Over.fiberProduct B).obj X).map g)).core :=
  Iso.core (Descent.vectorBundlePseudofunctorEquivPullbackIso n _)

/-- The base change comparison is that of the pseudofunctor of vector bundles of rank `n`. -/
@[simp]
lemma mapObjEquivIso_hom_app_iso (X : Over B) {T T' : Over B} (g : T' ⟶ T)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    ((mapObjEquivIso n X g).hom.app E).iso =
      (Descent.vectorBundlePseudofunctorEquivPullbackIso n
        (((Over.fiberProduct B).obj X).map g)).app E.of :=
  (rfl)

/-- The inverse base change comparison is that of the pseudofunctor of vector bundles of
rank `n`. -/
@[simp]
lemma mapObjEquivIso_inv_app_iso (X : Over B) {T T' : Over B} (g : T' ⟶ T)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    ((mapObjEquivIso n X g).inv.app E).iso =
      ((Descent.vectorBundlePseudofunctorEquivPullbackIso n
        (((Over.fiberProduct B).obj X).map g)).app E.of).symm :=
  (rfl)

/-- Over `T`, restriction along a morphism `i : N ⟶ X` over `B` is pullback of vector bundles along
`T ×_B N ⟶ T ×_B X`. -/
noncomputable def mappingRestrictObjEquivIso {N X : Over B} (i : N ⟶ X) (T : Over B) :
    ((Stack.mappingRestrict (Descent.vectorBundlePseudofunctor n).core i).app
        (.mk (op T))).toFunctor ⋙ (objEquiv n N T).functor ≅
      (objEquiv n X T).functor ⋙
        (FiniteLocallyFreeSheaf.FixedRank.pullback (((Over.fiberProduct B).map i).app T)).core :=
  Iso.core (Descent.vectorBundlePseudofunctorEquivPullbackIso n _)

/-- The restriction comparison is the comparison of pullback functors for the pseudofunctor of
vector bundles of rank `n`. -/
@[simp]
lemma mappingRestrictObjEquivIso_hom_app_iso {N X : Over B} (i : N ⟶ X) (T : Over B)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    ((mappingRestrictObjEquivIso n i T).hom.app E).iso =
      (Descent.vectorBundlePseudofunctorEquivPullbackIso n
        (((Over.fiberProduct B).map i).app T)).app E.of :=
  (rfl)

/-- The inverse restriction comparison is the inverse comparison of pullback functors for the
pseudofunctor of vector bundles of rank `n`. -/
@[simp]
lemma mappingRestrictObjEquivIso_inv_app_iso {N X : Over B} (i : N ⟶ X) (T : Over B)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    ((mappingRestrictObjEquivIso n i T).inv.app E).iso =
      ((Descent.vectorBundlePseudofunctorEquivPullbackIso n
        (((Over.fiberProduct B).map i).app T)).app E.of).symm :=
  (rfl)

section Aut

variable {X T : Over B}

/-- The automorphism group of a point of the stack of vector bundles of rank `n` on `X` over `T` is
the automorphism group of the corresponding vector bundle on `T ×_B X`. -/
noncomputable def autMulEquiv (E : (vectorBundleStack n X).obj (.mk (op T))) :
    Aut E ≃* Aut ((objEquiv n X T).functor.obj E).of :=
  ((objEquiv n X T).fullyFaithfulFunctor.autMulEquivOfFullyFaithful E).trans (Core.autMulEquiv _)

/-- An automorphism of a point and the corresponding automorphism of the vector bundle have the same
underlying morphism of modules. -/
@[simp]
lemma autMulEquiv_apply_asIso_hom_hom_hom (E : (vectorBundleStack n X).obj (.mk (op T)))
    (g : Aut E) : (autMulEquiv n E g).asIso.hom.hom.hom = g.asIso.hom.iso.hom.hom.hom :=
  congrArg (fun e ↦ e.hom.hom.hom) (Core.autMulEquiv_apply_asIso ((objEquiv n X T).functor.obj E)
    ((objEquiv n X T).fullyFaithfulFunctor.autMulEquivOfFullyFaithful E g))

/-- **Automorphisms of points of the Picard stack.** The automorphism group of a point of
`vectorBundleStack 1 X` over `T` is the group of global units of `T ×_B X`, acting by
multiplication. -/
noncomputable def unitsMulEquivAut (E : (vectorBundleStack 1 X).obj (.mk (op T))) :
    Γ(pullback T.hom X.hom, ⊤)ˣ ≃* Aut E :=
  let M := ((objEquiv 1 X T).functor.obj E).of
  have : SheafOfModules.isInvertible _ M.obj.obj :=
    (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one M.obj).2 M.rank_apply
  (Scheme.Modules.unitsGlobalSectionsMulEquivAut M.obj.obj).trans
    ((autMulEquiv 1 E).trans
      (((ObjectProperty.fullyFaithfulι _).comp
        (ObjectProperty.fullyFaithfulι _)).autMulEquivOfFullyFaithful M)).symm

/-- The automorphism of a line bundle given by a global unit is multiplication by that unit. -/
@[simp]
lemma unitsMulEquivAut_apply_asIso_hom_iso_hom_hom_hom
    (E : (vectorBundleStack 1 X).obj (.mk (op T))) (r : Γ(pullback T.hom X.hom, ⊤)ˣ) :
    (unitsMulEquivAut E r).asIso.hom.iso.hom.hom.hom =
      Scheme.Modules.globalSectionsSmul ((objEquiv 1 X T).functor.obj E).of.obj.obj r := by
  let M := ((objEquiv 1 X T).functor.obj E).of
  have : SheafOfModules.isInvertible _ M.obj.obj :=
    (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one M.obj).2 M.rank_apply
  have h := MulEquiv.apply_symm_apply ((autMulEquiv 1 E).trans
    (((ObjectProperty.fullyFaithfulι _).comp
      (ObjectProperty.fullyFaithfulι _)).autMulEquivOfFullyFaithful M))
    (Scheme.Modules.unitsGlobalSectionsMulEquivAut M.obj.obj r)
  exact (autMulEquiv_apply_asIso_hom_hom_hom 1 E _).symm.trans
    ((congrArg (fun e ↦ e.asIso.hom) h).trans
      (Scheme.Modules.unitsGlobalSectionsMulEquivAut_apply_hom M.obj.obj r))

end Aut

end vectorBundleStack

end TauCeti.AlgebraicGeometry
