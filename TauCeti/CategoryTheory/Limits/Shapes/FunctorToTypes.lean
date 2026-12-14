/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Products, coproducts, and canonical covers of type-valued functors

Complements to `Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes`:

* **Binary products**: the forward map of
  `FunctorToTypes.binaryProductIso F G : F ⨯ G ≅ FunctorToTypes.prod F G` evaluated at a point has
  the two categorical projections of the point as components
  (`CategoryTheory.FunctorToTypes.binaryProductIso_hom_app_fst`,
  `CategoryTheory.FunctorToTypes.binaryProductIso_hom_app_snd`), the counterparts of Mathlib's
  `binaryProductIso_inv_comp_fst_apply` and `binaryProductIso_inv_comp_snd_apply`.
* **Indexed coproducts**: the pointwise disjoint union (sigma) functor
  `CategoryTheory.FunctorToTypes.sigmaFunctor`, its canonical inclusions
  `CategoryTheory.FunctorToTypes.sigmaFunctorι`, and
  `CategoryTheory.FunctorToTypes.isColimitCofanSigma`, showing that it is the categorical
  coproduct in `C ⥤ Type w`.
* **Canonical cover by corepresentables**: `CategoryTheory.FunctorToTypes.elementsCover` and the
  pointwise-surjective map `CategoryTheory.FunctorToTypes.elementsCoverMap`.

## References

* https://github.com/TauCetiProject/TauCeti/pull/50061 (weiwensangsang): adapted from private
  helpers there.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory.FunctorToTypes

variable {C : Type u} [Category.{v} C] (F G : C ⥤ Type w)

/-- The first component of `binaryProductIso` at a point is its first categorical projection. -/
lemma binaryProductIso_hom_app_fst (c : C) (p : (F ⨯ G).obj c) :
    ((binaryProductIso F G).hom.app c p).fst = (Limits.prod.fst : F ⨯ G ⟶ F).app c p := by
  -- `FunctorToTypes.prod.fst_app` exposes `TypeCat.ofHom`, so `TypeCat.hom_ofHom`/`Fun.coe_mk`
  -- are required (`simpa` without `only` simplifies `binaryProductIso_hom_comp_fst` to `True`).
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, prod.fst_app,
    TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] using
    ConcreteCategory.congr_hom (congr_app (binaryProductIso_hom_comp_fst F G) c) p

/-- The second component of `binaryProductIso` at a point is its second categorical projection. -/
lemma binaryProductIso_hom_app_snd (c : C) (p : (F ⨯ G).obj c) :
    ((binaryProductIso F G).hom.app c p).snd = (Limits.prod.snd : F ⨯ G ⟶ G).app c p := by
  -- Same `TypeCat.ofHom` unfolding as `binaryProductIso_hom_app_fst`.
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, prod.snd_app,
    TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] using
    ConcreteCategory.congr_hom (congr_app (binaryProductIso_hom_comp_snd F G) c) p

/-- The pointwise disjoint union (sigma) functor `B ↦ Σ j, (X j).obj B` of a family
`X : J → C ⥤ Type w`. -/
@[expose] def sigmaFunctor {J : Type w} (X : J → C ⥤ Type w) : C ⥤ Type w where
  obj B := Σ j : J, (X j).obj B
  map g := TypeCat.ofHom fun p ↦ ⟨p.fst, (X p.fst).map g p.snd⟩

/-- Objects of `sigmaFunctor X` are dependent pairs `Σ j, (X j).obj B`. -/
lemma sigmaFunctor_obj {J : Type w} (X : J → C ⥤ Type w) (B : C) :
    (sigmaFunctor X).obj B = Σ j : J, (X j).obj B :=
  rfl

/-- Applying `(sigmaFunctor X).map g` maps the second component via `(X j).map g`. -/
@[simp]
lemma sigmaFunctor_map_apply {J : Type w} (X : J → C ⥤ Type w) {B₁ B₂ : C} (g : B₁ ⟶ B₂)
    (j : J) (x : (X j).obj B₁) :
    (sigmaFunctor X).map g ⟨j, x⟩ = ⟨j, (X j).map g x⟩ :=
  rfl

/-- The `j`-th canonical inclusion `X j ⟶ sigmaFunctor X`. -/
@[expose] def sigmaFunctorι {J : Type w} (X : J → C ⥤ Type w) (j : J) :
    X j ⟶ sigmaFunctor X where
  app _ := TypeCat.ofHom fun x ↦ ⟨j, x⟩

/-- Evaluating `sigmaFunctorι X j` at `x` yields `⟨j, x⟩`. -/
@[simp]
lemma sigmaFunctorι_app {J : Type w} (X : J → C ⥤ Type w) (j : J) (B : C) (x : (X j).obj B) :
    (sigmaFunctorι X j).app B x = ⟨j, x⟩ :=
  rfl

/-- `sigmaFunctor X` with the inclusions `sigmaFunctorι X` is a coproduct in `C ⥤ Type w`. -/
noncomputable def isColimitCofanSigma {J : Type w} (X : J → C ⥤ Type w) :
    IsColimit (Cofan.mk (sigmaFunctor X) (sigmaFunctorι X)) := by
  refine evaluationJointlyReflectsColimits _ fun B ↦
    (isColimitMapCoconeCofanMkEquiv ((evaluation C _).obj B) _ _).symm
      ((Cofan.isColimit_cofanTypes_iff _).mp (CofanTypes.isColimit_mk _ ?_ ?_ ?_)).some
  · exact fun p ↦ ⟨p.fst, p.snd, rfl⟩
  · exact fun _ _ _ h ↦ by cases h; rfl
  · exact fun _ _ _ _ h ↦ by cases h; rfl

/-- The canonical cover of `E : C ⥤ Type (max u v w)` by the corepresentable functors of all its
elements, as `FunctorToTypes.sigmaFunctor`. -/
abbrev elementsCover (E : C ⥤ Type (max u v w)) : C ⥤ Type (max u v w) :=
  sigmaFunctor fun x : E.Elements ↦ uliftCoyoneda.{max u w}.obj (Opposite.op x.obj)

/-- The canonical pointwise-surjective map `elementsCover E ⟶ E` sending `(x, f)` to `E.map f x`. -/
def elementsCoverMap (E : C ⥤ Type (max u v w)) : elementsCover E ⟶ E where
  app _ := TypeCat.ofHom fun p ↦ E.map p.snd.down p.fst.val
  naturality _ _ g := by ext p; exact E.map_comp_apply p.snd.down g p.fst.val

/-- Evaluating `elementsCoverMap E` on `⟨x, f⟩` applies `E.map f.down` to `x.val`. -/
@[simp]
lemma elementsCoverMap_app (E : C ⥤ Type (max u v w)) (B : C) (p : (elementsCover E).obj B) :
    (elementsCoverMap E).app B p = E.map p.snd.down p.fst.val :=
  (rfl)

end CategoryTheory.FunctorToTypes

