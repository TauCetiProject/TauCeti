/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Charted
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Points on `k`-algebras are points of the base change to `k`

Let `k` be an algebra over a commutative ring `R` and `Y` a scheme over `Spec R`. A point of `Y`
with values in a `k`-algebra `A`, a morphism `Spec A ⟶ Y` over `Spec R`, is the same as a point of
the base change `Y_k = Y ×_{Spec R} Spec k` with values in `A`, a morphism `Spec A ⟶ Y_k` over
`Spec k`. So the points of `Y` on `k`-algebras (`TauCeti.CommAlgCat.algPointsFunctor R k`) are the
points functor of `Y_k` over `k`.

## Main definitions

* `TauCeti.CommAlgCat.algPointsFunctorIso`: the points on `k`-algebras of a scheme over `Spec R`
  are the points of its base change to `k`, naturally in the scheme.
* `TauCeti.CommAlgCat.algebraPointsFunctorBaseChangeIso`: the same comparison for one scheme, for
  functors on commutative algebras.

## Main results

* `CategoryTheory.Over.Hom.exists_comp_pullback_map_eq_iff_exists_comp_eq`: the points of the base
  change that factor through the base change of a morphism.
* `CategoryTheory.Over.Hom.isIso_pullback_map_of_bijective`: a morphism over `Spec R` that is
  bijective on points with values in `k`-algebras becomes an isomorphism after base change to `k`.
-/

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.CommAlgCat

variable (R k : Type u) [CommRing R] [CommRing k] [Algebra R k]

/-- **Points on `k`-algebras are points of the base change.** For a scheme `Y` over `Spec R`, its
points with values in `k`-algebras are the points of the base change `Y ×_{Spec R} Spec k` over
`Spec k`: morphisms `Spec A ⟶ Y` over `Spec R` correspond to morphisms to the pullback over
`Spec k` (`Over.mapPullbackAdj`), naturally in `A` and in `Y`. -/
noncomputable def algPointsFunctorIso :
    algPointsFunctor R k ≅
      Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R k))) ⋙ pointsFunctor k :=
  Functor.isoWhiskerLeft yoneda
      ((Functor.whiskeringLeft _ _ (Type u)).mapIso (NatIso.op (algSpecCompOverMapIso R k))) ≪≫
    Functor.isoWhiskerRight
      (Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap R k)))).compYonedaIso.symm
      ((Functor.whiskeringLeft _ _ (Type u)).obj (algSpec (CommRingCat.of k)).op)

variable {R k}

-- Not `@[simp]`: the type of the left-hand side contains `Functor.comp_obj`, which `simp`
-- rewrites first, so the lemma would not be in simp-normal form.
/-- `algPointsFunctorIso` sends a point to its transpose under `Over.mapPullbackAdj`. -/
theorem algPointsFunctorIso_hom_app_app_apply {Y : Over (Spec (CommRingCat.of R))}
    {A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ}
    (x : (algSpec (CommRingCat.of R)).obj
      (op (_root_.CommAlgCat.restrictScalarsObj (algebraMap R k) A.unop.unop)) ⟶ Y) :
    ((algPointsFunctorIso R k).hom.app Y).app A x =
      (Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap R k)))).homEquiv _ Y
        ((algSpecCompOverMapIso R k).hom.app A.unop ≫ x) :=
  (rfl)

/-- The inverse of `algPointsFunctorIso` sends a point of the base change to its transpose under
`Over.mapPullbackAdj`. -/
theorem algPointsFunctorIso_inv_app_app_apply {Y : Over (Spec (CommRingCat.of R))}
    {A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ}
    (y : (algSpec (CommRingCat.of k)).obj A.unop ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R k)))).obj Y) :
    ((algPointsFunctorIso R k).inv.app Y).app A y =
      (algSpecCompOverMapIso R k).inv.app A.unop ≫
        ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap R k)))).homEquiv _ Y).symm
          y :=
  (rfl)

variable (k) in
/-- **Points of the base change.** For a scheme `Y` over `Spec R`, the points of the base change
`Y ×_{Spec R} Spec k` with values in a `k`-algebra `A` are the points of `Y` with values in `A`,
regarded as an `R`-algebra. This is `algPointsFunctorIso` for the functors on commutative algebras
instead of the double opposites. -/
noncomputable def algebraPointsFunctorBaseChangeIso (Y : Over (Spec (CommRingCat.of R))) :
    (algebraPointsFunctor k).obj
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R k)))).obj Y) ≅
      _root_.CommAlgCat.restrictScalars (algebraMap R k) ⋙ (algebraPointsFunctor R).obj Y :=
  Functor.isoWhiskerLeft (opOp _) ((algPointsFunctorIso R k).app Y).symm

end TauCeti.CommAlgCat

namespace CategoryTheory.Over.Hom

open TauCeti.CommAlgCat

variable {R k : Type u} [CommRing R] [CommRing k] [Algebra R k]

/-- `algebraPointsFunctorBaseChangeIso` composes a point of the base change of `Y` with the
projection to `Y`. -/
@[simp]
theorem algebraPointsFunctorBaseChangeIso_hom_app_left {Y : Over (Spec (CommRingCat.of R))}
    {A : CommAlgCat.{u} k} (y : (algSpec (.of k)).obj (op A) ⟶
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R k)))).obj Y)) :
    dsimp% Over.Hom.left ((algebraPointsFunctorBaseChangeIso k Y).hom.app A y) =
      y.left ≫ pullback.fst Y.hom (Spec.map (CommRingCat.ofHom (algebraMap R k))) := by
  -- By definition, the component at `A` is that of the inverse of `algPointsFunctorIso` at
  -- `op (op A)`.
  refine (congrArg Over.Hom.left
    (algPointsFunctorIso_inv_app_app_apply (A := op (op A)) y)).trans ?_
  simp only [Over.comp_left, Over.mapPullbackAdj_homEquiv_symm_left,
    algSpecCompOverMapIso_inv_app_left]
  -- The first factor is the identity of `Spec A`, written as a morphism between two objects that
  -- agree by definition but not syntactically, so `simp` does not remove it.
  exact Category.id_comp _

/-- `algebraPointsFunctorBaseChangeIso` is natural in the scheme. -/
-- `simp↓`: otherwise `CategoryTheory.Functor.comp_obj` first rewrites a type on the left.
@[simp↓]
theorem algebraPointsFunctorBaseChangeIso_hom_app_comp {Y Z : Over (Spec (CommRingCat.of R))}
    (f : Y ⟶ Z) {A : CommAlgCat.{u} k} (y : (algSpec (.of k)).obj (op A) ⟶
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R k)))).obj Y)) :
    (algebraPointsFunctorBaseChangeIso k Z).hom.app A
        (y ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R k)))).map f) =
      (algebraPointsFunctorBaseChangeIso k Y).hom.app A y ≫ f := by
  -- By definition, the component at `A` is that of the inverse of `algPointsFunctorIso` at
  -- `op (op A)`, and the functors of points act on morphisms by composition.
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app ((algPointsFunctorIso R k).inv.naturality f) (op (op A))) y
  exact h

/-- A point of the base change of `Z` factors through the base change of a morphism `f : Y ⟶ Z`
exactly when the corresponding point of `Z` factors through `f`. -/
theorem exists_comp_pullback_map_eq_iff_exists_comp_eq {Y Z : Over (Spec (CommRingCat.of R))}
    (f : Y ⟶ Z) {A : CommAlgCat.{u} k} (z : (algSpec (.of k)).obj (op A) ⟶
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R k)))).obj Z)) :
    (∃ g, g ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R k)))).map f = z) ↔
      ∃ g, g ≫ f = (algebraPointsFunctorBaseChangeIso k Z).hom.app A z := by
  refine (((algebraPointsFunctorBaseChangeIso k Y).app A).toEquiv.exists_congr fun g ↦ ?_)
  refine Iff.trans ?_ (Eq.congr_left (f.algebraPointsFunctorBaseChangeIso_hom_app_comp g))
  exact ((algebraPointsFunctorBaseChangeIso k Z).app A).toEquiv.apply_eq_iff_eq.symm

/-- **Isomorphisms after base change are detected on `k`-algebras.** A morphism `f : X ⟶ Y` over
`Spec R` that is bijective on points with values in every `k`-algebra becomes an isomorphism after
base change along `Spec k ⟶ Spec R`. -/
theorem isIso_pullback_map_of_bijective {X Y : Over (Spec (CommRingCat.of R))} (f : X ⟶ Y)
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A] [Algebra k A] [IsScalarTower R k A],
      Function.Bijective (fun x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ X ↦
        x ≫ f)) :
    IsIso ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R k)))).map f) := by
  -- it suffices that `f` is an isomorphism on the points functors on `k`-algebras
  suffices IsIso ((algPointsFunctor R k).map f) by
    have : IsIso ((pointsFunctor k).map
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R k)))).map f)) :=
      (NatIso.isIso_map_iff (algPointsFunctorIso R k) f).mp this
    exact isIso_of_reflects_iso _ (pointsFunctor k)
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun B ↦ ?_
  let A := B.unop.unop
  let : Algebra R A := Algebra.compHom A (algebraMap R k)
  have : IsScalarTower R k A := .of_algebraMap_eq' rfl
  -- the relative spectrum of `A` is `Spec A` with its structure morphism
  let e : (algSpec (CommRingCat.of R)).obj
      (op (_root_.CommAlgCat.restrictScalarsObj (algebraMap R k) A)) ≅
        Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
    algSpecObjIsoOverMk (R := CommRingCat.of R) _
  -- `f` acts on points by composition: `algPointsFunctor_map_app_apply`
  exact (NatTrans.isIso_app_iff_of_iso (yoneda.map f) e.op).mp
    ((ConcreteCategory.isIso_iff_bijective _).mpr (h A))

end CategoryTheory.Over.Hom
