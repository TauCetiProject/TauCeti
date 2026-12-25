/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Charted
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints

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

## Main results

* `CategoryTheory.Over.Hom.isIso_pullback_map_of_bijective`: a morphism over `Spec R` that is
  bijective on points with values in `k`-algebras becomes an isomorphism after base change to `k`.
* `CategoryTheory.Over.Hom.isIso_of_bijective`: a morphism over `Spec R` that is bijective on
  points with values in `R`-algebras is an isomorphism.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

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

end TauCeti.CommAlgCat

namespace CategoryTheory.Over.Hom

open TauCeti.CommAlgCat

variable {R k : Type u} [CommRing R] [CommRing k] [Algebra R k]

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

/-- **Isomorphisms are detected on points over `R`-algebras.** A morphism `f : X ⟶ Y` over `Spec R`
that is bijective on points with values in every `R`-algebra is an isomorphism. -/
theorem isIso_of_bijective {X Y : Over (Spec (CommRingCat.of R))} (f : X ⟶ Y)
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A],
      Function.Bijective (fun x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ X ↦
        x ≫ f)) :
    IsIso f := by
  -- every affine point of `X` or `Y` lies over `Spec R` for some `R`-algebra structure
  suffices IsIso ((Over.forget _).map f) from isIso_of_reflects_iso f (Over.forget _)
  refine Scheme.isIso_of_forall_spec_bijective f.left fun B ↦ ⟨fun a a' haa' ↦ ?_, fun b ↦ ?_⟩
  · revert a'
    induction a using Scheme.affinePointOver_induction X.hom with
    | over A a ha =>
      intro a' (haa' : a ≫ f.left = a' ≫ f.left)
      have ha' : a' ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
        rw [← Over.w f, ← Category.assoc, ← haa', Category.assoc, Over.w f, ha]
      exact congrArg Over.Hom.left ((h A).injective (a₁ := Over.homMk a ha)
        (a₂ := Over.homMk a' ha') (Over.OverMorphism.ext haa'))
  · induction b using Scheme.affinePointOver_induction Y.hom with
    | over A b hb =>
      obtain ⟨x, hx⟩ := (h A).surjective (Over.homMk b hb)
      exact ⟨x.left, congrArg Over.Hom.left hx⟩

end CategoryTheory.Over.Hom
