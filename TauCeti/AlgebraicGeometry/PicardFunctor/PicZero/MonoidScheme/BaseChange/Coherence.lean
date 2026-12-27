/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.BaseChange.Basic

/-!
# Coherence for base change of represented rigidified Picard functors

The represented comparison `rigidifiedPicardZeroBaseChangeIso` is compatible with identity
and successive base changes, via `rigidifiedPicardZeroBaseChangeIso_hom_id` and
`rigidifiedPicardZeroBaseChangeIso_hom_comp`. The laws use the canonical monoid-scheme and
slice pullback comparisons.

We use the left-ordered pullback to compare base-changed monoid schemes, and
the slice pullback as the base change of a representing scheme.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite
open TauCeti.AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

attribute [local instance] baseChangeMonObj

variable {S S' S'' : Scheme.{u}} (g : S' ⟶ S) (h : S'' ⟶ S') {G : Over S} [MonObj G]

/-- Direct and successive base change agree on translation-invariant rigidified classes. -/
theorem rigidifiedPicardZeroFunctorBaseChangeIso_hom_app_comp (T : Over S'')
    (a : (rigidifiedPicardZeroFunctor
      (Over.mk (pullback.fst h (Over.mk (pullback.fst g G.hom)).hom))).obj (op T)) :
    (rigidifiedPicardZeroFunctor G).map ((Over.mapComp h g).inv.app T).op
        ((rigidifiedPicardZeroFunctorBaseChangeIso G (h ≫ g)).hom.app (op T)
          (((Over.pullbackLeftCompIso g h G).inv.rigidifiedPicardZeroFunctorPullback).app
            (op T) a)) =
      (rigidifiedPicardZeroFunctorBaseChangeIso G g).hom.app (op ((Over.map h).obj T))
        ((rigidifiedPicardZeroFunctorBaseChangeIso (Over.mk (pullback.fst g G.hom)) h).hom.app
          (op T) a) := by
  apply rigidifiedPicardZeroFunctorι_app_injective
  apply RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id
    (baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) _)
  simp only [Functor.comp_obj]
  rw [toLineBundleClass_rigidifiedPicardZeroFunctor_map,
    toLineBundleClass_rigidifiedPicardZeroFunctorBaseChangeIso_hom_app,
    Over.Hom.toLineBundleClass_rigidifiedPicardZeroFunctorPullback_app,
    toLineBundleClass_rigidifiedPicardZeroFunctorBaseChangeIso_hom_app,
    toLineBundleClass_rigidifiedPicardZeroFunctorBaseChangeIso_hom_app]
  simp only [LineBundleClass.pullback_comp]
  exact congrArg (fun k ↦ LineBundleClass.pullback k _)
    (by
      simpa only [Over.pullbackLeftMap_def, Over.pullbackLeftCompIso_inv_left,
        Over.map_obj_hom, Over.mk_hom] using
        Over.pullback_map_mapComp_inv_app_left_comp G.hom g h T)

variable {P : Over S} {Q : Over S'} {R D : Over S''}
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom)) ⋙
    forget CommGrpCat).RepresentableBy Q)
  (hR : (rigidifiedPicardZeroFunctor
    (Over.mk (pullback.fst h (Over.mk (pullback.fst g G.hom)).hom)) ⋙
    forget CommGrpCat).RepresentableBy R)
  (hD : (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst (h ≫ g) G.hom)) ⋙
    forget CommGrpCat).RepresentableBy D)

/-- The canonical comparison of representatives along a composite agrees with the two
successive comparisons, using the pullback associators on the family and on its representative. -/
theorem rigidifiedPicardZeroBaseChangeIso_hom_comp :
    hD.rigidifiedPicardZeroPullbackMap hR (Over.pullbackLeftCompIso g h G).inv ≫
        (rigidifiedPicardZeroBaseChangeIso G (h ≫ g) hP hD).hom =
      ((rigidifiedPicardZeroBaseChangeIso (Over.mk (pullback.fst g G.hom)) h hQ hR).hom ≫
        (Over.pullback h).map (rigidifiedPicardZeroBaseChangeIso G g hP hQ).hom) ≫
          (Over.pullbackComp h g).inv.app P := by
  apply ((Over.mapPullbackAdj (h ≫ g)).homEquiv R P).symm.injective
  apply hP.homEquiv'.injective
  rw [homEquiv'_comp_rigidifiedPicardZeroBaseChangeIso_hom,
    Functor.RepresentableBy.homEquiv'_rigidifiedPicardZeroPullbackMap,
    Over.pullbackComp_homEquiv_symm, Adjunction.homEquiv_naturality_right_symm]
  let a := ((Over.mapPullbackAdj h).homEquiv R Q).symm
    (rigidifiedPicardZeroBaseChangeIso (Over.mk (pullback.fst g G.hom)) h hQ hR).hom
  let b := ((Over.mapPullbackAdj g).homEquiv ((Over.map h).obj R) P).symm
    (a ≫ (rigidifiedPicardZeroBaseChangeIso G g hP hQ).hom)
  rw [hP.homEquiv'_comp ((Over.mapComp h g).hom.app R) b]
  dsimp only [b, a]
  rw [homEquiv'_comp_rigidifiedPicardZeroBaseChangeIso_hom,
    homEquiv'_rigidifiedPicardZeroBaseChangeIso_hom]
  have w := congrArg ((rigidifiedPicardZeroFunctor G).map ((Over.mapComp h g).hom.app R).op)
    (rigidifiedPicardZeroFunctorBaseChangeIso_hom_app_comp g h R (hR.homEquiv' (𝟙 R)))
  have c : (rigidifiedPicardZeroFunctor G).map ((Over.mapComp h g).inv.app R).op ≫
      (rigidifiedPicardZeroFunctor G).map ((Over.mapComp h g).hom.app R).op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, Iso.hom_inv_id_app]
    exact (rigidifiedPicardZeroFunctor G).map_id _
  rw [← CommGrpCat.comp_apply, c, CommGrpCat.id_apply] at w
  exact w

section Identity

/-- The comparison for an identity base change gives the original class. -/
@[simp↓] -- Compare classes before simplifying the intermediate functor objects.
theorem rigidifiedPicardZeroFunctorBaseChangeIso_hom_app_id (T : Over S)
    (a : (rigidifiedPicardZeroFunctor G).obj (op T)) :
    (rigidifiedPicardZeroFunctor G).map ((Over.mapId S).inv.app T).op
        ((rigidifiedPicardZeroFunctorBaseChangeIso G (𝟙 S)).hom.app (op T)
          ((Over.pullbackLeftIdIso G).hom.rigidifiedPicardZeroFunctorPullback.app (op T) a)) =
      a := by
  apply rigidifiedPicardZeroFunctorι_app_injective
  apply RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id
    (baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) _)
  rw [toLineBundleClass_rigidifiedPicardZeroFunctor_map,
    toLineBundleClass_rigidifiedPicardZeroFunctorBaseChangeIso_hom_app,
    Over.Hom.toLineBundleClass_rigidifiedPicardZeroFunctorPullback_app]
  simp only [LineBundleClass.pullback_comp]
  have w : ((Over.pullback G.hom).map ((Over.mapId S).inv.app T)).left ≫
        (pullbackRightPullbackFstIso (𝟙 S) G.hom T.hom).inv ≫
          Over.pullbackLeftMap T.hom (Over.pullbackLeftIdIso G).hom = 𝟙 _ := by
    apply pullback.hom_ext <;>
      simp [Category.assoc, Over.pullback_map_left]
  rw [w, LineBundleClass.pullback_id]
  -- `Over.mapId` acts as the identity on the underlying schemes.
  exact rfl

variable {I : Over S}
  (hI : (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst (𝟙 S) G.hom)) ⋙
    forget CommGrpCat).RepresentableBy I)

/-- The comparison for an identity base change is the identity of the original representative
after identifying the families and the pulled-back representative. -/
@[reassoc (attr := simp)]
theorem rigidifiedPicardZeroBaseChangeIso_hom_id :
    hI.rigidifiedPicardZeroPullbackMap hP (Over.pullbackLeftIdIso G).hom ≫
        (rigidifiedPicardZeroBaseChangeIso G (𝟙 S) hP hI).hom ≫ Over.pullbackId.hom.app P =
      𝟙 P := by
  let d := hI.rigidifiedPicardZeroPullbackMap hP (Over.pullbackLeftIdIso G).hom
  let e := (rigidifiedPicardZeroBaseChangeIso G (𝟙 S) hP hI).hom
  have w : d ≫ e ≫ Over.pullbackId.hom.app P = (Over.mapId S).inv.app P ≫
      ((Over.mapPullbackAdj (𝟙 S)).homEquiv P P).symm (d ≫ e) := by
    apply Over.OverMorphism.ext
    simp [Over.comp_left, Category.assoc]
  rw [w]
  apply hP.homEquiv'.injective
  rw [hP.homEquiv'_comp]
  dsimp only [d, e]
  rw [homEquiv'_comp_rigidifiedPicardZeroBaseChangeIso_hom,
    Functor.RepresentableBy.homEquiv'_rigidifiedPicardZeroPullbackMap]
  exact rigidifiedPicardZeroFunctorBaseChangeIso_hom_app_id P (hP.homEquiv' (𝟙 P))

end Identity

end TauCeti.GroupScheme
