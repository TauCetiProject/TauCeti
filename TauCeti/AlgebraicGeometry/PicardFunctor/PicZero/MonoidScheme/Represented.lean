/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Pullback
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Representable.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
public import TauCeti.CategoryTheory.Yoneda
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Pullback between represented rigidified Picard functors

Given representing schemes for the translation-invariant rigidified Picard functors,
pullback of line bundles is represented by a homomorphism reversing the original monoid
homomorphism. Its value on the universal class corresponding to `𝟙 Q` gives the comparison
between the pulled-back
normalized universal families.

## References

* J. S. Milne, *Abelian Varieties*, I §8, Theorem 8.9.
* `poincareLineBundle`, `mk_poincareLineBundle`, and `mk_pullback_poincareLineBundle` in
  `TauCeti.AlgebraicGeometry.PicardFunctor.Poincare` for the universal family.
* `relativePicardDegreeZeroRepresentedPullback` in
  `TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.Pullback` for the represented map.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  MonObj Opposite TauCeti.AlgebraicGeometry TauCeti.GroupScheme Over.Hom

namespace CategoryTheory.Functor.RepresentableBy

universe u

noncomputable section

variable {S : Scheme.{u}} {G H : Over S} [MonObj G] [MonObj H] {P Q : Over S}

/-- The morphism representing pullback on `Pic⁰`, from the representative of the target's
functor to the representative of the source's functor. -/
def rigidifiedPicardZeroPullbackMap
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
    (hQ : (rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat).RepresentableBy Q)
    (f : G ⟶ H) [IsMonHom f] : Q ⟶ P :=
  hQ.homOfNatTrans hP (Functor.whiskerRight (rigidifiedPicardZeroFunctorPullback f) (forget _))

/-- The represented pullback is the morphism induced by the natural transformation of
rigidified Picard functors under the two representing equivalences. -/
theorem rigidifiedPicardZeroPullbackMap_def
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
    (hQ : (rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat).RepresentableBy Q)
    (f : G ⟶ H) [IsMonHom f] :
    hP.rigidifiedPicardZeroPullbackMap hQ f =
      hQ.homOfNatTrans hP
        (Functor.whiskerRight (rigidifiedPicardZeroFunctorPullback f) (forget _)) := by
  rw [rigidifiedPicardZeroPullbackMap]

/-- On every test scheme, the represented pullback sends classes to their rigidified pullbacks. -/
@[simp]
theorem homEquiv'_comp_rigidifiedPicardZeroPullbackMap
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
    (hQ : (rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat).RepresentableBy Q)
    (f : G ⟶ H) [IsMonHom f] {T : Over S} (a : T ⟶ Q) :
    hP.homEquiv' (a ≫ rigidifiedPicardZeroPullbackMap hP hQ f) =
      (rigidifiedPicardZeroFunctorPullback f).app (op T) (hQ.homEquiv' a) :=
  hQ.homEquiv_comp_homOfNatTrans hP
    (Functor.whiskerRight (rigidifiedPicardZeroFunctorPullback f) (forget _)) a

/-- The represented map corresponds to the pullback of the universal class. -/
@[simp]
theorem homEquiv'_rigidifiedPicardZeroPullbackMap
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
    (hQ : (rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat).RepresentableBy Q)
    (f : G ⟶ H) [IsMonHom f] :
    hP.homEquiv' (hP.rigidifiedPicardZeroPullbackMap hQ f) =
      f.rigidifiedPicardZeroFunctorPullback.app (op Q) (hQ.homEquiv' (𝟙 Q)) := by
  simpa only [Category.id_comp] using hP.homEquiv'_comp_rigidifiedPicardZeroPullbackMap hQ f (𝟙 Q)

/-- Identity of a monoid scheme induces the identity of its Picard representative. -/
@[simp]
theorem rigidifiedPicardZeroPullbackMap_id
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P) :
    rigidifiedPicardZeroPullbackMap hP hP (𝟙 G) = 𝟙 P := by
  simp only [rigidifiedPicardZeroPullbackMap, rigidifiedPicardZeroFunctorPullback_id,
    Functor.whiskerRight_id', Functor.RepresentableBy.homOfNatTrans_id]

/-- The represented pullback reverses composition. -/
@[reassoc]
theorem rigidifiedPicardZeroPullbackMap_comp {J : Over S} [MonObj J] {R : Over S}
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
    (hQ : (rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat).RepresentableBy Q)
    (hR : (rigidifiedPicardZeroFunctor J ⋙ forget CommGrpCat).RepresentableBy R)
    (f : G ⟶ H) (g : H ⟶ J) [IsMonHom f] [IsMonHom g] :
    rigidifiedPicardZeroPullbackMap hP hR (f ≫ g) =
      rigidifiedPicardZeroPullbackMap hQ hR g ≫ rigidifiedPicardZeroPullbackMap hP hQ f := by
  simp only [rigidifiedPicardZeroPullbackMap, rigidifiedPicardZeroFunctorPullback_comp,
    Functor.whiskerRight_comp]
  exact hR.homOfNatTrans_comp hQ hP
    (Functor.whiskerRight (rigidifiedPicardZeroFunctorPullback g) (forget _))
    (Functor.whiskerRight (rigidifiedPicardZeroFunctorPullback f) (forget _))

/-- Pullback of the represented rigidified Picard functors preserves their group laws. -/
theorem isMonHom_rigidifiedPicardZeroPullbackMap
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
    (hQ : (rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat).RepresentableBy Q)
    (f : G ⟶ H) [IsMonHom f] :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    letI := CommGrpObj.ofRepresentableBy Q _ hQ
    IsMonHom (rigidifiedPicardZeroPullbackMap hP hQ f) := by
  dsimp only [rigidifiedPicardZeroPullbackMap]
  exact Functor.RepresentableBy.isMonHom_homOfNatTrans
    (F := (rigidifiedPicardZeroFunctor H ⋙ forget₂ CommGrpCat GrpCat) ⋙ forget₂ GrpCat MonCat)
    (G := (rigidifiedPicardZeroFunctor G ⋙ forget₂ CommGrpCat GrpCat) ⋙ forget₂ GrpCat MonCat)
    hQ hP (Functor.whiskerRight
      (Functor.whiskerRight (rigidifiedPicardZeroFunctorPullback f) (forget₂ CommGrpCat GrpCat))
      (forget₂ GrpCat MonCat))

section NormalizedFamilies

variable (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)

/-- A normalized universal family for a represented translation-invariant rigidified Picard
functor, obtained by choosing a representative of the universal class corresponding to `𝟙 P`. -/
def rigidifiedPicardZeroUniversalBundle :
    RigidifiedLineBundle (baseChangeSection G.hom η[G].left
      (η[G].w.trans Over.tensorUnit_hom) P) :=
  hP.universalRigidifiedLineBundle
    (Functor.whiskerRight (rigidifiedPicardZeroFunctorι G) (forget CommGrpCat))

/-- The class of the normalized universal family is the universal class corresponding to `𝟙 P`. -/
@[simp]
theorem mk_rigidifiedPicardZeroUniversalBundle :
    RigidifiedLineBundleClass.mk (rigidifiedPicardZeroUniversalBundle hP) =
      (rigidifiedPicardZeroFunctorι G).app (op P) (hP.homEquiv' (𝟙 P)) :=
  hP.mk_universalRigidifiedLineBundle
    (Functor.whiskerRight (rigidifiedPicardZeroFunctorι G) (forget CommGrpCat))

/-- The normalized universal family pulled back along a test morphism represents that
morphism's rigidified class. -/
@[simp↓]
theorem mk_pullback_rigidifiedPicardZeroUniversalBundle {T : Over S} (a : T ⟶ P) :
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_pullback_map G.hom η[G].left _ a)
      (rigidifiedPicardZeroUniversalBundle hP)) =
      (rigidifiedPicardZeroFunctorι G).app (op T) (hP.homEquiv' a) :=
  hP.mk_pullback_universalRigidifiedLineBundle
    (Functor.whiskerRight (rigidifiedPicardZeroFunctorι G) (forget CommGrpCat)) a

/-- Pullback of the class of the normalized universal bundle gives the rigidified class of
the parameter morphism. -/
@[simp↓]
theorem pullback_mk_rigidifiedPicardZeroUniversalBundle {T : Over S} (a : T ⟶ P) :
    RigidifiedLineBundleClass.pullback
      (baseChangeSection_comp_pullback_map G.hom η[G].left _ a)
      (RigidifiedLineBundleClass.mk hP.rigidifiedPicardZeroUniversalBundle) =
      (rigidifiedPicardZeroFunctorι G).app (op T) (hP.homEquiv' a) := by
  rw [RigidifiedLineBundleClass.pullback_mk, mk_pullback_rigidifiedPicardZeroUniversalBundle]

/-- If pulling the universal bundle back along `a` recovers `L` as a rigidified line bundle,
then a parameter `d` recovers `L` exactly when `d = a`. -/
theorem eq_iff_nonempty_rigidifiedIso_pullback_rigidifiedPicardZeroUniversalBundle
    {T : Over S} {L : RigidifiedLineBundle (baseChangeSection G.hom η[G].left
      (η[G].w.trans Over.tensorUnit_hom) T)} {a : T ⟶ P}
    (ha : Nonempty (RigidifiedIso (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_pullback_map G.hom η[G].left _ a)
      hP.rigidifiedPicardZeroUniversalBundle) L)) (d : T ⟶ P) :
    d = a ↔ Nonempty (RigidifiedIso (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_pullback_map G.hom η[G].left _ d)
      hP.rigidifiedPicardZeroUniversalBundle) L) :=
  hP.eq_iff_nonempty_rigidifiedIso_pullback_universalRigidifiedLineBundle
    (Functor.whiskerRight (rigidifiedPicardZeroFunctorι G) (forget CommGrpCat))
    (rigidifiedPicardZeroFunctorι_app_injective G (op T)) ha d

variable (hQ : (rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat).RepresentableBy Q)
  (f : G ⟶ H) [IsMonHom f]

/-- Pulling back the normalized family along the original map in the source factor agrees
as a rigidified class with pulling back along the represented dual map in the test factor. -/
theorem
    mk_pullback_rigidifiedPicardZeroUniversalBundle_eq_mk_pullback_rigidifiedPicardZeroPullbackMap :
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      ((baseChangeSection_comp_whiskerLeft_left (η[G].w.trans Over.tensorUnit_hom)
        (η[H].w.trans Over.tensorUnit_hom) f (Over.one_hom_left f) Q).trans
        (Category.id_comp _).symm) (rigidifiedPicardZeroUniversalBundle hQ)) =
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_pullback_map G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)
        (rigidifiedPicardZeroPullbackMap hP hQ f)) (rigidifiedPicardZeroUniversalBundle hP)) := by
  rw [mk_pullback_rigidifiedPicardZeroUniversalBundle]
  let universal := hQ.homEquiv' (𝟙 Q)
  let pullback := rigidifiedPicardFunctorPullback (η[G].w.trans Over.tensorUnit_hom)
    (η[H].w.trans Over.tensorUnit_hom) f (Over.one_hom_left f)
  have hsource : (rigidifiedPicardZeroFunctorι H).app (op Q) universal =
      RigidifiedLineBundleClass.mk (rigidifiedPicardZeroUniversalBundle hQ) :=
    (mk_rigidifiedPicardZeroUniversalBundle hQ).symm
  calc
    _ = pullback.app (op Q) ((rigidifiedPicardZeroFunctorι H).app (op Q) universal) := by
      refine (RigidifiedLineBundleClass.pullback_mk _ _).symm.trans ?_
      exact (rigidifiedPicardFunctorPullback_app_apply _ _ f _ (op Q) _).symm.trans
        (congrArg (fun a ↦ pullback.app (op Q) a) hsource.symm)
    _ = (rigidifiedPicardZeroFunctorι G).app (op Q)
        ((rigidifiedPicardZeroFunctorPullback f).app (op Q) universal) :=
      (f.rigidifiedPicardZeroFunctorPullback_ι_app (op Q) universal).symm
    _ = _ := by rw [homEquiv'_rigidifiedPicardZeroPullbackMap]

/-- The two pullbacks of the universal family are isomorphic by a map carrying the first
trivialization along the unit section to the second. -/
theorem exists_iso_pullback_rigidifiedPicardZeroUniversalBundle :
    let A := RigidifiedLineBundle.pullback
      ((baseChangeSection_comp_whiskerLeft_left (η[G].w.trans Over.tensorUnit_hom)
        (η[H].w.trans Over.tensorUnit_hom) f (Over.one_hom_left f) Q).trans
        (Category.id_comp _).symm) (rigidifiedPicardZeroUniversalBundle hQ)
    let B := RigidifiedLineBundle.pullback
      (baseChangeSection_comp_pullback_map G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)
        (rigidifiedPicardZeroPullbackMap hP hQ f)) (rigidifiedPicardZeroUniversalBundle hP)
    Nonempty (RigidifiedIso A B) :=
  RigidifiedLineBundleClass.mk_eq_mk_iff.mp
    (mk_pullback_rigidifiedPicardZeroUniversalBundle_eq_mk_pullback_rigidifiedPicardZeroPullbackMap
      hP hQ f)

/-- The rigidified comparison of universal bundles characterizes the represented pullback map. -/
theorem eq_rigidifiedPicardZeroPullbackMap_iff (d : Q ⟶ P) :
    d = hP.rigidifiedPicardZeroPullbackMap hQ f ↔
    let A := RigidifiedLineBundle.pullback
      ((baseChangeSection_comp_whiskerLeft_left (η[G].w.trans Over.tensorUnit_hom)
        (η[H].w.trans Over.tensorUnit_hom) f (Over.one_hom_left f) Q).trans
        (Category.id_comp _).symm) hQ.rigidifiedPicardZeroUniversalBundle
    let B := RigidifiedLineBundle.pullback
      (baseChangeSection_comp_pullback_map G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) d)
      hP.rigidifiedPicardZeroUniversalBundle
    Nonempty (RigidifiedIso A B) := by
  exact (hP.eq_iff_nonempty_rigidifiedIso_pullback_rigidifiedPicardZeroUniversalBundle
    ((hP.exists_iso_pullback_rigidifiedPicardZeroUniversalBundle hQ f).map RigidifiedIso.symm)
    d).trans ⟨fun h ↦ h.map RigidifiedIso.symm, fun h ↦ h.map RigidifiedIso.symm⟩

end NormalizedFamilies

end

end CategoryTheory.Functor.RepresentableBy
