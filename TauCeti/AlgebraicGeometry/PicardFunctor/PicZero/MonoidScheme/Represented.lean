/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Pullback
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Pullback between represented rigidified Picard functors

Given representing schemes for the translation-invariant rigidified Picard functors,
pullback of line bundles is represented by a homomorphism reversing the original monoid
homomorphism. Its value on the identity class gives the comparison between the pulled-back
normalized universal families.

## References

* J. S. Milne, *Abelian Varieties*, I §8, Theorem 8.9.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  MonObj Opposite TauCeti.AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

noncomputable section

variable {S : Scheme.{u}} {G H : Over S} [MonObj G] [MonObj H] {P Q : Over S}

/-- The morphism representing pullback on `Pic⁰`, from the representative of the target's
functor to the representative of the source's functor. -/
def rigidifiedPicardZeroPullbackMap
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
    (hQ : (rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat).RepresentableBy Q)
    (f : G ⟶ H) [IsMonHom f] : Q ⟶ P :=
  hP.homEquiv'.symm ((rigidifiedPicardZeroFunctorPullback f).app (op Q) (hQ.homEquiv' (𝟙 Q)))

/-- On every test scheme, the represented pullback sends classes to their rigidified pullbacks. -/
theorem homEquiv_rigidifiedPicardZeroPullbackMap
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
    (hQ : (rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat).RepresentableBy Q)
    (f : G ⟶ H) [IsMonHom f] {T : Over S} (a : T ⟶ Q) :
    hP.homEquiv' (a ≫ rigidifiedPicardZeroPullbackMap hP hQ f) =
      (rigidifiedPicardZeroFunctorPullback f).app (op T) (hQ.homEquiv' a) := by
  rw [Functor.RepresentableBy.homEquiv'_comp, rigidifiedPicardZeroPullbackMap,
    Equiv.apply_symm_apply]
  have ha := hQ.homEquiv'_comp a (𝟙 Q)
  rw [Category.comp_id] at ha
  exact (NatTrans.naturality_apply (rigidifiedPicardZeroFunctorPullback f) a.op _).symm.trans
    (congrArg (fun c ↦ (rigidifiedPicardZeroFunctorPullback f).app (op T) c) ha.symm)

/-- Identity of a monoid scheme induces the identity of its Picard representative. -/
@[simp]
theorem rigidifiedPicardZeroPullbackMap_id
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P) :
    rigidifiedPicardZeroPullbackMap hP hP (𝟙 G) = 𝟙 P := by
  rw [rigidifiedPicardZeroPullbackMap, rigidifiedPicardZeroFunctorPullback_id,
    NatTrans.id_app, ConcreteCategory.id_apply, Equiv.symm_apply_apply]

/-- The represented pullback reverses composition. -/
@[reassoc]
theorem rigidifiedPicardZeroPullbackMap_comp {J : Over S} [MonObj J] {R : Over S}
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
    (hQ : (rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat).RepresentableBy Q)
    (hR : (rigidifiedPicardZeroFunctor J ⋙ forget CommGrpCat).RepresentableBy R)
    (f : G ⟶ H) (g : H ⟶ J) [IsMonHom f] [IsMonHom g] :
    rigidifiedPicardZeroPullbackMap hP hR (f ≫ g) =
      rigidifiedPicardZeroPullbackMap hQ hR g ≫ rigidifiedPicardZeroPullbackMap hP hQ f := by
  apply hP.homEquiv'.injective
  conv_lhs => rw [← Category.id_comp (rigidifiedPicardZeroPullbackMap hP hR (f ≫ g))]
  rw [homEquiv_rigidifiedPicardZeroPullbackMap, homEquiv_rigidifiedPicardZeroPullbackMap,
    rigidifiedPicardZeroFunctorPullback_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
  congr 1
  rw [← Category.id_comp (rigidifiedPicardZeroPullbackMap hQ hR g),
    homEquiv_rigidifiedPicardZeroPullbackMap]

/-- Pullback of the represented rigidified Picard functors preserves their group laws. -/
theorem isMonHom_rigidifiedPicardZeroPullbackMap
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
    (hQ : (rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat).RepresentableBy Q)
    (f : G ⟶ H) [IsMonHom f] :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    letI := CommGrpObj.ofRepresentableBy Q _ hQ
    IsMonHom (rigidifiedPicardZeroPullbackMap hP hQ f) := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let := CommGrpObj.ofRepresentableBy Q _ hQ
  apply (isMonHom_iff_forall_one_comp_mul_comp _).2
  intro T
  let eP : (T ⟶ P) ≃* (rigidifiedPicardZeroFunctor G).obj (op T) :=
    Functor.RepresentableBy.homMulEquiv
    (F := rigidifiedPicardZeroFunctor G ⋙ forget₂ CommGrpCat GrpCat) hP T
  let eQ : (T ⟶ Q) ≃* (rigidifiedPicardZeroFunctor H).obj (op T) :=
    Functor.RepresentableBy.homMulEquiv
    (F := rigidifiedPicardZeroFunctor H ⋙ forget₂ CommGrpCat GrpCat) hQ T
  have hp (a : T ⟶ P) : eP a = hP.homEquiv' a :=
    Functor.RepresentableBy.homMulEquiv_apply
      (F := rigidifiedPicardZeroFunctor G ⋙ forget₂ CommGrpCat GrpCat) hP a
  have hq (a : T ⟶ Q) : eQ a = hQ.homEquiv' a :=
    Functor.RepresentableBy.homMulEquiv_apply
      (F := rigidifiedPicardZeroFunctor H ⋙ forget₂ CommGrpCat GrpCat) hQ a
  have hmap (a : T ⟶ Q) :
      eP (a ≫ rigidifiedPicardZeroPullbackMap hP hQ f) =
        (rigidifiedPicardZeroFunctorPullback f).app _ (eQ a) := by
    rw [hp, hq, homEquiv_rigidifiedPicardZeroPullbackMap]
  constructor
  · apply eP.injective
    simp only [hmap, map_one]
  · intro a b
    apply eP.injective
    simp only [hmap, map_mul]

section NormalizedFamilies

variable (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)

/-- A normalized universal family for a represented translation-invariant rigidified Picard
functor, obtained by choosing a representative of its identity class. -/
def rigidifiedPicardZeroUniversalBundle :
    RigidifiedLineBundle (baseChangeSection G.hom η[G].left
      (η[G].w.trans Over.tensorUnit_hom) P) :=
  (RigidifiedLineBundleClass.mk_surjective
    ((rigidifiedPicardZeroFunctorι G).app (op P) (hP.homEquiv' (𝟙 P)))).choose

/-- The class of the normalized universal family represents the identity. -/
theorem mk_rigidifiedPicardZeroUniversalBundle :
    RigidifiedLineBundleClass.mk (rigidifiedPicardZeroUniversalBundle hP) =
      (rigidifiedPicardZeroFunctorι G).app (op P) (hP.homEquiv' (𝟙 P)) :=
  (RigidifiedLineBundleClass.mk_surjective _).choose_spec

/-- The normalized universal family pulled back along a test morphism represents that
morphism's rigidified class. -/
theorem mk_pullback_rigidifiedPicardZeroUniversalBundle {T : Over S} (a : T ⟶ P) :
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_pullback_map G.hom η[G].left _ a)
      (rigidifiedPicardZeroUniversalBundle hP)) =
      (rigidifiedPicardZeroFunctorι G).app (op T) (hP.homEquiv' a) := by
  rw [← rigidifiedPicardFunctor_map_mk, mk_rigidifiedPicardZeroUniversalBundle,
    ← NatTrans.naturality_apply]
  have ha := hP.homEquiv'_comp a (𝟙 P)
  rw [Category.comp_id] at ha
  exact congrArg (fun c ↦ (rigidifiedPicardZeroFunctorι G).app (op T) c) ha.symm

variable (hQ : (rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat).RepresentableBy Q)
  (f : G ⟶ H) [IsMonHom f]

/-- Pulling back the normalized family along the original map in the source factor agrees
as a rigidified class with pulling back along the represented dual map in the test factor. -/
theorem mk_pullback_rigidifiedPicardZeroUniversalBundle_eq :
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      ((baseChangeSection_comp_whiskerLeft_left (η[G].w.trans Over.tensorUnit_hom)
        (η[H].w.trans Over.tensorUnit_hom) f (unit_comp_left_of_isMonHom f) Q).trans
        (Category.id_comp _).symm) (rigidifiedPicardZeroUniversalBundle hQ)) =
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_pullback_map G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)
        (rigidifiedPicardZeroPullbackMap hP hQ f)) (rigidifiedPicardZeroUniversalBundle hP)) := by
  have hclass := homEquiv_rigidifiedPicardZeroPullbackMap hP hQ f (𝟙 Q)
  rw [Category.id_comp] at hclass
  rw [mk_pullback_rigidifiedPicardZeroUniversalBundle]
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (rigidifiedPicardZeroFunctorPullback_comp_ι f) (op Q))
    (hQ.homEquiv' (𝟙 Q))
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ← hclass,
    ← mk_rigidifiedPicardZeroUniversalBundle,
    rigidifiedPicardFunctorPullback_app_apply] at h
  exact (RigidifiedLineBundleClass.pullback_mk _ _).symm.trans h.symm

/-- The two pullbacks of the universal family are isomorphic by a map carrying the first
trivialization along the unit section to the second. -/
theorem exists_iso_pullback_rigidifiedPicardZeroUniversalBundle :
    let A := RigidifiedLineBundle.pullback
      ((baseChangeSection_comp_whiskerLeft_left (η[G].w.trans Over.tensorUnit_hom)
        (η[H].w.trans Over.tensorUnit_hom) f (unit_comp_left_of_isMonHom f) Q).trans
        (Category.id_comp _).symm) (rigidifiedPicardZeroUniversalBundle hQ)
    let B := RigidifiedLineBundle.pullback
      (baseChangeSection_comp_pullback_map G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)
        (rigidifiedPicardZeroPullbackMap hP hQ f)) (rigidifiedPicardZeroUniversalBundle hP)
    ∃ e : A.lineBundle.obj ≅ B.lineBundle.obj,
      (Scheme.Modules.pullback (baseChangeSection G.hom η[G].left
        (η[G].w.trans Over.tensorUnit_hom) Q)).map e.hom ≫ B.rigidification.hom =
        A.rigidification.hom :=
  RigidifiedLineBundleClass.mk_eq_mk_iff.mp
    (mk_pullback_rigidifiedPicardZeroUniversalBundle_eq hP hQ f)

end NormalizedFamilies

end

end TauCeti.GroupScheme
