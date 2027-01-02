/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Quotient.RelationFamily.Basic
public import TauCeti.AlgebraicGeometry.Hilbert.Family.ProperFlat
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FiberProduct
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic

/-!
# Proper flat relations in a separated ambient scheme

A monomorphism to a separated ambient scheme sends a relation proper and flat over the
first factor to a proper flat closed family. This construction only needs jointly monic
projections. For an equivalence relation the pulled-back ideals distinguish the classes
on all test schemes, and the original relation is the kernel pair of the classifier.

`comap_ambientClass` recovers the original class before imposing flatness or equivalence.
`ambientClassifier_ι` identifies the classified family after forgetting properness and flatness.

This is the family construction in Kleiman, *The Picard scheme*, Lemma 4.9. No
representability of the relative Hilbert functor is used here.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RelationFamily

universe u

noncomputable section

variable {S Z P R : Scheme.{u}} {f : Z ⟶ S} {g : P ⟶ S} {i : R ⟶ pullback f f}

variable (j : Z ⟶ P) (hj : j ≫ g = f)

/-- Pull back the kernel ideal of `R ⟶ Z ×ₛ Z ⟶ Z ×ₛ P` to `T ×ₛ P` along the test
point on the first factor. -/
public def ambientClass (i : R ⟶ pullback f f) {T : Over S} (x : T ⟶ Over.mk f) :
    (pullback T.hom g).IdealSheafData :=
  (relationFamily (i ≫ pullback.mapSnd f g f j hj).ker).app (op T) x

/-- The ambient ideal is the comap of the kernel ideal along the ambient pullback map. -/
public theorem ambientClass_def {T : Over S} (x : T ⟶ Over.mk f) :
    ambientClass j hj i x =
      (i ≫ pullback.mapSnd f g f j hj).ker.comap ((Over.pullback g).map x).left :=
  relationFamily_app _ _

/-- Changing the test point pulls its ambient ideal back along the induced ambient map. -/
public theorem ambientClass_comp {T U : Over S} (a : U ⟶ T) (x : T ⟶ Over.mk f) :
    ambientClass j hj i (a ≫ x) = (ambientClass j hj i x).comap ((Over.pullback g).map a).left := by
  rw [ambientClass_def, ambientClass_def, Functor.map_comp, Over.comp_left,
    Scheme.IdealSheafData.comap_comp]

variable [IsProper (i ≫ pullback.fst f f)] [Mono j] [IsSeparated g]
  (hm : JointlyMono₂ (i ≫ pullback.fst f f) (i ≫ pullback.snd f f))

include hm in
/-- The ambient class is the closed image of the actual test relation. -/
public theorem ambientClass_eq_map {T : Over S} (x : T ⟶ Over.mk f) :
    ambientClass j hj i x = ((relationFamily i.ker).app (op T) x).map
      (pullback.mapSnd T.hom g f j hj) := by
  have := isClosedImmersion_ker_subschemeι_comp_mapSnd j hj hm
  rw [ambientClass_def, relationFamily_app, Scheme.Hom.ker_comp]
  exact i.ker.comap_map_of_isPullback_of_isClosedImmersion_comp _
    (isPullback_pullbackMap_left_mapSnd j g hj x)

include hm in
/-- Restricting the ambient class along the change of second factor recovers the original class. -/
public theorem comap_ambientClass {T : Over S} (x : T ⟶ Over.mk f) :
    (ambientClass j hj i x).comap (pullback.mapSnd T.hom g f j hj) =
      (relationFamily i.ker).app (op T) x := by
  have := isClosedImmersion_ker_subschemeι_comp_mapSnd j hj hm
  have recover := Scheme.IdealSheafData.comap_map_of_isClosedImmersion_comp i.ker
    (pullback.mapSnd f g f j hj)
  rw [relationFamily_app, ambientClass_def, Scheme.Hom.ker_comp,
    ← Scheme.IdealSheafData.comap_comp, ← (isPullback_pullbackMap_left_mapSnd j g hj x).w,
    Scheme.IdealSheafData.comap_comp]
  exact congrArg
    (fun I : (pullback f f).IdealSheafData ↦ I.comap ((Over.pullback f).map x).left) recover

include hm in
private theorem ambientClass_eq_iff_relationFamily {T : Over S} (x y : T ⟶ Over.mk f) :
    ambientClass j hj i x = ambientClass j hj i y ↔
      (relationFamily i.ker).app (op T) x = (relationFamily i.ker).app (op T) y := by
  constructor
  · intro h
    rw [← comap_ambientClass j hj hm x, ← comap_ambientClass j hj hm y, h]
  · intro h
    rw [ambientClass_eq_map j hj hm x, ambientClass_eq_map j hj hm y, h]

variable (hrel : IsEquivalenceRelation (i ≫ pullback.fst f f) (i ≫ pullback.snd f f))

include hrel in
/-- The ideal on the ambient scheme still detects the original relation on all tests. -/
public theorem ambientClass_eq_iff {T : Over S} (x y : T ⟶ Over.mk f) :
    ambientClass j hj i x = ambientClass j hj i y ↔
      ∃ r : T.left ⟶ R, r ≫ i ≫ pullback.fst f f = x.left ∧
        r ≫ i ≫ pullback.snd f f = y.left := by
  have : IsSeparated f := by rw [← hj]; infer_instance
  have hm := IsEquivalenceRelation.jointlyMono₂ (h := hrel)
  have : IsClosedImmersion i := isClosedImmersion_of_isProper_fst (i := i)
  exact (ambientClass_eq_iff_relationFamily j hj hm x y).trans (relationFamily_app_eq_iff hrel x y)

include hm in
/-- The ambient class has proper and flat projection to each test scheme. -/
public theorem isProper_and_flat_ambientClass_projection [Flat (i ≫ pullback.fst f f)]
    {T : Over S} (x : T ⟶ Over.mk f) :
    IsProper ((ambientClass j hj i x).subschemeι ≫ pullback.fst T.hom g) ∧
      Flat ((ambientClass j hj i x).subschemeι ≫ pullback.fst T.hom g) := by
  let a := i ≫ pullback.mapSnd f g f j hj
  have : IsClosedImmersion a := isClosedImmersion_comp_mapSnd j hj hm
  have hproper : IsProper (a ≫ pullback.fst f g) := by
    dsimp only [a]
    rw [Category.assoc, pullback.mapSnd_fst]
    infer_instance
  have : Flat (a ≫ pullback.fst f g) := by
    dsimp only [a]
    rw [Category.assoc, pullback.mapSnd_fst]
    infer_instance
  have h : a.ker ∈ (properFlatSubfunctor g).obj (op (Over.mk f)) :=
    mem_properFlatSubfunctor_obj_iff.mpr
      ⟨(a.property_ker_subschemeι_comp_iff _ @IsProper).mpr hproper,
        a.flat_ker_subschemeι_comp (pullback.fst f g)⟩
  have hx : (baseChangeIdealSheafFunctor g).map x.op a.ker ∈
      (properFlatSubfunctor g).obj (op T) := (properFlatSubfunctor g).map x.op h
  rw [baseChangeIdealSheafFunctor_map_apply] at hx
  rw [ambientClass_def]
  exact mem_properFlatSubfunctor_obj_iff.mp hx

variable [Flat (i ≫ pullback.fst f f)]

/-- Send a point of the original scheme to its proper flat closed class in the ambient scheme. -/
public def ambientClassifier (h : JointlyMono₂ (i ≫ pullback.fst f f) (i ≫ pullback.snd f f)) :
    yoneda.obj (Over.mk f) ⟶ (properFlatSubfunctor g).toFunctor :=
  Subfunctor.lift (relationFamily (i ≫ pullback.mapSnd f g f j hj).ker) (by
    rintro T _ ⟨x, rfl⟩
    exact mem_properFlatSubfunctor_obj_iff.mpr (isProper_and_flat_ambientClass_projection j hj h x))

include hm in
/-- The classifier factors the ambient relation family through the proper flat subfunctor. -/
@[reassoc (attr := simp)]
public theorem ambientClassifier_ι :
    ambientClassifier j hj hm ≫ (properFlatSubfunctor g).ι =
      relationFamily (i ≫ pullback.mapSnd f g f j hj).ker := by
  unfold ambientClassifier
  apply Subfunctor.lift_ι

include hm in
/-- The underlying ideal of the classified family on a test scheme is the ambient class. -/
@[simp↓]
public theorem ambientClassifier_app_val {T : Over S} (x : T ⟶ Over.mk f) :
    ((ambientClassifier j hj hm).app (op T) x).val = ambientClass j hj i x :=
  (rfl)

/-- The ambient scheme detects the relation as a kernel pair of presheaves on all tests. -/
public theorem isKernelPair_ambientClassifier :
    IsKernelPair (ambientClassifier j hj (IsEquivalenceRelation.jointlyMono₂ (h := hrel)))
      (yoneda.map (fst i)) (yoneda.map (snd i)) := by
  have : IsSeparated f := by rw [← hj]; infer_instance
  have hm := IsEquivalenceRelation.jointlyMono₂ (h := hrel)
  have : IsClosedImmersion i := isClosedImmersion_of_isProper_fst (i := i)
  apply IsPullback.of_forall_isPullback_app
  rintro ⟨T⟩
  have h := (Types.isPullback_iff _ _ _ _).mp ((isKernelPair_relationFamily hrel).app (op T))
  refine (Types.isPullback_iff _ _ _ _).mpr ⟨?_, h.2.1, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    rw [types_comp_apply, types_comp_apply, yoneda_map_app, yoneda_map_app,
      ambientClassifier_app_val, ambientClassifier_app_val]
    apply (ambientClass_eq_iff_relationFamily j hj hm (x ≫ fst i) (x ≫ snd i)).mpr
    simpa only [types_comp_apply, yoneda_map_app, TypeCat.ofHom_apply] using
      ConcreteCategory.congr_hom h.1 x
  · intro x y e
    have he := congrArg Subtype.val e
    rw [ambientClassifier_app_val, ambientClassifier_app_val] at he
    exact h.2.2 x y ((ambientClass_eq_iff_relationFamily j hj hm x y).mp he)

end

end TauCeti.AlgebraicGeometry.RelationFamily
