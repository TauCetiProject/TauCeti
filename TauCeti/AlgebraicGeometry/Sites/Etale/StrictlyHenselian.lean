/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Henselian
public import TauCeti.AlgebraicGeometry.Sites.Etale.BaseChange
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
public import TauCeti.CategoryTheory.Abelian.RightDerived
public import TauCeti.CategoryTheory.Sites.GlobalSections
public import TauCeti.CategoryTheory.Sites.Point.InitialElement
public import TauCeti.RingTheory.Henselian.Strict

import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Étale stalks over a strictly henselian local ring

The geometric closed-point stalk is computed by sections over the whole spectrum.
An étale neighbourhood of the closed point has a unique section through that point.
The comparison makes global sections exact on abelian sheaves and gives vanishing in positive
derived degrees.

## Main declarations

* CommRingCat.existsUnique_lift_localClosedPoint gives the section through a
  residue-field point, already over a henselian local base.
* CommRingCat.localClosedPointSheafFiberIso identifies sections with the stalk.
* CommRingCat.localClosedPointCompSheafFiberIso identifies sections over an étale
  neighbourhood `Spec R ⟶ Y` with the stalk at the image of the closed point.
* CommRingCat.smallEtalePushforwardLocalClosedPointStalkIso computes direct-image stalks.
* CommRingCat.isZero_rightDerived_sheafSections_localClosedPoint_succ gives vanishing.

## References

* [Stacks Project, Lemma 59.55.1](https://stacks.math.columbia.edu/tag/03QO)
-/

public section

open AlgebraicGeometry Scheme CategoryTheory Limits Opposite IsLocalRing

namespace CommRingCat

universe u

section Stalk

variable (R : CommRingCat.{u}) [TauCeti.IsStrictlyHenselianLocalRing R]

local instance : IsSepClosed (ResidueField R) :=
  TauCeti.IsStrictlyHenselianLocalRing.isSepClosed_residueField

/-- The point of the small étale site corresponding to the closed point of a strictly
henselian local spectrum. -/
@[expose] noncomputable def localClosedPointEtalePoint : (smallEtaleTopology (Spec R)).Point :=
  pointSmallEtale (localClosedPoint R)

variable (A : Type*) [Category* A] [HasColimitsOfSize.{u, u} A]

section EtaleNeighbourhood

variable {Y : Scheme.{u}} (j : Spec R ⟶ Y) {p : Spec (.of (ResidueField R)) ⟶ Y}
  (hp : localClosedPoint R ≫ j = p)

/-- The residue-field point as an element in the fibre of the étale neighbourhood `j` at the
geometric point `p` through which it factors. -/
noncomputable def localClosedPointCompFiber [Etale j] :
    (pointSmallEtale p).fiber.obj (Etale.mk j) :=
  Over.homMk (localClosedPoint R) hp

/-- The fibre element of the étale neighbourhood `j` is the residue-field point. -/
@[simp]
theorem localClosedPointCompFiber_left [Etale j] :
    (localClosedPointCompFiber R j hp).left = localClosedPoint R :=
  (rfl)

/-- An étale `u : V ⟶ Y` with a point `t` over `localClosedPoint R ≫ j` has a unique lift
of `j` through `t`: base change `u` along `j` and lift over the henselian base. -/
private theorem existsUnique_lift_localClosedPoint_comp {V : Scheme.{u}} (u : V ⟶ Y) [Etale u]
    (t : Spec (.of (ResidueField R)) ⟶ V) (ht : t ≫ u = localClosedPoint R ≫ j) :
    ∃! g : Spec R ⟶ V, g ≫ u = j ∧ localClosedPoint R ≫ g = t := by
  obtain ⟨g, ⟨hg₁, hg₂⟩, hg_unique⟩ := R.existsUnique_lift_localClosedPoint
    (pullback.snd u j) (pullback.lift t (localClosedPoint R) ht) (pullback.lift_snd ..)
  refine ⟨g ≫ pullback.fst _ _, ⟨?_, ?_⟩, fun f ⟨hf₁, hf₂⟩ ↦ ?_⟩
  · rw [Category.assoc, pullback.condition, reassoc_of% hg₁]
  · rw [reassoc_of% hg₂, pullback.lift_fst]
  · have h := hg_unique (pullback.lift f (𝟙 _) (by rw [hf₁, Category.id_comp]))
      ⟨pullback.lift_snd _ _ _, pullback.hom_ext (by simp [hf₂]) (by simp)⟩
    rw [← h, pullback.lift_fst]

variable [Etale j]

/-- An étale neighbourhood of `p` receives a unique map from `j` through the residue-field
point. -/
private theorem existsUnique_map_localClosedPointCompFiber (U : Y.Etale)
    (s : (pointSmallEtale p).fiber.obj U) :
    ∃! g : Etale.mk j ⟶ U,
      (pointSmallEtale p).fiber.map g (localClosedPointCompFiber R j hp) = s := by
  obtain ⟨g, ⟨hg₁, hg₂⟩, hg_unique⟩ :=
    existsUnique_lift_localClosedPoint_comp R j U.hom s.left ((Over.w s).trans hp.symm)
  refine ⟨MorphismProperty.Over.homMk g hg₁, Over.OverMorphism.ext hg₂, fun f hf ↦ ?_⟩
  apply MorphismProperty.Over.Hom.ext
  exact hg_unique f.left ⟨MorphismProperty.Over.w f, congrArg Over.Hom.left hf⟩

/-- For an étale morphism `j : Spec R ⟶ Y` from a strictly henselian local spectrum, sections
over the étale neighbourhood `j` are naturally isomorphic to the geometric stalk at the image
`p = localClosedPoint R ≫ j` of the closed point. The comparison sends a section to its germ. -/
noncomputable def localClosedPointCompSheafFiberIso :
    (sheafSections (smallEtaleTopology Y) A).obj (op (Etale.mk j)) ≅
      (pointSmallEtale p).sheafFiber :=
  sheafSectionsNatIsoEvaluation _ _ ≪≫
    Functor.isoWhiskerLeft (sheafToPresheaf _ _)
      ((pointSmallEtale p).presheafFiberIsoOfExistsUnique A (localClosedPointCompFiber R j hp)
        (existsUnique_map_localClosedPointCompFiber R j hp)) ≪≫
      (pointSmallEtale p).sheafToPresheafCompPresheafFiberIso

/-- The comparison from sections over an étale neighbourhood to the stalk takes the germ at
the residue-field point. -/
@[simp]
theorem localClosedPointCompSheafFiberIso_hom_app (F : Sheaf (smallEtaleTopology Y) A) :
    (localClosedPointCompSheafFiberIso R A j hp).hom.app F =
      (sheafSectionsNatIsoEvaluation _ A).hom.app F ≫
        (pointSmallEtale p).toPresheafFiber (Etale.mk j) (localClosedPointCompFiber R j hp)
          F.obj ≫
        (pointSmallEtale p).sheafToPresheafCompPresheafFiberIso.hom.app F := by
  simp only [localClosedPointCompSheafFiberIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    GrothendieckTopology.Point.presheafFiberIsoOfExistsUnique_hom_app]
  rfl

end EtaleNeighbourhood

/-- The residue-field point as an element in the fibre of the identity étale neighbourhood. -/
noncomputable def localClosedPointFiber :
    (localClosedPointEtalePoint R).fiber.obj (Etale.mk (𝟙 (Spec R))) :=
  localClosedPointCompFiber R (𝟙 _) (Category.comp_id _)

/-- The identity-neighbourhood fibre element is the `j = 𝟙` case of the étale-neighbourhood
one. -/
theorem localClosedPointFiber_eq :
    localClosedPointFiber R = localClosedPointCompFiber R (𝟙 _) (Category.comp_id _) :=
  (rfl)

/-- Over a strictly henselian local ring, the geometric closed-point stalk of a small étale
presheaf is its value on the entire spectrum. The comparison sends a section to its germ. -/
@[stacks 03QO]
noncomputable def localClosedPointPresheafFiberIso :
    (CategoryTheory.evaluation (Spec R).Etaleᵒᵖ A).obj (op (Etale.mk (𝟙 (Spec R)))) ≅
      (localClosedPointEtalePoint R).presheafFiber :=
  (localClosedPointEtalePoint R).presheafFiberIsoOfExistsUnique A (localClosedPointFiber R)
    (existsUnique_map_localClosedPointCompFiber R (𝟙 _) (Category.comp_id _))

/-- The comparison from sections to the stalk takes the germ in the identity neighbourhood. -/
@[simp]
theorem localClosedPointPresheafFiberIso_hom_app (P : (Spec R).Etaleᵒᵖ ⥤ A) :
    (localClosedPointPresheafFiberIso R A).hom.app P =
      (localClosedPointEtalePoint R).toPresheafFiber (Etale.mk (𝟙 (Spec R)))
        (localClosedPointFiber R) P :=
  GrothendieckTopology.Point.presheafFiberIsoOfExistsUnique_hom_app _ A _ _ P

/-- Global sections on the spectrum of a strictly henselian local ring are naturally
isomorphic to the geometric closed-point stalk. -/
noncomputable def localClosedPointSheafFiberIso :
    (sheafSections (smallEtaleTopology (Spec R)) A).obj (op (Etale.mk (𝟙 (Spec R)))) ≅
      (localClosedPointEtalePoint R).sheafFiber :=
  localClosedPointCompSheafFiberIso R A (𝟙 _) (Category.comp_id _)

/-- The sheaf comparison sends a global section to its germ at the closed point. -/
@[simp]
theorem localClosedPointSheafFiberIso_hom_app
    (F : Sheaf (smallEtaleTopology (Spec R)) A) :
    (localClosedPointSheafFiberIso R A).hom.app F =
      (sheafSectionsNatIsoEvaluation _ A).hom.app F ≫
        (localClosedPointEtalePoint R).toPresheafFiber (Etale.mk (𝟙 (Spec R)))
          (localClosedPointFiber R) F.obj ≫
        (localClosedPointEtalePoint R).sheafToPresheafCompPresheafFiberIso.hom.app F :=
  localClosedPointCompSheafFiberIso_hom_app R A (𝟙 _) (Category.comp_id _) F

/-- At the geometric closed point of a strictly henselian local base, the stalk of
small étale direct image is naturally isomorphic to global sections on the source. -/
noncomputable def smallEtalePushforwardLocalClosedPointStalkIso {X : Scheme.{u}} (f : X ⟶ Spec R) :
    f.smallEtalePushforward A ⋙ (R.localClosedPointEtalePoint).sheafFiber ≅
      (sheafSections (smallEtaleTopology X) A).obj (op (Etale.mk (𝟙 X))) := by
  exact Functor.isoWhiskerLeft _ (R.localClosedPointSheafFiberIso A).symm ≪≫
    f.smallEtalePushforwardCompSectionsIso A (Etale.mk (𝟙 (Spec R))) ≪≫
      (sheafSections (smallEtaleTopology X) A).mapIso f.smallEtaleBaseChangeObjIdIso.symm.op

/-- The inverse comparison takes global sections to germs at the closed point,
using the canonical identification of the pulled-back identity neighbourhood. -/
@[simp]
theorem smallEtalePushforwardLocalClosedPointStalkIso_inv_app {X : Scheme.{u}}
    (f : X ⟶ Spec R) (F : Sheaf (smallEtaleTopology X) A) :
    (R.smallEtalePushforwardLocalClosedPointStalkIso A f).inv.app F =
      F.obj.map f.smallEtaleBaseChangeObjIdIso.hom.op ≫
        (R.localClosedPointSheafFiberIso A).hom.app ((f.smallEtalePushforward A).obj F) := by
  simp only [smallEtalePushforwardLocalClosedPointStalkIso, Iso.trans_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Iso.symm_inv,
    Functor.mapIso_inv, Iso.op_inv, f.smallEtalePushforwardCompSectionsIso_inv_app,
    Category.assoc]
  exact congrArg (F.obj.map f.smallEtaleBaseChangeObjIdIso.hom.op ≫ ·) (Category.id_comp _)

/-- The forward comparison inverts the germ map and transports the resulting section
to the identity neighbourhood of the source. -/
@[simp]
theorem smallEtalePushforwardLocalClosedPointStalkIso_hom_app {X : Scheme.{u}}
    (f : X ⟶ Spec R) (F : Sheaf (smallEtaleTopology X) A) :
    (R.smallEtalePushforwardLocalClosedPointStalkIso A f).hom.app F =
      (R.localClosedPointSheafFiberIso A).inv.app ((f.smallEtalePushforward A).obj F) ≫
        F.obj.map f.smallEtaleBaseChangeObjIdIso.inv.op := by
  simp only [smallEtalePushforwardLocalClosedPointStalkIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom,
    Functor.mapIso_hom, Iso.op_hom, f.smallEtalePushforwardCompSectionsIso_hom_app]
  exact congrArg ((R.localClosedPointSheafFiberIso A).inv.app
    ((f.smallEtalePushforward A).obj F) ≫ ·) (Category.id_comp _)

/-- Global sections on the small étale site of a strictly henselian local spectrum are exact
for abelian sheaves. The section functor already preserves limits. -/
instance preservesFiniteColimits_localClosedPointSheafSections :
    PreservesFiniteColimits ((sheafSections (smallEtaleTopology (Spec R)) AddCommGrpCat.{u}).obj
      (op (Etale.mk (𝟙 (Spec R))))) :=
  preservesFiniteColimits_of_natIso (localClosedPointSheafFiberIso R AddCommGrpCat.{u}).symm

/-- The global sections functor preserves homology of short complexes of abelian sheaves. -/
instance preservesHomology_localClosedPointSheafSections :
    ((sheafSections (smallEtaleTopology (Spec R)) AddCommGrpCat.{u}).obj
      (op (Etale.mk (𝟙 (Spec R))))).PreservesHomology := by
  let Γ := (sheafSections (smallEtaleTopology (Spec R)) AddCommGrpCat.{u}).obj
    (op (Etale.mk (𝟙 (Spec R))))
  have : PreservesFiniteLimits Γ :=
    preservesFiniteLimits_of_natIso (localClosedPointSheafFiberIso R AddCommGrpCat.{u}).symm
  have : PreservesFiniteColimits Γ := preservesFiniteColimits_localClosedPointSheafSections R
  exact inferInstanceAs Γ.PreservesHomology

/-- Higher derived global sections on a strictly henselian local spectrum vanish. -/
theorem isZero_rightDerived_sheafSections_localClosedPoint_succ
    (F : Sheaf (smallEtaleTopology (Spec R)) AddCommGrpCat.{u}) (n : ℕ) :
    IsZero (((sheafSections (smallEtaleTopology (Spec R)) AddCommGrpCat.{u}).obj
      (op (Etale.mk (𝟙 (Spec R))))).rightDerived (n + 1) |>.obj F) :=
  ((sheafSections (smallEtaleTopology (Spec R)) AddCommGrpCat.{u}).obj
    (op (Etale.mk (𝟙 (Spec R))))).isZero_rightDerived_succ F n

end Stalk

end CommRingCat
