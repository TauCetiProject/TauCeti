/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Pushforward
import TauCeti.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Restriction of higher direct images to source opens

Nested source opens induce restriction maps of higher direct images. The maps compose,
and the resolution comparison identifies them with degreewise restriction followed by homology.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

universe u

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Restrict to a source open and push forward to the target. -/
abbrev openPushforward (U : X.Opens) : X.Modules ⥤ S.Modules :=
  U.restrictPushforward ⋙ pushforward f

instance (U : X.Opens) : (openPushforward f U).Additive :=
  inferInstanceAs (U.restrictPushforward ⋙ pushforward f).Additive

/-- The ordinary restriction map between the pushforwards from nested source opens. -/
def openPushforwardMap {U V : X.Opens} (h : V ≤ U) :
    openPushforward f U ⟶ openPushforward f V :=
  Functor.whiskerRight (restrictPushforwardMap h) (pushforward f)

/-- On target sections, the pushforward map restricts to the smaller source open. -/
@[simp]
lemma openPushforwardMap_app_app {U V : X.Opens} (h : V ≤ U) (M : X.Modules)
    (T : S.Opens) :
    ((openPushforwardMap f h).app M).app T =
      M.presheaf.map (homOfLE (Scheme.Opens.ι_image_preimage_mono h (f ⁻¹ᵁ T))).op := by
  -- Whiskering by pushforward evaluates the original restriction map at `f ⁻¹ᵁ T`.
  exact restrictPushforwardMap_app_app h M (f ⁻¹ᵁ T)

/-- Ordinary pushforward restriction along the identity inclusion is the identity. -/
@[simp]
lemma openPushforwardMap_refl (W : X.Opens) :
    openPushforwardMap f (le_refl W) = 𝟙 (openPushforward f W) := by
  unfold openPushforwardMap
  rw [W.restrictPushforwardMap_refl, Functor.whiskerRight_id']

/-- Successive ordinary pushforward restrictions agree with direct restriction. -/
@[simp, reassoc]
lemma openPushforwardMap_comp {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) :
    openPushforwardMap f h ≫ openPushforwardMap f h' = openPushforwardMap f (h'.trans h) := by
  unfold openPushforwardMap
  rw [← Functor.whiskerRight_comp, restrictPushforwardMap_comp]

/-- Apply pushforward from a source open degreewise to a cochain complex. -/
abbrev openPushforwardComplex (W : X.Opens) (K : CochainComplex X.Modules ℕ) :
    CochainComplex S.Modules ℕ :=
  ((openPushforward f W).mapHomologicalComplex _).obj K

/-- The cochain map given by restricting degreewise to a smaller source open. -/
abbrev openPushforwardComplexMap {W W' : X.Opens} (h : W' ≤ W)
    (K : CochainComplex X.Modules ℕ) :
    openPushforwardComplex f W K ⟶ openPushforwardComplex f W' K :=
  (NatTrans.mapHomologicalComplex (openPushforwardMap f h) _).app K

private def openPushforwardIso (W : X.Opens) :
    openPushforward f W ≅ Modules.restrictFunctor W.ι ⋙ pushforward (W.ι ≫ f) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (pushforwardComp W.ι f)

private def openPushforwardRightDerivedIso (W : X.Opens) (q : ℕ) :
    (openPushforward f W).rightDerived q ≅
      Modules.restrictFunctor W.ι ⋙ (W.ι ≫ f).higherDirectImage q :=
  Functor.rightDerivedPrecompIso _ _ _ (openPushforwardIso f W) q

/-- Compute the higher direct image on a source open by applying the restricted pushforward
to an injective resolution on the ambient source and taking homology. -/
def higherDirectImageResolutionIso {M : X.Modules} (I : InjectiveResolution M)
    (W : X.Opens) (q : ℕ) :
    ((W.ι ≫ f).higherDirectImage q).obj (M.restrict W.ι) ≅
      (openPushforwardComplex f W I.cocomplex).homology q :=
  ((openPushforwardRightDerivedIso f W q).symm.app M) ≪≫
    I.isoRightDerivedObj (openPushforward f W) q

/-- After the pushforward composition comparison, the hom on homology is the usual
computation by the restricted injective resolution. -/
theorem higherDirectImageResolutionIso_hom_comp_homologyMap {M : X.Modules}
    (I : InjectiveResolution M) (W : X.Opens) (q : ℕ) :
    (higherDirectImageResolutionIso f I W q).hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex
          (Functor.associator (Modules.restrictFunctor W.ι) (pushforward W.ι) (pushforward f) ≪≫
            Functor.isoWhiskerLeft _ (pushforwardComp W.ι f)).hom _).app I.cocomplex ≫
          (Functor.mapHomologicalComplexCompIso
            (Iso.refl (Modules.restrictFunctor W.ι ⋙ pushforward (W.ι ≫ f))) _).inv.app
              I.cocomplex) q =
      (((Modules.restrictFunctor W.ι).mapInjectiveResolution I).isoRightDerivedObj
        (pushforward (W.ι ≫ f)) q).hom := by
  have h := Functor.rightDerivedPrecompIso_app_hom (openPushforward f W)
    (Modules.restrictFunctor W.ι) (pushforward (W.ι ≫ f)) (openPushforwardIso f W) I q
  rw [higherDirectImageResolutionIso, Iso.trans_hom, Category.assoc]
  let e := (openPushforwardRightDerivedIso f W q).app M
  exact (congrArg (e.inv ≫ ·) h.symm).trans (e.inv_hom_id_assoc _)

/-- The restriction map of higher direct images on nested source opens. -/
def higherDirectImageRestrictMap {W W' : X.Opens} (h : W' ≤ W) (q : ℕ) :
    Modules.restrictFunctor W.ι ⋙ (W.ι ≫ f).higherDirectImage q ⟶
      Modules.restrictFunctor W'.ι ⋙ (W'.ι ≫ f).higherDirectImage q :=
  (openPushforwardRightDerivedIso f W q).inv ≫
    (openPushforwardMap f h).rightDerived q ≫ (openPushforwardRightDerivedIso f W' q).hom

/-- Restriction along the identity inclusion is the identity on higher direct images. -/
@[simp]
theorem higherDirectImageRestrictMap_refl (W : X.Opens) (q : ℕ) :
    f.higherDirectImageRestrictMap (le_refl W) q = 𝟙 _ := by
  rw [higherDirectImageRestrictMap, openPushforwardMap_refl, NatTrans.rightDerived_id,
    Category.id_comp, Iso.inv_hom_id]

/-- Restrictions of higher direct images compose along nested source opens. -/
@[simp, reassoc]
theorem higherDirectImageRestrictMap_comp {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (q : ℕ) :
    f.higherDirectImageRestrictMap h q ≫ f.higherDirectImageRestrictMap h' q =
      f.higherDirectImageRestrictMap (h'.trans h) q := by
  simp only [higherDirectImageRestrictMap, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← NatTrans.rightDerived_comp_assoc, openPushforwardMap_comp]

/-- On a coefficient sheaf, the two derived restrictions compose to the direct restriction. -/
@[reassoc (attr := simp)]
theorem higherDirectImageRestrictMap_comp_app {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V)
    (M : X.Modules) (q : ℕ) :
    (f.higherDirectImageRestrictMap h q).app M ≫ (f.higherDirectImageRestrictMap h' q).app M =
      (f.higherDirectImageRestrictMap (h'.trans h) q).app M := by
  rw [← NatTrans.comp_app, f.higherDirectImageRestrictMap_comp]

/-- Under the canonical degree-zero isomorphisms, derived restriction on nested source opens
is ordinary restriction followed by pushforward, with the composition comparisons. -/
@[reassoc]
theorem higherDirectImageRestrictMap_zero {W W' : X.Opens} (h : W' ≤ W) (M : X.Modules) :
    ((W.ι ≫ f).higherDirectImageZeroIso).inv.app (M.restrict W.ι) ≫
      (higherDirectImageRestrictMap f h 0).app M ≫
      ((W'.ι ≫ f).higherDirectImageZeroIso).hom.app (M.restrict W'.ι) =
    (pushforwardComp W.ι f).inv.app (M.restrict W.ι) ≫
      (pushforward f).map ((restrictPushforwardMap h).app M) ≫
      (pushforwardComp W'.ι f).hom.app (M.restrict W'.ι) := by
  have compare (A : X.Opens) :
      (openPushforward f A).toRightDerivedZero.app M ≫
        (openPushforwardRightDerivedIso f A 0).hom.app M =
      (openPushforwardIso f A).hom.app M ≫
        (A.ι ≫ f).higherDirectImageZeroIso.inv.app (M.restrict A.ι) := by
    rw [higherDirectImageZeroIso_inv]
    exact Functor.toRightDerivedZero_app_comp_rightDerivedPrecompIso_hom_app _ _ _ _ M
  have left : (W.ι ≫ f).higherDirectImageZeroIso.inv.app (M.restrict W.ι) ≫
      (openPushforwardRightDerivedIso f W 0).inv.app M =
      (openPushforwardIso f W).inv.app M ≫ (openPushforward f W).toRightDerivedZero.app M := by
    rw [← cancel_epi ((openPushforwardIso f W).hom.app M),
      ← reassoc_of% (compare W), Iso.hom_inv_id_app, Category.comp_id,
      Iso.hom_inv_id_app_assoc]
  have right : (openPushforward f W').toRightDerivedZero.app M ≫
      (openPushforwardRightDerivedIso f W' 0).hom.app M ≫
      (W'.ι ≫ f).higherDirectImageZeroIso.hom.app (M.restrict W'.ι) =
      (openPushforwardIso f W').hom.app M := by
    rw [reassoc_of% (compare W'), Iso.inv_hom_id_app, Category.comp_id]
  simp only [higherDirectImageRestrictMap, NatTrans.comp_app, Category.assoc]
  rw [reassoc_of% left, (openPushforwardMap f h).toRightDerivedZero_app_comp_rightDerived_app_assoc,
    right]
  simp only [openPushforwardIso, openPushforwardMap, Iso.trans_hom, Iso.trans_inv,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.id_comp, Category.comp_id]

/-- The resolution comparison is natural with respect to the map lifted to the two resolutions. -/
@[reassoc]
theorem higherDirectImageResolutionIso_naturality {M N : X.Modules} (a : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N) (W : X.Opens) (q : ℕ) :
    ((W.ι ≫ f).higherDirectImage q).map ((Modules.restrictFunctor W.ι).map a) ≫
      (higherDirectImageResolutionIso f J W q).hom =
    (higherDirectImageResolutionIso f I W q).hom ≫
      HomologicalComplex.homologyMap (((openPushforward f W).mapHomologicalComplex _).map
        (InjectiveResolution.desc a J I)) q := by
  -- Naturality of the comparison is stated for the composite functor.
  change (Modules.restrictFunctor W.ι ⋙ (W.ι ≫ f).higherDirectImage q).map a ≫ _ = _
  simp only [higherDirectImageResolutionIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
    Category.assoc, NatTrans.naturality_assoc]
  rw [InjectiveResolution.isoRightDerivedObj_hom_naturality a I J _
    (InjectiveResolution.desc_commutes_zero a J I)]
  simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map]

/-- Derived restriction is computed on an injective resolution by the degreewise restriction map. -/
@[reassoc]
theorem higherDirectImageRestrictMap_comp_resolutionIso {M : X.Modules}
    (I : InjectiveResolution M) {W W' : X.Opens} (h : W' ≤ W) (q : ℕ) :
    (higherDirectImageRestrictMap f h q).app M ≫ (higherDirectImageResolutionIso f I W' q).hom =
      (higherDirectImageResolutionIso f I W q).hom ≫
        HomologicalComplex.homologyMap (openPushforwardComplexMap f h I.cocomplex) q := by
  simp only [higherDirectImageRestrictMap, higherDirectImageResolutionIso, NatTrans.comp_app,
    Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [I.rightDerived_app_eq (openPushforwardMap f h) q]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    HomologicalComplex.homologyFunctor_map]

end

end AlgebraicGeometry.Scheme.Hom
