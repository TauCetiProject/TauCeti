/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.SourceRestriction
public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.ComposableArrows.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.CategoryTheory.Abelian.CommSq.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import Mathlib.Topology.Sheaves.MayerVietoris
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The Mayer–Vietoris sequence of higher direct images

For a morphism of schemes and two source opens, restriction gives a Mayer–Vietoris sequence on
the target. The short exact sequence for flasque modules yields connecting maps on higher direct
images by applying it to an injective resolution.

Adapted from the Jacobian formalization by Axel Delaval, Jie Xu, and Shitan Xu.

## Main results

* `AlgebraicGeometry.Scheme.Hom.higherDirectImageMayerVietorisSequence_exact`:
  the six-term sequence is exact.
* `AlgebraicGeometry.Scheme.Hom.higherDirectImageMayerVietorisδ_naturality`: the connecting
  maps commute with morphisms of coefficient sheaves.
* `AlgebraicGeometry.Scheme.Hom.isZero_higherDirectImage_finset_sup_of_card_le`:
  vanishing on an intersection-closed class bounds the nonvanishing degrees on a union of a
  nonempty finite family from that class.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

universe u

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S)

variable (U V : X.Opens)

private lemma openPushforwardMap_square :
    openPushforwardMap f (le_sup_left : U ≤ U ⊔ V) ≫
      openPushforwardMap f (inf_le_left : U ⊓ V ≤ U) =
    openPushforwardMap f (le_sup_right : V ≤ U ⊔ V) ≫
      openPushforwardMap f (inf_le_right : U ⊓ V ≤ V) := by
  rw [openPushforwardMap_comp, openPushforwardMap_comp]

private abbrev mayerVietorisPushforward (M : X.Modules) : ShortComplex S.Modules :=
  CommSq.shortComplex' (CommSq.mk
    (show (openPushforwardMap f (le_sup_left : U ≤ U ⊔ V)).app M ≫
        (openPushforwardMap f (inf_le_left : U ⊓ V ≤ U)).app M =
      (openPushforwardMap f (le_sup_right : V ≤ U ⊔ V)).app M ≫
        (openPushforwardMap f (inf_le_right : U ⊓ V ≤ V)).app M by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, openPushforwardMap_square]))

private lemma mayerVietorisSheafCondition (M : X.Modules) (T : S.Opens) :
    let o := fun W : X.Opens ↦ W.ι ''ᵁ (W.ι ⁻¹ᵁ (f ⁻¹ᵁ T))
    (Opens.mayerVietorisSquare' (T := X)
      { X₁ := o (U ⊓ V)
        X₂ := o U
        X₃ := o V
        X₄ := o (U ⊔ V)
        f₁₂ := homOfLE (Scheme.Opens.ι_image_preimage_mono inf_le_left (f ⁻¹ᵁ T))
        f₁₃ := homOfLE (Scheme.Opens.ι_image_preimage_mono inf_le_right (f ⁻¹ᵁ T))
        f₂₄ := homOfLE (Scheme.Opens.ι_image_preimage_mono le_sup_left (f ⁻¹ᵁ T))
        f₃₄ := homOfLE (Scheme.Opens.ι_image_preimage_mono le_sup_right (f ⁻¹ᵁ T))
        fac := Subsingleton.elim _ _ }
      (by
          -- Unfold the square's vertices to apply the image-preimage identity to each one.
          change (_ ''ᵁ _) = (_ ''ᵁ _) ⊔ (_ ''ᵁ _)
          simp only [Scheme.Opens.ι_image_preimage]; exact inf_sup_left _ _ _)
      (by
          -- The intersection condition uses the same vertices, with infimum in place of union.
          change (_ ''ᵁ _) = (_ ''ᵁ _) ⊓ (_ ''ᵁ _)
          simp only [Scheme.Opens.ι_image_preimage]
          exact inf_inf_distrib_left _ _ _)).SheafCondition
      M.presheaf :=
  GrothendieckTopology.MayerVietorisSquare.sheafCondition_of_sheaf _
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)

private lemma isPullback_openPushforwardMap (M : X.Modules) :
    IsPullback ((openPushforwardMap f (le_sup_left : U ≤ U ⊔ V)).app M)
      ((openPushforwardMap f (le_sup_right : V ≤ U ⊔ V)).app M)
      ((openPushforwardMap f (inf_le_left : U ⊓ V ≤ U)).app M)
      ((openPushforwardMap f (inf_le_right : U ⊓ V ≤ V)).app M) := by
  have : ReflectsLimitsOfShape WalkingCospan (Modules.toPresheaf S) :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  apply IsPullback.of_map_of_faithful (Modules.toPresheaf S)
  apply IsPullback.of_forall_isPullback_app
  intro T
  -- The underlying presheaf morphisms evaluate to the section maps of the module sheaves.
  change IsPullback (((openPushforwardMap f le_sup_left).app M).app T.unop)
    (((openPushforwardMap f le_sup_right).app M).app T.unop)
    (((openPushforwardMap f inf_le_left).app M).app T.unop)
    (((openPushforwardMap f inf_le_right).app M).app T.unop)
  simp only [openPushforwardMap_app_app]
  exact mayerVietorisSheafCondition f U V M T.unop

private lemma mayerVietorisPushforward_shortExact (M : X.Modules) [M.presheaf.IsFlasque] :
    (mayerVietorisPushforward f U V M).ShortExact := by
  have h := isPullback_openPushforwardMap f U V M
  have : Epi ((openPushforwardMap f (inf_le_left : U ⊓ V ≤ U)).app M) :=
    Modules.Hom.epi_of_surjective_on_affineOpens _ fun T _ ↦ by
      rw [openPushforwardMap_app_app]
      exact (AddCommGrpCat.epi_iff_surjective _).1 (TopCat.Presheaf.IsFlasque.epi _)
  exact ShortComplex.ShortExact.mk' h.exact_shortComplex' h.mono_shortComplex'_f
    (biprod.epi_desc_of_epi_left _ _)

/-- The two composites of restriction to the intersection agree on cochain complexes. -/
theorem higherDirectImageMayerVietorisSquare (K : CochainComplex X.Modules ℕ) :
    CommSq (openPushforwardComplexMap f (le_sup_left : U ≤ U ⊔ V) K)
      (openPushforwardComplexMap f (le_sup_right : V ≤ U ⊔ V) K)
      (openPushforwardComplexMap f (inf_le_left : U ⊓ V ≤ U) K)
      (openPushforwardComplexMap f (inf_le_right : U ⊓ V ≤ V) K) :=
  CommSq.mk (by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.mapHomologicalComplex_comp,
      ← NatTrans.mapHomologicalComplex_comp, openPushforwardMap_comp, openPushforwardMap_comp])

/-- The Mayer–Vietoris short complex of cochain complexes on the target. Its first map is
restriction to the two opens; its second map is restriction from `U` minus restriction from `V`. -/
abbrev higherDirectImageMayerVietorisComplex (K : CochainComplex X.Modules ℕ) :
    ShortComplex (CochainComplex S.Modules ℕ) :=
  (higherDirectImageMayerVietorisSquare f U V K).shortComplex'

/-- The first map to the biproduct is the pair of restrictions to the two source opens. -/
@[simp]
theorem higherDirectImageMayerVietorisComplex_f (K : CochainComplex X.Modules ℕ) :
    (higherDirectImageMayerVietorisComplex f U V K).f =
      biprod.lift (openPushforwardComplexMap f (le_sup_left : U ≤ U ⊔ V) K)
        (openPushforwardComplexMap f (le_sup_right : V ≤ U ⊔ V) K) := rfl

/-- The map to the intersection restricts from `U` with positive sign and from `V` with
negative sign. -/
@[simp]
theorem higherDirectImageMayerVietorisComplex_g (K : CochainComplex X.Modules ℕ) :
    (higherDirectImageMayerVietorisComplex f U V K).g =
      biprod.desc (openPushforwardComplexMap f (inf_le_left : U ⊓ V ≤ U) K)
        (-openPushforwardComplexMap f (inf_le_right : U ⊓ V ≤ V) K) := rfl

private def mayerVietorisComplexEvalIso (K : CochainComplex X.Modules ℕ) (n : ℕ) :
    mayerVietorisPushforward f U V (K.X n) ≅
      (higherDirectImageMayerVietorisComplex f U V K).map (HomologicalComplex.eval _ _ n) :=
  let E := HomologicalComplex.eval S.Modules (.up ℕ) n
  let sq := higherDirectImageMayerVietorisSquare f U V K
  (E.map_commSq sq).shortComplexIsoShortComplex'.symm ≪≫
    (sq.shortComplexMapIso (F := E)).symm ≪≫
    E.mapShortComplex.mapIso sq.shortComplexIsoShortComplex'

private theorem higherDirectImageMayerVietorisComplex_shortExact (K : CochainComplex X.Modules ℕ)
    (hK : ∀ n, (K.X n).presheaf.IsFlasque) :
    (higherDirectImageMayerVietorisComplex f U V K).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    letI := hK n
    ShortComplex.shortExact_of_iso (mayerVietorisComplexEvalIso f U V K n)
      (mayerVietorisPushforward_shortExact f U V (K.X n))

private def mayerVietorisComplexMap {K L : CochainComplex X.Modules ℕ} (a : K ⟶ L) :
    higherDirectImageMayerVietorisComplex f U V K ⟶
      higherDirectImageMayerVietorisComplex f U V L where
  τ₁ := ((openPushforward f (U ⊔ V)).mapHomologicalComplex _).map a
  τ₂ := biprod.map (((openPushforward f U).mapHomologicalComplex _).map a)
    (((openPushforward f V).mapHomologicalComplex _).map a)
  τ₃ := ((openPushforward f (U ⊓ V)).mapHomologicalComplex _).map a
  comm₁₂ := by
    apply biprod.hom_ext <;> simp [higherDirectImageMayerVietorisComplex]
  comm₂₃ := by
    apply biprod.hom_ext' <;> simp [higherDirectImageMayerVietorisComplex]

/-- The Mayer–Vietoris complex of an injective resolution is short exact. -/
theorem higherDirectImageMayerVietorisResolution_shortExact {M : X.Modules}
    (I : InjectiveResolution M) :
    (higherDirectImageMayerVietorisComplex f U V I.cocomplex).ShortExact :=
  higherDirectImageMayerVietorisComplex_shortExact f U V _ fun n ↦
    have := I.injective n
    inferInstance

/-- The connecting map from the degree `q` higher direct image on `U ⊓ V` to the
degree `q + 1` higher direct image on `U ⊔ V`. The sequence uses the difference of
restrictions in the order `U`, then `V`. -/
def higherDirectImageMayerVietorisδ (M : X.Modules) (q : ℕ) :
    (((U ⊓ V).ι ≫ f).higherDirectImage q).obj (M.restrict (U ⊓ V).ι) ⟶
      (((U ⊔ V).ι ≫ f).higherDirectImage (q + 1)).obj (M.restrict (U ⊔ V).ι) :=
  (higherDirectImageResolutionIso f (injectiveResolution M) (U ⊓ V) q).hom ≫
    (higherDirectImageMayerVietorisResolution_shortExact f U V
      (injectiveResolution M)).δ q (q + 1) rfl ≫
    (higherDirectImageResolutionIso f (injectiveResolution M) (U ⊔ V) (q + 1)).inv

@[reassoc]
private theorem higherDirectImageMayerVietorisδ_comp_chosenResolutionIso (M : X.Modules) (q : ℕ) :
    higherDirectImageMayerVietorisδ f U V M q ≫
      (higherDirectImageResolutionIso f (injectiveResolution M) (U ⊔ V) (q + 1)).hom =
    (higherDirectImageResolutionIso f (injectiveResolution M) (U ⊓ V) q).hom ≫
      (higherDirectImageMayerVietorisResolution_shortExact f U V
        (injectiveResolution M)).δ q (q + 1) rfl := by
  simp only [higherDirectImageMayerVietorisδ, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- On any injective resolution, the boundary is the homology connecting map of the
Mayer–Vietoris short complex, whose second arrow is restriction from `U` minus restriction from
`V`. -/
@[reassoc]
theorem higherDirectImageMayerVietorisδ_comp_resolutionIso {M : X.Modules}
    (I : InjectiveResolution M) (q : ℕ) :
    higherDirectImageMayerVietorisδ f U V M q ≫
      (higherDirectImageResolutionIso f I (U ⊔ V) (q + 1)).hom =
    (higherDirectImageResolutionIso f I (U ⊓ V) q).hom ≫
      (higherDirectImageMayerVietorisResolution_shortExact f U V I).δ q (q + 1) rfl := by
  let J := injectiveResolution M
  let α := InjectiveResolution.desc (𝟙 M) I J
  have compare (W : X.Opens) (n : ℕ) :
      (higherDirectImageResolutionIso f I W n).hom =
        (higherDirectImageResolutionIso f J W n).hom ≫
          HomologicalComplex.homologyMap
            (((openPushforward f W).mapHomologicalComplex _).map α) n := by
    have h := higherDirectImageResolutionIso_naturality f (𝟙 M) J I W n
    -- View the two maps as one map of the composite functor to rewrite the identity.
    change ((Modules.restrictFunctor W.ι ⋙ (W.ι ≫ f).higherDirectImage n).map (𝟙 M)) ≫ _ = _ at h
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h
  rw [compare (U ⊔ V) (q + 1), higherDirectImageMayerVietorisδ_comp_chosenResolutionIso_assoc,
    compare (U ⊓ V) q, Category.assoc]
  exact congrArg (_ ≫ ·) (HomologicalComplex.HomologySequence.δ_naturality
    (mayerVietorisComplexMap f U V α)
    (higherDirectImageMayerVietorisResolution_shortExact f U V J)
    (higherDirectImageMayerVietorisResolution_shortExact f U V I) q (q + 1) rfl)

/-- The Mayer–Vietoris connecting map for higher direct images is natural in the coefficients. -/
@[reassoc]
theorem higherDirectImageMayerVietorisδ_naturality {M N : X.Modules} (a : M ⟶ N) (q : ℕ) :
    higherDirectImageMayerVietorisδ f U V M q ≫
      (((U ⊔ V).ι ≫ f).higherDirectImage (q + 1)).map ((Modules.restrictFunctor (U ⊔ V).ι).map a) =
    (((U ⊓ V).ι ≫ f).higherDirectImage q).map ((Modules.restrictFunctor (U ⊓ V).ι).map a) ≫
      higherDirectImageMayerVietorisδ f U V N q := by
  let I := injectiveResolution M
  let J := injectiveResolution N
  let α := InjectiveResolution.desc a J I
  let e := higherDirectImageResolutionIso f J (U ⊔ V) (q + 1)
  rw [← cancel_mono e.hom]
  simp only [Category.assoc]
  rw [higherDirectImageResolutionIso_naturality f a I J (U ⊔ V) (q + 1),
    higherDirectImageMayerVietorisδ_comp_resolutionIso_assoc f U V I,
    higherDirectImageMayerVietorisδ_comp_resolutionIso f U V J,
    higherDirectImageResolutionIso_naturality_assoc f a I J (U ⊓ V) q]
  exact congrArg (_ ≫ ·) (HomologicalComplex.HomologySequence.δ_naturality
    (mayerVietorisComplexMap f U V α)
    (higherDirectImageMayerVietorisResolution_shortExact f U V I)
    (higherDirectImageMayerVietorisResolution_shortExact f U V J) q (q + 1) rfl)

/-- Six terms of the Mayer–Vietoris sequence on the target, in degrees `q` and `q + 1`.
In each degree the maps are the pair of restrictions and their difference. -/
def higherDirectImageMayerVietorisSequence (M : X.Modules) (q : ℕ) : ComposableArrows S.Modules 5 :=
  ComposableArrows.mk₅
    (biprod.lift ((higherDirectImageRestrictMap f (le_sup_left : U ≤ U ⊔ V) q).app M)
      ((higherDirectImageRestrictMap f (le_sup_right : V ≤ U ⊔ V) q).app M))
    (biprod.desc ((higherDirectImageRestrictMap f (inf_le_left : U ⊓ V ≤ U) q).app M)
      (-((higherDirectImageRestrictMap f (inf_le_right : U ⊓ V ≤ V) q).app M)))
    (higherDirectImageMayerVietorisδ f U V M q)
    (biprod.lift ((higherDirectImageRestrictMap f (le_sup_left : U ≤ U ⊔ V) (q + 1)).app M)
      ((higherDirectImageRestrictMap f (le_sup_right : V ≤ U ⊔ V) (q + 1)).app M))
    (biprod.desc ((higherDirectImageRestrictMap f (inf_le_left : U ⊓ V ≤ U) (q + 1)).app M)
      (-((higherDirectImageRestrictMap f (inf_le_right : U ⊓ V ≤ V) (q + 1)).app M)))

/-- The six terms and five maps of the relative Mayer–Vietoris sequence. -/
theorem higherDirectImageMayerVietorisSequence_def (M : X.Modules) (q : ℕ) :
    higherDirectImageMayerVietorisSequence f U V M q =
      ComposableArrows.mk₅
        (biprod.lift ((higherDirectImageRestrictMap f (le_sup_left : U ≤ U ⊔ V) q).app M)
          ((higherDirectImageRestrictMap f (le_sup_right : V ≤ U ⊔ V) q).app M))
        (biprod.desc ((higherDirectImageRestrictMap f (inf_le_left : U ⊓ V ≤ U) q).app M)
          (-((higherDirectImageRestrictMap f (inf_le_right : U ⊓ V ≤ V) q).app M)))
        (higherDirectImageMayerVietorisδ f U V M q)
        (biprod.lift ((higherDirectImageRestrictMap f (le_sup_left : U ≤ U ⊔ V) (q + 1)).app M)
          ((higherDirectImageRestrictMap f (le_sup_right : V ≤ U ⊔ V) (q + 1)).app M))
        (biprod.desc ((higherDirectImageRestrictMap f (inf_le_left : U ⊓ V ≤ U) (q + 1)).app M)
        (-((higherDirectImageRestrictMap f (inf_le_right : U ⊓ V ≤ V) (q + 1)).app M))) := by
  unfold higherDirectImageMayerVietorisSequence
  rfl

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

private def higherDirectImageMayerVietorisMiddleIso {M : X.Modules}
    (I : InjectiveResolution M) (q : ℕ) :
    (((U.ι ≫ f).higherDirectImage q).obj (M.restrict U.ι) ⊞
      ((V.ι ≫ f).higherDirectImage q).obj (M.restrict V.ι)) ≅
      (higherDirectImageMayerVietorisComplex f U V I.cocomplex).X₂.homology q :=
  biprod.mapIso (higherDirectImageResolutionIso f I U q) (higherDirectImageResolutionIso f I V q) ≪≫
    ((HomologicalComplex.homologyFunctor S.Modules (.up ℕ) q).mapBiprod
      (openPushforwardComplex f U I.cocomplex) (openPushforwardComplex f V I.cocomplex)).symm

private lemma higherDirectImageMayerVietorisMiddleIso_hom {M : X.Modules}
    (I : InjectiveResolution M) (q : ℕ) :
    (higherDirectImageMayerVietorisMiddleIso f U V I q).hom =
      biprod.desc ((higherDirectImageResolutionIso f I U q).hom ≫
        (HomologicalComplex.homologyFunctor S.Modules (.up ℕ) q).map biprod.inl)
      ((higherDirectImageResolutionIso f I V q).hom ≫
        (HomologicalComplex.homologyFunctor S.Modules (.up ℕ) q).map biprod.inr) := by
  rw [higherDirectImageMayerVietorisMiddleIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapBiprod_inv]
  apply biprod.hom_ext' <;> simp [biprod.mapIso]

private lemma higherDirectImageMayerVietoris_lift_comp {M : X.Modules}
    (I : InjectiveResolution M) (q : ℕ) :
    biprod.lift ((higherDirectImageRestrictMap f (le_sup_left : U ≤ U ⊔ V) q).app M)
      ((higherDirectImageRestrictMap f (le_sup_right : V ≤ U ⊔ V) q).app M) ≫
      (higherDirectImageMayerVietorisMiddleIso f U V I q).hom =
    (higherDirectImageResolutionIso f I (U ⊔ V) q).hom ≫
      HomologicalComplex.homologyMap
        (higherDirectImageMayerVietorisComplex f U V I.cocomplex).f q := by
  rw [higherDirectImageMayerVietorisMiddleIso_hom, higherDirectImageMayerVietorisComplex_f]
  let H := HomologicalComplex.homologyFunctor S.Modules (.up ℕ) q
  have hU := higherDirectImageRestrictMap_comp_resolutionIso f I (le_sup_left : U ≤ U ⊔ V) q
  have hV := higherDirectImageRestrictMap_comp_resolutionIso f I (le_sup_right : V ≤ U ⊔ V) q
  exact (H.comp_map_biprod_lift hU.symm hV.symm).symm

private lemma higherDirectImageMayerVietoris_desc_comp {M : X.Modules}
    (I : InjectiveResolution M) (q : ℕ) :
    biprod.desc ((higherDirectImageRestrictMap f (inf_le_left : U ⊓ V ≤ U) q).app M)
      (-((higherDirectImageRestrictMap f (inf_le_right : U ⊓ V ≤ V) q).app M)) ≫
      (higherDirectImageResolutionIso f I (U ⊓ V) q).hom =
    (higherDirectImageMayerVietorisMiddleIso f U V I q).hom ≫
      HomologicalComplex.homologyMap
        (higherDirectImageMayerVietorisComplex f U V I.cocomplex).g q := by
  rw [higherDirectImageMayerVietorisMiddleIso_hom, higherDirectImageMayerVietorisComplex_g]
  let H := HomologicalComplex.homologyFunctor S.Modules (.up ℕ) q
  have hU := higherDirectImageRestrictMap_comp_resolutionIso f I (inf_le_left : U ⊓ V ≤ U) q
  have hV := higherDirectImageRestrictMap_comp_resolutionIso f I (inf_le_right : U ⊓ V ≤ V) q
  apply Eq.symm
  apply H.biprod_desc_comp_map hU.symm
  · rw [Functor.map_neg, Preadditive.comp_neg, Preadditive.neg_comp]
    exact congrArg Neg.neg hV.symm

/-- The six-term sequence of higher direct images for two source opens is exact. -/
theorem higherDirectImageMayerVietorisSequence_exact (M : X.Modules) (q : ℕ) :
    (higherDirectImageMayerVietorisSequence f U V M q).Exact := by
  let I := injectiveResolution M
  let h := higherDirectImageMayerVietorisResolution_shortExact f U V (injectiveResolution M)
  let e : higherDirectImageMayerVietorisSequence f U V M q ≅
      HomologicalComplex.HomologySequence.composableArrows₅ h q (q + 1) rfl :=
    ComposableArrows.isoMk₅
      (higherDirectImageResolutionIso f I (U ⊔ V) q)
      (higherDirectImageMayerVietorisMiddleIso f U V I q)
      (higherDirectImageResolutionIso f I (U ⊓ V) q)
      (higherDirectImageResolutionIso f I (U ⊔ V) (q + 1))
      (higherDirectImageMayerVietorisMiddleIso f U V I (q + 1))
      (higherDirectImageResolutionIso f I (U ⊓ V) (q + 1))
      (higherDirectImageMayerVietoris_lift_comp f U V I q)
      (higherDirectImageMayerVietoris_desc_comp f U V I q)
      (higherDirectImageMayerVietorisδ_comp_resolutionIso f U V I q)
      (higherDirectImageMayerVietoris_lift_comp f U V I (q + 1))
      (higherDirectImageMayerVietoris_desc_comp f U V I (q + 1))
  exact ComposableArrows.exact_of_iso e.symm
    (HomologicalComplex.HomologySequence.composableArrows₅_exact h q (q + 1) rfl)

/-- The composite of the two Mayer–Vietoris restriction maps is zero. -/
@[simp↓, reassoc (attr := simp↓)]
theorem higherDirectImageMayerVietorisSequence_lift_desc (M : X.Modules) (q : ℕ) :
    biprod.lift ((higherDirectImageRestrictMap f (le_sup_left : U ≤ U ⊔ V) q).app M)
      ((higherDirectImageRestrictMap f (le_sup_right : V ≤ U ⊔ V) q).app M) ≫
    biprod.desc ((higherDirectImageRestrictMap f (inf_le_left : U ⊓ V ≤ U) q).app M)
      (-((higherDirectImageRestrictMap f (inf_le_right : U ⊓ V ≤ V) q).app M)) = 0 :=
  (higherDirectImageMayerVietorisSequence_exact f U V M q).zero' 0 1 2

/-- The difference of restrictions followed by the connecting map is zero. -/
@[simp↓, reassoc (attr := simp↓)]
theorem higherDirectImageMayerVietorisSequence_desc_δ (M : X.Modules) (q : ℕ) :
    biprod.desc ((higherDirectImageRestrictMap f (inf_le_left : U ⊓ V ≤ U) q).app M)
      (-((higherDirectImageRestrictMap f (inf_le_right : U ⊓ V ≤ V) q).app M)) ≫
    higherDirectImageMayerVietorisδ f U V M q = 0 :=
  (higherDirectImageMayerVietorisSequence_exact f U V M q).zero' 1 2 3

/-- The connecting map followed by restriction in the next degree is zero. -/
@[simp↓, reassoc (attr := simp↓)]
theorem higherDirectImageMayerVietorisSequence_δ_lift (M : X.Modules) (q : ℕ) :
    higherDirectImageMayerVietorisδ f U V M q ≫
    biprod.lift ((higherDirectImageRestrictMap f (le_sup_left : U ≤ U ⊔ V) (q + 1)).app M)
      ((higherDirectImageRestrictMap f (le_sup_right : V ≤ U ⊔ V) (q + 1)).app M) = 0 :=
  (higherDirectImageMayerVietorisSequence_exact f U V M q).zero' 2 3 4

/-- The pair of restrictions from the union followed by their difference on the intersection
is exact in degree `q`. -/
theorem higherDirectImageMayerVietorisSequence_lift_desc_exact (M : X.Modules) (q : ℕ) :
    (ShortComplex.mk
      (biprod.lift ((higherDirectImageRestrictMap f (le_sup_left : U ≤ U ⊔ V) q).app M)
        ((higherDirectImageRestrictMap f (le_sup_right : V ≤ U ⊔ V) q).app M))
      (biprod.desc ((higherDirectImageRestrictMap f (inf_le_left : U ⊓ V ≤ U) q).app M)
        (-((higherDirectImageRestrictMap f (inf_le_right : U ⊓ V ≤ V) q).app M)))
      (higherDirectImageMayerVietorisSequence_lift_desc f U V M q)).Exact :=
  (higherDirectImageMayerVietorisSequence_exact f U V M q).exact 0

/-- The difference of restrictions followed by the connecting map is exact. -/
theorem higherDirectImageMayerVietorisSequence_desc_δ_exact (M : X.Modules) (q : ℕ) :
    (ShortComplex.mk
      (biprod.desc ((higherDirectImageRestrictMap f (inf_le_left : U ⊓ V ≤ U) q).app M)
        (-((higherDirectImageRestrictMap f (inf_le_right : U ⊓ V ≤ V) q).app M)))
      (higherDirectImageMayerVietorisδ f U V M q)
      (higherDirectImageMayerVietorisSequence_desc_δ f U V M q)).Exact :=
  (higherDirectImageMayerVietorisSequence_exact f U V M q).exact 1

/-- The connecting map followed by the pair of restrictions in the next degree is exact. -/
theorem higherDirectImageMayerVietorisSequence_δ_lift_exact (M : X.Modules) (q : ℕ) :
    (ShortComplex.mk (higherDirectImageMayerVietorisδ f U V M q)
      (biprod.lift ((higherDirectImageRestrictMap f (le_sup_left : U ≤ U ⊔ V) (q + 1)).app M)
        ((higherDirectImageRestrictMap f (le_sup_right : V ≤ U ⊔ V) (q + 1)).app M))
      (higherDirectImageMayerVietorisSequence_δ_lift f U V M q)).Exact :=
  (higherDirectImageMayerVietorisSequence_exact f U V M q).exact 2

/-- Vanishing on the two opens in degree `q + 1` and on their intersection in degree `q`
implies vanishing on their union in degree `q + 1`. -/
theorem isZero_higherDirectImage_sup_succ (M : X.Modules) (q : ℕ)
    (hUV : IsZero ((((U ⊓ V).ι ≫ f).higherDirectImage q).obj (M.restrict (U ⊓ V).ι)))
    (hU : IsZero (((U.ι ≫ f).higherDirectImage (q + 1)).obj (M.restrict U.ι)))
    (hV : IsZero (((V.ι ≫ f).higherDirectImage (q + 1)).obj (M.restrict V.ι))) :
    IsZero ((((U ⊔ V).ι ≫ f).higherDirectImage (q + 1)).obj (M.restrict (U ⊔ V).ι)) := by
  have h := higherDirectImageMayerVietorisSequence_δ_lift_exact f U V M q
  exact h.isZero_X₂ (hUV.eq_of_src _ _) ((biprod_isZero_iff _ _).2 ⟨hU, hV⟩ |>.eq_of_tgt _ _)

section FiniteCover

variable {ι : Type*}

/-- If an intersection-closed class of source opens has vanishing higher direct images from
degree `N` onwards, the union of a nonempty finite family of `s.card` such opens has vanishing
from `N + s.card - 1` onwards. -/
theorem isZero_higherDirectImage_finset_sup_of_card_le (M : X.Modules)
    (B : X.Opens → Prop) (hB : ∀ W W', B W → B W' → B (W ⊓ W')) (N : ℕ)
    (hN : ∀ W, B W → ∀ q ≥ N, IsZero (((W.ι ≫ f).higherDirectImage q).obj (M.restrict W.ι)))
    (s : Finset ι) (hs : s.Nonempty) (W : ι → X.Opens) (hW : ∀ i ∈ s, B (W i))
    (q : ℕ) (hq : N + s.card - 1 ≤ q) :
    IsZero ((((s.sup W).ι ≫ f).higherDirectImage q).obj (M.restrict (s.sup W).ι)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction generalizing W q with
  | singleton a =>
    rw [Finset.sup_singleton]
    exact hN (W a) (hW a (Finset.mem_singleton_self a)) q (by simpa using hq)
  | cons a s ha hs ih =>
    have hsize := hs.card_pos
    rw [Finset.card_cons] at hq
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have hA := hW a (Finset.mem_cons_self a s)
    have hS i hi := hW i (Finset.mem_cons_of_mem hi)
    have hI := ih (fun i ↦ W a ⊓ W i) (fun i hi ↦ hB _ _ hA (hS i hi)) p (by omega)
    rw [← Finset.sup_inf_distrib_left] at hI
    rw [Finset.sup_cons]
    exact isZero_higherDirectImage_sup_succ f (W a) (s.sup W) M p hI
      (hN _ hA _ (by omega)) (ih W hS _ (by omega))

end FiniteCover

end

end AlgebraicGeometry.Scheme.Hom
