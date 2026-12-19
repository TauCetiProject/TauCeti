/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Pushforward
public import Mathlib.CategoryTheory.ComposableArrows.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.CategoryTheory.Abelian.RightDerived
import Mathlib.Topology.Sheaves.MayerVietoris
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.CommSq
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The Mayer–Vietoris sequence of higher direct images

For a morphism of schemes and two source opens, restriction gives a Mayer–Vietoris sequence on
the target. The short exact sequence for flasque modules yields connecting maps on higher direct
images by applying it to an injective resolution.

## Main results

* `AlgebraicGeometry.Scheme.Hom.higherDirectImageMayerVietorisSequence_exact`:
  the six-term sequence is exact.
* `AlgebraicGeometry.Scheme.Hom.higherDirectImageMayerVietorisδ_naturality`: the connecting
  maps commute with morphisms of coefficient sheaves.
* `AlgebraicGeometry.Scheme.Hom.isZero_higherDirectImage_finset_sup_of_card_le`:
  vanishing on an intersection-closed family bounds the nonvanishing degrees on its finite union.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

universe u

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S)

private abbrev openPushforward (U : X.Opens) : X.Modules ⥤ S.Modules :=
  U.restrictPushforward ⋙ pushforward f

private instance (U : X.Opens) : (openPushforward f U).Additive :=
  inferInstanceAs (U.restrictPushforward ⋙ pushforward f).Additive

private def openPushforwardMap {U V : X.Opens} (h : V ≤ U) :
    openPushforward f U ⟶ openPushforward f V :=
  Functor.whiskerRight (restrictPushforwardMap h) (pushforward f)

private lemma openPushforwardMap_app_app {U V : X.Opens} (h : V ≤ U) (M : X.Modules)
    (T : S.Opens) :
    ((openPushforwardMap f h).app M).app T =
      M.presheaf.map (homOfLE (Scheme.Opens.ι_image_preimage_mono h (f ⁻¹ᵁ T))).op := by
  exact restrictPushforwardMap_app_app h M (f ⁻¹ᵁ T)

private lemma openPushforwardMap_refl (W : X.Opens) :
    openPushforwardMap f (le_refl W) = 𝟙 (openPushforward f W) := by
  unfold openPushforwardMap
  rw [restrictPushforwardMap_refl, Functor.whiskerRight_id']

private lemma openPushforwardMap_comp {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) :
    openPushforwardMap f h ≫ openPushforwardMap f h' = openPushforwardMap f (h'.trans h) := by
  unfold openPushforwardMap
  rw [← Functor.whiskerRight_comp, restrictPushforwardMap_comp]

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
      (M.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}) :=
  GrothendieckTopology.MayerVietorisSquare.sheafCondition_of_sheaf _
    ((sheafCompose _ (CategoryTheory.forget AddCommGrpCat.{u})).obj
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M))

private lemma mayerVietorisPushforward_f_fst (M : X.Modules) :
    (mayerVietorisPushforward f U V M).f ≫ biprod.fst =
      (openPushforwardMap f (le_sup_left : U ≤ U ⊔ V)).app M :=
  biprod.lift_fst _ _

private lemma mayerVietorisPushforward_f_snd (M : X.Modules) :
    (mayerVietorisPushforward f U V M).f ≫ biprod.snd =
      (openPushforwardMap f (le_sup_right : V ≤ U ⊔ V)).app M :=
  biprod.lift_snd _ _

private lemma openPushforwardMap_comp_app_apply {W W' : X.Opens} (h : W' ≤ W)
    (M : X.Modules) (T : S.Opens) {P : S.Modules}
    (a : (openPushforward f W).obj M ⟶ P) (b : P ⟶ (openPushforward f W').obj M)
    (hab : a ≫ b = (openPushforwardMap f h).app M)
    (x : Γ((openPushforward f W).obj M, T)) :
    b.app T (a.app T x) = M.presheaf.map
      (homOfLE (Scheme.Opens.ι_image_preimage_mono h (f ⁻¹ᵁ T))).op x := by
  rw [← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app, hab, openPushforwardMap_app_app]
  -- The two inclusions in the section restriction are definitionally equal.
  rfl

private lemma mayerVietorisPushforward_f_fst_app (M : X.Modules) (T : S.Opens)
    (x : Γ((mayerVietorisPushforward f U V M).X₁, T)) :
    (biprod.fst : _ ⟶ (openPushforward f U).obj M).app T
        ((mayerVietorisPushforward f U V M).f.app T x) =
      M.presheaf.map
        (homOfLE (Scheme.Opens.ι_image_preimage_mono
          (le_sup_left : U ≤ U ⊔ V) (f ⁻¹ᵁ T))).op x :=
  openPushforwardMap_comp_app_apply f le_sup_left M T _ _
    (mayerVietorisPushforward_f_fst f U V M) x

private lemma mayerVietorisPushforward_f_snd_app (M : X.Modules) (T : S.Opens)
    (x : Γ((mayerVietorisPushforward f U V M).X₁, T)) :
    (biprod.snd : _ ⟶ (openPushforward f V).obj M).app T
        ((mayerVietorisPushforward f U V M).f.app T x) =
      M.presheaf.map
        (homOfLE (Scheme.Opens.ι_image_preimage_mono
          (le_sup_right : V ≤ U ⊔ V) (f ⁻¹ᵁ T))).op x :=
  openPushforwardMap_comp_app_apply f le_sup_right M T _ _
    (mayerVietorisPushforward_f_snd f U V M) x

private lemma mayerVietorisPushforward_inl_g_app (M : X.Modules) (T : S.Opens)
    (x : Γ((openPushforward f U).obj M, T)) :
    (mayerVietorisPushforward f U V M).g.app T
        ((biprod.inl : (openPushforward f U).obj M ⟶ _).app T x) =
      M.presheaf.map
        (homOfLE (Scheme.Opens.ι_image_preimage_mono
          (inf_le_left : U ⊓ V ≤ U) (f ⁻¹ᵁ T))).op x :=
  openPushforwardMap_comp_app_apply f inf_le_left M T biprod.inl
    (mayerVietorisPushforward f U V M).g (biprod.inl_desc _ _) x

private lemma mayerVietorisPushforward_app_injective (M : X.Modules) (T : S.Opens) :
    Function.Injective ((mayerVietorisPushforward f U V M).f.app T) := by
  intro x y h
  apply (mayerVietorisSheafCondition f U V M T).ext
  · have h' := congrArg ((biprod.fst : _ ⟶ (openPushforward f U).obj M).app T) h
    rw [mayerVietorisPushforward_f_fst_app, mayerVietorisPushforward_f_fst_app] at h'
    exact h'
  · have h' := congrArg ((biprod.snd : _ ⟶ (openPushforward f V).obj M).app T) h
    rw [mayerVietorisPushforward_f_snd_app, mayerVietorisPushforward_f_snd_app] at h'
    exact h'

private lemma mayerVietorisPushforward_app_exact (M : X.Modules) (T : S.Opens)
    (y : Γ((mayerVietorisPushforward f U V M).X₂, T))
    (hy : (mayerVietorisPushforward f U V M).g.app T y = 0) :
    ∃ x, (mayerVietorisPushforward f U V M).f.app T x = y := by
  let l := (openPushforwardMap f (inf_le_left : U ⊓ V ≤ U)).app M
  let r := (openPushforwardMap f (inf_le_right : U ⊓ V ≤ V)).app M
  -- Identify the differential with the difference of the two restrictions on the biproduct.
  rw [show (mayerVietorisPushforward f U V M).g = biprod.fst ≫ l - biprod.snd ≫ r by
      rw [sub_eq_add_neg, ← Preadditive.comp_neg]; exact biprod.desc_eq] at hy
  have h : l.app T (Modules.Hom.app biprod.fst T y) =
      r.app T (Modules.Hom.app biprod.snd T y) := by
    rw [Modules.Hom.sub_app] at hy
    -- The additive-group morphism is evaluated via its underlying additive homomorphism,
    -- so that the pointwise subtraction law applies to the kernel equation.
    have hz : ((biprod.fst ≫ l).app T - (biprod.snd ≫ r).app T).hom y =
        (0 : Γ((openPushforward f (U ⊓ V)).obj M, T)) := hy
    rw [AddCommGrpCat.hom_sub, AddMonoidHom.sub_apply, sub_eq_zero] at hz
    simpa only [Modules.Hom.comp_app, ConcreteCategory.comp_apply] using hz
  dsimp only [l, r] at h
  rw [openPushforwardMap_app_app, openPushforwardMap_app_app] at h
  let hs := mayerVietorisSheafCondition f U V M T
  set x : Γ((mayerVietorisPushforward f U V M).X₁, T) := hs.glue _ _ h with hx
  refine ⟨x, ?_⟩
  have h₁ : (biprod.fst : _ ⟶ (openPushforward f U).obj M).app T
      ((mayerVietorisPushforward f U V M).f.app T x) =
        (biprod.fst : _ ⟶ (openPushforward f U).obj M).app T y := by
    rw [mayerVietorisPushforward_f_fst_app, hx]
    exact hs.map_f₂₄_op_glue _ _ h
  have h₂ : (biprod.snd : _ ⟶ (openPushforward f V).obj M).app T
      ((mayerVietorisPushforward f U V M).f.app T x) =
        (biprod.snd : _ ⟶ (openPushforward f V).obj M).app T y := by
    rw [mayerVietorisPushforward_f_snd_app, hx]
    exact hs.map_f₃₄_op_glue _ _ h
  exact (biprod_total_app T _).symm.trans ((congrArg₂ (· + ·)
    (congrArg ((biprod.inl : (openPushforward f U).obj M ⟶ _).app T) h₁)
    (congrArg ((biprod.inr : (openPushforward f V).obj M ⟶ _).app T) h₂)).trans
    (biprod_total_app T y))

private lemma mayerVietorisPushforward_app_surjective (M : X.Modules) [M.presheaf.IsFlasque]
    (T : S.Opens) : Function.Surjective ((mayerVietorisPushforward f U V M).g.app T) := by
  intro z
  obtain ⟨x, hx⟩ := (AddCommGrpCat.epi_iff_surjective _).1
    (TopCat.Presheaf.IsFlasque.epi (F := M.presheaf)
      (homOfLE (Scheme.Opens.ι_image_preimage_mono (inf_le_left : U ⊓ V ≤ U) (f ⁻¹ᵁ T))).op) z
  -- The sections lifted by flasqueness are the sections of the restricted pushforward on `T`.
  change Γ((openPushforward f U).obj M, T) at x
  refine ⟨(biprod.inl : (openPushforward f U).obj M ⟶
    (mayerVietorisPushforward f U V M).X₂).app T x, ?_⟩
  rw [mayerVietorisPushforward_inl_g_app]
  exact hx

private lemma mayerVietorisPushforward_shortExact (M : X.Modules) [M.presheaf.IsFlasque] :
    (mayerVietorisPushforward f U V M).ShortExact := by
  let Q := mayerVietorisPushforward f U V M
  refine ShortComplex.ShortExact.mk' ?_ ?_
    (Modules.Hom.epi_of_surjective_on_affineOpens _
      (fun T _ ↦ mayerVietorisPushforward_app_surjective f U V M T))
  · rw [Q.exact_iff_epi_kernel_lift]
    apply Modules.Hom.epi_of_surjective_on_affineOpens
    intro T _ z
    have hz : Q.g.app T ((kernel.ι Q.g).app T z) = 0 := by
      rw [← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app, kernel.condition,
        Modules.Hom.zero_app]
      exact AddMonoidHom.zero_apply z
    obtain ⟨x, hx⟩ := mayerVietorisPushforward_app_exact f U V M T _ hz
    refine ⟨x, ?_⟩
    have he : Mono ((kernel.ι Q.g).app T) := by
      let ev : TopCat.Presheaf AddCommGrpCat.{u} S ⥤ AddCommGrpCat.{u} :=
        (CategoryTheory.evaluation _ _).obj (op T)
      -- Application to sections is forgetful passage to presheaves followed by evaluation.
      change Mono (((toPresheaf S) ⋙ ev).map (kernel.ι Q.g))
      infer_instance
    apply (AddCommGrpCat.mono_iff_injective _).1 he
    rw [← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app, kernel.lift_ι]
    exact hx
  · constructor
    intro C g h e
    apply hom_ext
    intro T
    ext z
    exact mayerVietorisPushforward_app_injective f U V M T
      (congrArg (fun k ↦ k.app T z) e)

private abbrev openPushforwardComplex (W : X.Opens) (K : CochainComplex X.Modules ℕ) :
    CochainComplex S.Modules ℕ :=
  ((openPushforward f W).mapHomologicalComplex _).obj K

private abbrev openPushforwardComplexMap {W W' : X.Opens} (h : W' ≤ W)
    (K : CochainComplex X.Modules ℕ) :
    openPushforwardComplex f W K ⟶ openPushforwardComplex f W' K :=
  (NatTrans.mapHomologicalComplex (openPushforwardMap f h) _).app K

private abbrev mayerVietorisComplex (K : CochainComplex X.Modules ℕ) :
    ShortComplex (CochainComplex S.Modules ℕ) :=
  CommSq.shortComplex' (CommSq.mk
    (show openPushforwardComplexMap f (le_sup_left : U ≤ U ⊔ V) K ≫
        openPushforwardComplexMap f (inf_le_left : U ⊓ V ≤ U) K =
      openPushforwardComplexMap f (le_sup_right : V ≤ U ⊔ V) K ≫
        openPushforwardComplexMap f (inf_le_right : U ⊓ V ≤ V) K by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.mapHomologicalComplex_comp,
        ← NatTrans.mapHomologicalComplex_comp, openPushforwardMap_square]))

private def mayerVietorisComplexEvalIso (K : CochainComplex X.Modules ℕ) (n : ℕ) :
    mayerVietorisPushforward f U V (K.X n) ≅
      (mayerVietorisComplex f U V K).map (HomologicalComplex.eval _ _ n) :=
  ShortComplex.isoMk (Iso.refl _)
    ((HomologicalComplex.eval _ _ n).mapBiprod (openPushforwardComplex f U K)
      (openPushforwardComplex f V K)).symm (Iso.refl _) (by
      simp only [Iso.refl_hom, Iso.symm_hom, Category.id_comp]
      exact (biprod.lift_mapBiprod (HomologicalComplex.eval S.Modules (.up ℕ) n)
          (openPushforwardComplex f U K) (openPushforwardComplex f V K)
          (openPushforwardComplexMap f (le_sup_left : U ≤ U ⊔ V) K)
          (openPushforwardComplexMap f (le_sup_right : V ≤ U ⊔ V) K)).symm) (by
      simp only [Iso.refl_hom, Iso.symm_hom, Category.comp_id]
      -- The evaluation functor applied to the restriction complex is the restriction of `K.X n`.
      -- Use its mapped terms in the biproduct comparison before simplifying the negative map.
      have h := biprod.mapBiprod_inv_map_desc (HomologicalComplex.eval S.Modules (.up ℕ) n)
          (openPushforwardComplex f U K) (openPushforwardComplex f V K)
          (openPushforwardComplexMap f (inf_le_left : U ⊓ V ≤ U) K)
          (-openPushforwardComplexMap f (inf_le_right : U ⊓ V ≤ V) K)
      rw [Functor.map_neg] at h
      exact h)

private lemma mayerVietorisComplex_shortExact (K : CochainComplex X.Modules ℕ)
    (hK : ∀ n, (K.X n).presheaf.IsFlasque) : (mayerVietorisComplex f U V K).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    letI := hK n
    ShortComplex.shortExact_of_iso (mayerVietorisComplexEvalIso f U V K n)
      (mayerVietorisPushforward_shortExact f U V (K.X n))

private def mayerVietorisComplexMap {K L : CochainComplex X.Modules ℕ} (a : K ⟶ L) :
    mayerVietorisComplex f U V K ⟶ mayerVietorisComplex f U V L where
  τ₁ := ((openPushforward f (U ⊔ V)).mapHomologicalComplex _).map a
  τ₂ := biprod.map (((openPushforward f U).mapHomologicalComplex _).map a)
    (((openPushforward f V).mapHomologicalComplex _).map a)
  τ₃ := ((openPushforward f (U ⊓ V)).mapHomologicalComplex _).map a
  comm₁₂ := by
    apply biprod.hom_ext <;> simp [mayerVietorisComplex]
  comm₂₃ := by
    apply biprod.hom_ext' <;> simp [mayerVietorisComplex]

private def openPushforwardIso (W : X.Opens) :
    openPushforward f W ≅ Modules.restrictFunctor W.ι ⋙ pushforward (W.ι ≫ f) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (pushforwardComp W.ι f)

private def openPushforwardRightDerivedIso (W : X.Opens) (q : ℕ) :
    (openPushforward f W).rightDerived q ≅
      Modules.restrictFunctor W.ι ⋙ (W.ι ≫ f).higherDirectImage q :=
  Functor.rightDerivedPrecompIso _ _ _ (openPushforwardIso f W) q

private def higherDirectImageResolutionIso {M : X.Modules} (I : InjectiveResolution M)
    (W : X.Opens) (q : ℕ) :
    ((W.ι ≫ f).higherDirectImage q).obj (M.restrict W.ι) ≅
      (openPushforwardComplex f W I.cocomplex).homology q :=
  ((openPushforwardRightDerivedIso f W q).symm.app M) ≪≫
    I.isoRightDerivedObj (openPushforward f W) q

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

private lemma mayerVietorisResolution_shortExact (M : X.Modules) :
    (mayerVietorisComplex f U V (injectiveResolution M).cocomplex).ShortExact :=
  mayerVietorisComplex_shortExact f U V _ fun n ↦
    have := (injectiveResolution M).injective n
    inferInstance

/-- The connecting map from the degree `q` higher direct image on `U ⊓ V` to the
degree `q + 1` higher direct image on `U ⊔ V`. The sequence uses the difference of
restrictions in the order `U`, then `V`. -/
def higherDirectImageMayerVietorisδ (M : X.Modules) (q : ℕ) :
    (((U ⊓ V).ι ≫ f).higherDirectImage q).obj (M.restrict (U ⊓ V).ι) ⟶
      (((U ⊔ V).ι ≫ f).higherDirectImage (q + 1)).obj (M.restrict (U ⊔ V).ι) :=
  (higherDirectImageResolutionIso f (injectiveResolution M) (U ⊓ V) q).hom ≫
    (mayerVietorisResolution_shortExact f U V M).δ q (q + 1) rfl ≫
    (higherDirectImageResolutionIso f (injectiveResolution M) (U ⊔ V) (q + 1)).inv

@[reassoc]
private lemma higherDirectImageResolutionIso_naturality {M N : X.Modules} (a : M ⟶ N)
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
  -- Both homology maps are induced by applying `openPushforward` to the same resolution lift.
  rfl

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
  simp only [higherDirectImageMayerVietorisδ, Category.assoc]
  rw [higherDirectImageResolutionIso_naturality f a I J (U ⊔ V) (q + 1),
    Iso.inv_hom_id_assoc, higherDirectImageResolutionIso_naturality_assoc f a I J (U ⊓ V) q,
    Iso.inv_hom_id, Category.comp_id]
  exact congrArg (_ ≫ ·) (HomologicalComplex.HomologySequence.δ_naturality
    (mayerVietorisComplexMap f U V α) (mayerVietorisResolution_shortExact f U V M)
    (mayerVietorisResolution_shortExact f U V N) q (q + 1) rfl)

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
@[simp]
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

@[reassoc]
private lemma higherDirectImageRestrictMap_comp_resolutionIso {M : X.Modules}
    (I : InjectiveResolution M) {W W' : X.Opens} (h : W' ≤ W) (q : ℕ) :
    (higherDirectImageRestrictMap f h q).app M ≫ (higherDirectImageResolutionIso f I W' q).hom =
      (higherDirectImageResolutionIso f I W q).hom ≫
        HomologicalComplex.homologyMap (openPushforwardComplexMap f h I.cocomplex) q := by
  simp only [higherDirectImageRestrictMap, higherDirectImageResolutionIso, NatTrans.comp_app,
    Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [I.rightDerived_app_eq (openPushforwardMap f h) q]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    HomologicalComplex.homologyFunctor_map]

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

private def higherDirectImageMayerVietorisMiddleIso {M : X.Modules}
    (I : InjectiveResolution M) (q : ℕ) :
    (((U.ι ≫ f).higherDirectImage q).obj (M.restrict U.ι) ⊞
      ((V.ι ≫ f).higherDirectImage q).obj (M.restrict V.ι)) ≅
      (mayerVietorisComplex f U V I.cocomplex).X₂.homology q :=
  biprod.mapIso (higherDirectImageResolutionIso f I U q) (higherDirectImageResolutionIso f I V q) ≪≫
    ((HomologicalComplex.homologyFunctor S.Modules (.up ℕ) q).mapBiprod
      (openPushforwardComplex f U I.cocomplex) (openPushforwardComplex f V I.cocomplex)).symm

private lemma higherDirectImageMayerVietoris_lift_comp {M : X.Modules}
    (I : InjectiveResolution M) (q : ℕ) :
    biprod.lift ((higherDirectImageRestrictMap f (le_sup_left : U ≤ U ⊔ V) q).app M)
      ((higherDirectImageRestrictMap f (le_sup_right : V ≤ U ⊔ V) q).app M) ≫
      (higherDirectImageMayerVietorisMiddleIso f U V I q).hom =
    (higherDirectImageResolutionIso f I (U ⊔ V) q).hom ≫
      HomologicalComplex.homologyMap (mayerVietorisComplex f U V I.cocomplex).f q := by
  let H := HomologicalComplex.homologyFunctor S.Modules (.up ℕ) q
  let e := H.mapBiprod (openPushforwardComplex f U I.cocomplex)
    (openPushforwardComplex f V I.cocomplex)
  -- Expose the biproduct comparison in the composite so its inverse can be cancelled.
  change _ ≫ (_ ≫ e.inv) = _ ≫ H.map (mayerVietorisComplex f U V I.cocomplex).f
  rw [← cancel_mono e.hom, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id,
    Category.assoc]
  rw [show (H.map (mayerVietorisComplex f U V I.cocomplex).f) ≫ e.hom = _ from
    biprod.map_lift_mapBiprod H _ _ _ _]
  apply biprod.hom_ext <;>
    simp [H, higherDirectImageRestrictMap_comp_resolutionIso]

private lemma higherDirectImageMayerVietoris_desc_comp {M : X.Modules}
    (I : InjectiveResolution M) (q : ℕ) :
    biprod.desc ((higherDirectImageRestrictMap f (inf_le_left : U ⊓ V ≤ U) q).app M)
      (-((higherDirectImageRestrictMap f (inf_le_right : U ⊓ V ≤ V) q).app M)) ≫
      (higherDirectImageResolutionIso f I (U ⊓ V) q).hom =
    (higherDirectImageMayerVietorisMiddleIso f U V I q).hom ≫
      HomologicalComplex.homologyMap (mayerVietorisComplex f U V I.cocomplex).g q := by
  let H := HomologicalComplex.homologyFunctor S.Modules (.up ℕ) q
  let e := H.mapBiprod (openPushforwardComplex f U I.cocomplex)
    (openPushforwardComplex f V I.cocomplex)
  -- Expose the biproduct comparison in the composite to evaluate the mapped difference.
  change _ = (_ ≫ e.inv) ≫ H.map (mayerVietorisComplex f U V I.cocomplex).g
  rw [Category.assoc, show e.inv ≫ H.map (mayerVietorisComplex f U V I.cocomplex).g = _ from
    biprod.mapBiprod_inv_map_desc H _ _ _ _]
  apply biprod.hom_ext'
  · simp only [← Category.assoc, biprod.mapIso, biprod.inl_map, biprod.inl_desc,
      higherDirectImageRestrictMap_comp_resolutionIso]
    rw [Category.assoc, biprod.inl_desc]
    simp only [H, HomologicalComplex.homologyFunctor_map]
  · simp only [← Category.assoc, biprod.mapIso, biprod.inr_map, biprod.inr_desc,
      Preadditive.neg_comp, Functor.map_neg, higherDirectImageRestrictMap_comp_resolutionIso]
    rw [Category.assoc, biprod.inr_desc, Preadditive.comp_neg]
    simp only [H, HomologicalComplex.homologyFunctor_map]

/-- The six-term sequence of higher direct images for two source opens is exact. -/
theorem higherDirectImageMayerVietorisSequence_exact (M : X.Modules) (q : ℕ) :
    (higherDirectImageMayerVietorisSequence f U V M q).Exact := by
  let I := injectiveResolution M
  let h := mayerVietorisResolution_shortExact f U V M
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
      (by simp [higherDirectImageMayerVietorisSequence, higherDirectImageMayerVietorisδ,
        HomologicalComplex.HomologySequence.composableArrows₅, I])
      (higherDirectImageMayerVietoris_lift_comp f U V I (q + 1))
      (higherDirectImageMayerVietoris_desc_comp f U V I (q + 1))
  exact ComposableArrows.exact_of_iso e.symm
    (HomologicalComplex.HomologySequence.composableArrows₅_exact h q (q + 1) rfl)

/-- The pair of restrictions from the union followed by their difference on the intersection
is exact in degree `q`. -/
theorem higherDirectImageMayerVietorisSequence_lift_desc_exact (M : X.Modules) (q : ℕ) :
    (ShortComplex.mk
      (biprod.lift ((higherDirectImageRestrictMap f (le_sup_left : U ≤ U ⊔ V) q).app M)
        ((higherDirectImageRestrictMap f (le_sup_right : V ≤ U ⊔ V) q).app M))
      (biprod.desc ((higherDirectImageRestrictMap f (inf_le_left : U ⊓ V ≤ U) q).app M)
        (-((higherDirectImageRestrictMap f (inf_le_right : U ⊓ V ≤ V) q).app M)))
      (by exact (higherDirectImageMayerVietorisSequence_exact f U V M q).zero' 0 1 2)).Exact :=
  (higherDirectImageMayerVietorisSequence_exact f U V M q).exact 0

/-- The difference of restrictions followed by the connecting map is exact. -/
theorem higherDirectImageMayerVietorisSequence_desc_δ_exact (M : X.Modules) (q : ℕ) :
    (ShortComplex.mk
      (biprod.desc ((higherDirectImageRestrictMap f (inf_le_left : U ⊓ V ≤ U) q).app M)
        (-((higherDirectImageRestrictMap f (inf_le_right : U ⊓ V ≤ V) q).app M)))
      (higherDirectImageMayerVietorisδ f U V M q)
      (by exact (higherDirectImageMayerVietorisSequence_exact f U V M q).zero' 1 2 3)).Exact :=
  (higherDirectImageMayerVietorisSequence_exact f U V M q).exact 1

/-- The connecting map followed by the pair of restrictions in the next degree is exact. -/
theorem higherDirectImageMayerVietorisSequence_δ_lift_exact (M : X.Modules) (q : ℕ) :
    (ShortComplex.mk (higherDirectImageMayerVietorisδ f U V M q)
      (biprod.lift ((higherDirectImageRestrictMap f (le_sup_left : U ≤ U ⊔ V) (q + 1)).app M)
        ((higherDirectImageRestrictMap f (le_sup_right : V ≤ U ⊔ V) (q + 1)).app M))
      (by exact (higherDirectImageMayerVietorisSequence_exact f U V M q).zero' 2 3 4)).Exact :=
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
degree `N` onwards, the union of `s.card` such opens has vanishing from `N + s.card - 1` onwards. -/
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
