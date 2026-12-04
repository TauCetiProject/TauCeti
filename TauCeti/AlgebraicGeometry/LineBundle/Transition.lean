/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.SectionLimits

/-!
# Invertible sheaves from transition functions

Local sections of a line bundle are functions on the members of an open cover, related on
overlaps by multiplication by the transition functions.

## References

* The Stacks Project, Tag 00AL, for the construction by compatible tuples and Tag 0B8M for
  invertibility of locally free modules of rank one.
-/

public section

open CategoryTheory Limits Opposite TopCat.Presheaf
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable {X : Scheme.{u}}

private noncomputable def chartUnit (V : X.Opens) : V.toScheme.Modules :=
  SheafOfModules.unit V.toScheme.ringCatSheaf

private noncomputable abbrev openUnitPushforward (U : X.Opens) : X.Modules :=
  (Modules.pushforward U.ι).obj (chartUnit U)

private noncomputable def openUnitPushforwardMap {U V : X.Opens} (h : V ≤ U)
    (s : Γ(X, V)) : openUnitPushforward U ⟶ openUnitPushforward V :=
  let a := X.homOfLE h
  let M := (Modules.pushforward a).obj (SheafOfModules.unit V.toScheme.ringCatSheaf)
  (Modules.pushforward U.ι).map (M.unitHomEquivTop.symm (V.topIso.inv s)) ≫
    (Modules.pushforwardComp a U.ι).hom.app _ ≫
    (Modules.pushforwardCongr (X.homOfLE_ι h)).hom.app _

private abbrev openUnitSupport (U W : X.Opens) : X.Opens :=
  U.ι ''ᵁ (U.ι ⁻¹ᵁ W)

private theorem openUnitSupport_eq (U W : X.Opens) : openUnitSupport U W = U ⊓ W := by
  rw [openUnitSupport, Hom.image_preimage_eq_opensRange_inf, Opens.opensRange_ι]

private theorem openUnitSupport_mono {U V : X.Opens} (h : V ≤ U) (W : X.Opens) :
    openUnitSupport V W ≤ openUnitSupport U W := by
  rw [openUnitSupport_eq, openUnitSupport_eq]
  exact inf_le_inf_right W h

private theorem openUnitSupport_le (V W : X.Opens) : openUnitSupport V W ≤ V :=
  (openUnitSupport_eq V W).trans_le inf_le_left

private theorem openUnitSupport_le_right (V W : X.Opens) : openUnitSupport V W ≤ W :=
  (openUnitSupport_eq V W).trans_le inf_le_right

-- The unit sheaf over the preimage of W has functions on its image as sections.
private noncomputable def openUnitSectionsEquiv (U W : X.Opens) :
    Γ(openUnitPushforward U, W) ≃ Γ(X, openUnitSupport U W) :=
  Equiv.refl _

private theorem openUnitPushforwardMap_app {U V : X.Opens} (h : V ≤ U)
    (s : Γ(X, V)) (W : X.Opens) (t : Γ(openUnitPushforward U, W)) :
    openUnitSectionsEquiv V W ((openUnitPushforwardMap h s).app W t) =
      TopCat.Presheaf.restrictOpen (F := X.presheaf) (openUnitSectionsEquiv U W t)
        (openUnitSupport V W) (openUnitSupport_mono h W) *
      TopCat.Presheaf.restrictOpen (F := X.presheaf) s
        (openUnitSupport V W) (openUnitSupport_le V W) := by
  let a := X.homOfLE h
  let M := (Modules.pushforward a).obj (chartUnit V)
  let WU := U.ι ⁻¹ᵁ W
  let t' := openUnitSectionsEquiv U W t
  have e : V.ι ⁻¹ᵁ W = a ⁻¹ᵁ WU :=
    congrArg (fun f : V.toScheme ⟶ X ↦ f ⁻¹ᵁ W) (X.homOfLE_ι h).symm
  have hmul :
      Modules.Hom.app (M.unitHomEquivTop.symm (V.topIso.inv s)) WU t' =
        a.app WU t' * V.toScheme.presheaf.map (homOfLE le_top).op (V.topIso.inv s) := by
    exact (Modules.unitHomEquivTop_symm_val_app M (V.topIso.inv s) WU t').trans
      (TauCeti.AlgebraicGeometry.pushforward_obj_smul a (chartUnit V) t' _)
  have happ :
      openUnitSectionsEquiv V W ((openUnitPushforwardMap h s).app W t) =
        V.toScheme.presheaf.map (eqToHom e).op
          (Modules.Hom.app (M.unitHomEquivTop.symm (V.topIso.inv s)) WU t') :=
    TauCeti.AlgebraicGeometry.pushforward_composite_app a U.ι V.ι (X.homOfLE_ι h)
      (chartUnit V) (chartUnit U) (M.unitHomEquivTop.symm (V.topIso.inv s)) W t
  let eOpen := (V.ι.opensFunctor.map (eqToHom e)).op
  let topOpen := (V.ι.opensFunctor.map
    (homOfLE (x := a ⁻¹ᵁ WU) le_top)).op
  have hleft :
      a.app WU ≫ V.toScheme.presheaf.map (eqToHom e).op =
        X.presheaf.map (homOfLE (openUnitSupport_mono h W)).op := by
    calc
      _ = X.presheaf.map (homOfLE (X.ι_image_homOfLE_le_ι_image h WU)).op ≫
          X.presheaf.map eOpen :=
        congrArg₂ (· ≫ ·) (X.homOfLE_app h WU) (V.toScheme_presheaf_map _)
      _ = _ := by rw [← Functor.map_comp]; congr 1
  have hright :
      V.topIso.inv ≫ V.toScheme.presheaf.map (homOfLE le_top).op ≫
          V.toScheme.presheaf.map (eqToHom e).op =
        X.presheaf.map (homOfLE (openUnitSupport_le V W)).op := by
    calc
      _ = X.presheaf.map (eqToHom V.ι_image_top).op ≫
          X.presheaf.map topOpen ≫ X.presheaf.map eOpen :=
        congrArg₂ (· ≫ ·) V.topIso_inv
          (congrArg₂ (· ≫ ·) (V.toScheme_presheaf_map _) (V.toScheme_presheaf_map _))
      _ = _ := by rw [← Functor.map_comp, ← Functor.map_comp]; congr 1
  refine happ.trans ((congrArg (fun x : Γ(V.toScheme, a ⁻¹ᵁ WU) ↦
    V.toScheme.presheaf.map (eqToHom e).op x) hmul).trans ?_)
  refine (map_mul (V.toScheme.presheaf.map (eqToHom e).op).hom _ _).trans ?_
  exact congrArg₂ (fun x y : Γ(X, openUnitSupport V W) ↦ x * y)
    (ConcreteCategory.congr_hom hleft t') (ConcreteCategory.congr_hom hright s)

variable {I : Type u} (U : I → X.Opens)
  (r : ∀ i j, Γ(X, U i ⊓ U j))

private noncomputable def productToOverlapsLeft :
    ∏ᶜ (fun i ↦ openUnitPushforward (U i)) ⟶
      ∏ᶜ (fun indices : I × I ↦ openUnitPushforward (U indices.fst ⊓ U indices.snd)) :=
  Pi.lift fun indices ↦
    Pi.π (fun i ↦ openUnitPushforward (U i)) indices.fst ≫ openUnitPushforwardMap inf_le_left 1

private noncomputable def productToOverlapsRight :
    ∏ᶜ (fun i ↦ openUnitPushforward (U i)) ⟶
      ∏ᶜ (fun indices : I × I ↦ openUnitPushforward (U indices.fst ⊓ U indices.snd)) :=
  Pi.lift fun indices ↦
    Pi.π (fun i ↦ openUnitPushforward (U i)) indices.snd ≫
      openUnitPushforwardMap inf_le_right (r indices.fst indices.snd)

@[reassoc]
private theorem productToOverlapsLeft_π (i j : I) :
    productToOverlapsLeft U ≫ Pi.π _ (i, j) =
      Pi.π (fun k ↦ openUnitPushforward (U k)) i ≫ openUnitPushforwardMap inf_le_left 1 :=
  Pi.lift_comp_π _ _

@[reassoc]
private theorem productToOverlapsRight_π (i j : I) :
    productToOverlapsRight U r ≫ Pi.π _ (i, j) =
      Pi.π (fun k ↦ openUnitPushforward (U k)) j ≫
        openUnitPushforwardMap inf_le_right (r i j) :=
  Pi.lift_comp_π _ _

/-- The module of tuples of local sections agreeing on the overlaps after
multiplication by the given transition functions. -/
private noncomputable abbrev transitionModule : X.Modules :=
  equalizer (productToOverlapsLeft U) (productToOverlapsRight U r)

private noncomputable def transitionModuleι :
    transitionModule U r ⟶ ∏ᶜ (fun i ↦ openUnitPushforward (U i)) :=
  equalizer.ι _ _

/-- Project a compatible tuple of local sections to its component on the chosen open. -/
private noncomputable def transitionModuleπ (i : I) :
    transitionModule U r ⟶ openUnitPushforward (U i) :=
  transitionModuleι U r ≫ Pi.π (fun i ↦ openUnitPushforward (U i)) i

private theorem transitionModuleπ_comp_overlap (i j : I) :
    transitionModuleπ U r i ≫ openUnitPushforwardMap inf_le_left 1 =
      transitionModuleπ U r j ≫ openUnitPushforwardMap inf_le_right (r i j) := by
  let p := Pi.π (fun k : I × I ↦ openUnitPushforward (U k.1 ⊓ U k.2)) (i, j)
  have h : transitionModuleι U r ≫ productToOverlapsLeft U ≫ p =
      transitionModuleι U r ≫ productToOverlapsRight U r ≫ p :=
    equalizer.condition_assoc _ _ _
  simpa only [p, productToOverlapsLeft_π, productToOverlapsRight_π,
    transitionModuleπ, Category.assoc] using h

private theorem exists_transitionModuleπ_app {W : X.Opens}
    (t : ∀ i, Γ(openUnitPushforward (U i), W))
    (ht : ∀ i j, (openUnitPushforwardMap inf_le_left 1).app W (t i) =
      (openUnitPushforwardMap inf_le_right (r i j)).app W (t j)) :
    ∃ s : Γ(transitionModule U r, W), ∀ i, (transitionModuleπ U r i).app W s = t i := by
  obtain ⟨y, hy⟩ := Modules.exists_productSections t
  have hOverlaps : (productToOverlapsLeft U).app W y = (productToOverlapsRight U r).app W y := by
    apply Modules.productSections_ext
    rintro ⟨i, j⟩
    have hLeft := congrArg (fun m ↦ Modules.Hom.app m W y) (productToOverlapsLeft_π U i j)
    have hRight := congrArg (fun m ↦ Modules.Hom.app m W y) (productToOverlapsRight_π U r i j)
    simp only [Modules.Hom.comp_app, ConcreteCategory.comp_apply, hy] at hLeft hRight
    exact hLeft.trans ((ht i j).trans hRight.symm)
  obtain ⟨s, hs⟩ := Modules.exists_equalizerSections _ _ y hOverlaps
  have hι : (transitionModuleι U r).app W s = y := hs
  refine ⟨s, fun i ↦ ?_⟩
  rw [transitionModuleπ, Modules.Hom.comp_app, ConcreteCategory.comp_apply, hι]
  exact hy i

private theorem transitionModule_ext {W : X.Opens} {s t : Γ(transitionModule U r, W)}
    (h : ∀ i, (transitionModuleπ U r i).app W s = (transitionModuleπ U r i).app W t) :
    s = t := by
  have hι : (transitionModuleι U r).app W s = (transitionModuleι U r).app W t :=
    Modules.productSections_ext h
  exact Modules.equalizerι_app_injective _ _ _ hι

open TopCat.Presheaf in
private theorem restrict_injective_of_eq {A B : X.Opens} (h : B = A) :
    Function.Injective (fun s : Γ(X, A) ↦ restrictOpen (F := X.presheaf) s B h.le) := by
  subst B
  intro s t he
  simpa only [restrict_self] using he

variable (a : ∀ i : I, I → Γ(X, U i))

open TopCat.Presheaf in
private noncomputable def chartTuple {W : X.Opens} (i : I) (v : Γ(X, W))
    (j : I) : Γ(X, openUnitSupport (U j) W) :=
  restrictOpen (F := X.presheaf) (a j i) _ (openUnitSupport_le (U j) W) *
    restrictOpen (F := X.presheaf) v _ (openUnitSupport_le_right (U j) W)

open TopCat.Presheaf in
private theorem chartTuple_compatible (hmul : ∀ i j k,
    restrictOpen (F := X.presheaf) (a i j) (U i ⊓ U j) inf_le_left *
      restrictOpen (F := X.presheaf) (a j k) (U i ⊓ U j) inf_le_right =
    restrictOpen (F := X.presheaf) (a i k) (U i ⊓ U j) inf_le_left)
    {W T : X.Opens} {i j k : I} (v : Γ(X, W))
    (hj : T ≤ openUnitSupport (U j) W) (hk : T ≤ openUnitSupport (U k) W) :
    restrictOpen (F := X.presheaf) (a j k) T (hj.trans (openUnitSupport_le _ _)) *
      restrictOpen (F := X.presheaf) (chartTuple U a i v k) T hk =
    restrictOpen (F := X.presheaf) (chartTuple U a i v j) T hj := by
  have hT : T ≤ U j ⊓ U k := le_inf (hj.trans (openUnitSupport_le _ _))
    (hk.trans (openUnitSupport_le _ _))
  have h := congrArg (fun s ↦ restrictOpen (F := X.presheaf) s T hT) (hmul j k i)
  simp only [chartTuple, TopCat.Presheaf.restrict, map_mul, ← CommRingCat.comp_apply,
    ← Functor.map_comp, ← op_comp, homOfLE_comp] at h ⊢
  rw [← mul_assoc, h]

open TopCat.Presheaf in
private theorem chartTuple_self (hself : ∀ i, a i i = 1)
    {W : X.Opens} (i : I) (v : Γ(X, W)) :
    chartTuple U a i v i =
      restrictOpen (F := X.presheaf) v _ (openUnitSupport_le_right (U i) W) := by
  simp only [chartTuple, hself, TopCat.Presheaf.restrict, map_one, one_mul]

private theorem transitionModuleπ_app_injective (i : I) {W : X.Opens} (hW : W ≤ U i) :
    Function.Injective ((transitionModuleπ U r i).app W) := by
  intro s t h
  apply transitionModule_ext U r
  intro j
  have hEq : openUnitSupport (U j ⊓ U i) W = openUnitSupport (U j) W := by
    rw [openUnitSupport_eq, openUnitSupport_eq, inf_assoc, inf_eq_right.mpr hW]
  apply (openUnitSectionsEquiv (U j) W).injective
  apply restrict_injective_of_eq hEq
  have hCompat (x : Γ(transitionModule U r, W)) :=
    congrArg (openUnitSectionsEquiv (U j ⊓ U i) W)
      (ConcreteCategory.congr_hom
        (congrArg (fun m ↦ Modules.Hom.app m W) (transitionModuleπ_comp_overlap U r j i)) x)
  have hs := hCompat s
  have ht := hCompat t
  simp only [Modules.Hom.comp_app, ConcreteCategory.comp_apply, openUnitPushforwardMap_app,
    TopCat.Presheaf.restrict, map_one, mul_one, h] at hs ht
  exact hs.trans ht.symm

open TopCat.Presheaf in
private theorem transitionModuleπ_app_surjective
    (hself : ∀ i, a i i = 1)
    (hmul : ∀ i j k,
      restrictOpen (F := X.presheaf) (a i j) (U i ⊓ U j) inf_le_left *
        restrictOpen (F := X.presheaf) (a j k) (U i ⊓ U j) inf_le_right =
      restrictOpen (F := X.presheaf) (a i k) (U i ⊓ U j) inf_le_left)
    (i : I) {W : X.Opens} (hW : W ≤ U i) :
    Function.Surjective ((transitionModuleπ U
      (fun j k ↦ restrictOpen (F := X.presheaf) (a j k) (U j ⊓ U k) inf_le_left) i).app W) := by
  intro t
  have hEq : openUnitSupport (U i) W = W :=
    (openUnitSupport_eq _ _).trans (inf_eq_right.mpr hW)
  let t' := openUnitSectionsEquiv (U i) W t
  let v := restrictOpen (F := X.presheaf) t' W hEq.ge
  let q (j : I) : Γ(openUnitPushforward (U j), W) :=
    (openUnitSectionsEquiv (U j) W).symm (chartTuple U a i v j)
  obtain ⟨s, hs⟩ := exists_transitionModuleπ_app U
    (fun j k ↦ restrictOpen (F := X.presheaf) (a j k) (U j ⊓ U k) inf_le_left) q (by
      intro j k
      apply (openUnitSectionsEquiv (U j ⊓ U k) W).injective
      simp only [openUnitPushforwardMap_app, q, Equiv.apply_symm_apply, restrict_restrict]
      simp only [TopCat.Presheaf.restrict, map_one, mul_one]
      exact ((mul_comm _ _).trans (chartTuple_compatible U a hmul (i := i) v
        (openUnitSupport_mono inf_le_left W) (openUnitSupport_mono inf_le_right W))).symm)
  have hFinal : chartTuple U a i v i = t' := by
    rw [chartTuple_self U a hself]
    dsimp only [v]
    rw [restrict_restrict, restrict_self]
  refine ⟨s, (hs i).trans ((openUnitSectionsEquiv (U i) W).injective ?_)⟩
  simpa only [q, Equiv.apply_symm_apply] using hFinal

private noncomputable def transitionModuleRestrictHom (i : I) :
    (transitionModule U r).restrict (U i).ι ⟶ chartUnit (U i) :=
  ((Modules.restrictAdjunction (U i).ι).homEquiv _ _).symm (transitionModuleπ U r i)

private theorem transitionModuleRestrictHom_app (i : I) (W : (U i).toScheme.Opens)
    (t : Γ((transitionModule U r).restrict (U i).ι, W)) :
    (transitionModuleRestrictHom U r i).app W t =
      (chartUnit (U i)).presheaf.map
        (eqToHom ((U i).ι.preimage_image_eq W).symm).op
        ((transitionModuleπ U r i).app ((U i).ι ''ᵁ W)
          (((transitionModule U r).restrictAppIso (U i).ι W).hom t)) := by
  rw [transitionModuleRestrictHom, Adjunction.homEquiv_counit, Modules.Hom.comp_app,
    Modules.restrictAdjunction_counit_app_app]
  have h := Modules.restrictFunctor_map_app_restrictAppIso_hom (U i).ι
    (transitionModuleπ U r i) W
  exact congrArg (fun z : Γ(openUnitPushforward (U i), (U i).ι ''ᵁ W) ↦
    (chartUnit (U i)).presheaf.map (eqToHom ((U i).ι.preimage_image_eq W).symm).op z)
      (ConcreteCategory.congr_hom h t)

open TopCat.Presheaf in
private theorem isIso_transitionModuleRestrictHom
    (hself : ∀ i, a i i = 1)
    (hmul : ∀ i j k,
      restrictOpen (F := X.presheaf) (a i j) (U i ⊓ U j) inf_le_left *
        restrictOpen (F := X.presheaf) (a j k) (U i ⊓ U j) inf_le_right =
      restrictOpen (F := X.presheaf) (a i k) (U i ⊓ U j) inf_le_left) (i : I) :
    IsIso (transitionModuleRestrictHom U
      (fun j k ↦ restrictOpen (F := X.presheaf) (a j k) (U j ⊓ U k) inf_le_left) i) := by
  refine Modules.Hom.isIso_iff_isIso_app.mpr fun W ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective,
    show ⇑((transitionModuleRestrictHom U
      (fun j k ↦ restrictOpen (F := X.presheaf) (a j k) (U j ⊓ U k) inf_le_left) i).app W) = _ from
        funext (transitionModuleRestrictHom_app U _ i W)]
  have hW := (U i).ι_image_le W
  apply (ConcreteCategory.bijective_of_isIso _).comp
  exact (Function.Bijective.comp
    ⟨transitionModuleπ_app_injective U _ i hW,
      transitionModuleπ_app_surjective U a hself hmul i hW⟩
    (ConcreteCategory.bijective_of_isIso _))

open TopCat.Presheaf in
private theorem exists_coordinateSection
    (hmul : ∀ i j k,
      restrictOpen (F := X.presheaf) (a i j) (U i ⊓ U j) inf_le_left *
        restrictOpen (F := X.presheaf) (a j k) (U i ⊓ U j) inf_le_right =
      restrictOpen (F := X.presheaf) (a i k) (U i ⊓ U j) inf_le_left) (k : I) :
    let c i j := restrictOpen (F := X.presheaf) (a i j) (U i ⊓ U j) inf_le_left
    ∃ s : Γ(transitionModule U c, ⊤),
      ∀ i, (transitionModuleπ U c i).app ⊤ s = (openUnitSectionsEquiv (U i) ⊤).symm
        (restrictOpen (F := X.presheaf) (a i k) _ (openUnitSupport_le (U i) ⊤)) := by
  let q (i : I) : Γ(openUnitPushforward (U i), ⊤) :=
    (openUnitSectionsEquiv (U i) ⊤).symm
      (restrictOpen (F := X.presheaf) (a i k) _ (openUnitSupport_le (U i) ⊤))
  apply exists_transitionModuleπ_app U _ q
  intro i j
  have h := congrArg (fun s ↦ restrictOpen (F := X.presheaf) s _
    (openUnitSupport_le (U i ⊓ U j) ⊤)) (hmul i j k)
  simp only [TopCat.Presheaf.restrict, map_mul, ← CommRingCat.comp_apply,
    ← Functor.map_comp, ← op_comp, homOfLE_comp] at h
  apply (openUnitSectionsEquiv (U i ⊓ U j) ⊤).injective
  simp only [openUnitPushforwardMap_app, q, Equiv.apply_symm_apply, restrict_restrict]
  simp only [TopCat.Presheaf.restrict, map_one, mul_one]
  exact (mul_comm _ _).trans h |>.symm

private theorem transitionModuleRestrictHom_coordinateSection (i : I)
    (s : Γ(transitionModule U r, ⊤)) (a : Γ(X, U i))
    (hs : (transitionModuleπ U r i).app ⊤ s =
      (openUnitSectionsEquiv (U i) ⊤).symm
        (TopCat.Presheaf.restrictOpen (F := X.presheaf) a _ (openUnitSupport_le (U i) ⊤))) :
    (transitionModuleRestrictHom U r i).app ⊤
      (((transitionModule U r).restrictAppIso (U i).ι ⊤).inv
        ((transitionModule U r).presheaf.map (homOfLE le_top).op s)) =
      (U i).topIso.inv a := by
  let V := (U i).ι ''ᵁ (⊤ : (U i).toScheme.Opens)
  let πi := transitionModuleπ U r i
  have hnat : πi.app V ((transitionModule U r).presheaf.map (homOfLE le_top).op s) =
      (openUnitPushforward (U i)).presheaf.map (homOfLE le_top).op (πi.app ⊤ s) := by
    simpa only [Modules.mapPresheaf_app, unop_op] using
      (πi.mapPresheaf.naturality_apply (homOfLE (show V ≤ ⊤ from le_top)).op s)
  rw [transitionModuleRestrictHom_app]
  have h := congrArg (fun z : Γ(openUnitPushforward (U i), V) ↦
    (U i).toScheme.presheaf.map (eqToHom ((U i).ι.preimage_image_eq ⊤).symm).op z) hnat
  refine h.trans ?_
  rw [Modules.pushforward_obj_presheaf_map, hs]
  let b := homOfLE ((U i).ι.preimage_mono (show V ≤ ⊤ from le_top))
  let c := eqToHom ((U i).ι.preimage_image_eq (⊤ : (U i).toScheme.Opens)).symm
  let d := homOfLE (openUnitSupport_le (U i) ⊤)
  let b' := ((U i).ι.opensFunctor.map b).op
  let c' := ((U i).ι.opensFunctor.map c).op
  have hb : (U i).toScheme.presheaf.map b.op = X.presheaf.map b' :=
    (U i).toScheme_presheaf_map _
  have hc : (U i).toScheme.presheaf.map c.op = X.presheaf.map c' :=
    (U i).toScheme_presheaf_map _
  have hMaps :
      X.presheaf.map d.op ≫ (U i).toScheme.presheaf.map b.op ≫
        (U i).toScheme.presheaf.map c.op = (U i).topIso.inv := by
    have h1 := congrArg (X.presheaf.map d.op ≫ ·) (congrArg₂ (· ≫ ·) hb hc)
    have h2 : X.presheaf.map d.op ≫ X.presheaf.map b' ≫ X.presheaf.map c' =
        X.presheaf.map (d.op ≫ b' ≫ c') := by
      simp only [Functor.map_comp]
    have h3 : X.presheaf.map (d.op ≫ b' ≫ c') = (U i).topIso.inv :=
      (congrArg X.presheaf.map (Subsingleton.elim _ _)).trans (U i).topIso_inv.symm
    exact h1.trans (h2.trans h3)
  exact ConcreteCategory.congr_hom hMaps a

/-- A cover by basic opens of compatible coordinate ratios comes from global sections of an
invertible sheaf. The nonvanishing locus of each global section is its corresponding cover open. -/
theorem exists_invertibleSheaf_of_coordinateCover
    (hcover : ⨆ i, U i = ⊤)
    (hBasic : ∀ i j, X.basicOpen (a i j) = U i ⊓ U j)
    (hself : ∀ i, a i i = 1)
    (hmul : ∀ i j k,
      X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (a i j) *
        X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (a j k) =
      X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (a i k)) :
    ∃ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (s : I → Γ(L.obj, ⊤)),
      ∀ i, L.obj.nonvanishingLocus (s i) = U i := by
  let c (i j : I) : Γ(X, U i ⊓ U j) :=
    TopCat.Presheaf.restrictOpen (F := X.presheaf) (a i j) _ inf_le_left
  let M := transitionModule U c
  let iso (i : I) : M.restrict (U i).ι ≅ chartUnit (U i) :=
    letI := isIso_transitionModuleRestrictHom U a hself hmul i
    asIso (transitionModuleRestrictHom U c i)
  have hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover
      (X := X) (M := M)).mpr
      ⟨I, U, .mk hcover, fun i ↦ ⟨(iso i).symm⟩⟩
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf X := ⟨M, hM⟩
  choose s hs using exists_coordinateSection U a hmul
  refine ⟨L, s, fun k ↦ ?_⟩
  have hLocal (i : I) : U i ⊓ M.nonvanishingLocus (s k) = U i ⊓ U k := by
    let V := (U i).ι ''ᵁ (⊤ : (U i).toScheme.Opens)
    let t : Γ(M, V) := M.presheaf.map (homOfLE le_top).op (s k)
    let t' := (M.restrictAppIso (U i).ι ⊤).inv t
    have hUnit : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
        (U i).toScheme (chartUnit (U i)) :=
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_unit (U i).toScheme
    have hCoord := transitionModuleRestrictHom_coordinateSection U c i (s k) (a i k) (hs k i)
    have hNv : (M.restrict (U i).ι).nonvanishingLocus t' =
        (U i).toScheme.basicOpen ((U i).topIso.inv (a i k)) := by
      rw [← Modules.nonvanishingLocus_hom_app (iso i)]
      exact (congrArg (chartUnit (U i)).nonvanishingLocus hCoord).trans
        (Modules.nonvanishingLocus_unit _)
    have hImage := congrArg ((U i).ι ''ᵁ ·) hNv
    rw [Hom.nonvanishingLocus_restrictAppIso_inv, Hom.image_preimage_eq_opensRange_inf,
      Opens.opensRange_ι, Opens.ι_image_basicOpen_topIso_inv, hBasic] at hImage
    simp only [t, V, Modules.nonvanishingLocus_map, Opens.ι_image_top,
      ← inf_assoc, inf_idem] at hImage
    exact hImage
  calc
    L.obj.nonvanishingLocus (s k) = (⨆ i, U i) ⊓ M.nonvanishingLocus (s k) := by
      rw [hcover, top_inf_eq]
    _ = ⨆ i, U i ⊓ U k := by rw [iSup_inf_eq]; exact iSup_congr hLocal
    _ = U k := by rw [← iSup_inf_eq, hcover, top_inf_eq]

end AlgebraicGeometry.Scheme
