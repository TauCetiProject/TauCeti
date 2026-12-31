/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Subsheaf

/-!
# Effective epimorphic families of sheaves of sets

The sheaves take values in `Type w`, where sheafification exists and inverts exactly the locally
bijective morphisms. On a site `C : Type u` with `Category.{v} C`, both hold for `w = max u v`.

## Main results

* `CategoryTheory.Sheaf.effectiveEpiFamily_iff_jointly_epi` and
  `CategoryTheory.Sheaf.effectiveEpiFamily_iff_exists_sieve`: a family of morphisms of sheaves is
  effective epimorphic if and only if it is jointly epimorphic, if and only if every section of the
  target lifts to the family on a covering sieve.
* `CategoryTheory.Sheaf.effectiveEpiFamily_presheafToSheaf_map_iff`: the sheafification of a family
  of morphisms of presheaves is effective epimorphic if and only if the union of the images is
  locally the whole target.
* `CategoryTheory.Sheaf.effectiveEpiFamily_sheafify_uliftYoneda_iff`: a family of sheafified
  representables is effective epimorphic if and only if the arrows generate a covering sieve.
-/

public section

open CategoryTheory Limits Opposite CategoryTheory.GrothendieckTopology

universe t w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Family

variable [HasSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)] {F : Sheaf J (Type w)}
  {ι : Type*} {Y : ι → Sheaf J (Type w)} {π : (i : ι) → Y i ⟶ F}

/-- The family `π` is jointly epimorphic if and only if the union of the images of the `π i` is
locally all of `F`. -/
private theorem jointly_epi_iff_sheafify_eq_top :
    (∀ (W : Sheaf J (Type w)) (m m' : F ⟶ W), (∀ i, π i ≫ m = π i ≫ m') → m = m') ↔
      (⨆ i, Subfunctor.range (π i).hom).sheafify J = ⊤ := by
  rw [Subfunctor.sheafify_iSup_range_eq_top_iff_hom_ext]
  exact ⟨fun h W m m' hm ↦ congrArg (·.hom) (h W ⟨m⟩ ⟨m'⟩ fun i ↦ hom_ext (hm i)),
    fun h W m m' hm ↦ hom_ext (h W _ _ fun i ↦ congrArg (·.hom) (hm i))⟩

/-- If the union of the images of the `π i` is locally all of `F`, then `π` is an effective
epimorphic family. -/
private theorem effectiveEpiFamily_of_sheafify_eq_top
    (h : (⨆ i, Subfunctor.range (π i).hom).sheafify J = ⊤) : EffectiveEpiFamily Y π := by
  let G := ⨆ i, Subfunctor.range (π i).hom
  have : IsIso (G.sheafify J).ι := (Subfunctor.eq_top_iff_isIso _).1 h
  have hG (i : ι) : (π i).hom ≫ inv (G.sheafify J).ι =
      Subfunctor.lift (π i).hom (le_iSup (fun i ↦ Subfunctor.range (π i).hom) i) ≫
        Subfunctor.homOfLe (G.le_sheafify J) := by
    simp [IsIso.comp_inv_eq]
  have hd {W : Sheaf J (Type w)} (e : (i : ι) → (Y i ⟶ W))
      (he : ∀ {Z : Sheaf J (Type w)} (i j : ι) (g : Z ⟶ Y i) (g' : Z ⟶ Y j),
        g ≫ π i = g' ≫ π j → g ≫ e i = g' ≫ e j) : ∃ m : F ⟶ W, ∀ i, π i ≫ m = e i := by
    obtain ⟨d, hd⟩ := Subfunctor.exists_desc_iSup_range (fun i ↦ (π i).hom) (fun i ↦ (e i).hom)
      fun i j V y y' hy ↦ by
        -- Sections with the same image in `F` come from a section of the fibre product.
        obtain ⟨z, rfl, rfl⟩ := Types.exists_of_isPullback ((IsPullback.of_hasPullback (π i)
          (π j)).map (sheafToPresheaf J (Type w) ⋙ (evaluation _ _).obj V)) y y' hy
        simpa using ConcreteCategory.congr_hom
          (congrArg (fun φ : _ ⟶ W ↦ φ.hom.app V) (he i j _ _ pullback.condition)) z
    refine ⟨⟨inv (G.sheafify J).ι ≫
      G.sheafifyLift d ((isSheaf_iff_isSheaf_of_type J _).1 W.property)⟩, fun i ↦ hom_ext ?_⟩
    rw [ObjectProperty.FullSubcategory.comp_hom, reassoc_of% hG i, Subfunctor.to_sheafifyLift, hd]
  exact ⟨⟨{
    desc := fun e he ↦ (hd e @he).choose
    fac := fun e he i ↦ (hd e @he).choose_spec i
    uniq := fun e he m hm ↦ jointly_epi_iff_sheafify_eq_top.2 h _ _ _ fun i ↦
      (hm i).trans ((hd e @he).choose_spec i).symm }⟩⟩

/-- A family of morphisms of sheaves of sets is effective epimorphic if and only if it is jointly
epimorphic. -/
theorem effectiveEpiFamily_iff_jointly_epi :
    EffectiveEpiFamily Y π ↔
      ∀ (W : Sheaf J (Type w)) (m m' : F ⟶ W), (∀ i, π i ≫ m = π i ≫ m') → m = m' :=
  ⟨fun _ _ m m' hm ↦ EffectiveEpiFamily.hom_ext Y π m m' hm,
    fun h ↦ effectiveEpiFamily_of_sheafify_eq_top (jointly_epi_iff_sheafify_eq_top.1 h)⟩

/-- The sheafification of a family of morphisms of presheaves of sets is effective epimorphic if
and only if the union of the images is locally the whole target. -/
theorem effectiveEpiFamily_presheafToSheaf_map_iff {Q : Cᵒᵖ ⥤ Type w} {P : ι → Cᵒᵖ ⥤ Type w}
    (φ : (i : ι) → P i ⟶ Q) :
    EffectiveEpiFamily (fun i ↦ (presheafToSheaf J (Type w)).obj (P i))
        (fun i ↦ (presheafToSheaf J (Type w)).map (φ i)) ↔
      (⨆ i, Subfunctor.range (φ i)).sheafify J = ⊤ := by
  rw [effectiveEpiFamily_iff_jointly_epi, Subfunctor.sheafify_iSup_range_eq_top_iff_hom_ext]
  refine forall_congr' fun W ↦ ?_
  let e (P : Cᵒᵖ ⥤ Type w) := (sheafificationAdjunction J (Type w)).homEquiv P W
  refine (e Q).forall_congr fun {m} ↦ (e Q).forall_congr fun {m'} ↦
    imp_congr (forall_congr' fun i ↦ ?_) (e Q).injective.eq_iff.symm
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
  exact (e (P i)).injective.eq_iff.symm

/-- A family of morphisms of sheaves of sets is effective epimorphic if and only if every section
of the target lifts to the family on a covering sieve. -/
theorem effectiveEpiFamily_iff_exists_sieve :
    EffectiveEpiFamily Y π ↔
      ∀ (U : C) (x : F.obj.obj (op U)), ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
        ∃ i, Presheaf.imageSieve (π i).hom x f := by
  rw [← Subfunctor.sheafify_iSup_range_eq_top_iff_exists_sieve]
  exact ⟨fun h ↦ jointly_epi_iff_sheafify_eq_top.1 (effectiveEpiFamily_iff_jointly_epi.1 h),
    effectiveEpiFamily_of_sheafify_eq_top⟩

/-- Effective epimorphic families of sheaves of sets are stable under base change. -/
instance effectiveEpiFamily_pullback_snd {G : Sheaf J (Type w)} (f : G ⟶ F)
    [EffectiveEpiFamily Y π] :
    EffectiveEpiFamily (fun i ↦ pullback (π i) f) (fun i ↦ pullback.snd (π i) f) := by
  refine effectiveEpiFamily_iff_exists_sieve.2 fun U x ↦ ?_
  obtain ⟨S, hS, hx⟩ := effectiveEpiFamily_iff_exists_sieve.1 ‹EffectiveEpiFamily Y π› U
    (f.hom.app (op U) x)
  simp only [Presheaf.imageSieve_apply] at hx
  refine ⟨S, hS, fun V g hg ↦ ?_⟩
  obtain ⟨i, y, hy⟩ := hx g hg
  obtain ⟨z, -, hz⟩ := Types.exists_of_isPullback ((IsPullback.of_hasPullback (π i) f).map
    (sheafToPresheaf J (Type w) ⋙ (evaluation _ _).obj (op V))) y (G.obj.map g.op x)
    (hy.trans (NatTrans.naturality_apply f.hom g.op x).symm)
  exact ⟨i, by simpa [Presheaf.imageSieve_apply] using ⟨z, hz⟩⟩

variable (π) in
/-- Covering each source of an effective epimorphic family of sheaves of sets by an effective
epimorphic family gives an effective epimorphic family. -/
theorem effectiveEpiFamily_comp {κ : ι → Type*} {U : (i : ι) → κ i → Sheaf J (Type w)}
    (p : (i : ι) → (k : κ i) → U i k ⟶ Y i) [EffectiveEpiFamily Y π]
    [∀ i, EffectiveEpiFamily (U i) (p i)] :
    EffectiveEpiFamily (fun a : Σ i, κ i ↦ U a.1 a.2) (fun a ↦ p a.1 a.2 ≫ π a.1) := by
  refine effectiveEpiFamily_iff_jointly_epi.2 fun W g g' h ↦
    EffectiveEpiFamily.hom_ext Y π g g' fun i ↦
      EffectiveEpiFamily.hom_ext (U i) (p i) _ _ fun k ↦ ?_
  simpa only [Category.assoc] using h ⟨i, k⟩

end Family

/-- The sheafified representables of a family of arrows into `U` form an effective epimorphic
family if and only if the arrows generate a covering sieve. For a small family, Mathlib's
`GrothendieckTopology.ofArrows_mem_iff_isLocallySurjective_sigmaDesc_uliftYoneda_map` describes the
same sieves by the morphism of presheaves out of the coproduct. -/
theorem effectiveEpiFamily_sheafify_uliftYoneda_iff [HasSheafify J (Type (max t v))]
    [J.WEqualsLocallyBijective (Type (max t v))] {U : C} {ι : Type*} {V : ι → C}
    (f : (i : ι) → V i ⟶ U) :
    EffectiveEpiFamily
        (fun i ↦ (presheafToSheaf J (Type (max t v))).obj (uliftYoneda.{t}.obj (V i)))
        (fun i ↦ (presheafToSheaf J (Type (max t v))).map (uliftYoneda.{t}.map (f i))) ↔
      Sieve.ofArrows V f ∈ J U := by
  have hf {W X : C} (g : W ⟶ U) (k : X ⟶ W) :
      (∃ i, Presheaf.imageSieve (uliftYoneda.{t}.map (f i)) ⟨g⟩ k) ↔
        (Sieve.ofArrows V f).pullback g k := by
    rw [Sieve.pullback_apply, Sieve.mem_ofArrows_iff]
    simp [Presheaf.imageSieve_apply, ULift.ext_iff, eq_comm]
  rw [effectiveEpiFamily_presheafToSheaf_map_iff,
    Subfunctor.sheafify_iSup_range_eq_top_iff_exists_sieve]
  refine ⟨fun h ↦ ?_, fun h W ⟨g⟩ ↦ ⟨_, J.pullback_stable g h, fun X k ↦ (hf g k).2⟩⟩
  obtain ⟨S, hS, hx⟩ := h U ⟨𝟙 U⟩
  exact J.superset_covering (fun X k hk ↦ by simpa using (hf (𝟙 U) k).1 (hx k hk)) hS

end CategoryTheory.Sheaf
