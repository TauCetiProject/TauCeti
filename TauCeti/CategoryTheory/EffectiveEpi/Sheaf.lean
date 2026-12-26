/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import TauCeti.CategoryTheory.Sites.SheafifyYoneda

/-!
# Effective epimorphic families of sheaves of sets

## Main results

* `CategoryTheory.Sheaf.effectiveEpiFamily_iff_jointly_epi` and
  `CategoryTheory.Sheaf.effectiveEpiFamily_iff_exists_sieve`: a family of morphisms of sheaves is
  effective epimorphic if and only if it is jointly epimorphic, if and only if every section of the
  target lifts to the family on a covering sieve.
* `CategoryTheory.Sheaf.effectiveEpiFamily_sheafify_uliftYoneda_iff`: a family of sheafified
  representables is effective epimorphic if and only if the arrows generate a covering sieve.
-/

public section

open CategoryTheory Limits Opposite CategoryTheory.GrothendieckTopology

universe v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Family

variable {F : Sheaf J (Type (max u v))} {ι : Type*} {Y : ι → Sheaf J (Type (max u v))}
  {π : (i : ι) → Y i ⟶ F}

/-- The union of the images of the `π i` is locally all of `F` if and only if every section of `F`
lifts to the family `π` on a covering sieve. -/
private theorem sheafify_iSup_range_eq_top_iff :
    (⨆ i, Subfunctor.range (π i).hom).sheafify J = ⊤ ↔
      ∀ (U : C) (x : F.obj.obj (op U)), ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
        ∃ i, Presheaf.imageSieve (π i).hom x f := by
  -- By definition, a section is in the sheafification of a subfunctor `G` when its sieve
  -- `G.sieveOfSection` is covering. Mathlib has no lemma for this membership.
  refine ⟨fun h U x ↦ ?_, fun h ↦ eq_top_iff.2 fun U x _ ↦ ?_⟩
  · have hx : x ∈ ((⨆ i, Subfunctor.range (π i).hom).sheafify J).obj (op U) := by simp [h]
    exact ⟨_, hx, fun V f hf ↦ by simpa [Presheaf.imageSieve_apply] using hf⟩
  · obtain ⟨S, hS, hx⟩ := h U.unop x
    exact J.superset_covering (fun V f hf ↦ by
      simpa [Presheaf.imageSieve_apply] using hx f hf) hS

/-- Compatible morphisms out of the `Y i` descend to the union of the images of the `π i`. -/
private theorem exists_desc_iSup_range {W : Sheaf J (Type (max u v))} (e : (i : ι) → (Y i ⟶ W))
    (he : ∀ {Z : Sheaf J (Type (max u v))} (i j : ι) (g : Z ⟶ Y i) (g' : Z ⟶ Y j),
      g ≫ π i = g' ≫ π j → g ≫ e i = g' ≫ e j) :
    ∃ d : (⨆ i, Subfunctor.range (π i).hom).toFunctor ⟶ W.obj,
      ∀ i, Subfunctor.lift (π i).hom (le_iSup (fun i ↦ Subfunctor.range (π i).hom) i) ≫ d =
        (e i).hom := by
  have wd (V : C) (i j : ι) (y : (Y i).obj.obj (op V)) (y' : (Y j).obj.obj (op V))
      (hy : (π i).hom.app (op V) y = (π j).hom.app (op V) y') :
      (e i).hom.app (op V) y = (e j).hom.app (op V) y' := by
    have := he i j (sheafifyULiftYonedaEquiv.symm y) (sheafifyULiftYonedaEquiv.symm y')
      (sheafifyULiftYonedaEquiv.injective (by simpa using hy))
    simpa using congrArg sheafifyULiftYonedaEquiv this
  have hs (V : Cᵒᵖ) (s : (⨆ i, Subfunctor.range (π i).hom).toFunctor.obj V) :
      ∃ i y, (π i).hom.app V y = s.val := by simpa using s.property
  choose i y hy using hs
  refine ⟨{ app V := ↾fun s ↦ (e (i V s)).hom.app V (y V s), naturality V V' g := ?_ },
    fun j ↦ ?_⟩
  · ext s
    simpa using wd V'.unop _ _ _ ((Y (i V s)).obj.map g (y V s)) (by simp [hy])
  · ext V z
    simpa using wd V.unop _ _ _ z (by simp [hy])

/-- If the union of the images of the `π i` is locally all of `F`, then `π` is an effective
epimorphic family. -/
private theorem effectiveEpiFamily_of_sheafify_eq_top
    (h : (⨆ i, Subfunctor.range (π i).hom).sheafify J = ⊤) : EffectiveEpiFamily Y π := by
  let G := ⨆ i, Subfunctor.range (π i).hom
  let p (i : ι) : (Y i).obj ⟶ G.toFunctor :=
    Subfunctor.lift (π i).hom (le_iSup (fun i ↦ Subfunctor.range (π i).hom) i)
  let r : F.obj ⟶ (G.sheafify J).toFunctor := Subfunctor.lift (𝟙 F.obj) (h ▸ le_top)
  have hr : r ≫ (G.sheafify J).ι = 𝟙 F.obj := Subfunctor.lift_ι _ _
  have hp (i : ι) : (π i).hom ≫ r = p i ≫ Subfunctor.homOfLe (G.le_sheafify J) := by
    rw [← cancel_mono (G.sheafify J).ι, Category.assoc, hr, Category.comp_id, Category.assoc,
      Subfunctor.homOfLe_ι, Subfunctor.lift_ι]
  have hW (W : Sheaf J (Type (max u v))) := (isSheaf_iff_isSheaf_of_type J _).1 W.property
  have hd {W : Sheaf J (Type (max u v))} (e : (i : ι) → (Y i ⟶ W))
      (he : ∀ {Z : Sheaf J (Type (max u v))} (i j : ι) (g : Z ⟶ Y i) (g' : Z ⟶ Y j),
        g ≫ π i = g' ≫ π j → g ≫ e i = g' ≫ e j) : ∃ m : F ⟶ W, ∀ i, π i ≫ m = e i := by
    obtain ⟨d, hd⟩ := exists_desc_iSup_range e he
    refine ⟨⟨r ≫ G.sheafifyLift d (hW W)⟩, fun i ↦ Sheaf.hom_ext ?_⟩
    rw [ObjectProperty.FullSubcategory.comp_hom, reassoc_of% hp i, Subfunctor.to_sheafifyLift, hd]
  have hu {W : Sheaf J (Type (max u v))} (m m' : F ⟶ W) (hm : ∀ i, π i ≫ m = π i ≫ m') :
      m = m' := by
    have hι : (G.sheafify J).ι ≫ m.hom = (G.sheafify J).ι ≫ m'.hom := by
      refine Subfunctor.to_sheafify_lift_unique G (hW W) _ _ ?_
      rw [Subfunctor.homOfLe_ι_assoc, Subfunctor.homOfLe_ι_assoc]
      ext V ⟨x, hx⟩
      obtain ⟨i, y, rfl⟩ : ∃ i y, (π i).hom.app V y = x := by simpa [G] using hx
      simpa using ConcreteCategory.congr_hom (congrArg (fun φ : Y i ⟶ W ↦ φ.hom.app V) (hm i)) y
    exact Sheaf.hom_ext (by simpa [reassoc_of% hr] using congrArg (r ≫ ·) hι)
  exact ⟨⟨{
    desc := fun e he ↦ (hd e @he).choose
    fac := fun e he i ↦ (hd e @he).choose_spec i
    uniq := fun e he _ hm ↦ hu _ _ fun i ↦ (hm i).trans ((hd e @he).choose_spec i).symm }⟩⟩

/-- If two morphisms out of `F` agree as soon as their composites with all `π i` agree, then the
union of the images of the `π i` is locally all of `F`. -/
private theorem sheafify_eq_top_of_jointly_epi
    (h : ∀ (W : Sheaf J (Type (max u v))) (m m' : F ⟶ W), (∀ i, π i ≫ m = π i ≫ m') → m = m') :
    (⨆ i, Subfunctor.range (π i).hom).sheafify J = ⊤ := by
  let G := (⨆ i, Subfunctor.range (π i).hom).sheafify J
  let I : Sheaf J (Type (max u v)) := ⟨G.toFunctor, (isSheaf_iff_isSheaf_of_type J _).2
    (Subfunctor.sheafify_isSheaf _ ((isSheaf_iff_isSheaf_of_type J _).1 F.property))⟩
  let m : I ⟶ F := ⟨G.ι⟩
  have hG (i : ι) : Subfunctor.range (π i).hom ≤ G :=
    (le_iSup (fun i ↦ Subfunctor.range (π i).hom) i).trans (Subfunctor.le_sheafify J _)
  let p (i : ι) : Y i ⟶ I := ⟨Subfunctor.lift (π i).hom (hG i)⟩
  have hp (i : ι) : p i ≫ m = π i := Sheaf.hom_ext (Subfunctor.lift_ι _ (hG i))
  -- The morphism of presheaves underlying `m` is `G.ι`, by the definition of `m`.
  have : Mono m := (sheafToPresheaf J _).mono_of_mono_map (inferInstanceAs (Mono G.ι))
  have : Epi m := ⟨fun a b hab ↦ h _ a b fun i ↦ by
    rw [← hp, Category.assoc, hab, Category.assoc]⟩
  have : IsIso m := isIso_of_mono_of_epi m
  have : IsIso G.ι := inferInstanceAs (IsIso ((sheafToPresheaf J _).map m))
  exact (Subfunctor.range_ι G).symm.trans (Subfunctor.range_eq_top G.ι)

/-- A family of morphisms of sheaves of sets is effective epimorphic if and only if it is jointly
epimorphic. -/
theorem effectiveEpiFamily_iff_jointly_epi :
    EffectiveEpiFamily Y π ↔
      ∀ (W : Sheaf J (Type (max u v))) (m m' : F ⟶ W), (∀ i, π i ≫ m = π i ≫ m') → m = m' :=
  ⟨fun _ _ m m' hm ↦ EffectiveEpiFamily.hom_ext Y π m m' hm,
    fun h ↦ effectiveEpiFamily_of_sheafify_eq_top (sheafify_eq_top_of_jointly_epi h)⟩

/-- A family of morphisms of sheaves of sets is effective epimorphic if and only if every section
of the target lifts to the family on a covering sieve. -/
theorem effectiveEpiFamily_iff_exists_sieve :
    EffectiveEpiFamily Y π ↔
      ∀ (U : C) (x : F.obj.obj (op U)), ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
        ∃ i, Presheaf.imageSieve (π i).hom x f :=
  ⟨fun h ↦ sheafify_iSup_range_eq_top_iff.1
      (sheafify_eq_top_of_jointly_epi (effectiveEpiFamily_iff_jointly_epi.1 h)),
    fun h ↦ effectiveEpiFamily_of_sheafify_eq_top (sheafify_iSup_range_eq_top_iff.2 h)⟩

/-- Effective epimorphic families of sheaves of sets are stable under base change. -/
instance effectiveEpiFamily_pullback_snd {G : Sheaf J (Type (max u v))} (f : G ⟶ F)
    [EffectiveEpiFamily Y π] :
    EffectiveEpiFamily (fun i ↦ pullback (π i) f) (fun i ↦ pullback.snd (π i) f) := by
  refine effectiveEpiFamily_iff_exists_sieve.2 fun U x ↦ ?_
  obtain ⟨S, hS, hx⟩ := effectiveEpiFamily_iff_exists_sieve.1 ‹EffectiveEpiFamily Y π› U
    (f.hom.app (op U) x)
  refine ⟨S, hS, fun V g hg ↦ ?_⟩
  obtain ⟨i, y, hy⟩ := hx g hg
  have w : sheafifyULiftYonedaEquiv.symm y ≫ π i =
      sheafifyULiftYonedaEquiv.symm (G.obj.map g.op x) ≫ f :=
    sheafifyULiftYonedaEquiv.injective (by simp [hy])
  refine ⟨i, sheafifyULiftYonedaEquiv (pullback.lift _ _ w), ?_⟩
  rw [← sheafifyULiftYonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

end Family

/-- The sheafified representables of a family of arrows into `U` form an effective epimorphic
family if and only if the arrows generate a covering sieve. -/
theorem effectiveEpiFamily_sheafify_uliftYoneda_iff {U : C} {ι : Type*} [Small.{max u v} ι]
    {V : ι → C} (f : (i : ι) → V i ⟶ U) :
    EffectiveEpiFamily
        (fun i ↦ (presheafToSheaf J (Type (max u v))).obj (uliftYoneda.{u}.obj (V i)))
        (fun i ↦ (presheafToSheaf J (Type (max u v))).map (uliftYoneda.{u}.map (f i))) ↔
      Sieve.ofArrows V f ∈ J U := by
  -- Instance search does not find the coproducts over a small index type by itself.
  have : HasColimitsOfShape (Discrete ι) (Cᵒᵖ ⥤ Type (max u v)) :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{max u v} ι).symm)
  have : HasColimitsOfShape (Discrete (Shrink.{max u v} ι)) (Sheaf J (Type (max u v))) :=
    CategoryTheory.Sheaf.instHasColimitsOfShape
  have : HasColimitsOfShape (Discrete ι) (Sheaf J (Type (max u v))) :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{max u v} ι).symm)
  rw [J.ofArrows_mem_iff_isLocallySurjective_sigmaDesc_uliftYoneda_map.{u} f,
    ← Presheaf.isLocallySurjective_presheafToSheaf_map_iff, Sheaf.isLocallySurjective_iff_epi,
    ← epi_comp_iff_of_epi (sigmaComparison (presheafToSheaf J (Type (max u v))) _),
    sigmaComparison_map_desc, effectiveEpiFamily_iff_jointly_epi]
  refine ⟨fun h ↦ ⟨fun m m' hm ↦ h _ m m' fun i ↦ ?_⟩, fun _ W m m' hm ↦ ?_⟩
  · simpa using congrArg (Sigma.ι _ i ≫ ·) hm
  · refine (cancel_epi (Sigma.desc fun i ↦
      (presheafToSheaf J (Type (max u v))).map (uliftYoneda.{u}.map (f i)))).1 ?_
    exact Sigma.hom_ext _ _ fun i ↦ by simpa using hm i

end CategoryTheory.Sheaf
