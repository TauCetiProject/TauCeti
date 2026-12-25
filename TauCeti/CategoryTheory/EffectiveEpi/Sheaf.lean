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
public import Mathlib.CategoryTheory.Topos.Sheaf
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

/-- Morphisms out of `F` are determined by their composites with the `π i` if every section of
`F` lifts to the family `π` on a covering sieve. -/
private theorem jointly_epi_of_exists_sieve
    (h : ∀ (U : C) (x : F.obj.obj (op U)), ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
      ∃ i, Presheaf.imageSieve (π i).hom x f)
    {W : Sheaf J (Type (max u v))} (m m' : F ⟶ W) (hm : ∀ i, π i ≫ m = π i ≫ m') : m = m' := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  obtain ⟨S, hS, hx⟩ := h U.unop x
  refine (((isSheaf_iff_isSheaf_of_type J _).1 W.property) S hS).isSeparatedFor.ext
    fun V f hf ↦ ?_
  obtain ⟨i, y, hy⟩ := hx f hf
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← hy]
  exact ConcreteCategory.congr_hom (congrArg (fun φ : Y i ⟶ W ↦ φ.hom.app (op V)) (hm i)) y

/-- Local sections of `W` obtained from local lifts of `x` to the family `π` glue. -/
private theorem exists_glue_of_exists_sieve
    (h : ∀ (U : C) (x : F.obj.obj (op U)), ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
      ∃ i, Presheaf.imageSieve (π i).hom x f)
    {W : Sheaf J (Type (max u v))} (e : (i : ι) → (Y i ⟶ W))
    (wd : ∀ (V : C) (i j : ι) (y : (Y i).obj.obj (op V)) (y' : (Y j).obj.obj (op V)),
      (π i).hom.app (op V) y = (π j).hom.app (op V) y' →
        (e i).hom.app (op V) y = (e j).hom.app (op V) y')
    (U : C) (x : F.obj.obj (op U)) :
    ∃ t : W.obj.obj (op U), ∀ ⦃V : C⦄ (f : V ⟶ U) (i : ι) (y : (Y i).obj.obj (op V)),
      (π i).hom.app (op V) y = F.obj.map f.op x → W.obj.map f.op t = (e i).hom.app (op V) y := by
  have hW := (isSheaf_iff_isSheaf_of_type J _).1 W.property
  obtain ⟨S, hS, hx⟩ := h U x
  simp only [Presheaf.imageSieve_apply] at hx
  choose i y hy using hx
  let z : Presieve.FamilyOfElements W.obj S.arrows :=
    fun V f hf ↦ (e (i f hf)).hom.app (op V) (y f hf)
  have hz : z.Compatible := by
    intro V₁ V₂ Z g₁ g₂ f₁ f₂ h₁ h₂ comm
    dsimp only [z]
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    apply wd
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hy, hy, ← comp_apply,
      ← comp_apply, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, comm]
  obtain ⟨t, ht, -⟩ := hW S hS z hz
  refine ⟨t, fun V f j y' hy' ↦ ?_⟩
  refine (hW _ (J.pullback_stable f hS)).isSeparatedFor.ext fun Z g hg ↦ ?_
  have hg' : S (g ≫ f) := hg
  rw [← comp_apply, ← Functor.map_comp, ← op_comp, ht (g ≫ f) hg', ← NatTrans.naturality_apply]
  apply wd
  rw [hy, NatTrans.naturality_apply, hy', ← comp_apply, ← Functor.map_comp, ← op_comp]

/-- A family of morphisms compatible with `π` factors through `π` if every section of `F` lifts to
the family `π` on a covering sieve. -/
private theorem exists_desc_of_exists_sieve
    (h : ∀ (U : C) (x : F.obj.obj (op U)), ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
      ∃ i, Presheaf.imageSieve (π i).hom x f)
    {W : Sheaf J (Type (max u v))} (e : (i : ι) → (Y i ⟶ W))
    (he : ∀ {Z : Sheaf J (Type (max u v))} (i j : ι) (g : Z ⟶ Y i) (g' : Z ⟶ Y j),
      g ≫ π i = g' ≫ π j → g ≫ e i = g' ≫ e j) : ∃ m : F ⟶ W, ∀ i, π i ≫ m = e i := by
  have hW := (isSheaf_iff_isSheaf_of_type J _).1 W.property
  have wd : ∀ (V : C) (i j : ι) (y : (Y i).obj.obj (op V)) (y' : (Y j).obj.obj (op V)),
      (π i).hom.app (op V) y = (π j).hom.app (op V) y' →
        (e i).hom.app (op V) y = (e j).hom.app (op V) y' := by
    intro V i j y y' hy
    have := he i j (sheafifyULiftYonedaEquiv.symm y) (sheafifyULiftYonedaEquiv.symm y')
      (sheafifyULiftYonedaEquiv.injective (by simpa using hy))
    simpa using congrArg sheafifyULiftYonedaEquiv this
  choose t ht using exists_glue_of_exists_sieve h e wd
  refine ⟨ObjectProperty.homMk
    { app := fun U ↦ ↾fun x ↦ t U.unop x
      naturality := fun U U' g ↦ ?_ }, fun i ↦ ?_⟩
  · ext x
    -- Unfold the composite and the two `↾` maps: both sides are the glued sections.
    change t U'.unop (F.obj.map g x) = W.obj.map g (t U.unop x)
    obtain ⟨S, hS, hx⟩ := h U'.unop (F.obj.map g x)
    refine (hW S hS).isSeparatedFor.ext fun V f hf ↦ ?_
    obtain ⟨i, y, hy⟩ := hx f hf
    rw [ht _ _ f i y hy, ← comp_apply, ← Functor.map_comp]
    refine (ht _ _ (f ≫ g.unop) i y ?_).symm
    rw [hy, op_comp, Quiver.Hom.op_unop, Functor.map_comp, comp_apply]
  · apply Sheaf.hom_ext
    ext U y
    -- Unfold the composite: the component of the glued morphism at `π i y` is the glued section.
    change t U.unop ((π i).hom.app U y) = (e i).hom.app U y
    simpa using ht U.unop ((π i).hom.app U y) (𝟙 _) i y (by simp)

/-- If every section of `F` lifts to the family `π` on a covering sieve, then `π` is an effective
epimorphic family. -/
private theorem effectiveEpiFamily_of_exists_sieve
    (h : ∀ (U : C) (x : F.obj.obj (op U)), ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
      ∃ i, Presheaf.imageSieve (π i).hom x f) :
    EffectiveEpiFamily Y π :=
  ⟨⟨{
    desc := fun e he ↦ (exists_desc_of_exists_sieve h e @he).choose
    fac := fun e he i ↦ (exists_desc_of_exists_sieve h e @he).choose_spec i
    uniq := fun e he _ hm ↦ jointly_epi_of_exists_sieve h _ _ fun i ↦
      (hm i).trans ((exists_desc_of_exists_sieve h e @he).choose_spec i).symm }⟩⟩

/-- The section of the sheaf of closed sieves given by the closure of `S`. -/
private def closureSection {U : C} (S : Sieve U) : (Sheaf.Ω J).obj.obj (op U) :=
  ⟨J.close S, J.close_isClosed _⟩

/-- The section of the sheaf of closed sieves given by the maximal sieve. -/
private def topSection (U : C) : (Sheaf.Ω J).obj.obj (op U) :=
  ⟨(⊤ : Sieve U), fun _ _ _ ↦ trivial⟩

private theorem map_closureSection {U V : C} (f : V ⟶ U) (S : Sieve U) :
    (Sheaf.Ω J).obj.map f.op (closureSection S) = closureSection (S.pullback f) :=
  Subtype.ext (J.pullback_close f S).symm

private theorem map_topSection {U V : C} (f : V ⟶ U) :
    (Sheaf.Ω J).obj.map f.op (topSection U) = topSection (J := J) V :=
  Subtype.ext Sieve.pullback_top

private theorem closureSection_eq_topSection_iff {U : C} (S : Sieve U) :
    closureSection S = topSection (J := J) U ↔ S ∈ J U :=
  Subtype.ext_iff.trans (J.close_eq_top_iff_mem S)

/-- The sieve of arrows along which `x` lifts to some member of the family `π`. -/
private def liftSieve (π : (i : ι) → Y i ⟶ F) {U : C} (x : F.obj.obj (op U)) : Sieve U where
  arrows _ f := ∃ i, Presheaf.imageSieve (π i).hom x f
  downward_closed := fun ⟨i, hi⟩ g ↦ ⟨i, (Presheaf.imageSieve (π i).hom x).downward_closed hi g⟩

private theorem pullback_liftSieve {U V : C} (g : V ⟶ U) (x : F.obj.obj (op U)) :
    liftSieve π (F.obj.map g.op x) = (liftSieve π x).pullback g :=
  Sieve.ext fun _ f ↦ exists_congr fun i ↦ by
    rw [← Presheaf.pullback_imageSieve, Sieve.pullback_apply]

/-- If two morphisms out of `F` agree as soon as their composites with all `π i` agree, then every
section of `F` lifts to the family `π` on a covering sieve. -/
private theorem exists_sieve_of_jointly_epi
    (h : ∀ (W : Sheaf J (Type (max u v))) (m m' : F ⟶ W), (∀ i, π i ≫ m = π i ≫ m') → m = m')
    (U : C) (x : F.obj.obj (op U)) :
    ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
      ∃ i, Presheaf.imageSieve (π i).hom x f := by
  refine ⟨liftSieve π x, ?_, fun V f hf ↦ hf⟩
  -- In both `naturality` fields, `↾` and composition of functions unfold by definition, so the
  -- goal at an element is the evaluation lemma for the section.
  let χ : F ⟶ Sheaf.Ω J := ObjectProperty.homMk
    { app := fun V ↦ ↾fun x ↦ closureSection (liftSieve π x)
      naturality := fun V W g ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        (congrArg closureSection (pullback_liftSieve g.unop x)).trans
          (map_closureSection g.unop _).symm }
  let τ : F ⟶ Sheaf.Ω J := ObjectProperty.homMk
    { app := fun V ↦ ↾fun _ ↦ topSection V.unop
      naturality := fun _ _ g ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        (map_topSection g.unop).symm }
  have key : χ = τ := by
    refine h _ χ τ fun i ↦ ?_
    refine Sheaf.hom_ext (NatTrans.ext (funext fun V ↦
      ConcreteCategory.hom_ext _ _ fun y ↦ ?_))
    -- Unfold composition of sheaf morphisms, `homMk` and `↾` in `χ` and `τ`.
    change closureSection (liftSieve π ((π i).hom.app V y)) = topSection V.unop
    have htop : liftSieve π ((π i).hom.app V y) = ⊤ :=
      Sieve.id_mem_iff_eq_top.1 ⟨i, by rw [Presheaf.imageSieve_app]; trivial⟩
    exact (closureSection_eq_topSection_iff _).2 (htop ▸ J.top_mem _)
  have hx := congrArg (fun φ : F ⟶ Sheaf.Ω J ↦ φ.hom.app (op U) x) key
  -- Unfold `homMk` and `↾` in the values of `χ` and `τ` at `x`.
  change closureSection (liftSieve π x) = topSection U at hx
  exact (closureSection_eq_topSection_iff _).1 hx

/-- A family of morphisms of sheaves of sets is effective epimorphic if and only if it is jointly
epimorphic. -/
theorem effectiveEpiFamily_iff_jointly_epi :
    EffectiveEpiFamily Y π ↔
      ∀ (W : Sheaf J (Type (max u v))) (m m' : F ⟶ W), (∀ i, π i ≫ m = π i ≫ m') → m = m' :=
  ⟨fun _ _ m m' hm ↦ EffectiveEpiFamily.hom_ext Y π m m' hm,
    fun h ↦ effectiveEpiFamily_of_exists_sieve (exists_sieve_of_jointly_epi h)⟩

/-- A family of morphisms of sheaves of sets is effective epimorphic if and only if every section
of the target lifts to the family on a covering sieve. -/
theorem effectiveEpiFamily_iff_exists_sieve :
    EffectiveEpiFamily Y π ↔
      ∀ (U : C) (x : F.obj.obj (op U)), ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
        ∃ i, Presheaf.imageSieve (π i).hom x f :=
  ⟨fun h ↦ exists_sieve_of_jointly_epi (effectiveEpiFamily_iff_jointly_epi.1 h),
    effectiveEpiFamily_of_exists_sieve⟩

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
