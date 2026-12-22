/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.FreeResolution
public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
public import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Cohomology on a site commutes with filtered colimits

Let `B` be a class of objects of a site, and let `Cov` be a collection of finite coverings of
objects of `B` by objects of `B`, whose nonempty finite fibre products exist and lie in `B`.
Suppose that every covering of an object of `B` is refined by a covering in `Cov`. Then for `U` in
`B` and every `n`, the functor `Hⁿ(U, -)` on abelian sheaves commutes with small filtered colimits.

The class `B` need not contain a terminal object. When it does, the cohomology of the site commutes
with small filtered colimits as well.

In degree zero, finiteness of the coverings lets the sections of a filtered colimit over `U` be
glued at one stage of the diagram. The positive degrees then follow from
`CategoryTheory.Abelian.Ext.isColimitOn_of_isResolved`, since a class of positive degree vanishes
on some covering in `Cov`, and the free abelian sheaf on `U` is resolved by the finite biproducts
of the free abelian sheaves on the fibre products of the members of that covering.

## Main definitions

* `TauCeti.CategoryTheory.IsFiniteCechBasis`: the conditions on `B` and `Cov`.

## Main results

* `TauCeti.CategoryTheory.IsFiniteCechBasis.preservesColimitsOfShape_cohomologyPresheafFunctor`:
  `Hⁿ(U, -)` preserves small filtered colimits for `U` in `B`.
* `TauCeti.CategoryTheory.IsFiniteCechBasis.isIso_colimit_post_cohomologyPresheafFunctor`: the
  comparison map `colim Hⁿ(U, K_i) ⟶ Hⁿ(U, colim K_i)` is an isomorphism.
* `TauCeti.CategoryTheory.IsFiniteCechBasis.preservesColimitsOfShape_functorH`: the same for the
  cohomology of the site, when it has a terminal object in `B`.

## References

* [Stacks: Tag 0739](https://stacks.math.columbia.edu/tag/0739), in the section with
  [Tag 0737](https://stacks.math.columbia.edu/tag/0737).
-/

public section

noncomputable section

universe v u

open CategoryTheory Limits Opposite Abelian

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- A class `B` of objects of a site and a collection `Cov` of finite coverings of objects of `B`,
such that the nonempty finite fibre products of members of a covering in `Cov` exist and lie in
`B`, and every covering of an object of `B` is refined by a covering in `Cov`. -/
structure IsFiniteCechBasis (J : GrothendieckTopology C) (B : ObjectProperty C)
    (Cov : ∀ U : C, Set (PreZeroHypercover.{v} U)) : Prop where
  /-- The coverings in `Cov` are finite. -/
  finite {U : C} {E : PreZeroHypercover.{v} U} (hE : E ∈ Cov U) : Finite E.I₀
  /-- The families in `Cov` are coverings. -/
  sieve₀_mem {U : C} {E : PreZeroHypercover.{v} U} (hE : E ∈ Cov U) : E.sieve₀ ∈ J U
  /-- The targets of the coverings in `Cov` lie in `B`. -/
  target_mem {U : C} {E : PreZeroHypercover.{v} U} (hE : E ∈ Cov U) : B U
  /-- The members of the coverings in `Cov` lie in `B`. -/
  X_mem {U : C} {E : PreZeroHypercover.{v} U} (hE : E ∈ Cov U) (i : E.I₀) : B (E.X i)
  /-- The nonempty finite fibre products of members of a covering in `Cov` exist. -/
  hasWidePullback {U : C} {E : PreZeroHypercover.{v} U} (hE : E ∈ Cov U) (n : ℕ)
    (a : Fin (n + 1) → E.I₀) : HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)
  /-- The nonempty finite fibre products of members of a covering in `Cov` lie in `B`. -/
  widePullback_mem {U : C} {E : PreZeroHypercover.{v} U} (hE : E ∈ Cov U) (n : ℕ)
    (a : Fin (n + 1) → E.I₀) [HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)] :
    B (widePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k))
  /-- Every covering of an object of `B` is refined by a covering in `Cov`. -/
  exists_sieve₀_le {U : C} (hU : B U) {S : Sieve U} (hS : S ∈ J U) :
    ∃ E ∈ Cov U, E.sieve₀ ≤ S

namespace IsFiniteCechBasis

variable {J : GrothendieckTopology C} {B : ObjectProperty C}
  {Cov : ∀ U : C, Set (PreZeroHypercover.{v} U)}
  {I : Type v} [SmallCategory I] [IsFiltered I]

section Sections

variable [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
  {K : I ⥤ Sheaf J AddCommGrpCat.{v}} {c : Cocone K}

omit [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}] in
/-- Two sections of an abelian sheaf which agree on the members of a covering family are equal. -/
private lemma eq_of_sieve₀ {F : Sheaf J AddCommGrpCat.{v}} {U : C} {E : PreZeroHypercover.{v} U}
    (hE : E.sieve₀ ∈ J U) {s t : F.obj.obj (op U)}
    (h : ∀ i, F.obj.map (E.f i).op s = F.obj.map (E.f i).op t) : s = t := by
  have hF : Presieve.IsSheaf J (F.obj ⋙ forget AddCommGrpCat.{v}) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      ((sheafCompose J (forget AddCommGrpCat.{v})).obj F).property
  refine (hF _ hE).isSeparatedFor.ext fun W f hf ↦ ?_
  obtain ⟨_, r, _, ⟨i⟩, rfl⟩ := hf
  change F.obj.map (r ≫ E.f i).op s = F.obj.map (r ≫ E.f i).op t
  rw [op_comp, F.obj.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h i]

omit [IsFiltered I] [HasSheafify J AddCommGrpCat.{v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}] in
private lemma ι_map {i j : I} (φ : i ⟶ j) {W : Cᵒᵖ} (s : (K.obj i).obj.obj W) :
    (c.ι.app j).hom.app W ((K.map φ).hom.app W s) = (c.ι.app i).hom.app W s := by
  rw [← c.w φ]
  rfl

/-- Locally, a section of a filtered colimit of sheaves comes from a member of the diagram, and a
section of a member which vanishes in the colimit vanishes at a later stage. -/
private lemma local_colimit (hc : IsColimit c) (U : C) :
    (∀ s : c.pt.obj.obj (op U), ∃ S ∈ J U, ∀ ⦃W : C⦄ (f : W ⟶ U), S f →
      ∃ (i : I) (t : (K.obj i).obj.obj (op W)),
        (c.ι.app i).hom.app (op W) t = c.pt.obj.map f.op s) ∧
    ∀ (i : I) (t : (K.obj i).obj.obj (op U)), (c.ι.app i).hom.app (op U) t = 0 →
      ∃ S ∈ J U, ∀ ⦃W : C⦄ (f : W ⟶ U), S f →
        ∃ (j : I) (φ : i ⟶ j), (K.map φ).hom.app (op W) ((K.obj i).obj.map f.op t) = 0 := by
  let E := colimit.cocone (K ⋙ sheafToPresheaf J AddCommGrpCat.{v})
  have hE := colimit.isColimit (K ⋙ sheafToPresheaf J AddCommGrpCat.{v})
  let e : (Sheaf.sheafifyCocone E).pt ≅ c.pt :=
    (Sheaf.isColimitSheafifyCocone E hE).coconePointUniqueUpToIso hc
  let u : sheafify J E.pt ⟶ c.pt.obj := e.hom.hom
  have : IsIso u := inferInstanceAs (IsIso ((sheafToPresheaf J _).map e.hom))
  let q : E.pt ⟶ c.pt.obj := toSheafify J E.pt ≫ u
  have hq (i : I) : E.ι.app i ≫ q = (c.ι.app i).hom := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ u) (Sheaf.sheafifyCocone_ι_app_val E i).symm).trans ?_
    exact congrArg (fun f ↦ f.hom) (IsColimit.comp_coconePointUniqueUpToIso_hom
      (Sheaf.isColimitSheafifyCocone E hE) hc i)
  obtain ⟨_, _⟩ := (J.W_iff_isLocallyBijective q).1
    (J.W.comp_mem _ _ (J.W_toSheafify E.pt) (MorphismProperty.of_isIso J.W u))
  -- Sections of the presheaf colimit are elements of the colimit of the groups of sections.
  have hW (W : C) := isColimitOfPreserves (forget AddCommGrpCat.{v})
    (isColimitOfPreserves ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op W)) hE)
  have hq' (i : I) {W : C} (t : (K.obj i).obj.obj (op W)) :
      q.app (op W) ((E.ι.app i).app (op W) t) = (c.ι.app i).hom.app (op W) t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (hq i) (op W)) t
  refine ⟨fun s ↦ ⟨_, Presheaf.imageSieve_mem J q s, fun W f ⟨r, hr⟩ ↦ ?_⟩, fun i t ht ↦
    ⟨_, Presheaf.equalizerSieve_mem J q ((E.ι.app i).app (op U) t) 0 (by
      rw [hq', ht, map_zero]), fun W f hf ↦ ?_⟩⟩
  · obtain ⟨i, t, rfl⟩ := Types.jointly_surjective_of_isColimit (hW W) r
    exact ⟨i, t, (hq' i t).symm.trans hr⟩
  · have h₀ : (E.ι.app i).app (op W) ((K.obj i).obj.map f.op t) =
        (E.ι.app i).app (op W) 0 := by
      rw [map_zero]
      refine (ConcreteCategory.congr_hom ((E.ι.app i).naturality f.op) t).trans ?_
      exact Eq.trans hf (map_zero ((E.pt.map f.op).hom))
    obtain ⟨j, φ, hφ⟩ := (Types.FilteredColimit.isColimit_eq_iff' (hW W)
      ((K.obj i).obj.map f.op t) 0).1 h₀
    exact ⟨j, φ, hφ.trans (map_zero ((K.map φ).hom.app (op W)).hom)⟩

/-- Over an object of `B`, a section of a member of a filtered diagram which vanishes in the
colimit vanishes at a later stage. -/
private lemma exists_map_app_eq_zero (h : IsFiniteCechBasis J B Cov) (hc : IsColimit c) {U : C}
    (hU : B U) (i : I) (t : (K.obj i).obj.obj (op U)) (ht : (c.ι.app i).hom.app (op U) t = 0) :
    ∃ (j : I) (φ : i ⟶ j), (K.map φ).hom.app (op U) t = 0 := by
  obtain ⟨S, hS, H⟩ := (local_colimit hc U).2 i t ht
  obtain ⟨E, hE, hES⟩ := h.exists_sieve₀_le hU hS
  have := h.finite hE
  have := Fintype.ofFinite E.I₀
  choose k φ hφ using fun a ↦ H (E.f a) (hES _ (E.sieve₀_f a))
  obtain ⟨m, ψ, θ, hθ⟩ := IsFiltered.wideSpan φ
  refine ⟨m, ψ, eq_of_sieve₀ (h.sieve₀_mem hE) fun a ↦ ?_⟩
  have h₁ := ConcreteCategory.congr_hom ((K.map ψ).hom.naturality (E.f a).op) t
  refine h₁.symm.trans ?_
  rw [map_zero, ← hθ a, K.map_comp]
  exact (congrArg ((K.map (θ a)).hom.app (op (E.X a))) (hφ a)).trans (map_zero _)

/-- Let `t` and `t'` be sections of a member of a filtered diagram over two members of a covering
in `Cov`. If their images in the colimit are restrictions of one section, then at a later stage `t`
and `t'` agree on every object over both members of the covering. -/
private lemma exists_restrict_eq (h : IsFiniteCechBasis J B Cov) (hc : IsColimit c) {U : C}
    {E : PreZeroHypercover.{v} U} (hE : E ∈ Cov U) (s : c.pt.obj.obj (op U)) {k : I} {a b : E.I₀}
    (t : (K.obj k).obj.obj (op (E.X a))) (t' : (K.obj k).obj.obj (op (E.X b)))
    (ht : (c.ι.app k).hom.app _ t = c.pt.obj.map (E.f a).op s)
    (ht' : (c.ι.app k).hom.app _ t' = c.pt.obj.map (E.f b).op s) :
    ∃ (j : I) (ψ : k ⟶ j), ∀ ⦃Z : C⦄ (g : Z ⟶ E.X a) (g' : Z ⟶ E.X b), g ≫ E.f a = g' ≫ E.f b →
      (K.obj j).obj.map g.op ((K.map ψ).hom.app _ t) =
        (K.obj j).obj.map g'.op ((K.map ψ).hom.app _ t') := by
  have := h.hasWidePullback hE 1 ![a, b]
  let P : C := widePullback U (fun j ↦ E.X (![a, b] j)) fun j ↦ E.f (![a, b] j)
  let p : P ⟶ E.X a := WidePullback.π (fun j ↦ E.f (![a, b] j)) 0
  let p' : P ⟶ E.X b := WidePullback.π (fun j ↦ E.f (![a, b] j)) 1
  have hp : p ≫ E.f a = p' ≫ E.f b :=
    (WidePullback.π_arrow (fun j ↦ E.f (![a, b] j)) 0).trans
      (WidePullback.π_arrow (fun j ↦ E.f (![a, b] j)) 1).symm
  -- The difference of the restrictions to the fibre product vanishes in the colimit.
  have hzero : (c.ι.app k).hom.app _ ((K.obj k).obj.map p.op t - (K.obj k).obj.map p'.op t') =
      0 := by
    have h₁ := ConcreteCategory.congr_hom ((c.ι.app k).hom.naturality p.op) t
    have h₂ := ConcreteCategory.congr_hom ((c.ι.app k).hom.naturality p'.op) t'
    rw [map_sub, sub_eq_zero]
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    refine (congrArg (c.pt.obj.map p.op) ht).trans (Eq.trans ?_
      (congrArg (c.pt.obj.map p'.op) ht').symm)
    have h₃ := ConcreteCategory.congr_hom (congrArg (fun f ↦ c.pt.obj.map f.op) hp) s
    simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using h₃
  obtain ⟨j, ψ, hψ⟩ := h.exists_map_app_eq_zero hc (h.widePullback_mem hE 1 ![a, b]) k _ hzero
  rw [map_sub, sub_eq_zero] at hψ
  have hψ' : (K.obj j).obj.map p.op ((K.map ψ).hom.app _ t) =
      (K.obj j).obj.map p'.op ((K.map ψ).hom.app _ t') :=
    (ConcreteCategory.congr_hom ((K.map ψ).hom.naturality p.op) t).symm.trans
      (hψ.trans (ConcreteCategory.congr_hom ((K.map ψ).hom.naturality p'.op) t'))
  refine ⟨j, ψ, fun Z g g' hg ↦ ?_⟩
  let l : Z ⟶ P := WidePullback.lift (g ≫ E.f a) (Fin.cons g (Fin.cons g' finZeroElim))
    (by intro j; fin_cases j; exacts [rfl, hg.symm])
  have hl : l ≫ p = g := WidePullback.lift_π _ _ _ _ 0
  have hl' : l ≫ p' = g' := WidePullback.lift_π _ _ _ _ 1
  rw [← hl, ← hl', op_comp, op_comp, Functor.map_comp, Functor.map_comp]
  exact congrArg ((K.obj j).obj.map l.op) hψ'

/-- Over an object of `B`, a section of a filtered colimit of sheaves comes from a member of the
diagram. -/
private lemma exists_ι_app_eq (h : IsFiniteCechBasis J B Cov) (hc : IsColimit c) {U : C}
    (hU : B U) (s : c.pt.obj.obj (op U)) :
    ∃ (i : I) (t : (K.obj i).obj.obj (op U)), (c.ι.app i).hom.app (op U) t = s := by
  classical
  obtain ⟨S, hS, H⟩ := (local_colimit hc U).1 s
  obtain ⟨E, hE, hES⟩ := h.exists_sieve₀_le hU hS
  have := h.finite hE
  have := Fintype.ofFinite E.I₀
  -- Lift the restrictions of `s` to the members of a finite covering, at a common stage `k`.
  choose i t ht using fun a ↦ H (E.f a) (hES _ (E.sieve₀_f a))
  obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists (Finset.univ.image i)
  let φ (a : E.I₀) : i a ⟶ k := (hk (Finset.mem_image_of_mem i (Finset.mem_univ a))).some
  let t' (a : E.I₀) : (K.obj k).obj.obj (op (E.X a)) := (K.map (φ a)).hom.app _ (t a)
  have ht' (a : E.I₀) : (c.ι.app k).hom.app _ (t' a) = c.pt.obj.map (E.f a).op s :=
    (ι_map (φ a) (t a)).trans (ht a)
  -- At a later stage `m`, the lifts agree on overlaps, so they glue.
  choose j ψ hψ using fun a : E.I₀ × E.I₀ ↦
    h.exists_restrict_eq hc hE s (t' a.1) (t' a.2) (ht' a.1) (ht' a.2)
  obtain ⟨m, χ, θ, hθ⟩ := IsFiltered.wideSpan ψ
  have hF : Presieve.IsSheaf J ((K.obj m).obj ⋙ forget AddCommGrpCat.{v}) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      ((sheafCompose J (forget AddCommGrpCat.{v})).obj (K.obj m)).property
  obtain ⟨r, hr, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1
    ((Presieve.isSheafFor_iff_generate _).2 (hF _ (h.sieve₀_mem hE)))
    (fun a ↦ (K.map χ).hom.app _ (t' a)) (by
      intro a b Z g g' hg
      have h₁ := congrArg ((K.map (θ (a, b))).hom.app _) (hψ (a, b) g g' hg)
      have h₂ := ConcreteCategory.congr_hom ((K.map (θ (a, b))).hom.naturality g.op)
        ((K.map (ψ (a, b))).hom.app _ (t' a))
      have h₃ := ConcreteCategory.congr_hom ((K.map (θ (a, b))).hom.naturality g'.op)
        ((K.map (ψ (a, b))).hom.app _ (t' b))
      rw [← hθ (a, b), K.map_comp]
      exact h₂.symm.trans (h₁.trans h₃))
  refine ⟨m, r, eq_of_sieve₀ (h.sieve₀_mem hE) fun a ↦ ?_⟩
  have h₁ := ConcreteCategory.congr_hom ((c.ι.app m).hom.naturality (E.f a).op) r
  refine h₁.symm.trans ((congrArg ((c.ι.app m).hom.app _) (hr a)).trans ?_)
  exact (ι_map χ (t' a)).trans (ht' a)

end Sections

section Cohomology

variable [HasSheafify J AddCommGrpCat.{v}] [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]

/-- The free abelian sheaves on the objects of `B`. -/
private def freeSheaves (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}]
    (B : ObjectProperty C) : ObjectProperty (Sheaf J AddCommGrpCat.{v}) := fun M ↦
  ∃ U, B U ∧ (freeYonedaSheafFunctor J).obj U = M

/-- The finite biproducts of free abelian sheaves on objects of `B`. -/
private def finiteFreeSheaves (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}]
    (B : ObjectProperty C) : ObjectProperty (Sheaf J AddCommGrpCat.{v}) := fun M ↦
  ∃ (κ : Type v) (_ : Finite κ) (Y : κ → Sheaf J AddCommGrpCat.{v}) (b : Bicone Y),
    Nonempty b.IsBilimit ∧ (∀ k, freeSheaves J B (Y k)) ∧ b.pt = M

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
/-- The terms of the free complex of a covering in `Cov` are finite biproducts of free abelian
sheaves on objects of `B`. -/
private lemma finiteFreeSheaves_cechFreeSheaf (h : IsFiniteCechBasis J B Cov) {U : C}
    {E : PreZeroHypercover.{v} U} (hE : E ∈ Cov U) (n : ℕ) :
    finiteFreeSheaves J B (cechFreeSheaf E J (n + 1)) := by
  have := h.finite hE
  have := h.hasWidePullback hE n
  exact ⟨_, inferInstance, _, cechFreeSheafBicone E J, ⟨isBilimitCechFreeSheafBicone E J⟩,
    fun a ↦ ⟨_, h.widePullback_mem hE n a, rfl⟩, rfl⟩

/-- A class of positive degree on an object of `B` is killed by the free resolution of a covering
in `Cov`. -/
private lemma exists_shortExact_comp_eq_zero [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{v})] (h : IsFiniteCechBasis J B Cov) {U : C}
    (hU : B U) (n : ℕ) (F : Sheaf J AddCommGrpCat.{v})
    (x : Ext ((freeYonedaSheafFunctor J).obj U) F (n + 1)) :
    ∃ (N X : Sheaf J AddCommGrpCat.{v}) (f : N ⟶ X) (g : X ⟶ (freeYonedaSheafFunctor J).obj U)
      (w : f ≫ g = 0), (finiteFreeSheaves J B).IsResolved N ∧ finiteFreeSheaves J B X ∧
        (ShortComplex.mk f g w).ShortExact ∧ (Ext.mk₀ g).comp x (zero_add (n + 1)) = 0 := by
  -- The class vanishes on a covering sieve, so on the members of a covering `E` in `Cov`.
  obtain ⟨E, hE, hES⟩ := h.exists_sieve₀_le hU
    ((InjectiveResolution.of F).cohomologyPresheaf_equalizerSieve_zero_mem n (U := op U) x)
  have := h.finite hE
  have := h.hasWidePullback hE 0
  obtain ⟨N, f, w, hN, hS⟩ := exists_shortExact_cechFreeSheafπ E J (h.sieve₀_mem hE)
    (h.finiteFreeSheaves_cechFreeSheaf hE)
  refine ⟨N, _, f, _, w, hN, h.finiteFreeSheaves_cechFreeSheaf hE 0, hS, ?_⟩
  have := Fintype.ofFinite (Fin 1 → E.I₀)
  apply (Ext.biproductAddEquiv (isBilimitCechFreeSheafBicone E J (n := 1)) F (n + 1)).injective
  refine Eq.trans ?_ (map_zero _).symm
  ext1 a
  refine (Ext.mk₀_comp_mk₀_assoc _ _ _).trans ?_
  refine (congrArg (fun g ↦ (Ext.mk₀ g).comp x (zero_add (n + 1)))
    (cechFreeSheafBicone_ι_comp_cechFreeSheafπ E J a)).trans ?_
  have hbase : E.sieve₀ (WidePullback.base fun k ↦ E.f (a k)) := by
    rw [← WidePullback.π_arrow (fun k ↦ E.f (a k)) 0]
    exact E.sieve₀.downward_closed (E.sieve₀_f _) _
  exact Eq.trans (hES _ hbase) (map_zero ((F.cohomologyPresheaf (n + 1)).map _).hom)

variable {K : I ⥤ Sheaf J AddCommGrpCat.{v}} {c : Cocone K}
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- In degree zero, `Ext` out of the free abelian sheaf on an object of `B` sends a colimit cocone
to a colimit cocone. -/
private lemma isColimitOn_zero (h : IsFiniteCechBasis J B Cov) (hc : IsColimit c) {U : C}
    (hU : B U) :
    Ext.IsColimitOn c ((freeYonedaSheafFunctor J).obj U) 0 where
  surj x := by
    obtain ⟨i, t, ht⟩ := h.exists_ι_app_eq hc hU
      (freeYonedaSheafSectionsEquiv J U c.pt (Ext.addEquiv₀ x))
    refine ⟨i, Ext.mk₀ ((freeYonedaSheafSectionsEquiv J U _).symm t), ?_⟩
    rw [Ext.mk₀_comp_mk₀, ← Ext.mk₀_addEquiv₀_apply x]
    congr 1
    apply (freeYonedaSheafSectionsEquiv J U c.pt).injective
    refine (freeYonedaSheafSectionsEquiv_naturality_right J _ _).trans ?_
    rw [AddEquiv.apply_symm_apply, ht]
  inj i y hy := by
    obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective y
    rw [Ext.addEquiv₀_symm_apply, Ext.mk₀_comp_mk₀] at hy
    have hf : f ≫ c.ι.app i = 0 := by
      simpa using congrArg Ext.addEquiv₀ hy
    obtain ⟨j, φ, hφ⟩ := h.exists_map_app_eq_zero hc hU i (freeYonedaSheafSectionsEquiv J U _ f)
      ((freeYonedaSheafSectionsEquiv_naturality_right J _ _).symm.trans
        ((congrArg _ hf).trans (map_zero _)))
    refine ⟨j, φ, ?_⟩
    rw [Ext.addEquiv₀_symm_apply, Ext.mk₀_comp_mk₀]
    have : f ≫ K.map φ = 0 := (freeYonedaSheafSectionsEquiv J U _).injective (by
      rw [freeYonedaSheafSectionsEquiv_naturality_right, hφ, map_zero])
    rw [this, Ext.mk₀_zero]

variable [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]

/-- For `U` in `B` and a filtered colimit cocone `c` of abelian sheaves, `Hⁿ(U, c.pt)` is the
colimit of the groups `Hⁿ(U, K_i)`, in elementwise form. -/
theorem isColimitOn_freeYonedaSheaf (h : IsFiniteCechBasis J B Cov) (hc : IsColimit c) {U : C}
    (hU : B U) (n : ℕ) : Ext.IsColimitOn c ((freeYonedaSheafFunctor J).obj U) n := by
  refine Ext.isColimitOn_of_isResolved (G := freeSheaves J B) (P := finiteFreeSheaves J B)
    (fun _ hX ↦ hX) ?_ ?_ n ?_
  · rintro _ ⟨V, hV, rfl⟩
    exact h.isColimitOn_zero hc hV
  · rintro _ ⟨V, hV, rfl⟩ n F x
    exact h.exists_shortExact_comp_eq_zero hV n F x
  · obtain ⟨N, X, f, g, w, hN, hX, hS, -⟩ := h.exists_shortExact_comp_eq_zero hU 0
      ((freeYonedaSheafFunctor J).obj U) 0
    exact .of_shortExact hS hN hX

/-- **Cohomology commutes with filtered colimits.** Let `B` be a class of objects of a site and
`Cov` a collection of finite coverings of objects of `B`, whose nonempty finite fibre products
exist and lie in `B`, and which refine every covering of an object of `B`. Then for `U` in `B` and
every `n`, the functor `Hⁿ(U, -)` on abelian sheaves preserves small filtered colimits. -/
theorem preservesColimitsOfShape_cohomologyPresheafFunctor (h : IsFiniteCechBasis J B Cov) {U : C}
    (hU : B U) (n : ℕ) (I : Type v) [SmallCategory I] [IsFiltered I] :
    PreservesColimitsOfShape I (Sheaf.cohomologyPresheafFunctor J n ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U)) where
  preservesColimit := ⟨fun hc ↦
    ⟨haveI : ReflectsColimitsOfShape I (forget AddCommGrpCat.{v}) :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    (h.isColimitOn_freeYonedaSheaf hc hU n).isColimit⟩⟩

/-- For `U` in `B` and a small filtered diagram `K` of abelian sheaves, the comparison map
`colim Hⁿ(U, K_i) ⟶ Hⁿ(U, colim K_i)` is an isomorphism, the colimit on the right being taken in
abelian sheaves. -/
theorem isIso_colimit_post_cohomologyPresheafFunctor (h : IsFiniteCechBasis J B Cov) {U : C}
    (hU : B U) (n : ℕ) (K : I ⥤ Sheaf J AddCommGrpCat.{v}) :
    IsIso (colimit.post K (Sheaf.cohomologyPresheafFunctor J n ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U))) := by
  have := h.preservesColimitsOfShape_cohomologyPresheafFunctor hU n I
  infer_instance

/-- **Global cohomology commutes with filtered colimits** when the site has a terminal object in
`B`. -/
theorem preservesColimitsOfShape_functorH (h : IsFiniteCechBasis J B Cov) {T : C}
    (hT : IsTerminal T) (hTB : B T) (n : ℕ) (I : Type v) [SmallCategory I] [IsFiltered I] :
    PreservesColimitsOfShape I (Sheaf.functorH J n : Sheaf J AddCommGrpCat.{v} ⥤ _) :=
  have := h.preservesColimitsOfShape_cohomologyPresheafFunctor hTB n I
  preservesColimitsOfShape_of_natIso (Sheaf.cohomologyPresheafEvaluationIsoFunctorH n hT)

end Cohomology

end IsFiniteCechBasis

end TauCeti.CategoryTheory
