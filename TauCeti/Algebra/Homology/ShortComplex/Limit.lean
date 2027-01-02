/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Homology and exact limits

This file proves that homology of short complexes, and hence homology of homological complexes,
commutes with limits of every shape whose limits are exact. Consequently a limit of
quasi-isomorphisms is a quasi-isomorphism when limits of that shape are exact.

## Main results

* `TauCeti.shortComplexCyclesFunctor_preservesLimitsOfShape`: cycles of short complexes preserve
  all existing limits, exact or not.
* `TauCeti.preservesLimit_shortComplexHomologyFunctor`: homology of short complexes preserves the
  limit of a single diagram when `lim` preserves the homology of the associated short complex of
  diagrams, even if limits of that shape are not exact.
* `TauCeti.shortComplexHomologyFunctor_preservesLimitsOfShape`: homology of short complexes
  preserves limits of any exact shape.
* `TauCeti.homologicalComplexShortComplexFunctor_preservesLimitsOfShape`: the short complex
  associated to a homological complex preserves all existing limits.
* `TauCeti.homologicalComplexHomologyFunctor_preservesLimitsOfShape`: homology of homological
  complexes preserves limits of any exact shape.
* `CategoryTheory.ShortComplex.Exact.isLimitMapCone` and
  `CategoryTheory.ShortComplex.ShortExact.isLimitMapCone`: for an exact sequence of functors
  `0 ⟶ S₁ ⟶ S₂ ⟶ S₃`, if `S₂` and `S₃` send a cone to limit cones, so does `S₁`;
  if `S₂ ⟶ S₃` is an epimorphism, the same holds for `S₃`, given `S₁` and `S₂`, when the map from
  `S₂` of the vertex to the limit of the values of `S₃` is an epimorphism.
* `TauCeti.quasiIso_limMap`: a limit of quasi-isomorphisms of homological complexes is a
  quasi-isomorphism when limits of that shape are exact.
* `TauCeti.quasiIso_pi_map`: a product of quasi-isomorphisms of homological complexes is a
  quasi-isomorphism when products of that shape are exact.

## Implementation notes

A diagram `F : J ⥤ ShortComplex C` corresponds under `ShortComplex.functorEquivalence` to a short
complex `S` of diagrams. The limiting cone used here is the image of `S` under
`lim : (J ⥤ C) ⥤ C`, with legs assembled from the counit of that equivalence. Working with the
counit rather than with the definitional identification of this cone with `ShortComplex.limitCone`
keeps every intermediate statement well typed for `rw` and `simp`: in a general category, unlike in
a concrete one, neither the unit laws nor associativity hold definitionally, so the composites
appearing here cannot be manipulated by `rfl` alone.

If `lim` preserves the homology of `S`, for instance because `J`-shaped limits are exact, this
identifies the homology of this cone with the chosen limit of the pointwise homology diagram.

## Sources

This file is the exact-limit dual of `TauCeti/Algebra/Homology/ShortComplex/Colimit`, and follows
that file's exact-colimit construction step for step. The formal inputs are Joël Riou's short
complex API in Mathlib — `ShortComplex.functorEquivalence` in
`Mathlib/Algebra/Homology/ShortComplex/FunctorEquivalence`, `ShortComplex.isLimitOfIsLimitπ` in
`Mathlib/Algebra/Homology/ShortComplex/Limits`, `ShortComplex.mapHomologyIso` and
`NatTrans.app_homology` in `Mathlib/Algebra/Homology/ShortComplex/PreservesHomology` and
`Mathlib/Algebra/Homology/ShortComplex/HomologicalComplex` — together with the exactness class
`HasExactLimitsOfShape` of Dagur Asgeirsson, Isaac Hernando, Coleton Kotch and Adam Topaz in
`Mathlib/CategoryTheory/Abelian/GrothendieckAxioms/Basic`.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe u v w w'

variable {C : Type u} [Category.{v} C]

section

variable {J : Type w} [Category.{w'} J] [HasLimitsOfShape J C]

section HasZeroMorphisms

variable [HasZeroMorphisms C]

omit [HasLimitsOfShape J C] in
/-- Cycles of short complexes preserve all existing limits: a morphism `T ⟶ S.cycles` is the same as
a morphism to `S` with zero outer components from the short complex `T ⟶ T ⟶ T` of zero maps.
Neither exactness of the limits nor the existence of other limits of shape `J` is needed. -/
instance shortComplexCyclesFunctor_preservesLimitsOfShape [HasKernels C] [HasCokernels C] :
    PreservesLimitsOfShape J (ShortComplex.cyclesFunctor C) where
  preservesLimit {F} := ⟨fun {c} hc ↦
    let t (s : Cone (F ⋙ ShortComplex.cyclesFunctor C)) : Cone F :=
      { pt := .mk (0 : s.pt ⟶ s.pt) (0 : s.pt ⟶ s.pt) zero_comp
        π :=
          { app j := { τ₁ := 0, τ₂ := s.π.app j ≫ (F.obj j).iCycles, τ₃ := 0 }
            naturality i j f := by
              ext
              · simp
              · simp [← s.w f]
              · simp } }
    ⟨{  lift s := c.pt.liftCycles (hc.lift (t s)).τ₂ (by simp [(hc.lift (t s)).comm₂₃, t])
        fac s j := by
          rw [← cancel_mono (F.obj j).iCycles]
          have h := congrArg ShortComplex.Hom.τ₂ (hc.fac (t s) j)
          rw [ShortComplex.comp_τ₂] at h
          simpa using h
        uniq s m hm := by
          rw [← cancel_mono c.pt.iCycles, ShortComplex.liftCycles_i]
          let φ : (t s).pt ⟶ c.pt := { τ₁ := 0, τ₂ := m ≫ c.pt.iCycles, τ₃ := 0 }
          refine congrArg ShortComplex.Hom.τ₂ (hc.uniq (t s) φ fun j ↦ ?_)
          ext
          · simp [φ, t]
          · simp [φ, t, ← hm j]
          · simp [φ, t] }⟩⟩

private theorem lim_π_comp_mapNatTrans_evaluation
    (F : J ⥤ ShortComplex C) {X Y : J} (f : X ⟶ Y) :
    ((ShortComplex.functorEquivalence J C).inverse.obj F).mapNatTrans (lim.π X) ≫
        ((ShortComplex.functorEquivalence J C).inverse.obj F).mapNatTrans
          ((evaluation J C).map f) =
      ((ShortComplex.functorEquivalence J C).inverse.obj F).mapNatTrans (lim.π Y) := by
  ext <;>
    simp only [ShortComplex.comp_τ₁, ShortComplex.comp_τ₂, ShortComplex.comp_τ₃,
      ShortComplex.mapNatTrans_τ₁, ShortComplex.mapNatTrans_τ₂, ShortComplex.mapNatTrans_τ₃,
      evaluation_map_app, lim.π_app] <;>
    exact limit.w _ f

/-- The cone on `F : J ⥤ ShortComplex C` obtained by applying `lim` to the associated short
complex of diagrams. -/
private noncomputable def shortComplexLimCone (F : J ⥤ ShortComplex C) : Cone F where
  pt := ((ShortComplex.functorEquivalence J C).inverse.obj F).map lim
  π :=
    { app := fun j ↦
        ((ShortComplex.functorEquivalence J C).inverse.obj F).mapNatTrans (lim.π j) ≫
          (ShortComplex.diagramEvaluationIso F j).hom
      naturality := fun _ _ f ↦ by
        dsimp
        rw [Category.id_comp, Category.assoc,
          ← ShortComplex.diagramEvaluationIso_hom_naturality,
          ← Category.assoc]
        exact congrArg (· ≫ _) (lim_π_comp_mapNatTrans_evaluation F f).symm }

/-- The cone `shortComplexLimCone F` is limiting: each of its three components is the chosen limit
cone of the corresponding diagram in `C`, up to the identities contributed by the counit of
`ShortComplex.functorEquivalence`. -/
private noncomputable def isLimitShortComplexLimCone (F : J ⥤ ShortComplex C) :
    IsLimit (shortComplexLimCone F) :=
  ShortComplex.isLimitOfIsLimitπ _
    (IsLimit.ofIsoLimit (limit.isLimit (F ⋙ ShortComplex.π₁))
      (Cone.ext (Iso.refl _) fun _ ↦ by
        dsimp [shortComplexLimCone, ShortComplex.π₁]
        rw [ShortComplex.diagramEvaluationIso_hom_τ₁]
        exact (Category.comp_id _).symm.trans (Category.id_comp _).symm))
    (IsLimit.ofIsoLimit (limit.isLimit (F ⋙ ShortComplex.π₂))
      (Cone.ext (Iso.refl _) fun _ ↦ by
        dsimp [shortComplexLimCone, ShortComplex.π₂]
        rw [ShortComplex.diagramEvaluationIso_hom_τ₂]
        exact (Category.comp_id _).symm.trans (Category.id_comp _).symm))
    (IsLimit.ofIsoLimit (limit.isLimit (F ⋙ ShortComplex.π₃))
      (Cone.ext (Iso.refl _) fun _ ↦ by
        dsimp [shortComplexLimCone, ShortComplex.π₃]
        rw [ShortComplex.diagramEvaluationIso_hom_τ₃]
        exact (Category.comp_id _).symm.trans (Category.id_comp _).symm))

end HasZeroMorphisms

section PreservesHomologyOf

variable [Abelian C] (F : J ⥤ ShortComplex C)
  [(lim : (J ⥤ C) ⥤ C).PreservesLeftHomologyOf
    ((ShortComplex.functorEquivalence J C).inverse.obj F)]
  [(lim : (J ⥤ C) ⥤ C).PreservesRightHomologyOf
    ((ShortComplex.functorEquivalence J C).inverse.obj F)]

private theorem shortComplex_mapHomologyIso_limit (j : J) :
    (((ShortComplex.functorEquivalence J C).inverse.obj F).mapHomologyIso lim).inv ≫
        ShortComplex.homologyMap
          (((ShortComplex.functorEquivalence J C).inverse.obj F).mapNatTrans (lim.π j)) =
      limit.π ((ShortComplex.functorEquivalence J C).inverse.obj F).homology j ≫
        (((ShortComplex.functorEquivalence J C).inverse.obj F).mapHomologyIso
          ((evaluation J C).obj j)).inv := by
  -- Since `(lim.π j).app G = limit.π G j`, the projection on the right is the component of
  -- `NatTrans.app_homology (lim.π j)` on `(ShortComplex.functorEquivalence J C).inverse.obj F`.
  rw [Iso.eq_comp_inv, Category.assoc]
  exact (NatTrans.app_homology (lim.π j)
    ((ShortComplex.functorEquivalence J C).inverse.obj F)).symm

private theorem shortComplexHomologyLimit_compatibility (j : J) :
    limit.π ((ShortComplex.functorEquivalence J C).inverse.obj F).homology j ≫
        ((((ShortComplex.functorEquivalence J C).inverse.obj F).mapHomologyIso
             ((evaluation J C).obj j)).inv ≫
          ShortComplex.homologyMap (ShortComplex.diagramEvaluationIso F j).hom) =
      (((ShortComplex.functorEquivalence J C).inverse.obj F).mapHomologyIso lim).inv ≫
        ShortComplex.homologyMap
          (((ShortComplex.functorEquivalence J C).inverse.obj F).mapNatTrans (lim.π j) ≫
            (ShortComplex.diagramEvaluationIso F j).hom) := by
  rw [ShortComplex.homologyMap_comp, ← Category.assoc, ← Category.assoc,
    shortComplex_mapHomologyIso_limit]

/-- Homology of the limit cone `shortComplexLimCone F` is the chosen limit of the pointwise
homology diagram of `F`. -/
private noncomputable def shortComplexHomologyLimitConeIso :
    (Cone.postcompose (ShortComplex.homologyDiagramIso F).inv).obj
        (limit.cone ((ShortComplex.functorEquivalence J C).inverse.obj F).homology) ≅
      (ShortComplex.homologyFunctor C).mapCone (shortComplexLimCone F) :=
  Cone.ext (((ShortComplex.functorEquivalence J C).inverse.obj F).mapHomologyIso lim).symm
    (fun j ↦ by
      dsimp [shortComplexLimCone, ShortComplex.homologyFunctor]
      rw [ShortComplex.homologyDiagramIso_inv_app]
      exact shortComplexHomologyLimit_compatibility F j)

/-- Homology of short complexes preserves the limit of a diagram `F` as soon as
`lim : (J ⥤ C) ⥤ C` preserves the homology of the associated short complex of diagrams.
Limits of shape `J` need not be exact. -/
theorem preservesLimit_shortComplexHomologyFunctor :
    PreservesLimit F (ShortComplex.homologyFunctor C) :=
  preservesLimit_of_preserves_limit_cone
    (isLimitShortComplexLimCone F)
    ((IsLimit.equivOfNatIsoOfIso
      (ShortComplex.homologyDiagramIso F).symm
      (limit.cone ((ShortComplex.functorEquivalence J C).inverse.obj F).homology)
      ((ShortComplex.homologyFunctor C).mapCone (shortComplexLimCone F))
      (shortComplexHomologyLimitConeIso F)) (limit.isLimit _))

end PreservesHomologyOf

variable [Abelian C] [HasExactLimitsOfShape J C]

/-- Homology of short complexes preserves limits of any exact shape. -/
instance shortComplexHomologyFunctor_preservesLimitsOfShape :
    PreservesLimitsOfShape J (ShortComplex.homologyFunctor C) where
  preservesLimit {F} := preservesLimit_shortComplexHomologyFunctor F

variable {I D : Type*} [Category D] [HasZeroMorphisms D] [HasLimitsOfShape J D]
  (c : ComplexShape I) (q : I)

/-- Sending a homological complex to its short complex at one degree preserves all existing
limits. -/
instance homologicalComplexShortComplexFunctor_preservesLimitsOfShape :
    PreservesLimitsOfShape J
      (HomologicalComplex.shortComplexFunctor D c q) where
  preservesLimit {F} := by
    apply preservesLimit_of_preserves_limit_cone (limit.isLimit F)
    apply ShortComplex.isLimitOfIsLimitπ
    · exact isLimitOfPreserves (HomologicalComplex.eval D c (c.prev q))
        (limit.isLimit F)
    · exact isLimitOfPreserves (HomologicalComplex.eval D c q)
        (limit.isLimit F)
    · exact isLimitOfPreserves (HomologicalComplex.eval D c (c.next q))
        (limit.isLimit F)

/-- Homology in any degree of a homological complex preserves limits of any exact shape. -/
instance homologicalComplexHomologyFunctor_preservesLimitsOfShape :
    PreservesLimitsOfShape J
      (HomologicalComplex.homologyFunctor C c q) := by
  exact preservesLimitsOfShape_of_natIso
    (HomologicalComplex.homologyFunctorIso C c q).symm

variable {c}

/-- **Limits of quasi-isomorphisms.** If limits of shape `J` are exact, a morphism of `J`-shaped
diagrams of homological complexes which is a quasi-isomorphism at every index induces a
quasi-isomorphism on limits: homology commutes with these limits. -/
theorem quasiIso_limMap {F G : J ⥤ HomologicalComplex C c} (φ : F ⟶ G)
    (hφ : ∀ j, QuasiIso (φ.app j)) : QuasiIso (limMap φ) := by
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor C c q
  have (j : J) : IsIso ((CategoryTheory.Functor.whiskerRight φ H).app j) :=
    (quasiIsoAt_iff_isIso_homologyMap (φ.app j) q).mp ((hφ j).quasiIsoAt q)
  have : IsIso (CategoryTheory.Functor.whiskerRight φ H) := NatIso.isIso_of_isIso_app _
  have : IsIso (H.map (limMap φ) ≫ limit.post G H) := by
    rw [limit.map_post]
    infer_instance
  exact IsIso.of_isIso_comp_right (H.map (limMap φ)) (limit.post G H)

end

/-- **Products of quasi-isomorphisms.** If products indexed by `β` are exact, the product of a
family of quasi-isomorphisms of homological complexes is a quasi-isomorphism. -/
theorem quasiIso_pi_map [Abelian C] {I : Type*} {c : ComplexShape I}
    {β : Type w} [HasLimitsOfShape (Discrete β) C]
    [HasExactLimitsOfShape (Discrete β) C] {K L : β → HomologicalComplex C c}
    (φ : ∀ b, K b ⟶ L b) (hφ : ∀ b, QuasiIso (φ b)) : QuasiIso (Limits.Pi.map φ) :=
  quasiIso_limMap (F := Discrete.functor K) (G := Discrete.functor L)
    (Discrete.natTrans fun b ↦ φ b.as) fun b ↦ hφ b.as

end TauCeti

namespace CategoryTheory.ShortComplex

open Limits

variable {C J K : Type*} [Category* C] [Abelian C] [Category* J] [Category* K]

/-- **Kernels commute with limits.** Let `0 ⟶ S₁ ⟶ S₂ ⟶ S₃` be an exact sequence of
functors `K ⥤ C`. If `S₂` and `S₃` send a cone to limit cones, so does `S₁`. -/
noncomputable def Exact.isLimitMapCone {S : ShortComplex (K ⥤ C)}
    (hS : S.Exact) [Mono S.f]
    {H : J ⥤ K} {t : Cone H} (h₂ : IsLimit (S.X₂.mapCone t)) (h₃ : IsLimit (S.X₃.mapCone t)) :
    IsLimit (S.X₁.mapCone t) :=
  have hS' (k : K) : (S.map ((evaluation K C).obj k)).Exact := hS.map _
  have hf (k : K) : Mono (S.map ((evaluation K C).obj k)).f := inferInstanceAs (Mono (S.f.app k))
  let v (u : Cone (H ⋙ S.X₁)) : Cone (H ⋙ S.X₂) :=
    (Cone.postcompose (Functor.whiskerLeft H S.f)).obj u
  have hv (u) : h₂.lift (v u) ≫ S.g.app t.pt = 0 := h₃.hom_ext fun j ↦ by
    have h := h₂.fac (v u) j
    have hz := NatTrans.congr_app S.zero (H.obj j)
    dsimp [v] at h hz ⊢
    rw [Category.assoc, ← S.g.naturality, reassoc_of% h, hz, comp_zero, zero_comp]
  let l (u : Cone (H ⋙ S.X₁)) : u.pt ⟶ S.X₁.obj t.pt := (hS' t.pt).lift _ (hv u)
  have hl (u) : l u ≫ S.f.app t.pt = h₂.lift (v u) := (hS' t.pt).lift_f _ (hv u)
  { lift := l
    fac u j := (cancel_mono (S.f.app (H.obj j))).1 <| by
      have h := h₂.fac (v u) j
      dsimp [v] at h ⊢
      rw [Category.assoc, S.f.naturality, reassoc_of% hl u, h]
    uniq u m hm := (cancel_mono (S.f.app t.pt)).1 <| (h₂.uniq (v u) _ fun j ↦ by
      have h := hm j
      dsimp [v] at h ⊢
      rw [Category.assoc, ← S.f.naturality, reassoc_of% h]).trans (hl u).symm }

/-- **Cokernels that commute with limits.** Let `0 ⟶ S₁ ⟶ S₂ ⟶ S₃ ⟶ 0` be a short exact sequence of
functors `K ⥤ C` such that `S₁` and `S₂` send a cone `t` to limit cones. Then so does `S₃` if the
map from `S₂(t)` to a limit of the values of `S₃` is an epimorphism. -/
noncomputable def ShortExact.isLimitMapCone {S : ShortComplex (K ⥤ C)}
    (hS : S.ShortExact) {H : J ⥤ K} {t : Cone H} (h₁ : IsLimit (S.X₁.mapCone t))
    (h₂ : IsLimit (S.X₂.mapCone t)) {c : Cone (H ⋙ S.X₃)} (hc : IsLimit c)
    (hepi : Epi (S.g.app t.pt ≫ hc.lift (S.X₃.mapCone t))) : IsLimit (S.X₃.mapCone t) := by
  have := hS.mono_f
  have hSt (k : K) : (S.map ((evaluation K C).obj k)).ShortExact := hS.map_of_exact _
  let a (j : J) : S.X₂.obj t.pt ⟶ S.X₂.obj (H.obj j) := S.X₂.map (t.π.app j)
  let m : S.X₃.obj t.pt ⟶ c.pt := hc.lift (S.X₃.mapCone t)
  have hm (j : J) : (S.g.app t.pt ≫ m) ≫ c.π.app j = a j ≫ S.g.app (H.obj j) := by
    rw [Category.assoc, hc.fac]
    exact (S.g.naturality (t.π.app j)).symm
  -- a morphism to `S₂(t)` killed by the map to the limit lifts to `S₁(t)`
  have hlift {W : C} (y : W ⟶ S.X₂.obj t.pt) (hy : y ≫ S.g.app t.pt ≫ m = 0) :
      y ≫ S.g.app t.pt = 0 := by
    have hy' (j : J) : (y ≫ a j) ≫ S.g.app (H.obj j) = 0 := by
      rw [Category.assoc, ← hm, ← Category.assoc, hy, zero_comp]
    let l (j : J) : W ⟶ S.X₁.obj (H.obj j) :=
      have := (hSt (H.obj j)).mono_f
      (hSt (H.obj j)).exact.lift _ (hy' j)
    have hl (j : J) : l j ≫ S.f.app (H.obj j) = y ≫ a j :=
      have := (hSt (H.obj j)).mono_f
      (hSt (H.obj j)).exact.lift_f _ (hy' j)
    let v : Cone (H ⋙ S.X₁) :=
      { pt := W
        π :=
          { app := l
            naturality i j f := (cancel_mono (S.f.app (H.obj j))).1 <| by
              have hw : a i ≫ S.X₂.map (H.map f) = a j := by
                rw [← Functor.map_comp, t.w]
              dsimp
              rw [Category.id_comp, hl, Category.assoc, S.f.naturality, reassoc_of% hl i, hw] } }
    have hv : h₁.lift v ≫ S.f.app t.pt = y := h₂.hom_ext fun j ↦ by
      have h := h₁.fac v j
      dsimp [v] at h ⊢
      rw [Category.assoc, ← S.f.naturality, reassoc_of% h, hl]
    rw [← hv, Category.assoc, ← NatTrans.comp_app, S.zero, NatTrans.app_zero, comp_zero]
  have : Epi (S.g.app t.pt) := (hSt t.pt).epi_g
  have : Mono m := Preadditive.mono_of_cancel_zero _ fun {W} x hx ↦ by
    obtain ⟨W', e, he, y, hy⟩ := surjective_up_to_refinements_of_epi (S.g.app t.pt) x
    rw [← cancel_epi e, hy, comp_zero]
    exact hlift y (by rw [← reassoc_of% hy, hx, comp_zero])
  have : Epi m := epi_of_epi (S.g.app t.pt) m
  have : IsIso m := isIso_of_mono_of_epi m
  exact hc.ofIsoLimit (Cone.ext (asIso m) fun j ↦ (hc.fac _ j).symm).symm

end CategoryTheory.ShortComplex
