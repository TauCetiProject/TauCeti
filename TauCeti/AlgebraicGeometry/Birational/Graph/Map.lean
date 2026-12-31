/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.Composition
public import TauCeti.AlgebraicGeometry.Birational.Graph.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Birational.Graph.Morphism
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Lift
import TauCeti.CategoryTheory.Comma.Over.OverClass

/-!
# Morphisms of graphs induced by morphisms of the factors

Let `f' : X' ⤏ Y'` and `f : X ⤏ Y` be rational maps, and `a : X' ⟶ X`, `b : Y' ⟶ Y` morphisms
with `a` dominant, such that `b ∘ f' = f ∘ a` as rational maps, in Mathlib's terms
`f'.compHom b = a.toRationalMap.comp f`. For `X'` reduced and preirreducible and `X` nonempty, as
the composite `f ∘ a` needs, the product
`a × b : X' × Y' ⟶ X × Y` maps the graph `Γ_{f'}` into the graph `Γ_f`
(`AlgebraicGeometry.Scheme.RationalMap.graphMap`), compatibly with the closed immersions and the
two projections. Indeed on a dense open `W` of the domain of the representative of `f'` the two
sides agree, so `(a × b) ∘ γ_{f'}` restricted to `W` factors through `γ_f`, and kernels can be
compared along the scheme-theoretically dominant inclusion of `W`
(`AlgebraicGeometry.Scheme.RationalMap.ker_graphLift_le_of_comp_eq`).

When `X` is reduced, `f` and `f'` are rational maps over a separated base `S` over which `Y` and
`Y'` are proper, the inclusions of their domains of definition are quasi-compact, and `a` is a
modification, the morphism `Γ_{f'} ⟶ Γ_f` is a modification, so proper, birational and
surjective: both first projections are modifications, and the first projection of `Γ_f` after
`Γ_{f'} ⟶ Γ_f` is the modification `a` after the first projection of `Γ_{f'}`. This applies to
the lift of a rational self-map to the normalization of a variety, through the normalization.

## Main definitions

* `AlgebraicGeometry.Scheme.RationalMap.graphMap`: the morphism `Γ_{f'} ⟶ Γ_f` induced by
  `a × b`.

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.graphMap_graphι`,
  `AlgebraicGeometry.Scheme.RationalMap.graphMap_graphFst` and
  `AlgebraicGeometry.Scheme.RationalMap.graphMap_graphSnd`: compatibility with the closed
  immersions into the products and with the projections.
* `AlgebraicGeometry.Scheme.RationalMap.isModification_graphMap` and
  `AlgebraicGeometry.Scheme.RationalMap.surjective_graphMap`: for a modification `a`, the morphism
  of graphs is a modification, hence surjective.
* `AlgebraicGeometry.Scheme.RationalMap.exists_hom_graph_of_toRationalMap_eq_comp`: morphisms
  `a : W ⟶ X` dominant and `b : W ⟶ Y` with `b = f ∘ a` factor through `Γ_f`.
* `AlgebraicGeometry.Scheme.RationalMap.exists_isDominant_hom_graph_of_toRationalMap_eq_comp`: over
  a field `K` with `Y` proper over `K`, the factorization is dominant and a morphism over `K`.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.Scheme

universe u

namespace RationalMap

variable {X Y X' Y' : Scheme.{u}} [IsReduced X'] [PreirreducibleSpace X'] [Nonempty X]
  {f' : X' ⤏ Y'} {f : X ⤏ Y} {a : X' ⟶ X} [IsDominant a] {b : Y' ⟶ Y}

/-- If `b ∘ f' = f ∘ a` as rational maps, with `X'` reduced and preirreducible and `a` dominant, the
image of `Γ_{f'}` under `a × b` lies in the graph `Γ_f`: the kernel of `γ_f` is contained in that
of `(a × b) ∘ (Γ_{f'} → X' × Y')`. -/
private theorem ker_graphLift_le_ker_graphι_comp_map (h : f'.compHom b = a.toRationalMap.comp f) :
    (graphLift f).ker ≤ (graphι f' ≫
      pullback.map _ _ _ _ a b (𝟙 _) (terminal.hom_ext _ _) (terminal.hom_ext _ _)).ker := by
  rw [Hom.ker_imageι_comp]
  set m := pullback.map (terminal.from X') (terminal.from Y') (terminal.from X) (terminal.from Y)
    a b (𝟙 _) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  -- the representatives of `b ∘ f'` and `f ∘ a` agree on a dense open `W`
  have hF : (f'.representative.compHom b).toRationalMap =
      (a.toPartialMap.comp f.representative).toRationalMap := by
    rw [← toRationalMap_comp, f.toRationalMap_representative, compHom_toRationalMap,
      f'.toRationalMap_representative]
    exact h
  obtain ⟨W, hW, hW', hWF, e⟩ := PartialMap.toRationalMap_eq_iff.mp hF
  rw [PartialMap.restrict_hom, PartialMap.restrict_hom, PartialMap.compHom_hom,
    ← PartialMap.compDomainRestrict_hom] at e
  -- the domain of `f'.representative.compHom b` is that of `f'.representative` by definition
  have hW'' : W ≤ f'.representative.domain := hW'
  have := Opens.isSchemeTheoreticallyDominant_homOfLE (fun x _ ↦ hW x) hW''
  have hfst : (graphLift f' ≫ m) ≫ pullback.fst _ _ =
      f'.representative.domain.ι ≫ a := by simp [m]
  have hsnd : (graphLift f' ≫ m) ≫ pullback.snd _ _ = f'.representative.hom ≫ b := by simp [m]
  refine ker_graphLift_le_of_comp_eq f (X'.homOfLE hW'') _
    (X'.homOfLE hWF ≫ PartialMap.compDomainRestrict a.toPartialMap f.representative) ?_ ?_
  · rw [hfst, Category.assoc, PartialMap.compDomainRestrict_ι, homOfLE_homOfLE_assoc]
    -- `a.toPartialMap` has domain `⊤` and morphism `X'.topIso.hom ≫ a` by definition, so both
    -- sides are `homOfLE_ι` up to unfolding, applied as terms
    exact (X'.homOfLE_ι_assoc hW'' a).trans (X'.homOfLE_ι_assoc _ a).symm
  · rw [hsnd]
    -- `e` is this identity, read through the same definitional equality of domains
    exact e.trans (Category.assoc _ _ _).symm

variable (f' f a b) in
/-- The morphism `Γ_{f'} ⟶ Γ_f` of graphs induced by `a × b : X' × Y' ⟶ X × Y`, when
`b ∘ f' = f ∘ a` as rational maps, `X'` is reduced and preirreducible and `a` is dominant. -/
def graphMap (h : f'.compHom b = a.toRationalMap.comp f) : graph f' ⟶ graph f :=
  IsClosedImmersion.lift (graphι f)
    (graphι f' ≫ pullback.map _ _ _ _ a b (𝟙 _) (terminal.hom_ext _ _) (terminal.hom_ext _ _))
    ((ker_graphι f).trans_le (ker_graphLift_le_ker_graphι_comp_map h))

/-- The morphism `Γ_{f'} ⟶ Γ_f` is the restriction of `a × b` to the graphs. -/
@[reassoc (attr := simp)]
theorem graphMap_graphι (h : f'.compHom b = a.toRationalMap.comp f) :
    graphMap f' f a b h ≫ graphι f =
      graphι f' ≫ pullback.map _ _ _ _ a b (𝟙 _) (terminal.hom_ext _ _) (terminal.hom_ext _ _) :=
  IsClosedImmersion.lift_fac _ _ _

/-- The morphism `Γ_{f'} ⟶ Γ_f` is compatible with the first projections and `a`. -/
@[reassoc (attr := simp)]
theorem graphMap_graphFst (h : f'.compHom b = a.toRationalMap.comp f) :
    graphMap f' f a b h ≫ graphFst f = graphFst f' ≫ a := by
  simp only [graphFst, graphClosureFst_def, graphMap_graphι_assoc, pullback.lift_fst]
  simp

/-- The morphism `Γ_{f'} ⟶ Γ_f` is compatible with the second projections and `b`. -/
@[reassoc (attr := simp)]
theorem graphMap_graphSnd (h : f'.compHom b = a.toRationalMap.comp f) :
    graphMap f' f a b h ≫ graphSnd f = graphSnd f' ≫ b := by
  simp only [graphSnd, graphClosureSnd_def, graphMap_graphι_assoc, pullback.lift_snd]
  simp

/-- **Schemes over the graph.** Let `a : W ⟶ X` and `b : W ⟶ Y` be morphisms with `a` dominant, `W`
reduced and preirreducible and `Y` separated. If `b = f ∘ a` as rational maps, then `(a, b)` factors
through the graph of `f`. -/
theorem exists_hom_graph_of_toRationalMap_eq_comp {W : Scheme.{u}} [IsReduced W]
    [PreirreducibleSpace W] [Y.IsSeparated] (f : X ⤏ Y) (a : W ⟶ X) [IsDominant a] (b : W ⟶ Y)
    (h : b.toRationalMap = a.toRationalMap.comp f) :
    ∃ e : W ⟶ graph f, e ≫ graphFst f = a ∧ e ≫ graphSnd f = b := by
  have h' : b.toRationalMap.compHom (𝟙 Y) = a.toRationalMap.comp f := by
    rw [← h]
    -- `b.toRationalMap` is by definition the class of `b.toPartialMap`
    exact (compHom_toRationalMap b.toPartialMap (𝟙 Y)).symm.trans
      (congrArg PartialMap.toRationalMap b.toPartialMap.compHom_id)
  -- the graph of `b` is isomorphic to `W`
  refine ⟨inv (graphFst b.toRationalMap) ≫ graphMap b.toRationalMap f a (𝟙 Y) h', ?_, ?_⟩
  · rw [Category.assoc, graphMap_graphFst, IsIso.inv_hom_id_assoc]
  · rw [Category.assoc, graphMap_graphSnd, Category.comp_id, Hom.graphSnd_toRationalMap,
      IsIso.inv_hom_id_assoc]

/-- **Models of the graph.** Let `f : X ⤏ Y` be a `K`-rational map with `X` reduced and nonempty,
`Y` proper over `K` and the inclusion of the domain of definition of `f` quasi-compact (for instance
`X` locally Noetherian). Let `q₁ : W ⟶ X` be a dominant morphism over `K` with `W` reduced and
preirreducible, and `q₂ : W ⟶ Y` a morphism with `q₂ = f ∘ q₁` as rational maps. Then `(q₁, q₂)`
factors through a dominant morphism `W ⟶ Γ_f` over `K`. -/
theorem exists_isDominant_hom_graph_of_toRationalMap_eq_comp (K : Type u) [Field K]
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))] [IsReduced X] [IsProper (Y ↘ Spec (.of K))]
    (f : X ⤏ Y) [f.IsOver (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))] [QuasiCompact f.domain.ι]
    {W : Scheme.{u}} [W.Over (Spec (.of K))] [IsReduced W] [PreirreducibleSpace W] (q₁ : W ⟶ X)
    [IsDominant q₁] [q₁.IsOver (Spec (.of K))] (q₂ : W ⟶ Y)
    (h : q₂.toRationalMap = q₁.toRationalMap.comp f) :
    letI := graphOver K f
    ∃ e : W ⟶ graph f, e ≫ graphFst f = q₁ ∧ e ≫ graphSnd f = q₂ ∧ IsDominant e ∧
      e.IsOver (Spec (.of K)) := by
  have : Y.IsSeparated := .of_isSeparated (Y ↘ Spec (.of K))
  let := graphOver K f
  have := isOver_graphFst_graphOver K f
  have := isModification_graphFst f (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  obtain ⟨e, rfl, rfl⟩ := exists_hom_graph_of_toRationalMap_eq_comp f q₁ q₂ h
  exact ⟨e, rfl, rfl, IsModification.isDominant_of_isDominant_comp (graphFst f) e,
    homIsOver_of_comp_eq (S := Spec (.of K)) (graphFst f) (f := e ≫ graphFst f) rfl⟩

variable {S : Scheme.{u}} (sX' : X' ⟶ S) (sY' : Y' ⟶ S) (sX : X ⟶ S) (sY : Y ⟶ S)
  [S.IsSeparated] [f'.IsOver sX' sY'] [f.IsOver sX sY] [IsProper sY'] [IsProper sY]
  [QuasiCompact f'.domain.ι] [QuasiCompact f.domain.ι] [IsReduced X] [IsModification a]

include sX' sY' sX sY in
/-- **The morphism of graphs along a modification is a modification.** Let `f'` and `f` be
rational maps over a separated base `S` over which `Y'` and `Y` are proper, with `X'` and `X`
reduced, `X'` preirreducible and the inclusions of the domains of definition quasi-compact. If
`b ∘ f' = f ∘ a` for a modification `a`, then `Γ_{f'} ⟶ Γ_f` is a modification: it is proper,
and an isomorphism over a dense open of `Γ_f` with dense preimage. -/
theorem isModification_graphMap (h : f'.compHom b = a.toRationalMap.comp f) :
    IsModification (graphMap f' f a b h) := by
  have := isModification_graphFst f' sX' sY'
  have := isModification_graphFst f sX sY
  have : IsModification (graphMap f' f a b h ≫ graphFst f) := by
    rw [graphMap_graphFst]
    infer_instance
  exact IsModification.of_comp _ (graphFst f)

include sX' sY' sX sY in
/-- **The morphism of graphs along a modification is surjective**, under the hypotheses of
`AlgebraicGeometry.Scheme.RationalMap.isModification_graphMap`: it is a dominant proper
morphism. -/
theorem surjective_graphMap (h : f'.compHom b = a.toRationalMap.comp f) :
    Surjective (graphMap f' f a b h) := by
  have := isModification_graphMap sX' sY' sX sY h
  exact surjective_of_isDominant_of_isClosed_range _ (Hom.isClosedMap _).isClosed_range

end RationalMap

end AlgebraicGeometry.Scheme
