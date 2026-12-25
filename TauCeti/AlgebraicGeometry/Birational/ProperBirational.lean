/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.Graph.Inverse
public import TauCeti.AlgebraicGeometry.Birational.Graph.Morphism
public import TauCeti.AlgebraicGeometry.Birational.PartialIso
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Proper birational maps

A partial isomorphism `φ : X ⤏ Y` of schemes (Mathlib's `AlgebraicGeometry.Scheme.PartialIso`, an
isomorphism `φ : U ≅ V` of dense opens) is a *proper birational map* when the closure `Γ_φ` of its
graph in `X × Y` is proper over both factors. Here `Γ_φ` is the scheme-theoretic image of the graph
`(ι_U, φ) : U → X × Y` of `φ` on its source, the graph closure
`TauCeti.AlgebraicGeometry.graphClosure` over the terminal scheme. For `X` reduced, `Γ_φ` is the
graph of the rational map of `φ` (`AlgebraicGeometry.Scheme.RationalMap.graph`), so the notion
depends only on that rational map: two partial isomorphisms of a reduced scheme agreeing on a dense
open are proper birational together. Weak factorization theorems factor proper birational maps
between regular schemes in characteristic zero into blow-ups and blow-downs along regular centres.

The exchange of factors identifies `Γ_φ` with `Γ_{φ⁻¹}`, so `φ` is proper birational exactly when
`φ.symm` is. For `Y` separated, the graph of a morphism to `Y` is closed, so a partial isomorphism
defined on all of `X` is proper birational exactly when it is proper as a morphism to `Y`. In
particular isomorphisms and the identity of a separated scheme are proper birational maps, while
the identity of a dense open `U ⊆ X`, viewed as a partial isomorphism from `U` to `X`, is proper
birational only when `U = X`: properness over both factors is not automatic, as the open immersion
of the affine line into the projective line shows. For `X` reduced and `Y` separated, the graph
of a morphism `f : X ⟶ Y` is isomorphic to `X` by its first projection, so a partial isomorphism
whose rational map is that of `f` is proper birational exactly when `f` is proper; in particular
modifications are proper birational maps. Finally, for `X` reduced and `Y` separated, and when
the inclusion of the domain of definition of `φ` is quasi-compact (for instance `X` locally
Noetherian), the first projection of the graph of a proper birational map is a modification, an
isomorphism over that domain; symmetrically for the second projection, with `X` and `Y` reduced,
`X` separated and the inclusion of the domain of definition of `φ⁻¹` quasi-compact.

Proper birational maps compose, as partial isomorphisms
(`AlgebraicGeometry.Scheme.PartialIso.trans`), in two situations. Both bound the graph closure
of the composite by a closed subscheme `C` of the product that is proper over both factors; no
reducedness, separatedness or Noetherian hypothesis is needed, since a scheme-theoretic image
lies in every closed subscheme through which the morphism factors
(`AlgebraicGeometry.Scheme.Hom.exists_isClosedImmersion_comp_eq_imageι`).

* *Over a separated base.* If `X` and `Y` are proper over a separated scheme `S`, every partial
  isomorphism over `S` is proper birational: its graph lies in the closed subscheme `X ×_S Y` of
  `X × Y`, which is proper over both factors as a base change of `Y → S` and of `X → S`.
  Composites of partial isomorphisms over `S` are over `S`
  (`AlgebraicGeometry.Scheme.PartialIso.IsOver.trans`), so this covers composites of proper
  birational maps between schemes proper over `S`.
* *When one factor is a morphism.* Let `ψ : Y ⤏ Z` be proper birational and `f : X ⟶ Y` proper. A
  partial isomorphism `χ : X ⤏ Z` that on its source is `ψ` after `f` is proper birational: its
  graph lies in the preimage `C = (X × Z) ×_{Y × Z} Γ_ψ`, that is `X ×_Y Γ_ψ`, of the graph
  closure `Γ_ψ` under `f × id`. This `C` is proper over `X` as a base change of `Γ_ψ → Y`, and over
  `Z` through the base change `C → Γ_ψ` of `f` followed by `Γ_ψ → Z`. So `φ.trans ψ` is proper
  birational when `φ` is a proper morphism `f` on its source, for instance the partial isomorphism
  `TauCeti.AlgebraicGeometry.IsModification.partialIso` of a modification, and, passing to
  inverses, when `φ` is proper birational and `ψ⁻¹` is a proper morphism on its source. For `X`
  reduced and `Y` separated, `φ` is `f` on its source as soon as it has the rational map of `f`
  (`AlgebraicGeometry.Scheme.PartialIso.iso_hom_ι_of_toRationalMap_eq`).

## Main definitions

* `AlgebraicGeometry.Scheme.PartialIso.IsProperBirational`: the graph closure of `φ` is proper
  over both factors.

## Main results

* `AlgebraicGeometry.Scheme.PartialIso.isProperBirational_iff_isProper_graph`: for `X` reduced, the
  condition on the graph of the rational map of `φ`.
* `AlgebraicGeometry.Scheme.PartialIso.isProperBirational_iff_of_toRationalMap_eq`: for `X`
  reduced, the condition depends only on the rational map of `φ`.
* `AlgebraicGeometry.Scheme.PartialIso.isProperBirational_symm_iff`: `φ` is proper birational if
  and only if `φ.symm` is.
* `AlgebraicGeometry.Scheme.PartialIso.isProperBirational_iff_isProper_of_isIso_source_ι`: for `Y`
  separated, a partial isomorphism defined on all of `X` is proper birational if and only if it is
  proper as a morphism to `Y`.
* `AlgebraicGeometry.Scheme.PartialIso.isProperBirational_iff_isProper_of_toRationalMap_eq`: for
  `X` reduced and `Y` separated, a partial isomorphism with the rational map of a morphism `f` is
  proper birational if and only if `f` is proper.
* `TauCeti.AlgebraicGeometry.IsModification.isProperBirational_partialIso`: a modification of a
  reduced scheme to a separated one is a proper birational map.
* `AlgebraicGeometry.Scheme.Opens.isProperBirational_partialIsoOfDense_iff`: the identity of a dense
  open `U` of a separated scheme `X` is a proper birational map from `U` to `X` if and only if
  `U = X`.
* `AlgebraicGeometry.Scheme.PartialIso.IsProperBirational.isModification_graphFst` and
  `AlgebraicGeometry.Scheme.PartialIso.IsProperBirational.isModification_graphSnd`: for reduced
  separated schemes, when the inclusions of the domains of definition of `φ` and of `φ⁻¹` are
  quasi-compact (for instance for locally Noetherian schemes), the projections of the graph of a
  proper birational map are modifications.
* `AlgebraicGeometry.Scheme.PartialIso.isProperBirational_of_isOver`: a partial isomorphism over a
  separated base `S` between schemes proper over `S` is proper birational.
* `AlgebraicGeometry.Scheme.PartialIso.isProperBirational_of_comp_eq`: a partial isomorphism that
  on its source is a proper birational map after a proper morphism is proper birational.
* `AlgebraicGeometry.Scheme.PartialIso.isProperBirational_trans_of_isProper_left`: `φ.trans ψ` is
  proper birational for `ψ` proper birational and `φ` a proper morphism on its source.
* `AlgebraicGeometry.Scheme.PartialIso.isProperBirational_trans_of_isProper_right`: `φ.trans ψ`
  is proper birational for `φ` proper birational and `ψ⁻¹` a proper morphism on its source.

## References

* [D. Abramovich, K. Karu, K. Matsuki and J. Włodarczyk, *Torification and factorization of
  birational maps*, J. Amer. Math. Soc. 15 (2002)](https://arxiv.org/abs/math/9904135),
  Definition 1.5.3.
* [D. Abramovich and M. Temkin, *Functorial factorization of birational maps for qe schemes in
  characteristic 0*, Algebra Number Theory 13 (2019)](https://arxiv.org/abs/1606.08414), §1.6.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.PartialIso

variable {X Y : Scheme.{u}}

/-- A partial isomorphism `φ : X ⤏ Y` is a *proper birational map* when the closure `Γ_φ` of its
graph in `X × Y`, the scheme-theoretic image of the graph `(ι_U, φ) : U → X × Y` of `φ` on its
source `U`, is proper over both factors (Abramovich–Karu–Matsuki–Włodarczyk, Definition 1.5.3;
Abramovich–Temkin 2019, §1.6). -/
@[mk_iff]
structure IsProperBirational (φ : X.PartialIso Y) : Prop where
  /-- The first projection `Γ_φ → X` of the graph closure is proper. -/
  isProper_graphClosureFst : IsProper (graphClosureFst (terminal.from X) (terminal.from Y) φ.source
    (φ.iso.hom ≫ φ.target.ι) (terminal.hom_ext _ _))
  /-- The second projection `Γ_φ → Y` of the graph closure is proper. -/
  isProper_graphClosureSnd : IsProper (graphClosureSnd (terminal.from X) (terminal.from Y) φ.source
    (φ.iso.hom ≫ φ.target.ι) (terminal.hom_ext _ _))

/-- For `X` reduced, `φ` is a proper birational map if and only if the graph `Γ_φ ⊆ X × Y` of the
rational map of `φ` is proper over both factors. -/
theorem isProperBirational_iff_isProper_graph [IsReduced X] (φ : X.PartialIso Y) :
    φ.IsProperBirational ↔
      IsProper (RationalMap.graphFst φ.toRationalMap) ∧
        IsProper (RationalMap.graphSnd φ.toRationalMap) := by
  have : φ.toPartialMap.IsOver (terminal.from X) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
  -- the graph of the rational map of `φ` is the graph closure of `φ.toPartialMap`, whose domain
  -- and morphism are `φ.source` and `φ.iso.hom ≫ φ.target.ι` by definition
  rw [isProperBirational_iff, ← RationalMap.graphIsoGraphClosure_hom_graphClosureFst
      φ.toRationalMap (terminal.from X) (terminal.from Y) φ.toPartialMap rfl,
    ← RationalMap.graphIsoGraphClosure_hom_graphClosureSnd
      φ.toRationalMap (terminal.from X) (terminal.from Y) φ.toPartialMap rfl,
    MorphismProperty.cancel_left_of_respectsIso @IsProper,
    MorphismProperty.cancel_left_of_respectsIso @IsProper]
  rfl

/-- For `X` reduced, the first projection of the graph of the rational map of a proper birational
map is proper. -/
theorem IsProperBirational.isProper_graphFst [IsReduced X] {φ : X.PartialIso Y}
    (hφ : φ.IsProperBirational) : IsProper (RationalMap.graphFst φ.toRationalMap) :=
  ((isProperBirational_iff_isProper_graph φ).mp hφ).1

/-- For `X` reduced, the second projection of the graph of the rational map of a proper birational
map is proper. -/
theorem IsProperBirational.isProper_graphSnd [IsReduced X] {φ : X.PartialIso Y}
    (hφ : φ.IsProperBirational) : IsProper (RationalMap.graphSnd φ.toRationalMap) :=
  ((isProperBirational_iff_isProper_graph φ).mp hφ).2

/-- For `X` reduced, being a proper birational map depends only on the rational map: two partial
isomorphisms agreeing on a dense open are proper birational together. -/
theorem isProperBirational_iff_of_toRationalMap_eq [IsReduced X] {φ ψ : X.PartialIso Y}
    (h : φ.toRationalMap = ψ.toRationalMap) :
    φ.IsProperBirational ↔ ψ.IsProperBirational := by
  rw [isProperBirational_iff_isProper_graph, isProperBirational_iff_isProper_graph, h]

/-- The inverse of a proper birational map is a proper birational map: the exchange of factors
identifies the graph closure of `φ` with that of `φ.symm`, exchanging the two projections. -/
theorem IsProperBirational.symm {φ : X.PartialIso Y} (hφ : φ.IsProperBirational) :
    φ.symm.IsProperBirational := by
  obtain ⟨h₁, h₂⟩ := hφ
  rw [← graphClosureSwapIso_hom_graphClosureSnd,
    MorphismProperty.cancel_left_of_respectsIso @IsProper] at h₁
  rw [← graphClosureSwapIso_hom_graphClosureFst,
    MorphismProperty.cancel_left_of_respectsIso @IsProper] at h₂
  exact ⟨h₂, h₁⟩

/-- A partial isomorphism is a proper birational map if and only if its inverse is. -/
@[simp]
theorem isProperBirational_symm_iff {φ : X.PartialIso Y} :
    φ.symm.IsProperBirational ↔ φ.IsProperBirational :=
  ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- **Proper birational maps defined everywhere.** For `Y` separated, a partial isomorphism `φ`
whose source is all of `X` (its inclusion `φ.source → X` is an isomorphism) is a proper birational
map if and only if `φ` followed by the inclusion of its target, `φ.source → Y`, is proper: the graph
of a morphism to a separated scheme is closed, so the graph closure is `φ.source`, by its first
projection. No reducedness is needed. -/
theorem isProperBirational_iff_isProper_of_isIso_source_ι [Y.IsSeparated] {φ : X.PartialIso Y}
    [IsIso φ.source.ι] : φ.IsProperBirational ↔ IsProper (φ.iso.hom ≫ φ.target.ι) := by
  set g := opensGraph (terminal.from X) (terminal.from Y) φ.source (φ.iso.hom ≫ φ.target.ι)
    (terminal.hom_ext _ _)
  -- the graph is a section of the separated first projection, up to the isomorphism `φ.source.ι`
  have : IsClosedImmersion (g ≫ pullback.fst _ _) := by
    rw [opensGraph_fst]
    infer_instance
  have : IsClosedImmersion g := .of_comp g (pullback.fst _ _)
  rw [isProperBirational_iff,
    ← MorphismProperty.cancel_left_of_respectsIso @IsProper g.toImage (graphClosureFst ..),
    ← MorphismProperty.cancel_left_of_respectsIso @IsProper g.toImage (graphClosureSnd ..),
    toGraphClosure_graphClosureFst, toGraphClosure_graphClosureSnd]
  exact and_iff_right inferInstance

/-- The partial isomorphism given by an isomorphism of schemes, with `Y` separated, is a proper
birational map. -/
theorem isProperBirational_ofIso [Y.IsSeparated] (e : X ≅ Y) : (ofIso e).IsProperBirational :=
  have : IsIso (ofIso e).source.ι := X.topIso.isIso_hom
  have : IsIso (ofIso e).target.ι := Y.topIso.isIso_hom
  isProperBirational_iff_isProper_of_isIso_source_ι.mpr inferInstance

/-- The identity of a separated scheme is a proper birational map. -/
theorem isProperBirational_refl [X.IsSeparated] : (refl X).IsProperBirational :=
  have : IsIso (refl X).source.ι := X.topIso.isIso_hom
  have : IsIso (refl X).target.ι := X.topIso.isIso_hom
  isProperBirational_iff_isProper_of_isIso_source_ι.mpr inferInstance

section Morphism

variable [IsReduced X] [Y.IsSeparated]

/-- **Proper birational maps given by morphisms.** For `X` reduced and `Y` separated, a partial
isomorphism `φ` whose rational map is that of a morphism `f : X ⟶ Y` is a proper birational map
if and only if `f` is proper: the graph of `f` is isomorphic to `X` by its first projection, and
its second projection is `f` after that isomorphism. -/
theorem isProperBirational_iff_isProper_of_toRationalMap_eq {φ : X.PartialIso Y} (f : X ⟶ Y)
    (h : φ.toRationalMap = f.toRationalMap) : φ.IsProperBirational ↔ IsProper f := by
  rw [isProperBirational_iff_isProper_graph, h, Hom.graphSnd_toRationalMap,
    MorphismProperty.cancel_left_of_respectsIso @IsProper]
  exact and_iff_right inferInstance

end Morphism

section Projections

variable [IsReduced X] [Y.IsSeparated] {φ : X.PartialIso Y}

/-- **The first projection of the graph of a proper birational map is a modification**, for `X`
reduced, `Y` separated and the inclusion of the domain of definition of `φ` quasi-compact (for
instance `X` locally Noetherian): it is proper, and an isomorphism over that dense open, which
has dense preimage. -/
theorem IsProperBirational.isModification_graphFst [QuasiCompact φ.toRationalMap.domain.ι]
    (hφ : φ.IsProperBirational) : IsModification (RationalMap.graphFst φ.toRationalMap) := by
  have := hφ.isProper_graphFst
  set f := φ.toRationalMap
  -- the inclusion of the source of the representative into the graph is dominant, `X` being
  -- reduced, and lands in the preimage of the domain of definition
  have : IsDominant (RationalMap.toGraph f) :=
    (RationalMap.graphLift f).isDominant_toImage_of_isReduced
  exact { exists_isIso_morphismRestrict := ⟨f.domain, f.dense_domain,
    Dense.mono (range_toGraphClosure_subset_preimage f.representative_domain_le_domain)
      (RationalMap.toGraph f).denseRange,
    inferInstance⟩ }

omit [Y.IsSeparated] in
/-- **The second projection of the graph of a proper birational map is a modification**, for `X`
and `Y` reduced, `X` separated and the inclusion of the domain of definition of `φ.symm`
quasi-compact (for instance `Y` locally Noetherian): it is proper, and an isomorphism over that
dense open, which has dense preimage. -/
theorem IsProperBirational.isModification_graphSnd [IsReduced Y] [X.IsSeparated]
    [QuasiCompact φ.symm.toRationalMap.domain.ι] (hφ : φ.IsProperBirational) :
    IsModification (RationalMap.graphSnd φ.toRationalMap) := by
  have := hφ.symm.isModification_graphFst
  rw [← RationalMap.graphSwapIso_hom_graphFst φ.ker_graphLift_comp_pullbackSymmetry_hom]
  infer_instance

end Projections

section Composition

variable {Z : Scheme.{u}}

/-- **Proper birational maps over a separated base.** For `X` and `Y` proper over a separated
scheme `S`, a partial isomorphism `φ : X ⤏ Y` over `S` is a proper birational map: its graph lies
in the closed subscheme `X ×_S Y` of `X × Y`, which is proper over both factors. In particular,
composites of such partial isomorphisms (`AlgebraicGeometry.Scheme.PartialIso.IsOver.trans`) are
proper birational. -/
theorem isProperBirational_of_isOver {S : Scheme.{u}} [S.IsSeparated] (sX : X ⟶ S) (sY : Y ⟶ S)
    [IsProper sX] [IsProper sY] {φ : X.PartialIso Y} (hφ : φ.IsOver sX sY) :
    φ.IsProperBirational := by
  -- the closed immersion `X ×_S Y ⟶ X × Y`, through which the graph of `φ` factors
  let i : pullback sX sY ⟶ pullback (terminal.from X) (terminal.from Y) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _) (terminal.hom_ext _ _)
  have : IsClosedImmersion i := by
    have : i = pullback.mapDesc sX sY (terminal.from S) ≫
        (pullback.congrHom (terminal.hom_ext _ _) (terminal.hom_ext _ _)).hom := by
      ext <;> simp [i]
    rw [this]
    infer_instance
  let k : φ.source.toScheme ⟶ pullback sX sY :=
    pullback.lift φ.source.ι (φ.iso.hom ≫ φ.target.ι) (by rw [Category.assoc]; exact Eq.symm hφ)
  have hk : k ≫ i = opensGraph (terminal.from X) (terminal.from Y) φ.source
      (φ.iso.hom ≫ φ.target.ι) (terminal.hom_ext _ _) := by
    ext <;> simp [i, k]
  have : IsProper (i ≫ pullback.fst _ _) := by
    rw [pullback.lift_fst]
    infer_instance
  have : IsProper (i ≫ pullback.snd _ _) := by
    rw [pullback.lift_snd]
    infer_instance
  exact ⟨isProper_graphClosureFst_of_comp_eq i k hk, isProper_graphClosureSnd_of_comp_eq i k hk⟩

/-- **Partial isomorphisms factoring through a proper birational map.** Let `ψ : Y ⤏ Z` be a
proper birational map and `f : X ⟶ Y` a proper morphism. A partial isomorphism `χ : X ⤏ Z` that on
its source is `ψ` after `f`, through a morphism `e` from the source of `χ` to that of `ψ`, is a
proper birational map: its graph lies in the preimage `X ×_Y Γ_ψ` of the graph closure `Γ_ψ` of `ψ`
under `f × id : X × Z ⟶ Y × Z`, a closed subscheme of `X × Z` that is proper over `X` as a base
change of `Γ_ψ → Y`, and over `Z` through its proper projection to `Γ_ψ`. -/
theorem isProperBirational_of_comp_eq {χ : X.PartialIso Z} {ψ : Y.PartialIso Z}
    (hψ : ψ.IsProperBirational) (f : X ⟶ Y) [IsProper f]
    (e : χ.source.toScheme ⟶ ψ.source.toScheme) (he₁ : e ≫ ψ.source.ι = χ.source.ι ≫ f)
    (he₂ : e ≫ ψ.iso.hom ≫ ψ.target.ι = χ.iso.hom ≫ χ.target.ι) : χ.IsProperBirational := by
  have := hψ.isProper_graphClosureSnd
  set gψ := opensGraph (terminal.from Y) (terminal.from Z) ψ.source (ψ.iso.hom ≫ ψ.target.ι)
    (terminal.hom_ext _ _)
  set gχ := opensGraph (terminal.from X) (terminal.from Z) χ.source (χ.iso.hom ≫ χ.target.ι)
    (terminal.hom_ext _ _)
  -- `f × id : X × Z ⟶ Y × Z` is the base change of `f` along the first projection
  set m := pullback.map (terminal.from X) (terminal.from Z) (terminal.from Y) (terminal.from Z) f
    (𝟙 Z) (𝟙 _) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  have hm : IsPullback m (pullback.fst _ _) (pullback.fst _ _) f :=
    IsPullback.pullback_map_fst (terminal.hom_ext _ _) (IsPullback.id_vert (terminal.from Z))
  -- the closed subscheme `C = (X × Z) ×_{Y × Z} Γ_ψ` of `X × Z`
  have hC := IsPullback.of_hasPullback m gψ.imageι
  have : IsProper m := MorphismProperty.of_isPullback hm.flip inferInstance
  have : IsProper (pullback.snd m gψ.imageι) := MorphismProperty.of_isPullback hC inferInstance
  have : IsProper (pullback.fst m gψ.imageι ≫ pullback.fst _ _) :=
    MorphismProperty.of_isPullback (hC.flip.paste_vert hm) (P := @IsProper)
      (by simpa [graphClosureFst_def] using hψ.isProper_graphClosureFst)
  have : IsProper (pullback.fst m gψ.imageι ≫ pullback.snd _ _) := by
    have : pullback.fst m gψ.imageι ≫ pullback.snd _ _ =
        pullback.snd m gψ.imageι ≫ graphClosureSnd (terminal.from Y) (terminal.from Z) ψ.source
          (ψ.iso.hom ≫ ψ.target.ι) (terminal.hom_ext _ _) := by
      rw [graphClosureSnd_def, ← pullback.condition_assoc]
      simp [m]
    rw [this]
    infer_instance
  -- the graph of `χ` factors through `C`, by `e` followed by the inclusion of the source of `ψ`
  -- into `Γ_ψ`
  let k : χ.source.toScheme ⟶ pullback m gψ.imageι :=
    pullback.lift gχ (e ≫ gψ.toImage) (by ext <;> simp [m, gχ, gψ, he₁, he₂])
  exact ⟨isProper_graphClosureFst_of_comp_eq _ k (pullback.lift_fst _ _ _),
    isProper_graphClosureSnd_of_comp_eq _ k (pullback.lift_fst _ _ _)⟩

/-- **Composition with a proper morphism on the left.** For `ψ : Y ⤏ Z` a proper birational map
and `φ : X ⤏ Y` a partial isomorphism that is a proper morphism `f : X ⟶ Y` on its source, the
composite `φ.trans ψ` is a proper birational map. This applies for instance to the partial
isomorphism of a modification `f`. -/
theorem isProperBirational_trans_of_isProper_left {φ : X.PartialIso Y} {ψ : Y.PartialIso Z}
    (f : X ⟶ Y) [IsProper f] (hf : φ.iso.hom ≫ φ.target.ι = φ.source.ι ≫ f)
    (hψ : ψ.IsProperBirational) : (φ.trans ψ).IsProperBirational :=
  isProperBirational_of_comp_eq hψ f (transSourceRestrict φ ψ)
    (by rw [transSourceRestrict_ι, hf, homOfLE_ι_assoc]) (transSourceRestrict_iso_hom φ ψ)

/-- **Composition with a proper morphism on the right.** For `φ : X ⤏ Y` a proper birational map
and `ψ : Y ⤏ Z` a partial isomorphism whose inverse is a proper morphism `g : Z ⟶ Y` on its
source, the composite `φ.trans ψ` is a proper birational map: its inverse
`ψ.symm.trans φ.symm` is one by `isProperBirational_trans_of_isProper_left`. -/
theorem isProperBirational_trans_of_isProper_right {φ : X.PartialIso Y} {ψ : Y.PartialIso Z}
    (hφ : φ.IsProperBirational) (g : Z ⟶ Y) [IsProper g]
    (hg : ψ.iso.inv ≫ ψ.source.ι = ψ.target.ι ≫ g) : (φ.trans ψ).IsProperBirational := by
  rw [← isProperBirational_symm_iff, trans_symm]
  exact isProperBirational_trans_of_isProper_left (φ := ψ.symm) g hg hφ.symm

end Composition

end AlgebraicGeometry.Scheme.PartialIso

namespace TauCeti.AlgebraicGeometry.IsModification

/-- **Modifications are proper birational maps.** The partial isomorphism of a modification
`f : X ⟶ Y`, with `X` reduced and `Y` separated, is a proper birational map, whose graph is the
graph of `f`. -/
theorem isProperBirational_partialIso {X Y : Scheme.{u}} [IsReduced X] [Y.IsSeparated] (f : X ⟶ Y)
    [IsModification f] : (partialIso f).IsProperBirational :=
  (Scheme.PartialIso.isProperBirational_iff_isProper_of_toRationalMap_eq f
    (toRationalMap_partialIso f)).mpr inferInstance

end TauCeti.AlgebraicGeometry.IsModification

namespace AlgebraicGeometry.Scheme.Opens

/-- **Properness over both factors is not automatic.** For a dense open `U` of a separated scheme
`X`, the identity of `U`, a partial isomorphism from `U` to `X`, is a proper birational map
if and only if `U` is all of `X`: otherwise the open immersion `U → X` is not proper, its image
being dense and not closed. For instance the affine line in the projective line is no proper
birational map. -/
theorem isProperBirational_partialIsoOfDense_iff {X : Scheme.{u}} [X.IsSeparated] {U : X.Opens}
    (hU : Dense (U : Set X)) : (U.partialIsoOfDense hU).IsProperBirational ↔ U = ⊤ := by
  have : IsIso (U.partialIsoOfDense hU).source.ι := U.toScheme.topIso.isIso_hom
  rw [PartialIso.isProperBirational_iff_isProper_of_isIso_source_ι, partialIsoOfDense_iso,
    MorphismProperty.cancel_left_of_respectsIso @IsProper, partialIsoOfDense_target]
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · have hc : IsClosed (U : Set X) := by
      rw [← Opens.range_ι]
      exact U.ι.isClosedMap.isClosed_range
    exact SetLike.coe_injective (by simpa using hc.closure_eq.symm.trans hU.closure_eq)
  · rw [h, ← Scheme.topIso_hom]
    infer_instance

end AlgebraicGeometry.Scheme.Opens
