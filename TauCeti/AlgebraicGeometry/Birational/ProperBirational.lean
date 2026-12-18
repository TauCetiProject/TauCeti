/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.Graph.Inverse
public import TauCeti.AlgebraicGeometry.Birational.Graph.Morphism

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

For reduced `X` and `Y` the exchange of factors identifies `Γ_φ` with `Γ_{φ⁻¹}`, so `φ` is proper
birational exactly when `φ.symm` is. For `X` reduced and `Y` separated, the graph of a morphism
`f : X ⟶ Y` is isomorphic to `X` by its first projection, so a partial isomorphism whose rational
map is that of `f` is proper birational exactly when `f` is proper. In particular modifications,
isomorphisms and the identity are proper birational maps, while the identity of a dense open
`U ⊆ X`, viewed as a partial isomorphism from `U` to `X`, is proper birational only when `U = X`:
properness over both factors is not automatic, as the open immersion of the affine line into the
projective line shows. Finally, for `X` reduced and `Y` separated, and when the inclusion of the
domain of definition of `φ` is quasi-compact (for instance `X` locally Noetherian), the first
projection of the graph of a proper birational map is a modification, an isomorphism over that
domain; symmetrically for the second projection, with `X` and `Y` reduced, `X` separated and the
inclusion of the domain of definition of `φ⁻¹` quasi-compact.

## Main definitions

* `AlgebraicGeometry.Scheme.PartialIso.IsProperBirational`: the graph closure of `φ` is proper
  over both factors.

## Main results

* `AlgebraicGeometry.Scheme.PartialIso.isProperBirational_iff_isProper_graph`: for `X` reduced, the
  condition on the graph of the rational map of `φ`.
* `AlgebraicGeometry.Scheme.PartialIso.isProperBirational_iff_of_toRationalMap_eq`: for `X`
  reduced, the condition depends only on the rational map of `φ`.
* `AlgebraicGeometry.Scheme.PartialIso.isProperBirational_symm_iff`: for reduced schemes, `φ` is
  proper birational if and only if `φ.symm` is.
* `AlgebraicGeometry.Scheme.PartialIso.isProperBirational_iff_isProper_of_toRationalMap_eq`: for
  `X` reduced and `Y` separated, a partial isomorphism with the rational map of a morphism `f` is
  proper birational if and only if `f` is proper.
* `TauCeti.AlgebraicGeometry.IsModification.isProperBirational_partialIso`: a modification of a
  reduced scheme to a separated one is a proper birational map.
* `AlgebraicGeometry.Scheme.Opens.isProperBirational_partialIsoOfDense_iff`: the identity of a dense
  open `U` of a reduced separated scheme `X` is a proper birational map from `U` to `X` if and only
  if `U = X`.
* `AlgebraicGeometry.Scheme.PartialIso.IsProperBirational.isModification_graphFst` and
  `AlgebraicGeometry.Scheme.PartialIso.IsProperBirational.isModification_graphSnd`: for reduced
  separated schemes, when the inclusions of the domains of definition of `φ` and of `φ⁻¹` are
  quasi-compact (for instance for locally Noetherian schemes), the projections of the graph of a
  proper birational map are modifications.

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

section Symm

variable [IsReduced X] [IsReduced Y]

/-- The inverse of a proper birational map of reduced schemes is a proper birational map: the
exchange of factors identifies the graph of `φ` with that of `φ.symm`. -/
theorem IsProperBirational.symm {φ : X.PartialIso Y} (hφ : φ.IsProperBirational) :
    φ.symm.IsProperBirational := by
  have hk := φ.ker_graphLift_comp_pullbackSymmetry_hom
  have := hφ.isProper_graphFst
  have := hφ.isProper_graphSnd
  refine (isProperBirational_iff_isProper_graph _).mpr ⟨?_, ?_⟩
  · rw [← RationalMap.graphSwapIso_inv_graphSnd hk]
    infer_instance
  · rw [← RationalMap.graphSwapIso_inv_graphFst hk]
    infer_instance

/-- A partial isomorphism of reduced schemes is a proper birational map if and only if its inverse
is. -/
@[simp]
theorem isProperBirational_symm_iff {φ : X.PartialIso Y} :
    φ.symm.IsProperBirational ↔ φ.IsProperBirational :=
  ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

end Symm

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

/-- The partial isomorphism given by an isomorphism of schemes, with `X` reduced and `Y`
separated, is a proper birational map. -/
theorem isProperBirational_ofIso (e : X ≅ Y) : (ofIso e).IsProperBirational :=
  (isProperBirational_iff_isProper_of_toRationalMap_eq e.hom
    (congrArg PartialMap.toRationalMap (toPartialMap_ofIso e))).mpr inferInstance

omit [Y.IsSeparated] in
/-- The identity of a reduced separated scheme is a proper birational map. -/
theorem isProperBirational_refl [X.IsSeparated] : (refl X).IsProperBirational :=
  (isProperBirational_iff_isProper_of_toRationalMap_eq (𝟙 X)
    (congrArg PartialMap.toRationalMap (toPartialMap_refl X))).mpr inferInstance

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
  have hle : f.representative.domain ≤ f.domain :=
    f.representative.le_domain_toRationalMap.trans_eq
      (congrArg RationalMap.domain f.toRationalMap_representative)
  -- the inclusion of the source of the representative into the graph is dominant, `X` being
  -- reduced, and lands in the preimage of the domain of definition
  have : IsDominant (RationalMap.toGraph f) :=
    (RationalMap.graphLift f).isDominant_toImage_of_isReduced
  exact { exists_isIso_morphismRestrict := ⟨f.domain, f.dense_domain,
    Dense.mono (range_toGraphClosure_subset_preimage hle) (RationalMap.toGraph f).denseRange,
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

/-- **Properness over both factors is not automatic.** For a dense open `U` of a reduced separated
scheme `X`, the identity of `U`, a partial isomorphism from `U` to `X`, is a proper birational map
if and only if `U` is all of `X`: otherwise the open immersion `U → X` is not proper, its image
being dense and not closed. For instance the affine line in the projective line is no proper
birational map. -/
theorem isProperBirational_partialIsoOfDense_iff {X : Scheme.{u}} [IsReduced X] [X.IsSeparated]
    {U : X.Opens} (hU : Dense (U : Set X)) :
    (U.partialIsoOfDense hU).IsProperBirational ↔ U = ⊤ := by
  rw [PartialIso.isProperBirational_iff_isProper_of_toRationalMap_eq U.ι
    (congrArg PartialMap.toRationalMap (toPartialMap_partialIsoOfDense U hU))]
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · have hc : IsClosed (U : Set X) := by
      rw [← Opens.range_ι]
      exact U.ι.isClosedMap.isClosed_range
    exact SetLike.coe_injective (by simpa using hc.closure_eq.symm.trans hU.closure_eq)
  · rw [h, ← Scheme.topIso_hom]
    infer_instance

end AlgebraicGeometry.Scheme.Opens
