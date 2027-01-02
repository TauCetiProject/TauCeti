/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.PathComponent
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.UniversalCover
public import TauCeti.Topology.CWComplex.Classical.CWType
public import TauCeti.Topology.Covering.Clopen
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.CWComplex
import TauCeti.Topology.CWComplex.Classical.DeltaGenerated
import TauCeti.Topology.CWComplex.Comparison
import TauCeti.Topology.Covering.Pullback

/-!
# The universal cover of a non-path-connected base

The endpoint projection `UniversalCover.proj : UniversalCover x₀ → X` is a covering map for any
locally path connected, semilocally simply connected `X` (`UniversalCover.isCoveringMap`); when
`X` is not path connected its range is exactly the path component of `x₀`
(`UniversalCover.range_proj`), and the fibres over the other path components are empty.

The deck-group computation `UniversalCover.deckFundamentalGroupEquiv` does use path
connectedness, since it goes through regularity of the covering, which includes surjectivity. For
a base that is not path connected this file therefore passes to the universal cover of the path
component of `x₀`. That component is path connected, is open and therefore locally path
connected, and absorbs ambient null-homotopies, so it inherits all three standing hypotheses
(`TauCeti/AlgebraicTopology/PathComponent.lean`). The deck group is unchanged by composing with
the inclusion into `X`, and `FundamentalGroup.pathComponentMulEquiv` identifies the fundamental
group of the path component with that of `X` at the same point. Thus the deck group of the
path-component cover is `(π₁(X, x₀))ᵐᵒᵖ`, with the same opposite-group convention pinned in
`TauCeti.UniversalCover.deckFundamentalGroupEquiv`.

## Main declarations

* `TauCeti.UniversalCover.PathComponentCover`: the universal cover of the path component of `x₀`.
* `TauCeti.UniversalCover.pathComponentCoverProj`: its projection down to `X`.
* `TauCeti.UniversalCover.isCoveringMap_pathComponentCoverProj` and
  `TauCeti.UniversalCover.range_pathComponentCoverProj`: it is a covering map of `X` with range
  the path component of `x₀`.
* `TauCeti.UniversalCover.existsUnique_continuousMap_lifts_pathComponentCoverProj`: the universal
  lifting property, stated for maps into `X`.
* `TauCeti.UniversalCover.deckPathComponentFundamentalGroupEquiv`: its deck group is
  `(π₁(X, x₀))ᵐᵒᵖ`.
* `TauCeti.CWType.exists_isCoveringMap_simplyConnectedSpace`: every point of a space of CW type is
  in the image of a simply connected covering space.

## References

It consumes the based-path universal cover adapted from Kim Morrison's
[mathlib4#38292](https://github.com/leanprover-community/mathlib4/pull/38292) and Mathlib's deck
group `deck`, from Kim Morrison's
[mathlib4#40135](https://github.com/leanprover-community/mathlib4/pull/40135).
-/

public section

universe u

open Topology CategoryTheory

namespace TauCeti.UniversalCover

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  [SemilocallySimplyConnectedSpace X] (x₀ : X)

/-- The universal cover of the path component of `x₀`. The component is path connected; local
path connectedness follows from its openness, and semilocal simple connectivity follows because
ambient null-homotopies based in the component remain there. -/
abbrev PathComponentCover : Type _ := UniversalCover (pathComponentSelf x₀)

/-- The projection of the universal cover of the path component of `x₀` down to `X`, the endpoint
projection followed by the inclusion of the path component. -/
abbrev pathComponentCoverProj : PathComponentCover x₀ → X :=
  Subtype.val ∘ UniversalCover.proj

/-- **The universal cover of a path component is a covering map into the ambient space.** The path
component is clopen, so fibres over the other path components are empty and evenly covered by
empty trivialisations. -/
theorem isCoveringMap_pathComponentCoverProj : IsCoveringMap (pathComponentCoverProj x₀) :=
  (UniversalCover.isCoveringMap (pathComponentSelf x₀)).subtypeVal_comp (IsClopen.pathComponent x₀)

omit [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] in
/-- The image of the path-component cover is exactly the path component of `x₀`. -/
theorem range_pathComponentCoverProj :
    Set.range (pathComponentCoverProj x₀) = pathComponent x₀ :=
  (UniversalCover.proj_surjective.range_comp Subtype.val).trans Subtype.range_coe

/-- **Universal property of the path-component cover.** A continuous map into `X` from a locally
path connected, simply connected space lifts uniquely once the image of one point is prescribed.
-/
theorem existsUnique_continuousMap_lifts_pathComponentCoverProj {A : Type*} [TopologicalSpace A]
    [LocallyPathConnectedSpace A] [SimplyConnectedSpace A] (f : C(A, X))
    (a₀ : A) (e₀ : PathComponentCover x₀) (he : pathComponentCoverProj x₀ e₀ = f a₀) :
    ∃! F : C(A, PathComponentCover x₀),
      F a₀ = e₀ ∧ pathComponentCoverProj x₀ ∘ F = f :=
  (isCoveringMap_pathComponentCoverProj x₀).existsUnique_continuousMap_lifts f a₀ e₀ he

omit [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] in
/-- Postcomposing the endpoint projection with the path-component inclusion does not change its
deck group. -/
theorem deck_pathComponentCoverProj :
    deck (pathComponentCoverProj x₀) =
      deck (UniversalCover.proj : PathComponentCover x₀ → (pathComponent x₀ : Set X)) :=
  deck_comp_of_injective Subtype.val_injective _

/-- **The deck group of the path-component cover is the opposite fundamental group of `X`.**
The inclusion leaves the deck group unchanged, the universal cover of the component has deck
group the opposite of its fundamental group, and
`FundamentalGroup.pathComponentMulEquiv` identifies that group with `π₁(X, x₀)`. -/
noncomputable def deckPathComponentFundamentalGroupEquiv :
    deck (pathComponentCoverProj x₀) ≃* (FundamentalGroup X x₀)ᵐᵒᵖ :=
  (MulEquiv.subgroupCongr (deck_pathComponentCoverProj x₀)).trans <|
    (UniversalCover.deckFundamentalGroupEquiv (pathComponentSelf x₀)).trans <|
      MulEquiv.op (FundamentalGroup.pathComponentMulEquiv x₀ (pathComponentSelf x₀))

/-- The inverse of an opposite equivalence acts on an `op` by the opposite of the inverse. -/
private theorem mulEquiv_op_symm_apply_op {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (h : H) : (MulEquiv.op e).symm (MulOpposite.op h) =
      MulOpposite.op (e.symm h) :=
  rfl

/-- The inverse deck-group equivalence sends `op g` to the loop deck transformation associated
to the inverse of the corresponding loop in the path component. -/
@[simp]
theorem deckPathComponentFundamentalGroupEquiv_symm_op (g : FundamentalGroup X x₀) :
    (deckPathComponentFundamentalGroupEquiv x₀).symm (MulOpposite.op g) =
      (MulEquiv.subgroupCongr (deck_pathComponentCoverProj x₀)).symm
        (UniversalCover.loopDeck (pathComponentSelf x₀)
          ((FundamentalGroup.pathComponentMulEquiv x₀ (pathComponentSelf x₀)).symm g)⁻¹) := by
  rw [deckPathComponentFundamentalGroupEquiv, MulEquiv.symm_trans_apply,
    MulEquiv.symm_trans_apply, mulEquiv_op_symm_apply_op,
    UniversalCover.deckFundamentalGroupEquiv_symm_op]

end TauCeti.UniversalCover

/-- **Spaces of CW type have simply connected coverings**: every point of a space `X` of CW type is
in the image of a covering map from a simply connected space. It is the base change to `X` of the
universal cover of a path component of a CW complex homotopy equivalent to `X`. -/
theorem TauCeti.CWType.exists_isCoveringMap_simplyConnectedSpace {X : Type u} [TopologicalSpace X]
    [CWType X] (x : X) :
    ∃ (E : TopCat.{u}) (q : E ⟶ TopCat.of X), SimplyConnectedSpace E ∧ IsCoveringMap q ∧
      x ∈ Set.range q := by
  obtain ⟨Z, _, _, C, _, ⟨e⟩⟩ := CWType.exists_homotopyEquiv (X := X)
  let := cwComplexUniv C
  have hp := UniversalCover.isCoveringMap_pathComponentCoverProj (e x)
  obtain ⟨z, hz⟩ : e x ∈ Set.range (UniversalCover.pathComponentCoverProj (e x)) := by
    rw [UniversalCover.range_pathComponentCoverProj]
    exact mem_pathComponent_self _
  have hq := hp.pullback_fst e.continuous
  exact ⟨TopCat.of (Function.Pullback e (UniversalCover.pathComponentCoverProj (e x))),
    TopCat.ofHom ⟨_, hq.continuous⟩, (hp.pullbackHomotopyEquiv e).simplyConnectedSpace, hq,
    ⟨⟨(x, z), hz.symm⟩, rfl⟩⟩
