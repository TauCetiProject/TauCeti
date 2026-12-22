/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.Geometric
public import TauCeti.AlgebraicTopology.UniversalCover.Action
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.Opposite

/-!
# Deck transformations of the universal cover

For a path-connected, locally path-connected, semilocally simply connected space `X`, the
endpoint projection from the based-path universal cover is regular. Indeed, the explicit
fundamental-group action from `UniversalCover.Action` acts through deck transformations and is
transitive on each fibre.

Combining this regularity with the simple connectedness of the universal cover and the generic
regular-cover comparison gives the convention-correct form of the classical calculation

`deck (UniversalCover.proj : UniversalCover x₀ → X) ≃* (FundamentalGroup X x₀)ᵐᵒᵖ`.

The opposite is genuine: the fundamental group acts on the universal cover by prepending the
inverse loop, while deck transformations are composed as homeomorphisms. This is the convention
pinned by `TauCeti.Deck.IsRegular.deckFundamentalGroupEquiv`.

## Main declarations

* `TauCeti.UniversalCover.loopDeck`: the deck transformation induced by a loop class.
* `TauCeti.UniversalCover.isRegular_proj`: regularity of the universal-cover projection.
* `TauCeti.UniversalCover.deckFundamentalGroupEquiv`: the deck group of the universal cover is
  the opposite fundamental group.
* `TauCeti.UniversalCover.deckFundamentalGroupEquiv_loopDeck`: it sends the deck transformation
  of a loop class `g` to the inverse of the opposite of `g`.
* `TauCeti.UniversalCover.isMulTorsionFree_deck`: the deck group of the universal cover is
  torsion-free when the fundamental group of the base is.
* `TauCeti.UniversalCover.deckFundamentalGroupEquiv_symm_mk_apply_basepointLift`: the deck
  transformation of the class of a loop `p` in the geometric fundamental group
  `TauCeti.GeometricFundamentalGroup X x₀ = (FundamentalGroup X x₀)ᵐᵒᵖ` sends the base lift to the
  endpoint of the lift of `p`.
* `TauCeti.UniversalCover.liftPath_trans_apply_one`: the lift of `p.trans q` from the base lift
  ends at the image of the base lift under the deck transformation of `q` followed by that of
  `p`, the homomorphism law for first-traverse concatenation.

## References

The construction uses the universal-cover action adapted from Kim Morrison's mathlib4 PR
[mathlib4#38292](https://github.com/leanprover-community/mathlib4/pull/38292), and the generic
comparison ultimately uses Junyan Xu's `IsQuotientCoveringMap.fundamentalGroupEquiv` from
`Mathlib.Topology.Homotopy.Lifting`.
-/

public section
noncomputable section

namespace TauCeti.UniversalCover

variable {X : Type*} [TopologicalSpace X] (x₀ : X)

/-- A loop class acts on the universal cover by a deck transformation of the endpoint
projection. -/
def loopDeck (g : FundamentalGroup X x₀) :
    deck (proj : UniversalCover x₀ → X) :=
  ⟨Homeomorph.smul g, deck.mem_iff.mpr (funext fun p => proj_smul g p)⟩

/-- The deck transformation induced by a loop class acts by the fundamental-group action. -/
@[simp]
lemma loopDeck_apply (g : FundamentalGroup X x₀) (p : UniversalCover x₀) :
    (loopDeck x₀ g).val p = g • p :=
  (rfl)

/-- The identity loop class induces the identity deck transformation. -/
@[simp]
lemma loopDeck_one : loopDeck x₀ 1 = 1 := by
  apply Subtype.ext
  apply Homeomorph.ext
  intro p
  rw [loopDeck_apply]
  exact one_smul _ _

/-- Multiplication of loop classes corresponds to composition of their deck transformations. -/
@[simp]
lemma loopDeck_mul (g h : FundamentalGroup X x₀) :
    loopDeck x₀ (g * h) = loopDeck x₀ g * loopDeck x₀ h := by
  apply Subtype.ext
  apply Homeomorph.ext
  intro p
  exact mul_smul g h p

/-- The fundamental-group action, bundled as a homomorphism into the deck group of the
universal-cover projection. -/
def loopDeckHom :
    FundamentalGroup X x₀ →* deck (proj : UniversalCover x₀ → X) where
  toFun := loopDeck x₀
  map_one' := loopDeck_one x₀
  map_mul' := loopDeck_mul x₀

@[simp]
lemma loopDeckHom_apply (g : FundamentalGroup X x₀) :
    loopDeckHom x₀ g = loopDeck x₀ g :=
  (rfl)

/-- The endpoint projection of the universal cover has regular deck action. -/
theorem isRegular_proj [PathConnectedSpace X] :
    Deck.IsRegular (proj : UniversalCover x₀ → X) := by
  rw [Deck.isRegular_iff_exists_apply_eq]
  refine ⟨proj_surjective, ?_⟩
  intro p q hpq
  obtain ⟨g, hg⟩ := proj_eq_iff_mem_orbit.mp hpq
  refine ⟨loopDeck x₀ g⁻¹, ?_⟩
  rw [loopDeck_apply, ← hg, inv_smul_smul]

/-- The deck transformation group of the based-path universal cover is the opposite of the
fundamental group of the base. -/
noncomputable def deckFundamentalGroupEquiv
    [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] :
    deck (proj : UniversalCover x₀ → X) ≃* (FundamentalGroup X x₀)ᵐᵒᵖ :=
  (isRegular_proj x₀).deckFundamentalGroupEquiv (isCoveringMap x₀)
    (basepointLift x₀)

/-- The inverse deck-to-fundamental-group equivalence recovers the explicit loop deck
transformation, with the inverse forced by the left-action convention. -/
@[simp]
lemma deckFundamentalGroupEquiv_symm_op
    [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X]
    (g : FundamentalGroup X x₀) :
    (deckFundamentalGroupEquiv x₀).symm (MulOpposite.op g) = loopDeck x₀ g⁻¹ := by
  apply (Deck.IsRegular.deckFundamentalGroupEquiv_symm_op_eq_iff
    (isRegular_proj x₀) (isCoveringMap x₀)
      (basepointLift x₀)
      g (loopDeck x₀ g⁻¹)).2
  -- Display the fundamental-group coercion and the chosen fibre point explicitly so the
  -- named monodromy calculation from `UniversalCover.Action` applies without unfolding either
  -- wrapper.
  change ((isCoveringMap x₀).monodromy g.toPath (basepointLift x₀) :
    UniversalCover x₀) = (loopDeck x₀ g⁻¹).val (basepointLift x₀)
  simpa only [deck.smul_eq_apply, loopDeck_apply] using monodromy_basepointLift x₀ g

/-- The deck-to-fundamental-group equivalence sends the deck transformation of a loop class `g`
to the inverse of the opposite of `g`, with the inverse forced by the left-action convention. -/
@[simp]
lemma deckFundamentalGroupEquiv_loopDeck
    [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X]
    (g : FundamentalGroup X x₀) :
    deckFundamentalGroupEquiv x₀ (loopDeck x₀ g) = (MulOpposite.op g)⁻¹ :=
  (MulEquiv.eq_symm_apply _).1 (by
    rw [← MulOpposite.op_inv, deckFundamentalGroupEquiv_symm_op, inv_inv])

/-- If the fundamental group of the base is torsion-free, then no deck transformation of the
universal cover other than the identity has finite order: the deck group is the opposite of the
fundamental group. -/
instance isMulTorsionFree_deck
    [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] [IsMulTorsionFree (FundamentalGroup X x₀)] :
    IsMulTorsionFree (deck (proj : UniversalCover x₀ → X)) :=
  (deckFundamentalGroupEquiv x₀).injective.isMulTorsionFree
    (deckFundamentalGroupEquiv x₀).toMonoidHom

section Geometric

variable [LocallyPathConnectedSpace X] [PathConnectedSpace X] [SemilocallySimplyConnectedSpace X]

/-- **Endpoint formula.** The deck transformation of the class of a loop `p` in the geometric
fundamental group sends the base lift to the endpoint of the lift of `p` starting at the base
lift. -/
theorem deckFundamentalGroupEquiv_symm_mk_apply_basepointLift (p : Path x₀ x₀) :
    ((deckFundamentalGroupEquiv x₀).symm (GeometricFundamentalGroup.mk p)).val
        (basepointLift x₀) =
      (isCoveringMap x₀).liftPath p.toContinuousMap (basepointLift x₀)
        (p.source.trans (basepointLift x₀).property.symm) 1 := by
  have h := (isRegular_proj x₀).deckFundamentalGroupEquiv_unop_monodromy (isCoveringMap x₀)
    (basepointLift x₀) ((deckFundamentalGroupEquiv x₀).symm (GeometricFundamentalGroup.mk p))
  -- Mathlib has no lemma for `FundamentalGroup.toPath (FundamentalGroup.fromPath γ) = γ`; both
  -- are reducible abbreviations, so `coe_monodromy_mk` matches the loop class directly.
  rw [← deckFundamentalGroupEquiv, MulEquiv.apply_symm_apply, MulOpposite.unop_op,
    (isCoveringMap x₀).coe_monodromy_mk, deck.smul_eq_apply] at h
  exact h.symm

/-- **The homomorphism law by path lifting.** The lift of `p.trans q` from the base lift ends at
the image of the base lift under the deck transformation of `q` followed by that of `p`. -/
theorem liftPath_trans_apply_one (p q : Path x₀ x₀) :
    (isCoveringMap x₀).liftPath (p.trans q).toContinuousMap (basepointLift x₀)
        ((p.trans q).source.trans (basepointLift x₀).property.symm) 1 =
      ((deckFundamentalGroupEquiv x₀).symm (GeometricFundamentalGroup.mk p)).val
        (((deckFundamentalGroupEquiv x₀).symm (GeometricFundamentalGroup.mk q)).val
          (basepointLift x₀)) := by
  rw [← deckFundamentalGroupEquiv_symm_mk_apply_basepointLift]
  simp

end Geometric

end TauCeti.UniversalCover
