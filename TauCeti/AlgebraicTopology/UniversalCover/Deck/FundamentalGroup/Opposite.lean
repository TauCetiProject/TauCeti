/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.Basic
public import TauCeti.Topology.Homotopy.Covering

/-!
# Deck transformations as the opposite fundamental group

For a regular covering map `p : E → X` with simply connected total space, the existing
comparison

  `Deck.IsRegular.fundamentalGroupEquiv : FundamentalGroup X x ≃* (deck p)ᵐᵒᵖ`

pins the convention: monodromy and deck transformations are commuting left actions on the fibre, and
matching them at a chosen point reverses multiplication. This file packages the equivalent
deck-to-fundamental-group form

  `deck p ≃* (FundamentalGroup X x)ᵐᵒᵖ`

and records its pointwise characterizations, for cover-classification arguments that pass
between deck transformations, loop classes, and fibre points.

## Main declarations

* `TauCeti.Deck.IsRegular.deckFundamentalGroupEquiv`: the deck group is isomorphic to the
  opposite fundamental group.
* `TauCeti.Deck.IsRegular.deckFundamentalGroupEquiv_unop_monodromy`: the loop class
  attached to a deck transformation has monodromy equal to that deck transformation on the
  chosen lift.
* `TauCeti.Deck.IsRegular.deckEquivFiber_eq_fundamentalGroupEquivFiber`: the deck-to-fibre
  equivalence and monodromy-to-fibre equivalence agree under this comparison.

## References

This is a formal consequence of `TauCeti.Deck.IsRegular.fundamentalGroupEquiv`, which in turn
uses Junyan Xu's `IsQuotientCoveringMap.fundamentalGroupEquiv` from
`Mathlib.Topology.Homotopy.Lifting`.
-/

public section

namespace TauCeti

namespace Deck

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {x : X}

namespace IsRegular

/-- For a regular covering map `p : E → X` with simply connected total space, the deck group
is isomorphic to the opposite of the fundamental group of the base:
`deck p ≃* (FundamentalGroup X x)ᵐᵒᵖ`.

The opposite is the same convention as in `fundamentalGroupEquiv`: deck transformations and
fundamental-group monodromy are commuting left actions on the fibre. -/
-- The public `rfl` characterization lemmas below need this exposed under Lean's module
-- export rules, as in the nearby deck-to-fibre equivalences.
@[expose] noncomputable def deckFundamentalGroupEquiv [SimplyConnectedSpace E]
    (hreg : IsRegular p) (hp : IsCoveringMap p) (e : p ⁻¹' {x}) :
    deck p ≃* (FundamentalGroup X x)ᵐᵒᵖ :=
  (MulEquiv.opOp (deck p)).trans (MulEquiv.op (hreg.fundamentalGroupEquiv hp e).symm)

/-- The deck-to-fundamental-group equivalence sends a deck transformation to the opposite
of the loop class corresponding to the opposite deck transformation under
`fundamentalGroupEquiv`. -/
@[simp]
lemma deckFundamentalGroupEquiv_apply [SimplyConnectedSpace E]
    (hreg : IsRegular p) (hp : IsCoveringMap p) (e : p ⁻¹' {x}) (φ : deck p) :
    hreg.deckFundamentalGroupEquiv hp e φ =
      MulOpposite.op ((hreg.fundamentalGroupEquiv hp e).symm (MulOpposite.op φ)) :=
  rfl

/-- The inverse deck-to-fundamental-group equivalence sends `op γ` to the deck
transformation corresponding to `γ` under `fundamentalGroupEquiv`. -/
@[simp]
lemma deckFundamentalGroupEquiv_symm_op [SimplyConnectedSpace E]
    (hreg : IsRegular p) (hp : IsCoveringMap p) (e : p ⁻¹' {x}) (γ : FundamentalGroup X x) :
    (hreg.deckFundamentalGroupEquiv hp e).symm (MulOpposite.op γ) =
      (hreg.fundamentalGroupEquiv hp e γ).unop :=
  rfl

/-- The loop class attached to a deck transformation has monodromy equal to that deck
transformation on the chosen lift. -/
lemma deckFundamentalGroupEquiv_unop_monodromy [SimplyConnectedSpace E]
    (hreg : IsRegular p) (hp : IsCoveringMap p) (e : p ⁻¹' {x}) (φ : deck p) :
    (hp.monodromy ((hreg.deckFundamentalGroupEquiv hp e φ).unop).toPath e : E) = φ • (e : E) := by
  rw [deckFundamentalGroupEquiv_apply, MulOpposite.unop_op]
  exact fundamentalGroupEquiv_symm_op_monodromy hreg hp e φ

/-- A deck transformation corresponds to a loop class exactly when that loop class's
monodromy moves the chosen lift by the deck transformation. -/
lemma deckFundamentalGroupEquiv_apply_eq_op_iff [SimplyConnectedSpace E]
    (hreg : IsRegular p) (hp : IsCoveringMap p) (e : p ⁻¹' {x})
    (φ : deck p) (γ : FundamentalGroup X x) :
    hreg.deckFundamentalGroupEquiv hp e φ = MulOpposite.op γ ↔
      (hp.monodromy γ.toPath e : E) = φ • (e : E) := by
  constructor
  · intro h
    have hunop : (hreg.deckFundamentalGroupEquiv hp e φ).unop = γ := by
      rw [h, MulOpposite.unop_op]
    rw [← hunop]
    exact deckFundamentalGroupEquiv_unop_monodromy hreg hp e φ
  · intro hmono
    have hF : hreg.fundamentalGroupEquiv hp e γ = MulOpposite.op φ :=
      (fundamentalGroupEquiv_apply_eq_iff hreg hp e γ (MulOpposite.op φ)).2
        (by simpa [eq_comm] using hmono)
    have hsymm : (hreg.deckFundamentalGroupEquiv hp e).symm (MulOpposite.op γ) = φ := by
      rw [deckFundamentalGroupEquiv_symm_op, hF, MulOpposite.unop_op]
    rw [← hsymm]
    exact (hreg.deckFundamentalGroupEquiv hp e).apply_symm_apply (MulOpposite.op γ)

/-- The inverse comparison is characterized by the same monodromy formula. -/
lemma deckFundamentalGroupEquiv_symm_op_eq_iff [SimplyConnectedSpace E]
    (hreg : IsRegular p) (hp : IsCoveringMap p) (e : p ⁻¹' {x})
    (γ : FundamentalGroup X x) (φ : deck p) :
    (hreg.deckFundamentalGroupEquiv hp e).symm (MulOpposite.op γ) = φ ↔
      (hp.monodromy γ.toPath e : E) = φ • (e : E) := by
  rw [← deckFundamentalGroupEquiv_apply_eq_op_iff hreg hp e φ γ]
  constructor
  · intro h
    rw [← h]
    exact (hreg.deckFundamentalGroupEquiv hp e).apply_symm_apply (MulOpposite.op γ)
  · intro h
    rw [← h]
    exact (hreg.deckFundamentalGroupEquiv hp e).symm_apply_apply φ

/-- A deck transformation maps to the identity loop class exactly when it fixes the chosen
lift. -/
lemma deckFundamentalGroupEquiv_eq_one_iff [SimplyConnectedSpace E]
    (hreg : IsRegular p) (hp : IsCoveringMap p) (e : p ⁻¹' {x}) (φ : deck p) :
    hreg.deckFundamentalGroupEquiv hp e φ = 1 ↔ φ • (e : E) = e := by
  rw [← MulOpposite.op_one, deckFundamentalGroupEquiv_apply_eq_op_iff]
  have hmon : (hp.monodromy (1 : FundamentalGroup X x).toPath e : E) = e := by
    exact congrArg Subtype.val ((fundamentalGroupEquiv_eq_one_iff hreg hp e 1).1 (by simp))
  rw [hmon]
  constructor
  · intro h
    exact h.symm
  · intro h
    exact h.symm

/-- Under the deck-to-fundamental-group comparison, the deck-to-fibre equivalence for a
regular cover agrees with the monodromy equivalence from `π₁` to the same fibre. -/
lemma deckEquivFiber_eq_fundamentalGroupEquivFiber [SimplyConnectedSpace E]
    (hreg : IsRegular p) (hp : IsCoveringMap p) (e : p ⁻¹' {x}) (φ : deck p) :
    deckEquivFiber hp hreg e φ =
      IsCoveringMap.fundamentalGroupEquivFiber hp e
        ((hreg.deckFundamentalGroupEquiv hp e φ).unop) := by
  ext
  rw [deckEquivFiber_apply_coe, IsCoveringMap.fundamentalGroupEquivFiber_apply_coe,
    deckFundamentalGroupEquiv_unop_monodromy]
  exact (deck.smul_eq_apply φ (e : E)).symm

end IsRegular

end Deck

end TauCeti
