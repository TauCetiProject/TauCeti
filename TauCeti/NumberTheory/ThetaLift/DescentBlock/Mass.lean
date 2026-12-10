/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import TauCeti.NumberTheory.ThetaLift.DescentBlock.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.NumberTheory.MulChar.Real

/-!
# The mass of the descent block datum

Over finite residue rings, the squared norms of the descent block datum
`TauCeti.ThetaLift.descentBlockDatum` sum to the product over the twist places of the number of
invertible top blocks times the number of lower blocks. The chosen places contribute one matrix
each, the inclusion, and the character values have norm one on the invertible top blocks.

## Main results

* `TauCeti.ThetaLift.sum_norm_sq_descentBlockDatum`: the squared norms of the block datum sum to
  `∏ w, Nat.card (GL ι (L w)) * Nat.card (L w) ^ (Nat.card ι * Nat.card κ)`.

## Provenance

The count is the finite mass `New.DescentPair.blockMass` of `New.DescentPair.blockFn_normSq` in
`grh/src/New/Determinant/Norms/AdjointThetaLift.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). The count adapts that of TauCetiProject/TauCeti#51648 by sqrt-of-2, stated
there for a single pair of residue rings.
-/

public section

open Matrix

namespace TauCeti.ThetaLift

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {C T : Type*}
  [Fintype C] [DecidableEq C] [Fintype T] [DecidableEq T] {K : C → Type*} {L : T → Type*}
  [∀ w, Zero (K w)] [∀ w, One (K w)] [∀ w, Fintype (K w)] [∀ w, CommRing (L w)]
  [∀ w, Fintype (L w)]

/-- **The mass of the block datum.** Over finite residue rings, the squared norms of the block
datum sum to the product over the twist places of the number of invertible top blocks times the
number of lower blocks. -/
theorem sum_norm_sq_descentBlockDatum {R : Type*} [NormedCommRing R] [NormMulClass R]
    [NormOneClass R] (χ : ∀ w, MulChar (L w) R) :
    ∑ X : ∀ w, Matrix (ι ⊕ κ) ι (K w), ∑ Y : ∀ w, Matrix (ι ⊕ κ) ι (L w),
        ‖descentBlockDatum χ X Y‖ ^ 2 =
      ∏ w, (Nat.card (GL ι (L w)) * Nat.card (L w) ^ (Nat.card ι * Nat.card κ) : ℝ) := by
  classical
  -- the squared norm splits into an indicator at the chosen places and one per twist place
  have hsplit (X : ∀ w, Matrix (ι ⊕ κ) ι (K w)) (Y : ∀ w, Matrix (ι ⊕ κ) ι (L w)) :
      ‖descentBlockDatum χ X Y‖ ^ 2 = (if X = fun _ ↦ fromRows 1 0 then 1 else 0) *
        ∏ w, (if IsUnit (Y w).toRows₁ then 1 else 0 : ℝ) := by
    by_cases hX : ∀ w, X w = fromRows 1 0
    · rw [descentBlockDatum_def, ite_eq_left hX, ite_eq_left (funext hX), one_mul, norm_prod,
        ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      split_ifs with hu
      · rw [← ((isUnit_iff_isUnit_det _).mp hu).unit_spec, (χ w).norm_apply_unit, one_pow]
      · rw [(χ w).map_nonunit (mt (isUnit_iff_isUnit_det _).mpr hu), norm_zero,
          zero_pow two_ne_zero]
    · rw [descentBlockDatum_def, ite_eq_right hX, ite_eq_right fun h ↦ hX (congrFun h),
        norm_zero, zero_pow two_ne_zero, zero_mul]
  simp only [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, one_mul]
  rw [← Fintype.prod_sum fun w (Y : Matrix (ι ⊕ κ) ι (L w)) ↦
    (if IsUnit Y.toRows₁ then 1 else 0 : ℝ)]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  -- the twist place `w` contributes the number of matrices with invertible top block
  rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    natCard_isUnit_toRows₁, Nat.cast_mul, Nat.cast_pow]

end TauCeti.ThetaLift
