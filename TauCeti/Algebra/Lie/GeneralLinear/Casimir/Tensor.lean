/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Relation
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Compact Casimir expansion for factor actions

The Casimir of a sum of actions separates into the distinguished-factor Casimir,
the Casimir of all other factors together, and the mixed terms for each slot.
-/

public section

namespace TauCeti

open Finset
open scoped InnerProductSpace

/-- Expand the total Casimir using one distinguished factor. Its mixed term with each slot
is the two-factor Casimir minus the individual Casimirs. -/
theorem relationCasimirOf_add_sum {n ι A : Type*} [Fintype n] [Fintype ι] [Ring A]
    (r : n → n → Prop) [DecidableRel r] (A₀ : n → n → A) (B : ι → n → n → A) :
    let Bsum (a b : n) := ∑ i, B i a b
    relationCasimirOf r (A₀ + Bsum) = relationCasimirOf r A₀ + relationCasimirOf r Bsum +
      ∑ i, (relationCasimirOf r (A₀ + B i) - relationCasimirOf r A₀ -
        relationCasimirOf r (B i)) := by
  simp only [relationCasimirOf_def, Pi.add_apply]
  let mix (a b : n) (i : ι) :=
    (A₀ a b + B i a b) * (A₀ b a + B i b a) - A₀ a b * A₀ b a - B i a b * B i b a
  have hmove : (∑ a, ∑ b ∈ univ.filter (r a), ∑ i, mix a b i) =
      ∑ i, ∑ a, ∑ b ∈ univ.filter (r a), mix a b i := calc
    _ = ∑ a, ∑ i, ∑ b ∈ univ.filter (r a), mix a b i :=
      sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := sum_comm
  simp_rw [← sum_sub_distrib]
  dsimp only [mix] at hmove
  rw [← hmove]
  simp_rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  have hmix (i : ι) : mix a b i = A₀ a b * B i b a + B i a b * A₀ b a := by
    simp only [mix, add_mul, mul_add]
    abel
  -- Evaluate the pointwise sum at `a, b` and fold its mixed terms back into `mix`.
  change (_ + ∑ i, B i a b) * (_ + ∑ i, B i b a) = _ + _ + ∑ i, mix a b i
  simp_rw [hmix, sum_add_distrib, ← mul_sum, ← sum_mul, add_mul, mul_add]
  abel

/-- Two-factor and individual-slot bounds give at least `δ` per slot for a total-action
eigenvector when the remaining-factor Casimir is nonnegative at that vector. -/
theorem le_eigenvalue_of_relationCasimirOf_slot_bounds {𝕜 n ι H : Type*}
    [RCLike 𝕜] [Fintype n] [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (r : n → n → Prop) [DecidableRel r]
    (A₀ : n → n → Module.End 𝕜 H) (B : ι → n → n → Module.End 𝕜 H) :
    let Bsum (a b : n) := ∑ i, B i a b
    ∀ {z : H} {C U δ θ : ℝ}, z ≠ 0 → relationCasimirOf r (A₀ + Bsum) z = (θ : 𝕜) • z →
      relationCasimirOf r A₀ z = (C : 𝕜) • z →
      0 ≤ RCLike.re ⟪z, relationCasimirOf r Bsum z⟫_𝕜 →
      (∀ i, (C + U + δ) * ‖z‖ ^ 2 ≤ RCLike.re ⟪z, relationCasimirOf r (A₀ + B i) z⟫_𝕜) →
      (∀ i, RCLike.re ⟪z, relationCasimirOf r (B i) z⟫_𝕜 ≤ U * ‖z‖ ^ 2) →
      C + (Fintype.card ι : ℝ) * δ ≤ θ := by
  intro Bsum z C U δ θ hz hθ hC hrest hpair hslot
  have hre (c : ℝ) : RCLike.re ⟪z, (c : 𝕜) • z⟫_𝕜 = c * ‖z‖ ^ 2 := by
    rw [inner_smul_real_right, RCLike.smul_re, inner_self_eq_norm_sq]
  have hform := congrArg (fun f : Module.End 𝕜 H ↦ RCLike.re ⟪z, f z⟫_𝕜)
    (relationCasimirOf_add_sum r A₀ B)
  dsimp only [Bsum] at hθ hrest
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, inner_add_right,
    inner_sub_right, inner_sum, map_add, map_sub, map_sum, hθ, hC,
    hre] at hform
  have hsum : (∑ _i : ι, δ * ‖z‖ ^ 2) ≤ ∑ i,
      (RCLike.re ⟪z, relationCasimirOf r (A₀ + B i) z⟫_𝕜 - C * ‖z‖ ^ 2 -
        RCLike.re ⟪z, relationCasimirOf r (B i) z⟫_𝕜) :=
    sum_le_sum fun i _ ↦ by linarith only [hpair i, hslot i]
  rw [sum_const, card_univ, nsmul_eq_mul] at hsum
  have hmul : (C + (Fintype.card ι : ℝ) * δ) * ‖z‖ ^ 2 ≤ θ * ‖z‖ ^ 2 := by
    rw [add_mul, mul_assoc]
    linarith only [hform, hrest, hsum]
  exact le_of_mul_le_mul_right hmul (pow_pos (norm_pos_iff.mpr hz) 2)

end TauCeti
