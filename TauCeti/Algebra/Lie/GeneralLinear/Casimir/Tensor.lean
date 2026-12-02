/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Compact Casimir expansion for factor actions

In the sum of the factor actions, the interactions with one distinguished factor can be
isolated one at a time. The Casimir of the remaining factors retains all their mutual
interactions. This identity applies to endomorphisms on any common tensor product.
-/

public section

namespace TauCeti

open Finset
open scoped InnerProductSpace

private theorem add_sum_mul_add_sum {A ι : Type*} [Ring A] [Fintype ι]
    (x y : A) (u v : ι → A) :
    (x + ∑ i, u i) * (y + ∑ i, v i) =
      x * y + (∑ i, u i) * (∑ i, v i) +
        ∑ i, ((x + u i) * (y + v i) - x * y - u i * v i) := by
  have h (i : ι) : (x + u i) * (y + v i) - x * y - u i * v i =
      x * v i + u i * y := by
    rw [add_mul, mul_add, mul_add]
    abel
  simp_rw [h, sum_add_distrib, ← mul_sum, ← sum_mul]
  rw [add_mul, mul_add, mul_add]
  abel

/-- For matrix-unit actions on a common tensor product, the Casimir of the total action is the
sum of the distinguished-factor Casimir, the Casimir of the remaining factors together, and
the mixed terms involving the distinguished factor one slot at a time. Each mixed term is the
two-factor Casimir minus its two individual Casimirs. -/
theorem glRelationCasimir_sum_slots {n ι A : Type*} [Fintype n] [Fintype ι] [Ring A]
    (r : n → n → Prop) [DecidableRel r] (A₀ : n → n → A) (B : ι → n → n → A) :
    let Q (T : n → n → A) := ∑ a, ∑ b ∈ univ.filter (r a), T a b * T b a
    let Bsum (a b : n) := ∑ i, B i a b
    Q (A₀ + Bsum) = Q A₀ + Q Bsum + ∑ i, (Q (A₀ + B i) - Q A₀ - Q (B i)) := by
  dsimp only [Pi.add_apply]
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
  exact add_sum_mul_add_sum (A₀ a b) (A₀ b a) (fun i ↦ B i a b) (fun i ↦ B i b a)

/-- For a total-action eigenvector, bounds on each two-factor and individual-factor quadratic
form give an eigenvalue increment of at least `δ` per slot. The remaining-factor Casimir is
assumed nonnegative at the vector. -/
theorem le_eigenvalue_of_glRelationCasimir_slot_bounds {n ι H : Type*}
    [Fintype n] [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (r : n → n → Prop) [DecidableRel r]
    (A₀ : n → n → Module.End ℂ H) (B : ι → n → n → Module.End ℂ H) :
    let Q (T : n → n → Module.End ℂ H) := ∑ a, ∑ b ∈ univ.filter (r a), T a b * T b a
    let Bsum (a b : n) := ∑ i, B i a b
    ∀ {z : H} {C U δ θ : ℝ}, z ≠ 0 → Q (A₀ + Bsum) z = (θ : ℂ) • z →
      Q A₀ z = (C : ℂ) • z → 0 ≤ RCLike.re ⟪z, Q Bsum z⟫_ℂ →
      (∀ i, (C + U + δ) * ‖z‖ ^ 2 ≤ RCLike.re ⟪z, Q (A₀ + B i) z⟫_ℂ) →
      (∀ i, RCLike.re ⟪z, Q (B i) z⟫_ℂ ≤ U * ‖z‖ ^ 2) →
      C + (Fintype.card ι : ℝ) * δ ≤ θ := by
  intro Q Bsum z C U δ θ hz hθ hC hrest hpair hslot
  have hre (c : ℝ) : RCLike.re ⟪z, (c : ℂ) • z⟫_ℂ = c * ‖z‖ ^ 2 := by
    rw [inner_smul_right]
    change RCLike.re (RCLike.ofReal c * ⟪z, z⟫_ℂ) = c * ‖z‖ ^ 2
    rw [RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
  have hform := congrArg (fun f : Module.End ℂ H ↦ RCLike.re ⟪z, f z⟫_ℂ)
    (glRelationCasimir_sum_slots r A₀ B)
  change RCLike.re ⟪z, Q (A₀ + Bsum) z⟫_ℂ =
    RCLike.re ⟪z, (Q A₀ + Q Bsum + ∑ i, (Q (A₀ + B i) - Q A₀ - Q (B i))) z⟫_ℂ at hform
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, inner_add_right,
    inner_sub_right, inner_sum, map_add, map_sub, map_sum, hθ, hC, hre] at hform
  have hsum : (∑ _i : ι, δ * ‖z‖ ^ 2) ≤ ∑ i,
      (RCLike.re ⟪z, Q (A₀ + B i) z⟫_ℂ - C * ‖z‖ ^ 2 - RCLike.re ⟪z, Q (B i) z⟫_ℂ) :=
    sum_le_sum fun i _ ↦ by linarith only [hpair i, hslot i]
  rw [sum_const, card_univ, nsmul_eq_mul] at hsum
  have hmul : (C + (Fintype.card ι : ℝ) * δ) * ‖z‖ ^ 2 ≤ θ * ‖z‖ ^ 2 := by
    rw [add_mul, mul_assoc]
    linarith only [hform, hrest, hsum]
  exact le_of_mul_le_mul_right hmul (pow_pos (norm_pos_iff.mpr hz) 2)

end TauCeti
