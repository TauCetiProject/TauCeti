/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.GroupTheory.FreeGroup.Growth

/-!
# Counting matrices of bounded norm in a subgroup containing a free family

Use the maximum absolute row sum (the operator norm for the sup norm). Over a discrete
proper normed ring such as `ℤ`, every norm ball contains only finitely many matrices.
A free pair in a subgroup of `GL n ℤ` with both norms at most `c > 1` gives at least
`2 ^ k` matrices up to norm `c ^ k`, and at least `T ^ (Real.logb c 2) / 2` up to norm
`T ≥ 1`. The estimates count elements of the subgroup itself, with no assumption on
the stabilizers of any action.

## References

* Z. Gao and P. Habegger, *Heights in families of abelian varieties and the Geometric
  Bogomolov Conjecture*, proof of Lemma 5.2.
-/

public section

open scoped Matrix.Norms.Operator

namespace Subgroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [NormedRing R]
  [ProperSpace R] [DiscreteTopology R] (Γ : Subgroup (GL n R))

/-- Only finitely many matrices in `Γ` have operator norm at most `T`. -/
theorem finite_setOf_linfty_opNorm_le (T : ℝ) :
    {g : Γ | ‖(g.val : Matrix n n R)‖ ≤ T}.Finite := by
  -- The operator norm induces the product topology on the entries.
  have hb : IsCompact (Metric.closedBall (0 : Matrix n n R) T) := isCompact_closedBall _ _
  have h : {A : Matrix n n R | ‖A‖ ≤ T}.Finite := by
    simpa [Metric.closedBall] using hb.finite_of_discrete
  exact h.preimage (Units.val_injective.comp Γ.subtype_injective).injOn

variable [NormOneClass R] {ι : Type*} [Fintype ι] {f : ι → Γ} {c T : ℝ}

omit [ProperSpace R] [DiscreteTopology R] [Fintype ι] in
private theorem linfty_opNorm_bounds (hf : ∀ i, ‖((f i).val : Matrix n n R)‖ ≤ c) :
    ‖((1 : Γ).val : Matrix n n R)‖ ≤ 1 ∧
    ∀ i (g : Γ), ‖((f i * g).val : Matrix n n R)‖ ≤ c * ‖(g.val : Matrix n n R)‖ := by
  constructor
  · rw [Subgroup.coe_one, Units.val_one, ← Matrix.diagonal_one,
      Matrix.linfty_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    simp
  · intro i g
    rw [Subgroup.coe_mul, Units.val_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hf i) (norm_nonneg _))

/-- A free family of `d` matrices in `Γ` of operator norm at most `c` gives at least
`d ^ k` distinct matrices of operator norm at most `c ^ k`. -/
theorem pow_le_ncard_linfty_opNorm_le_of_injective_lift
    (hf : Function.Injective (FreeGroup.lift f))
    (hb : ∀ i, ‖((f i).val : Matrix n n R)‖ ≤ c) (k : ℕ) :
    Fintype.card ι ^ k ≤ {g : Γ | ‖(g.val : Matrix n n R)‖ ≤ c ^ k}.ncard := by
  obtain ⟨h1, hm⟩ := Γ.linfty_opNorm_bounds hb
  by_cases hc : 0 ≤ c
  case neg =>
    have : IsEmpty ι := ⟨fun i ↦ hc ((norm_nonneg _).trans (hb i))⟩
    cases k with
    | zero =>
      rw [pow_zero, pow_zero]
      exact (Set.ncard_pos (Γ.finite_setOf_linfty_opNorm_le 1)).mpr ⟨1, h1⟩
    | succ k => simp
  obtain ⟨s, hs, h⟩ := FreeGroup.exists_finset_card_eq_pow_of_injective_lift
    (H := fun g : Γ ↦ ‖(g.val : Matrix n n R)‖) hf hc h1 hm k
  rw [← hs, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun g hg ↦ h g hg) (Γ.finite_setOf_linfty_opNorm_le _)

/-- The operator norm ball of radius `T ≥ 1` in a matrix group containing a free family
of size `d` and norm at most `c > 1` contains at least `T ^ (Real.logb c d) / d` elements. -/
theorem rpow_div_le_ncard_linfty_opNorm_le_of_injective_lift
    (hf : Function.Injective (FreeGroup.lift f)) (hc : 1 < c)
    (hb : ∀ i, ‖((f i).val : Matrix n n R)‖ ≤ c) (hT : 1 ≤ T) :
    T ^ Real.logb c (Fintype.card ι) / Fintype.card ι ≤
      ({g : Γ | ‖(g.val : Matrix n n R)‖ ≤ T}.ncard : ℝ) := by
  obtain ⟨h1, hm⟩ := Γ.linfty_opNorm_bounds hb
  obtain ⟨s, hs, h⟩ := FreeGroup.exists_finset_rpow_div_le_card_of_injective_lift
    (H := fun g : Γ ↦ ‖(g.val : Matrix n n R)‖) hf hc h1 hm hT
  refine hs.trans (Nat.cast_le.mpr ?_)
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun g hg ↦ h g hg) (Γ.finite_setOf_linfty_opNorm_le _)

end Subgroup
