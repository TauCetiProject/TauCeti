/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.LongestElement
public import TauCeti.QuantumGroups.RootOfUnity.LevelPairing.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Weighted
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.WeylCharacter

/-!
# The level-`ℓ` form on the weights of a Weyl character

Let `P` be a finite reduced root datum with a base, let `d` assign a natural number to each root,
and let `ℓ` be a natural number. Put `ℓ_β = ℓ / gcd(ℓ, d_β)` (`TauCeti.rootLevel`), and suppose that
the numbers `ℓ_β` are invariant under the reflections. They are if `d` is a symmetrizer
(`RootPairing.IsSymmetrizer.rootLevel_reflectionPerm`), and also if `d` is constant. Consider the
quadratic form `q(v) = ∑_β (⟨v, β^∨⟩ / ℓ_β)²` on the weight lattice. It is positive semidefinite,
and it vanishes at the weights orthogonal to all coroots, so it can be degenerate. If `d` is a
symmetrizer and `ℓ > 0`, then `q` is the quadratic form of the canonical form of the level-`ℓ`
pairing.

This file proves `q(μ) ≤ q(λ)` for every weight `μ` of the Weyl character `χ(λ)`, that is for every
`μ` at which the coefficient of `χ(λ)` is not zero. The weight `λ` need not be dominant.

The values of `q` are rational. But for `ℓ > 0`, `ℓ² q(v) = ∑_β gcd(ℓ, d_β)² ⟨v, β^∨⟩²` is the
quadratic form of an invariant form with integer values, so the inequality follows from
`RootPairing.InvariantForm.form_self_le_of_coeff_weylCharacter_ne_zero`. For `ℓ = 0` all `ℓ_β` are
`0`, so `q = 0` by the convention `a / 0 = 0`, and the inequality is trivial.

## Main results

* `RootPairing.sum_sq_coroot'_div_rootLevel_le_of_coeff_weylCharacter_ne_zero`: the inequality
  `q(μ) ≤ q(λ)`.
-/

public section

open TauCeti

namespace RootPairing

/-- **The level-`ℓ` form on the weights of a Weyl character**: if the coefficient of `χ(λ)` at `μ`
is not zero, then `q(μ) ≤ q(λ)`, for the positive semidefinite quadratic form
`q(v) = ∑_β (⟨v, β^∨⟩ / ℓ_β)²`, which can be degenerate. Here `P` is a finite reduced root datum
with a base, the numbers `ℓ_β = ℓ / gcd(ℓ, d_β)` are invariant under the reflections, and the values
of `q` are taken in any linearly ordered field `K`. The weight `λ` need not be dominant. For `ℓ = 0`
both sides are `0`, since `a / 0 = 0`. -/
theorem sum_sq_coroot'_div_rootLevel_le_of_coeff_weylCharacter_ne_zero
    {ι M N : Type*} (K : Type*) [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
    [P.IsReduced] [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d : ι → ℕ}
    {ℓ : ℕ} (hl : ∀ i j, rootLevel d ℓ (P.reflectionPerm i j) = rootLevel d ℓ j) {b : P.Base}
    {lam mu : M} (h : (weylCharacter P b lam).coeff mu ≠ 0) :
    ∑ i, ((P.coroot' i mu : K) / rootLevel d ℓ i) ^ 2 ≤
      ∑ i, ((P.coroot' i lam : K) / rootLevel d ℓ i) ^ 2 := by
  obtain rfl | hℓ := eq_or_ne ℓ 0
  · simp [rootLevel_def]
  have : NeZero ℓ := ⟨hℓ⟩
  let c : ι → ℤ := fun i ↦ (ℓ.gcd (d i) : ℤ) ^ 2
  -- `gcd(ℓ, d_β)` is determined by `ℓ_β`, since `ℓ_β gcd(ℓ, d_β) = ℓ` and `ℓ_β > 0`
  have hgcd (i j : ι) : ℓ.gcd (d (P.reflectionPerm i j)) = ℓ.gcd (d j) :=
    Nat.eq_of_mul_eq_mul_left (rootLevel_pos (d := d) j)
      (by rw [rootLevel_mul_gcd j, ← hl i j, rootLevel_mul_gcd])
  have hinv (i j : ι) : c (P.reflectionPerm i j) = c j := by simp only [c, hgcd]
  have hpos (i : ι) : 0 < c i :=
    pow_pos (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ (NeZero.pos ℓ))) 2
  -- the quadratic form is that of the weighted root form for `c`, divided by `ℓ²`
  have key (v : M) : ∑ i, ((P.coroot' i v : K) / rootLevel d ℓ i) ^ 2 =
      (P.weightedRootForm c v v : K) / (ℓ : K) ^ 2 := by
    rw [weightedRootForm_apply_apply, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hg : (rootLevel d ℓ i : K) * ℓ.gcd (d i) = ℓ := by exact_mod_cast rootLevel_mul_gcd i
    have h0 : (rootLevel d ℓ i : K) ≠ 0 := rootLevel_cast_ne_zero i
    have h1 : (ℓ.gcd (d i) : K) ≠ 0 :=
      right_ne_zero_of_mul (hg.trans_ne (Nat.cast_ne_zero.mpr hℓ))
    rw [← hg]
    push_cast [c]
    field_simp
  have hB := (P.weightedInvariantForm hinv hpos).form_self_le_of_coeff_weylCharacter_ne_zero
    (fun v ↦ by
      rw [weightedInvariantForm_form]
      exact P.weightedRootForm_self_nonneg (fun i ↦ (hpos i).le) v) h
  rw [weightedInvariantForm_form] at hB
  rw [key, key]
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr hB) (sq_nonneg _)

end RootPairing
