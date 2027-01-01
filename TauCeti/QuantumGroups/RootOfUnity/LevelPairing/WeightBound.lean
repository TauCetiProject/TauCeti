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

Let `P` be a finite reduced root datum with a base, a symmetrizer `d` and a level `ℓ`, and put
`ℓ_β = ℓ / gcd(ℓ, d_β)` (`TauCeti.rootLevel`). The canonical form of the level-`ℓ` pairing has the
quadratic form `q(v) = ∑_β (⟨v, β^∨⟩ / ℓ_β)²` on the weight lattice. It is positive semidefinite,
and it vanishes at the weights orthogonal to all coroots, so it can be degenerate.

This file proves `q(μ) ≤ q(λ)` for every weight `μ` of the Weyl character `χ(λ)`, that is for every
`μ` at which the coefficient of `χ(λ)` is not zero. The weight `λ` need not be dominant.

The values of `q` are rational. But `ℓ² q(v) = ∑_β gcd(ℓ, d_β)² ⟨v, β^∨⟩²` is the quadratic form of
an invariant form with integer values, so the inequality follows from
`RootPairing.InvariantForm.form_self_le_of_coeff_weylCharacter_ne_zero`.

## Main results

* `RootPairing.IsSymmetrizer.sum_sq_coroot'_div_rootLevel_le_of_coeff_weylCharacter_ne_zero`: the
  inequality `q(μ) ≤ q(λ)`.
-/

public section

open TauCeti

namespace RootPairing

/-- **The level-`ℓ` form on the weights of a Weyl character**: if the coefficient of `χ(λ)` at `μ`
is not zero, then `q(μ) ≤ q(λ)`, for the positive semidefinite quadratic form
`q(v) = ∑_β (⟨v, β^∨⟩ / ℓ_β)²`, which can be degenerate. Here `P` is a finite reduced root datum
with a base and a symmetrizer `d`, and the values of `q` are taken in any ordered field `K`. The
weight `λ` need not be dominant. For `ℓ = 0` both sides are `0`. -/
theorem IsSymmetrizer.sum_sq_coroot'_div_rootLevel_le_of_coeff_weylCharacter_ne_zero
    {ι M N : Type*} (K : Type*) [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
    [P.IsReduced] [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d : ι → ℕ}
    (hd : P.IsSymmetrizer d) (ℓ : ℕ) {b : P.Base} {lam mu : M}
    (h : (weylCharacter P b lam).coeff mu ≠ 0) :
    ∑ i, ((P.coroot' i mu : K) / rootLevel d ℓ i) ^ 2 ≤
      ∑ i, ((P.coroot' i lam : K) / rootLevel d ℓ i) ^ 2 := by
  obtain rfl | hℓ := eq_or_ne ℓ 0
  · simp [rootLevel_def]
  have : NeZero ℓ := ⟨hℓ⟩
  let c : ι → ℤ := fun i ↦ (ℓ.gcd (d i) : ℤ) ^ 2
  have hinv (i j : ι) : c (P.reflectionPerm i j) = c j := by simp only [c, hd.apply_reflectionPerm]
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
