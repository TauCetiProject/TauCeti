/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Stirling.Basic
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import Mathlib.GroupTheory.Perm.Option
import TauCeti.GroupTheory.Perm.OrbitCount.Option

/-!
# Permutations counted by their number of cycles

The permutations of an `n`-element type with `k` cycles, fixed points counted, number `[n k]`,
the unsigned Stirling number of the first kind `Nat.stirlingFirst n k`.

The proof is by induction on the number of points, through Mathlib's decomposition
`Equiv.Perm.decomposeOption` of a permutation of `Option α` into the image of `none` and a
permutation of `α`. Inserting `none` as a fixed point adds one cycle; inserting it into a cycle
of `τ` keeps the number of cycles. This is the recurrence `Nat.stirlingFirst_succ_succ`.

The numbers `[n k]` are the coefficients of the rising factorial `x (x + 1) ⋯ (x + n - 1)`, so this
polynomial is the generating function of the number of cycles.

A permutation of `n` points with `k` cycles has sign `(-1) ^ (n - k)`. The signs of the permutations
with `k` cycles therefore sum to the signed Stirling number of the first kind
`s(n, k) = (-1) ^ (n - k) [n k]`, and the generating function of the number of cycles with each
permutation weighted by its sign is the falling factorial `x (x - 1) ⋯ (x - n + 1)`.

## Main results

* `Nat.card_orbitCount_option_succ` gives the recurrence for the count on `Option α`.
* `Nat.card_orbitCount_eq_stirlingFirst`: the permutations of an `n`-element type with `k`
  cycles number `Nat.stirlingFirst n k`.
* `Nat.sum_sign_filter_orbitCount_eq_signedStirlingFirst`: the signs of the permutations of an
  `n`-element type with `k` cycles sum to `TauCeti.signedStirlingFirst n k`.
* `TauCeti.sum_pow_orbitCount`: `∑ σ, x ^ c(σ) = x (x + 1) ⋯ (x + n - 1)`, where `c(σ)` is the
  number of cycles of `σ`.
* `TauCeti.sum_sign_mul_pow_orbitCount`: `∑ σ, sign σ * x ^ c(σ) = x (x - 1) ⋯ (x - n + 1)`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  Lemma 1.3.6 and Proposition 1.3.7.
* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley, 1994,
  (6.8).
-/

public section

open Equiv TauCeti

namespace Nat

variable {α : Type*}

/-- The number of permutations of `Option α` with `k + 1` cycles is the number of permutations of
`α` with `k` cycles plus `#α` times the number with `k + 1` cycles. -/
theorem card_orbitCount_option_succ [Fintype α] (k : ℕ) :
    Nat.card {σ : Perm (Option α) // orbitCount σ = k + 1} =
      Nat.card {τ : Perm α // orbitCount τ = k} +
        Fintype.card α * Nat.card {τ : Perm α // orbitCount τ = k + 1} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  -- Sum over the image `i` of `none` and the induced permutation `τ` of `α`.
  rw [← (Perm.decomposeOption (α := α)).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_option]
  simp [Perm.decomposeOption_symm_apply, ← Perm.one_def]

/-- **Permutations by number of cycles** (Stanley EC1, Lemma 1.3.6; Graham–Knuth–Patashnik
(6.8)): the permutations of an `n`-element type with `k` cycles, fixed points counted, number
`[n k]`. -/
theorem card_orbitCount_eq_stirlingFirst [Fintype α] (k : ℕ) :
    Nat.card {σ : Perm α // orbitCount σ = k} = Nat.stirlingFirst (Fintype.card α) k := by
  classical
  refine Fintype.induction_empty_option (P := fun α _ ↦ ∀ k,
    Nat.card {σ : Perm α // orbitCount σ = k} = Nat.stirlingFirst (Fintype.card α) k)
    (fun α β _ e ih k ↦ ?_) (fun k ↦ ?_) (fun α _ ih k ↦ ?_) α k
  · let := Fintype.ofEquiv β e.symm
    rw [← Fintype.card_congr e, ← ih k]
    exact Nat.card_congr ((e.permCongr.subtypeEquiv fun σ ↦ by
      rw [orbitCount_permCongr])).symm
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun _ ↦ 0 = k) fun σ ↦ by
      rw [Subsingleton.elim σ 1, orbitCount_one, Nat.card_of_isEmpty])]
    cases k with
    | zero => simp
    | succ k => simp
  · rw [Fintype.card_option]
    cases k with
    | zero =>
      rw [Nat.stirlingFirst_succ_zero, Nat.card_eq_zero]
      exact Or.inl ⟨fun σ ↦ (Perm.orbitCount_pos σ.val).ne' σ.property⟩
    | succ k =>
      rw [card_orbitCount_option_succ, ih, ih, Nat.stirlingFirst_succ_succ, add_comm]

/-- **Signed count of permutations by number of cycles**: the signs of the permutations of an
`n`-element type with `k` cycles, fixed points counted, sum to the signed Stirling number of the
first kind `s(n, k) = (-1) ^ (n - k) [n k]`. -/
theorem sum_sign_filter_orbitCount_eq_signedStirlingFirst [Fintype α] [DecidableEq α] (k : ℕ) :
    ∑ σ : Perm α with orbitCount σ = k, (Perm.sign σ : ℤ) =
      signedStirlingFirst (Fintype.card α) k := by
  -- Every summand is `(-1) ^ (n - k)`, and there are `[n k]` of them.
  rw [Finset.sum_eq_card_nsmul (b := (-1) ^ (Fintype.card α - k)) fun σ hσ ↦ ?_,
    signedStirlingFirst_def, ← card_orbitCount_eq_stirlingFirst]
  · simp [Fintype.card_subtype, mul_comm]
  · simp [Perm.sign_eq_neg_one_pow_card_sub_orbitCount, (Finset.mem_filter.mp hσ).2]

end Nat

namespace TauCeti

open Polynomial in
/-- **The generating function of cycle counts** (Stanley EC1, Proposition 1.3.7): the sum of
`x ^ c(σ)` over the permutations of a finite type `α`, where `c(σ)` is the number of cycles of `σ`
with fixed points counted, is the rising factorial `x (x + 1) ⋯ (x + |α| - 1)`. -/
theorem sum_pow_orbitCount {R : Type*} [CommSemiring R] (α : Type*) [Fintype α] [DecidableEq α]
    (x : R) :
    ∑ σ : Perm α, x ^ orbitCount σ = ∏ j ∈ Finset.range (Fintype.card α), (x + j) := by
  have h : ∑ σ : Perm α, (X : R[X]) ^ orbitCount σ = ascPochhammer R (Fintype.card α) := by
    ext k
    rw [coeff_ascPochhammer, ← Nat.card_orbitCount_eq_stirlingFirst, Nat.card_eq_fintype_card,
      Fintype.card_subtype, finsetSum_coeff]
    simp [coeff_X_pow, eq_comm]
  rw [← ascPochhammer_eval_eq_prod_range, ← h, eval_finsetSum]
  simp

/-- **The signed generating function of cycle counts**: the sum of `sign σ * x ^ c(σ)` over the
permutations of a finite type `α`, where `c(σ)` is the number of cycles of `σ` with fixed points
counted, is the falling factorial `x (x - 1) ⋯ (x - |α| + 1)`. -/
theorem sum_sign_mul_pow_orbitCount {R : Type*} [CommRing R] (α : Type*) [Fintype α]
    [DecidableEq α] (x : R) :
    ∑ σ : Perm α, ((Perm.sign σ : ℤ) : R) * x ^ orbitCount σ =
      ∏ j ∈ Finset.range (Fintype.card α), (x - j) := by
  -- Up to the factor `(-1) ^ |α|`, this is `sum_pow_orbitCount` at `-x`.
  refine ((isUnit_neg_one (α := R)).pow (Fintype.card α)).mul_left_cancel ?_
  calc (-1) ^ Fintype.card α * ∑ σ : Perm α, ((Perm.sign σ : ℤ) : R) * x ^ orbitCount σ
      = ∑ σ : Perm α, (-x) ^ orbitCount σ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [← mul_assoc, σ.neg_one_pow_card_mul_sign, ← neg_pow]
    _ = (-1) ^ Fintype.card α * ∏ j ∈ Finset.range (Fintype.card α), (x - j) := by
        rw [sum_pow_orbitCount, ← ascPochhammer_eval_eq_prod_range,
          ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_prod_range]

end TauCeti
