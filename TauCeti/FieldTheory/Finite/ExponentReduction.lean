/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic

/-!
# Finite-field exponent reduction

Over a finite field `F` of cardinality `q`, every nonzero element satisfies `t ^ (q - 1) = 1`, so
monomials `∏ i, x i ^ g i` can be reduced to exponents strictly below `q` without changing
evaluations on `κ → F` or increasing degrees.

* `TauCeti.reducedExponent`: the reduced exponent `if k = 0 then 0 else (k - 1) % (q - 1) + 1`.
* `TauCeti.reducedExponentVec`, `TauCeti.reducedExponentVec_apply`: coordinatewise exponent
  reduction into `κ → Fin q` for `2 ≤ q`.
* `TauCeti.reducedExponent_def`, `TauCeti.reducedExponent_lt`, `TauCeti.reducedExponent_le`,
  `TauCeti.reducedExponent_zero`, `TauCeti.reducedExponent_eq_zero_iff`,
  `TauCeti.reducedExponent_zero_left`, `TauCeti.reducedExponent_one_left`,
  `TauCeti.reducedExponent_one`, `TauCeti.reducedExponent_eq_self_of_lt`,
  `TauCeti.reducedExponent_reducedExponent`, `TauCeti.reducedExponent_modEq`: defining equation,
  normal forms, and bounds.
* `TauCeti.pow_reducedExponent`: `t ^ reducedExponent (Nat.card F) k = t ^ k` for every `t : F`
  (also holding when `F` is infinite, where `Nat.card F = 0` and `reducedExponent 0 k = k`).
* `TauCeti.sum_prod_pow_fiberwise`: regrouping a weighted sum of monomials by their reduced
  exponent vectors.
-/

public section

namespace TauCeti

open Finset

/-- Reduces an exponent `k` modulo `q - 1` into `{0, ..., q - 1}` while preserving `0` and the
nonzero exponents modulo `q - 1`, so `t ^ reducedExponent (Nat.card F) k = t ^ k` over a finite
field `F`. -/
def reducedExponent (q k : ℕ) : ℕ :=
  if k = 0 then 0 else (k - 1) % (q - 1) + 1

/-- Explicit formula for the reduced exponent `reducedExponent q k`. -/
theorem reducedExponent_def (q k : ℕ) :
    reducedExponent q k = if k = 0 then 0 else (k - 1) % (q - 1) + 1 := by
  rfl

/-- Reducing exponent `0` yields `0`. -/
@[simp]
theorem reducedExponent_zero (q : ℕ) : reducedExponent q 0 = 0 := by
  unfold reducedExponent
  simp

/-- A reduced exponent is `0` if and only if the original exponent is `0`. -/
@[simp]
theorem reducedExponent_eq_zero_iff (q k : ℕ) : reducedExponent q k = 0 ↔ k = 0 := by
  unfold reducedExponent
  split_ifs with hk <;> simp [hk]

/-- With modulus parameter `q = 0`, exponent reduction is the identity. -/
@[simp]
theorem reducedExponent_zero_left (k : ℕ) : reducedExponent 0 k = k := by
  unfold reducedExponent
  split_ifs with hk <;> simp [hk]
  omega

/-- With modulus parameter `q = 1`, exponent reduction is the identity. -/
@[simp]
theorem reducedExponent_one_left (k : ℕ) : reducedExponent 1 k = k := by
  unfold reducedExponent
  split_ifs with hk <;> simp [hk]
  omega

/-- Reducing exponent `1` yields `1`. -/
@[simp]
theorem reducedExponent_one (q : ℕ) : reducedExponent q 1 = 1 := by
  unfold reducedExponent
  simp

/-- An exponent strictly below `q` is fixed by `reducedExponent q`. -/
@[simp]
theorem reducedExponent_eq_self_of_lt {q k : ℕ} (hk : k < q) : reducedExponent q k = k := by
  unfold reducedExponent
  split_ifs with hk0
  · exact hk0.symm
  · have hmod : (k - 1) % (q - 1) = k - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    omega

/-- For `2 ≤ q`, every reduced exponent `reducedExponent q k` is strictly less than `q`. -/
theorem reducedExponent_lt {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : reducedExponent q k < q := by
  unfold reducedExponent
  split_ifs with hk
  · omega
  · have := Nat.mod_lt (k - 1) (by omega : 0 < q - 1)
    omega

/-- Exponent reduction is idempotent:
`reducedExponent q (reducedExponent q k) = reducedExponent q k`. -/
@[simp]
theorem reducedExponent_reducedExponent (q k : ℕ) :
    reducedExponent q (reducedExponent q k) = reducedExponent q k := by
  rcases le_or_gt 2 q with hq | hq
  · exact reducedExponent_eq_self_of_lt (reducedExponent_lt hq k)
  · rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> simp

/-- Reduction does not increase exponents: `reducedExponent q k ≤ k`. -/
theorem reducedExponent_le (q k : ℕ) : reducedExponent q k ≤ k := by
  unfold reducedExponent
  split_ifs with hk
  · exact Nat.zero_le k
  · have := Nat.mod_le (k - 1) (q - 1)
    omega

/-- `reducedExponent q k` is congruent to `k` modulo `q - 1`. -/
theorem reducedExponent_modEq (q k : ℕ) : reducedExponent q k ≡ k [MOD q - 1] := by
  unfold reducedExponent
  split_ifs with hk
  · rw [hk]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    simpa [Nat.sub_add_cancel hk1] using (Nat.mod_modEq (k - 1) (q - 1)).add_right 1

/-- Over any field `F`, `t ^ reducedExponent (Nat.card F) k = t ^ k`. Over an infinite field
`Nat.card F = 0` and `reducedExponent 0 k = k`. -/
@[simp]
theorem pow_reducedExponent {F : Type*} [Field F] (t : F) (k : ℕ) :
    t ^ reducedExponent (Nat.card F) k = t ^ k := by
  cases finite_or_infinite F with
  | inl _ =>
    cases nonempty_fintype F
    rcases eq_or_ne t 0 with rfl | ht
    · by_cases hk : k = 0 <;> simp [hk]
    · exact pow_eq_pow_of_modEq (reducedExponent_modEq _ k)
        (by rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one t ht)
  | inr _ =>
    rw [Nat.card_eq_zero_of_infinite, reducedExponent_zero_left]

/-- Coordinatewise finite-field exponent reduction sending `g : κ → ℕ` into `κ → Fin q`, given
`hq : 2 ≤ q`. -/
def reducedExponentVec {κ : Type*} {q : ℕ} (hq : 2 ≤ q) (g : κ → ℕ) : κ → Fin q :=
  fun i => ⟨reducedExponent q (g i), reducedExponent_lt hq (g i)⟩

/-- Evaluation of `reducedExponentVec` at a coordinate `i`. -/
@[simp]
theorem reducedExponentVec_apply {κ : Type*} {q : ℕ} (hq : 2 ≤ q) (g : κ → ℕ) (i : κ) :
    reducedExponentVec hq g i = ⟨reducedExponent q (g i), reducedExponent_lt hq (g i)⟩ := by
  rfl

/-- Regroups a weighted sum of monomials `∏ i, x i ^ g e i` along the finite-field exponent
reduction `i ↦ reducedExponent (Nat.card F) (g e i)` into `M`. -/
theorem sum_prod_pow_fiberwise {F ι κ : Type*} [Field F] [Fintype κ]
    (hq : 2 ≤ Nat.card F) (S : Finset ι) (M : Finset (κ → Fin (Nat.card F)))
    (g : ι → κ → ℕ) (hg : ∀ e ∈ S, reducedExponentVec hq (g e) ∈ M)
    (x : κ → F) (w : ι → F) :
    ∑ e ∈ S, (∏ i, x i ^ g e i) * w e =
      ∑ m ∈ M, (∏ i, x i ^ (m i : ℕ)) *
        ∑ e ∈ S with reducedExponentVec hq (g e) = m, w e := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := S) (g := fun e => reducedExponentVec hq (g e)) (t := M) hg]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  have hm : reducedExponentVec hq (g e) = m := (mem_filter.mp he).2
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← pow_reducedExponent (x i) (g e i)]
  simp [← hm]

end TauCeti
