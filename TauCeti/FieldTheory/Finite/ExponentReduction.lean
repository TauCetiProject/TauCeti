/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Finite-field exponent reduction

Over a finite field `F` of cardinality `q`, every nonzero element satisfies `t ^ (q - 1) = 1`, so
monomials `∏ i, x i ^ g i` can be reduced to exponents strictly below `q` without changing
evaluations on `κ → F` or increasing degrees.

* `TauCeti.redDeg`: the reduced exponent `if k = 0 then 0 else (k - 1) % (q - 1) + 1`.
* `TauCeti.redDeg_eq`, `TauCeti.redDeg_lt`, `TauCeti.redDeg_le`: formula and degree bounds.
* `TauCeti.pow_redDeg`: `t ^ redDeg (Nat.card F) k = t ^ k` for every `t : F` (also holding
  when `F` is infinite, where `Nat.card F = 0` and `redDeg 0 k = k`).
* `TauCeti.sum_prod_pow_fiberwise`: regrouping a weighted sum of monomials by their reduced
  exponent vectors.
-/

public section

namespace TauCeti

open Finset

/-- Reduces an exponent `k` modulo `q - 1` into `{0, ..., q - 1}` while preserving `0` and the
nonzero exponents modulo `q - 1`, so `t ^ redDeg (Nat.card F) k = t ^ k` over a finite field
`F`. -/
def redDeg (q k : ℕ) : ℕ :=
  if k = 0 then 0 else (k - 1) % (q - 1) + 1

/-- Explicit formula for the reduced exponent `redDeg q k`. -/
theorem redDeg_eq (q k : ℕ) :
    redDeg q k = if k = 0 then 0 else (k - 1) % (q - 1) + 1 := by
  rfl

/-- For `2 ≤ q`, every reduced exponent `redDeg q k` is strictly less than `q`. -/
theorem redDeg_lt {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : redDeg q k < q := by
  unfold redDeg
  split_ifs with hk
  · omega
  · have := Nat.mod_lt (k - 1) (by omega : 0 < q - 1)
    omega

/-- Reduction does not increase exponents: `redDeg q k ≤ k`. -/
theorem redDeg_le (q k : ℕ) : redDeg q k ≤ k := by
  unfold redDeg
  split_ifs with hk
  · exact Nat.zero_le k
  · have := Nat.mod_le (k - 1) (q - 1)
    omega

/-- Over any field `F`, `t ^ redDeg (Nat.card F) k = t ^ k`. Over an infinite field `Nat.card F = 0`
and `redDeg 0 k = k`. -/
@[simp]
theorem pow_redDeg {F : Type*} [Field F] (t : F) (k : ℕ) :
    t ^ redDeg (Nat.card F) k = t ^ k := by
  cases finite_or_infinite F with
  | inl _ =>
    cases nonempty_fintype F
    unfold redDeg
    split_ifs with hk
    · simp [hk]
    · by_cases ht : t = 0
      · simp [ht, hk]
      · have hpow : t ^ (Nat.card F - 1) = 1 := by
          rw [Nat.card_eq_fintype_card]
          exact FiniteField.pow_card_sub_one_eq_one t ht
        have hk_eq : k = (Nat.card F - 1) * ((k - 1) / (Nat.card F - 1)) +
            ((k - 1) % (Nat.card F - 1) + 1) := by
          have hdm := Nat.div_add_mod (k - 1) (Nat.card F - 1)
          omega
        conv_rhs => rw [hk_eq, pow_add, pow_mul, hpow, one_pow, one_mul]
  | inr _ =>
    rw [Nat.card_eq_zero_of_infinite]
    unfold redDeg
    split_ifs with hk
    · simp [hk]
    · simp only [Nat.zero_sub, Nat.mod_zero]
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)
      rw [hk1]

/-- Regroups a weighted sum of monomials `∏ i, x i ^ g e i` along the finite-field exponent
reduction `i ↦ redDeg (Nat.card F) (g e i)` into `M`. -/
theorem sum_prod_pow_fiberwise {F ι κ : Type*} [Field F] [Fintype κ]
    (hq : 2 ≤ Nat.card F) (S : Finset ι) (M : Finset (κ → Fin (Nat.card F)))
    (g : ι → κ → ℕ)
    (hg : ∀ e ∈ S, (fun i => ⟨redDeg (Nat.card F) (g e i), redDeg_lt hq (g e i)⟩) ∈ M)
    (x : κ → F) (w : ι → F) :
    ∑ e ∈ S, (∏ i, x i ^ g e i) * w e =
      ∑ m ∈ M, (∏ i, x i ^ (m i : ℕ)) *
        ∑ e ∈ S with (fun i => ⟨redDeg (Nat.card F) (g e i), redDeg_lt hq (g e i)⟩) = m,
          w e := by
  classical
  let redVec (h : κ → ℕ) : κ → Fin (Nat.card F) :=
    fun i => ⟨redDeg (Nat.card F) (h i), redDeg_lt hq (h i)⟩
  rw [← sum_fiberwise_of_maps_to (s := S) (g := fun e => redVec (g e)) (t := M) hg]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  have hm : redVec (g e) = m := (mem_filter.mp he).2
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← pow_redDeg (x i) (g e i)]
  simp [← hm, redVec]

end TauCeti
