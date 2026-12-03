/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Basic

/-!
# The AKS polynomial congruences

The last step of the AKS primality test, as presented by Shoup, checks that
`(X + j) ^ n` and `X ^ n + j` have the same remainder on division by `X ^ r - 1` in
`(ZMod n)[X]` for every `j` with `1 ≤ j ≤ ℓ`. This file defines that finite family of polynomial
identities as a predicate on `n`, `r` and `ℓ`, independently of any claim that `ZMod n` is a
field, and relates it to the arithmetic used in the correctness proof of the test.

Equality of remainders modulo `X ^ r - 1` says that the two polynomials agree in the quotient ring
`(ZMod n)[X] ⧸ (X ^ r - 1)`. Hence the identities pass to every commutative ring `A` in which
`n = 0`, at every `ξ : A` with `ξ ^ r = 1`: there `(ξ + j) ^ n = ξ ^ n + j`. This is the form in
which they enter Shoup's correctness argument, with `A = (ZMod p)[X] ⧸ (X ^ r - 1)` for a prime
divisor `p` of `n` (Lemma 21.10). For a prime `n` the identities hold at every `r` and `ℓ`,
because the Frobenius map of `(ZMod n)[X]` is additive and fixes the constants.

## Main definitions

* `TauCeti.Computational.AKSIdentities n r ℓ`: `(X + j) ^ n ≡ X ^ n + j` modulo `X ^ r - 1` in
  `(ZMod n)[X]`, for `1 ≤ j ≤ ℓ`.

## Main results

* `TauCeti.Computational.aksIdentities_zero` and `TauCeti.Computational.AKSIdentities.mono`: the
  empty check range passes, and passing a check range implies passing every smaller one.
* `TauCeti.Computational.aksIdentities_succ_iff`: the check range grows one congruence at a time.
* `TauCeti.Computational.AKSIdentities.add_pow_eq_pow_add`: the identities hold in every
  commutative ring in which `n = 0`, at every `r`-th root of unity.
* `TauCeti.Computational.aksIdentities_iff_adjoinRoot`: the identities are exactly the
  corresponding equations in `AdjoinRoot (X ^ r - 1)` over `ZMod n`.
* `TauCeti.Computational.aksIdentities_of_prime`: for a prime `n` the identities hold at every
  `r` and `ℓ`.

The file ends with computed checks: the identities at the prime `5` pass for every `r` and `ℓ`;
with no bases even `n = 9` passes; and at `n = 9`, `r = 2`, `ℓ = 1` they fail, as the evaluation
at the square root of unity `1` of `ZMod 9` shows (`2 ^ 9 = 8 ≠ 2`).

## References

* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, 2nd ed., §21.2,
  pp. 549–550, and Figure 21.1, p. 550.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti.Computational

/-- The *AKS polynomial congruences*: for every `j` with `1 ≤ j ≤ ℓ`, the polynomials
`(X + j) ^ n` and `X ^ n + j` have the same remainder on division by `X ^ r - 1` in
`(ZMod n)[X]`. -/
def AKSIdentities (n r ℓ : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ ℓ →
    (X + C (j : ZMod n)) ^ n %ₘ (X ^ r - 1) = (X ^ n + C (j : ZMod n)) %ₘ (X ^ r - 1)

/-- `AKSIdentities n r ℓ` is the comparison of remainders modulo `X ^ r - 1` for `1 ≤ j ≤ ℓ`. -/
theorem aksIdentities_iff {n r ℓ : ℕ} :
    AKSIdentities n r ℓ ↔ ∀ j : ℕ, 1 ≤ j → j ≤ ℓ →
      (X + C (j : ZMod n)) ^ n %ₘ (X ^ r - 1) = (X ^ n + C (j : ZMod n)) %ₘ (X ^ r - 1) :=
  Iff.rfl

/-- The empty check range passes. -/
@[simp]
theorem aksIdentities_zero (n r : ℕ) : AKSIdentities n r 0 :=
  fun _ h1 h0 ↦ absurd (h1.trans h0) (by omega)

/-- Passing a check range implies passing every smaller one. -/
theorem AKSIdentities.mono {n r ℓ ℓ' : ℕ} (h : AKSIdentities n r ℓ) (hle : ℓ' ≤ ℓ) :
    AKSIdentities n r ℓ' :=
  fun j hj1 hj ↦ h j hj1 (hj.trans hle)

/-- The check range `1, …, ℓ + 1` passes exactly when `1, …, ℓ` passes and the congruence at
`j = ℓ + 1` holds. -/
theorem aksIdentities_succ_iff {n r ℓ : ℕ} :
    AKSIdentities n r (ℓ + 1) ↔ AKSIdentities n r ℓ ∧
      (X + C ((ℓ + 1 : ℕ) : ZMod n)) ^ n %ₘ (X ^ r - 1) =
        (X ^ n + C ((ℓ + 1 : ℕ) : ZMod n)) %ₘ (X ^ r - 1) := by
  refine ⟨fun h ↦ ⟨h.mono ℓ.le_succ, h _ (by omega) le_rfl⟩, fun ⟨h, hℓ⟩ j hj1 hj ↦ ?_⟩
  rcases hj.lt_or_eq with hj | rfl
  · exact h j hj1 (by omega)
  · exact hℓ

/-- The AKS congruences hold in every commutative ring `A` in which `n = 0`, at every `ξ : A`
with `ξ ^ r = 1`: there `(ξ + j) ^ n = ξ ^ n + j` for `j ≤ ℓ`. -/
theorem AKSIdentities.add_pow_eq_pow_add {n r ℓ : ℕ} (h : AKSIdentities n r ℓ)
    {A : Type*} [CommRing A] (hn : (n : A) = 0) {ξ : A} (hξ : ξ ^ r = 1) {j : ℕ} (hj : j ≤ ℓ) :
    (ξ + j) ^ n = ξ ^ n + j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp
  -- Evaluate both remainders at `ξ` along the ring map `ZMod n → A` that `n = 0` provides.
  let φ : ZMod n →+* A := ZMod.castHom (ringChar.dvd hn) A
  have hroot : (X ^ r - 1 : (ZMod n)[X]).eval₂ φ ξ = 0 := by simp [hξ]
  have := congrArg (eval₂ φ ξ) (h j hj1 hj)
  simpa only [eval₂_modByMonic_eq_self_of_root hroot, eval₂_pow, eval₂_add, eval₂_X, eval₂_C,
    eval₂_natCast, map_natCast] using this

/-- The AKS congruences are exactly the equations `(ξ + j) ^ n = ξ ^ n + j`, for `1 ≤ j ≤ ℓ`, at
the root `ξ` of `X ^ r - 1` in `AdjoinRoot (X ^ r - 1)` over `ZMod n`. -/
theorem aksIdentities_iff_adjoinRoot {n r ℓ : ℕ} :
    AKSIdentities n r ℓ ↔ ∀ j : ℕ, 1 ≤ j → j ≤ ℓ →
      (AdjoinRoot.root (X ^ r - 1 : (ZMod n)[X]) +
          (j : AdjoinRoot (X ^ r - 1 : (ZMod n)[X]))) ^ n =
        AdjoinRoot.root (X ^ r - 1 : (ZMod n)[X]) ^ n +
          (j : AdjoinRoot (X ^ r - 1 : (ZMod n)[X])) := by
  set f : (ZMod n)[X] := X ^ r - 1
  refine ⟨fun h j _ hj ↦ h.add_pow_eq_pow_add ?_ ?_ hj, fun h j hj1 hj ↦ ?_⟩
  · rw [← map_natCast (AdjoinRoot.of f), ZMod.natCast_self, map_zero]
  · rw [← sub_eq_zero, ← AdjoinRoot.mk_X, ← map_pow, ← map_one (AdjoinRoot.mk f), ← map_sub]
    exact AdjoinRoot.mk_self
  have hmk : AdjoinRoot.mk f ((X + C (j : ZMod n)) ^ n) =
      AdjoinRoot.mk f (X ^ n + C (j : ZMod n)) := by
    simpa [AdjoinRoot.mk_X, ← AdjoinRoot.mk_C, map_natCast] using h j hj1 hj
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- For `r = 0` the modulus `X ^ 0 - 1` is zero, so the quotient map is injective.
    rw [AdjoinRoot.mk_eq_mk] at hmk
    simp only [f, pow_zero, sub_self, zero_dvd_iff, sub_eq_zero] at hmk
    rw [hmk]
  · exact modByMonic_eq_of_dvd_sub (monic_X_pow_sub_one hr.ne') (AdjoinRoot.mk_eq_mk.1 hmk)

/-- For a prime `n` the AKS congruences hold at every `r` and every check range. -/
theorem aksIdentities_of_prime {n : ℕ} (hn : n.Prime) (r ℓ : ℕ) : AKSIdentities n r ℓ := by
  have : Fact n.Prime := ⟨hn⟩
  intro j _ _
  rw [add_pow_char, ← C_pow, ZMod.pow_card]

example (r ℓ : ℕ) : AKSIdentities 5 r ℓ := aksIdentities_of_prime Nat.prime_five r ℓ

example : AKSIdentities 9 2 0 := aksIdentities_zero 9 2

example : ¬ AKSIdentities 9 2 1 := fun h ↦ by
  have := h.add_pow_eq_pow_add (A := ZMod 9) (ξ := 1) (by decide) (one_pow 2) le_rfl
  revert this
  decide

end TauCeti.Computational

end
