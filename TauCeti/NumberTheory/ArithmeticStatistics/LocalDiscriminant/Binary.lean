/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import TauCeti.RingTheory.Polynomial.Resultant.FormDiscriminant
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Data.ZMod.AddMulEquiv
import TauCeti.FieldTheory.Finite.BinaryFormDiscriminant
import TauCeti.RingTheory.Polynomial.Resultant.Stickelberger

/-!
# The local proportion of binary forms with squarefree discriminant

For `n ≥ 2` and a prime `p`, the local factor `α_n(p)` of the density of integral binary forms
`a₀ xⁿ + a₁ xⁿ⁻¹ y + ⋯ + aₙ yⁿ` with squarefree discriminant is the probability that `p ^ 2`
does not divide the discriminant. The discriminant `Δ_n` used here is the fixed-degree binary
discriminant, the universal integer polynomial `TauCeti.universalDiscr n` in the coefficients, so
that forms with vanishing leading coefficients are included: no coefficient tuple is excluded or
read as a form of lower degree. Since `Δ_n` has integer coefficients, its residue modulo `p ^ 2`
is a function of the coefficients modulo `p ^ 2`, and `α_n(p)` is the exact finite proportion of
tuples of `n + 1` residues modulo `p ^ 2` at which `Δ_n` does not vanish modulo `p ^ 2`. It is the
normalized Haar measure of the set of binary forms over `ℤ_p` whose discriminant is not divisible
by `p ^ 2`.

At the prime `2` Stickelberger's congruence decides the local factor modulo `2`: the discriminant
of an integral binary form is a square modulo four, so it is divisible by four as soon as it is
even. Hence `α_n(2)` is the proportion of binary forms of degree `n` over `𝔽₂` with nonzero
discriminant, which is `1/2` for quadratics and `(1 - 1/2)(1 - 1/4) = 3/8` in every degree
`n ≥ 3` (`Polynomial.ncard_setOf_formDiscr_ne_zero_of_three_le`).

## Main definitions

* `TauCeti.binaryLocalProportion n p`: the proportion `α_n(p)` of tuples `a` of `n + 1` residues
  modulo `p ^ 2` at which the universal binary discriminant `Δ_n` is nonzero modulo `p ^ 2`.

## Main results

* `TauCeti.binaryLocalProportion_nonneg`, `TauCeti.binaryLocalProportion_le_one`: it is a
  proportion.
* `TauCeti.binaryLocalProportion_eq_natCard_not_dvd`: the numerator of `α_n(p)` counts the residue
  tuples whose canonical integral representatives have discriminant not divisible by `p ^ 2`. Any
  other integral lift gives the same answer, since evaluating an integer polynomial commutes with
  reduction (`MvPolynomial.aeval_intCast_eq_intCast_eval`).
* `TauCeti.binaryLocalProportion_two_eq_natCard_div`: `α_n(2)` is the proportion of coefficient
  tuples modulo `2` with nonzero discriminant.
* `TauCeti.binaryLocalProportion_two_two`: binary quadratic forms have `α₂(2) = 1/2`.
* `TauCeti.binaryLocalProportion_two_of_three_le`: in every degree `n ≥ 3`, `α_n(2) = 3/8`.

## Implementation notes

The tuple `a : Fin (n + 1) → ZMod (p ^ 2)` is read through `TauCeti.universalDiscr n`, whose
variable `aᵢ` is the coefficient of `Xⁱ` in `Polynomial.formDiscr`, so ascending rather than the
descending convention `a₀ xⁿ + ⋯ + aₙ yⁿ`. A proportion does not depend on how the coefficient
slots are ordered, and the binary discriminant is in any case unchanged by reversing the
coefficients (`Polynomial.formDiscr_reflect`).

## References

* M. Bhargava, A. Shankar and X. Wang, *Squarefree values of polynomial discriminants II*,
  Forum Math. Pi 13 (2025), e17, §1 and Appendix A (Proposition A.1).
-/

public section

open Polynomial

namespace TauCeti

/-- The proportion `α_n(p)` of tuples `a` of `n + 1` residues modulo `p ^ 2` at which the
universal discriminant `Δ_n` of binary forms of degree `n` is nonzero modulo `p ^ 2`. Forms with
vanishing leading coefficients are included and use the fixed-degree discriminant. For a prime
`p` it is the probability that a binary form of degree `n` over `ℤ_p` has discriminant not
divisible by `p ^ 2`. -/
noncomputable def binaryLocalProportion (n : ℕ) (p : ℕ+) : ℝ :=
  Nat.card {a : Fin (n + 1) → ZMod ((p : ℕ) ^ 2) //
      MvPolynomial.aeval a (universalDiscr n) ≠ 0} / (p : ℝ) ^ (2 * (n + 1))

/-- `α_n(p)` is the number of tuples of `n + 1` residues modulo `p ^ 2` at which `Δ_n` is nonzero,
divided by the number `p ^ (2 (n + 1))` of all tuples. -/
theorem binaryLocalProportion_def (n : ℕ) (p : ℕ+) :
    binaryLocalProportion n p =
      Nat.card {a : Fin (n + 1) → ZMod ((p : ℕ) ^ 2) //
          MvPolynomial.aeval a (universalDiscr n) ≠ 0} / (p : ℝ) ^ (2 * (n + 1)) :=
  (rfl)

/-- The proportion `α_n(p)` is nonnegative. -/
theorem binaryLocalProportion_nonneg (n : ℕ) (p : ℕ+) : 0 ≤ binaryLocalProportion n p := by
  rw [binaryLocalProportion_def]
  positivity

/-- The proportion `α_n(p)` is at most one: there are `p ^ (2 (n + 1))` tuples of `n + 1` residues
modulo `p ^ 2`. -/
theorem binaryLocalProportion_le_one (n : ℕ) (p : ℕ+) : binaryLocalProportion n p ≤ 1 := by
  rw [binaryLocalProportion_def]
  refine div_le_one_of_le₀ ?_ (by positivity)
  calc (Nat.card {a : Fin (n + 1) → ZMod ((p : ℕ) ^ 2) // _} : ℝ)
      ≤ Nat.card (Fin (n + 1) → ZMod ((p : ℕ) ^ 2)) := by
        exact_mod_cast Finite.card_subtype_le _
    _ = (p : ℝ) ^ (2 * (n + 1)) := by
        rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
        push_cast
        ring

/-- At the canonical integral representatives of a residue tuple `c` modulo `m`, the universal
binary discriminant vanishes modulo `m` exactly when `m` divides the integral discriminant. -/
private theorem aeval_universalDiscr_eq_zero_iff_dvd_val {n m : ℕ} [NeZero m]
    (c : Fin (n + 1) → ZMod m) :
    MvPolynomial.aeval c (universalDiscr n) = 0 ↔
      (m : ℤ) ∣ MvPolynomial.eval (fun i ↦ ((c i).val : ℤ)) (universalDiscr n) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← MvPolynomial.aeval_intCast_eq_intCast_eval]
  simp

/-- **The local proportion through integral lifts.** The numerator of `α_n(p)` counts the tuples
of residues modulo `p ^ 2` whose canonical integral representatives have discriminant `Δ_n` not
divisible by `p ^ 2`. -/
theorem binaryLocalProportion_eq_natCard_not_dvd (n : ℕ) (p : ℕ+) :
    binaryLocalProportion n p =
      Nat.card {a : Fin (n + 1) → ZMod ((p : ℕ) ^ 2) //
          ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval (fun i ↦ ((a i).val : ℤ)) (universalDiscr n)} /
        (p : ℝ) ^ (2 * (n + 1)) := by
  rw [binaryLocalProportion_def, Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ by
    rw [Ne, aeval_universalDiscr_eq_zero_iff_dvd_val, Nat.cast_pow])]

/-- **Stickelberger at two.** Modulo four, the universal binary discriminant vanishes at a tuple
`a + 2b` exactly when it vanishes at `a` modulo two: the discriminant of an integral binary form is
a square modulo four, so it is divisible by four as soon as it is even, and its residue modulo four
depends only on the coefficients modulo two. -/
private theorem aeval_universalDiscr_zmodSqPairEquiv_two_eq_zero_iff {n : ℕ}
    (ab : (Fin (n + 1) → ZMod 2) × (Fin (n + 1) → ZMod 2)) :
    MvPolynomial.aeval (zmodSqPairEquiv 2 (n + 1) ab) (universalDiscr n) = 0 ↔
      MvPolynomial.aeval ab.1 (universalDiscr n) = 0 := by
  have hmod : MvPolynomial.eval (fun i ↦ ((zmodSqPairEquiv 2 (n + 1) ab i).val : ℤ))
      (universalDiscr n) ≡ MvPolynomial.eval (fun i ↦ ((ab.1 i).val : ℤ)) (universalDiscr n)
        [ZMOD 4] :=
    eval_universalDiscr_modEq_four fun i ↦ by
      rw [val_zmodSqPairEquiv_apply, Int.ModEq, Nat.cast_add, Nat.cast_mul]
      omega
  rw [aeval_universalDiscr_eq_zero_iff_dvd_val, aeval_universalDiscr_eq_zero_iff_dvd_val]
  push_cast
  rw [hmod.dvd_iff]
  exact ⟨fun h ↦ (by norm_num : (2 : ℤ) ∣ 4).trans h, four_dvd_eval_universalDiscr_of_two_dvd⟩

/-- **The local proportion at two.** `α_n(2)` is the proportion of the `2 ^ (n + 1)` coefficient
tuples modulo two at which the universal binary discriminant is nonzero: by Stickelberger's
congruence an even binary discriminant is divisible by four. -/
theorem binaryLocalProportion_two_eq_natCard_div (n : ℕ) :
    binaryLocalProportion n 2 =
      Nat.card {a : Fin (n + 1) → ZMod 2 // MvPolynomial.aeval a (universalDiscr n) ≠ 0} /
        (2 : ℝ) ^ (n + 1) := by
  -- A tuple modulo four is a pair `(a, b)` of tuples modulo two, and only `a` matters.
  let e : {ab : (Fin (n + 1) → ZMod 2) × (Fin (n + 1) → ZMod 2) //
      MvPolynomial.aeval ab.1 (universalDiscr n) ≠ 0} ≃
      {c : Fin (n + 1) → ZMod (2 ^ 2) // MvPolynomial.aeval c (universalDiscr n) ≠ 0} :=
    (zmodSqPairEquiv 2 (n + 1)).subtypeEquiv fun ab ↦
      (aeval_universalDiscr_zmodSqPairEquiv_two_eq_zero_iff ab).not.symm
  rw [binaryLocalProportion_def, PNat.val_ofNat, ← Nat.card_congr e,
    Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (β := Fin (n + 1) → ZMod 2)
      (p := fun a ↦ MvPolynomial.aeval a (universalDiscr n) ≠ 0)), Nat.card_prod, Nat.card_fun,
    Nat.card_zmod, Nat.card_fin]
  push_cast
  field_simp
  ring

/-- The coefficient tuples modulo two at which `Δ_n` is nonzero, counted as polynomials of degree at
most `n` over `𝔽₂`. -/
private theorem natCard_aeval_universalDiscr_ne_zero (n : ℕ) :
    Nat.card {a : Fin (n + 1) → ZMod 2 // MvPolynomial.aeval a (universalDiscr n) ≠ 0} =
      {G : (ZMod 2)[X] | G.natDegree ≤ n ∧ G.formDiscr n ≠ 0}.ncard :=
  Polynomial.natCard_subtype_aeval_universalDiscr n (· ≠ 0)

/-- **Binary quadratic forms at two.** Half of the binary quadratic forms over `ℤ₂` have
discriminant not divisible by four: `α₂(2) = 1/2`. -/
theorem binaryLocalProportion_two_two : binaryLocalProportion 2 2 = 1 / 2 := by
  rw [binaryLocalProportion_two_eq_natCard_div, natCard_aeval_universalDiscr_ne_zero,
    Polynomial.ncard_setOf_formDiscr_two_ne_zero, Nat.card_zmod]
  norm_num

/-- **Binary forms of degree at least three at two.** In every degree `n ≥ 3`, a proportion
`α_n(2) = (1 - 1/2)(1 - 1/4) = 3/8` of the binary forms of degree `n` over `ℤ₂` have discriminant
not divisible by four. -/
theorem binaryLocalProportion_two_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    binaryLocalProportion n 2 = 3 / 8 := by
  rw [binaryLocalProportion_two_eq_natCard_div, natCard_aeval_universalDiscr_ne_zero,
    Polynomial.ncard_setOf_formDiscr_ne_zero_of_three_le _ hn, Nat.card_zmod]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 3 - 2 = m + 1 by omega,
    Nat.sub_eq_of_eq_add (show 2 ^ (m + 3) = 3 * 2 ^ (m + 1) + 2 ^ (m + 1) by ring)]
  push_cast
  field_simp
  ring

end TauCeti
