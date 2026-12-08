/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.Data.ZMod.AddMulEquiv
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
import Mathlib.FieldTheory.Perfect
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.Divisibility
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Discriminant
import TauCeti.RingTheory.Polynomial.Monic.Squarefree
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.Resultant.Stickelberger

/-!
# Local discriminant proportions of monic polynomials

For a prime `p`, the `p`-adic valuation of the discriminant of a monic integer polynomial
`x ^ n + a₁ x ^ (n - 1) + ⋯ + aₙ` is, as far as the values `0, …, j` are concerned, a function of
the coefficients modulo `p ^ (j + 1)`. The proportion `ν_j(n, p)` of coefficient tuples modulo
`p ^ (j + 1)` whose discriminant has valuation exactly `j` is therefore the normalized `p`-adic
Haar measure of the set of monic polynomials over `ℤ_p` with discriminant of valuation `j`. These
are the local factors of the densities of monic polynomials with squarefree, or nearly squarefree,
discriminant: `ν₀(n, p) + ν₁(n, p)` is the probability that `p ^ 2` does not divide the
discriminant.

This file defines `ν_j(n, p)` as an exact finite proportion and computes it in valuation zero.
A discriminant is prime to `p` exactly when the reduction modulo `p` is separable, that is,
squarefree over the perfect field `𝔽_p`. Counting monic squarefree polynomials over `𝔽_p`
(`Polynomial.ncard_monicSquarefreePolysOfDegree`) gives `ν₀(n, p) = 1 - 1/p` in every degree
`n ≥ 2`. In degrees `0` and `1` the discriminant is `1`, so `ν₀ = 1` and `ν_j = 0` for `j ≥ 1`.

It also computes `ν₁` at the prime `2` and `ν_j` in degree two at odd `p`. By Stickelberger's
congruence every discriminant is a square modulo four, so an even discriminant is divisible by
four and `ν₁(n, 2) = 0` in every degree. For odd `p` the discriminant `b ^ 2 - 4c` of
`x ^ 2 + b x + c` is, for each fixed `b`, a bijective function of `c` modulo `p ^ (j + 1)`, so
`ν_j(2, p)` is the proportion `(p - 1) / p ^ (j + 1)` of residues modulo `p ^ (j + 1)` of
valuation exactly `j`.

## Main definitions

* `TauCeti.monicProportion n p j`: the proportion `ν_j(n, p)` of tuples `c` of `n` residues
  modulo `p ^ (j + 1)` such that `p ^ j` divides the discriminant of the monic polynomial with
  lower coefficients the canonical lifts of `c`, and `p ^ (j + 1)` does not.

## Main results

* `TauCeti.monicProportion_nonneg`, `TauCeti.monicProportion_le_one`: it is a proportion.
* `TauCeti.monicProportion_of_le_one`: in degrees `0` and `1` it is `1` for `j = 0` and `0` for
  `j ≥ 1`, at every modulus `p > 1`.
* `TauCeti.monicProportion_zero_eq_one_sub_one_div`: for a prime `p` and `n ≥ 2`,
  `ν₀(n, p) = 1 - 1/p`.
* `TauCeti.monicProportion_one_eq_zero_of_eq_two`: `ν₁(n, 2) = 0` in every degree `n`.
* `TauCeti.monicProportion_quadratic_eq_one_sub_one_div_div_pow`: for odd `p` and every `j`,
  `ν_j(2, p) = (1 - 1/p) / p ^ j`; in particular `ν₁(2, p) = p⁻¹ (1 - p⁻¹)`.
* `TauCeti.monicOfCoeff_val_zmodSqPairEquiv`: writing a residue tuple modulo `p ^ 2` as a pair
  `(a, b)` of residue tuples modulo `p` through `TauCeti.zmodSqPairEquiv`, its monic lift is
  `F_a + p B_b`, the monic lift of `a` plus `p` times the lift of `b` of degree `< n`.

## Implementation notes

The coefficient tuple `c : Fin n → ZMod (p ^ (j + 1))` is read through
`TauCeti.Polynomial.monicOfCoeff`, which indexes coefficients by the power of `x`. A proportion
does not depend on how the coefficient slots are ordered, so this agrees with the descending
convention `x ^ n + a₁ x ^ (n - 1) + ⋯ + aₙ`. Congruent integral coefficient tuples have
congruent discriminants (`TauCeti.Polynomial.discr_monicOfCoeff_modEq`), so by
`TauCeti.Polynomial.dvd_discr_monicOfCoeff_val_iff` any integral lift of the residues, not only the
canonical one, computes the condition defining `ν_j(n, p)`.

## References

* A. Ash, J. Brakenhoff and T. Zarrabi, *Equality of polynomial and field discriminants*,
  Experiment. Math. 16 (2007), §2 and §6 (Propositions 6.4 and 6.7).
* M. Bhargava, A. Shankar and X. Wang, *Squarefree values of polynomial discriminants I*,
  Invent. Math. 228 (2022), §1.
* M. Bhargava, A. Shankar and X. Wang, *Squarefree values of polynomial discriminants II*,
  Forum Math. Pi 13 (2025), e17, §1 and Appendix A.
-/

public section

open Polynomial

namespace TauCeti

/-- The proportion `ν_j(n, p)` of tuples `c` of `n` residues modulo `p ^ (j + 1)` for which the
discriminant of the monic integer polynomial with lower coefficients the canonical lifts
`(c i).val` is divisible by `p ^ j` but not by `p ^ (j + 1)`. For a prime `p` it is the
probability that a monic polynomial of degree `n` over `ℤ_p` has discriminant of valuation
exactly `j`. -/
noncomputable def monicProportion (n : ℕ) (p : ℕ+) (j : ℕ) : ℝ :=
  Nat.card {c : Fin n → ZMod ((p : ℕ) ^ (j + 1)) //
      (p : ℤ) ^ j ∣ (Polynomial.monicOfCoeff fun i ↦ ((c i).val : ℤ)).discr ∧
        ¬ (p : ℤ) ^ (j + 1) ∣ (Polynomial.monicOfCoeff fun i ↦ ((c i).val : ℤ)).discr} /
    (p : ℝ) ^ ((j + 1) * n)

/-- `ν_j(n, p)` is the number of residue tuples modulo `p ^ (j + 1)` whose canonically lifted
discriminant has valuation exactly `j`, divided by the number `p ^ ((j + 1) * n)` of all tuples. -/
theorem monicProportion_def (n : ℕ) (p : ℕ+) (j : ℕ) :
    monicProportion n p j =
      Nat.card {c : Fin n → ZMod ((p : ℕ) ^ (j + 1)) //
          (p : ℤ) ^ j ∣ (Polynomial.monicOfCoeff fun i ↦ ((c i).val : ℤ)).discr ∧
            ¬ (p : ℤ) ^ (j + 1) ∣ (Polynomial.monicOfCoeff fun i ↦ ((c i).val : ℤ)).discr} /
        (p : ℝ) ^ ((j + 1) * n) :=
  (rfl)

variable {n : ℕ}

/-- The proportion `ν_j(n, p)` is nonnegative. -/
theorem monicProportion_nonneg (n : ℕ) (p : ℕ+) (j : ℕ) : 0 ≤ monicProportion n p j := by
  rw [monicProportion_def]
  positivity

/-- The proportion `ν_j(n, p)` is at most one: there are `p ^ ((j + 1) * n)` tuples of `n` residues
modulo `p ^ (j + 1)`. -/
theorem monicProportion_le_one (n : ℕ) (p : ℕ+) (j : ℕ) : monicProportion n p j ≤ 1 := by
  rw [monicProportion_def]
  refine div_le_one_of_le₀ ?_ (by positivity)
  calc (Nat.card {c : Fin n → ZMod ((p : ℕ) ^ (j + 1)) // _} : ℝ)
      ≤ Nat.card (Fin n → ZMod ((p : ℕ) ^ (j + 1))) := by
        exact_mod_cast Finite.card_subtype_le _
    _ = (p : ℝ) ^ ((j + 1) * n) := by
        rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
        push_cast
        ring

/-- In degrees `0` and `1` the discriminant is `1`, so at every modulus `p > 1` the proportion
`ν_j(n, p)` is `1` in valuation `j = 0` and `0` in every valuation `j ≥ 1`. -/
theorem monicProportion_of_le_one (hn : n ≤ 1) {p : ℕ+} (hp : p ≠ 1) (j : ℕ) :
    monicProportion n p j = if j = 0 then 1 else 0 := by
  -- A monic polynomial of degree at most one has discriminant `1`.
  have hdiscr (c : Fin n → ℤ) : (Polynomial.monicOfCoeff c).discr = 1 := by
    interval_cases n
    · rw [eq_one_of_monic_natDegree_zero (Polynomial.monic_monicOfCoeff c)
        (Polynomial.natDegree_monicOfCoeff c), ← C_1, discr_C]
    · exact discr_of_degree_eq_one <| by
        rw [degree_eq_natDegree (Polynomial.monic_monicOfCoeff c).ne_zero,
          Polynomial.natDegree_monicOfCoeff, Nat.cast_one]
  have hdvd (k : ℕ) : (p : ℤ) ^ k ∣ 1 ↔ k = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, Int.natCast_dvd_natCast, Nat.dvd_one, Nat.pow_eq_one]
    simp [hp]
  rw [monicProportion_def]
  simp only [hdiscr, hdvd, Nat.add_one_ne_zero, not_false_eq_true,
    and_true]
  split_ifs with hj
  · subst hj
    simp
  · simp [hj]

/-- **The unit-discriminant proportion.** For a prime `p` and `n ≥ 2`, a proportion
`ν₀(n, p) = 1 - 1/p` of the monic polynomials of degree `n` over `ℤ_p` have discriminant prime to
`p`: these are the polynomials whose reduction modulo `p` is squarefree, and over `𝔽_p` there are
`p ^ n - p ^ (n - 1)` monic squarefree polynomials of degree `n`. -/
theorem monicProportion_zero_eq_one_sub_one_div (hn : 2 ≤ n) {p : ℕ+} (hp : (p : ℕ).Prime) :
    monicProportion n p 0 = 1 - 1 / (p : ℝ) := by
  have := Fact.mk hp
  have hiff (c : Fin n → ZMod (p : ℕ)) :
      ((p : ℤ) ^ 0 ∣ (Polynomial.monicOfCoeff fun i ↦ ((c i).val : ℤ)).discr ∧
        ¬ (p : ℤ) ∣ (Polynomial.monicOfCoeff fun i ↦ ((c i).val : ℤ)).discr) ↔
        Squarefree (Polynomial.monicOfCoeff c) := by
    rw [pow_zero, ← (Polynomial.monic_monicOfCoeff _).separable_map_zmod_iff_not_dvd_discr,
      Polynomial.map_monicOfCoeff, ← PerfectField.separable_iff_squarefree]
    simp
  have hcard : Nat.card {c : Fin n → ZMod (p : ℕ) // Squarefree (Polynomial.monicOfCoeff c)} =
      (p : ℕ) ^ n - (p : ℕ) ^ (n - 1) := by
    have h := ncard_monicSquarefreePolysOfDegree (ZMod (p : ℕ)) hn
    rw [Nat.card_zmod] at h
    rw [← Polynomial.ncard_setOf_monic_natDegree_eq_and, ← h]
    congr 1
    ext f
    simp only [Set.mem_ofPred_eq, mem_monicSquarefreePolysOfDegree_iff]
    tauto
  -- Specialize the definition to `j = 0`, where the moduli `p ^ (0 + 1)` are `p`.
  rw [monicProportion_def, zero_add, pow_one, pow_one,
    Nat.card_congr (Equiv.subtypeEquivRight hiff), hcard]
  -- Write `n = m + 1`, so that the count is `p ^ (m + 1) - p ^ m = p ^ m * (p - 1)`.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  push_cast [Nat.add_sub_cancel, Nat.cast_sub (Nat.pow_le_pow_right hp.pos (m.le_add_right 1)),
    one_mul]
  field_simp
  ring

/-- **No discriminant has valuation one at two.** In every degree `n`, `ν₁(n, 2) = 0`: by
Stickelberger's congruence the discriminant of an integral polynomial is a square minus four
times an integer, so it is divisible by four as soon as it is even. -/
theorem monicProportion_one_eq_zero_of_eq_two {p : ℕ+} (hp : (p : ℕ) = 2) (n : ℕ) :
    monicProportion n p 1 = 0 := by
  have hp' : (p : ℤ) = 2 := by exact_mod_cast hp
  have hempty (c : Fin n → ZMod ((p : ℕ) ^ (1 + 1))) :
      ¬ ((p : ℤ) ^ 1 ∣ (Polynomial.monicOfCoeff fun i ↦ ((c i).val : ℤ)).discr ∧
        ¬ (p : ℤ) ^ (1 + 1) ∣ (Polynomial.monicOfCoeff fun i ↦ ((c i).val : ℤ)).discr) := by
    obtain ⟨s, t, h⟩ :=
      (Polynomial.monicOfCoeff fun i ↦ ((c i).val : ℤ)).exists_discr_eq_sq_sub_four_mul
    rw [h, hp']
    have hs := Int.sq_emod_four s
    omega
  rw [monicProportion_def, Nat.card_eq_zero.mpr (.inl ⟨fun c ↦ hempty c.val c.property⟩),
    Nat.cast_zero, zero_div]

/-- **The quadratic local proportions.** For odd `p` and every `j`,
`ν_j(2, p) = (1 - 1/p) / p ^ j`. For a prime `p` this is the proportion of monic quadratics over
`ℤ_p` whose discriminant has valuation exactly `j`; in particular `ν₁(2, p) = p⁻¹ (1 - p⁻¹)`. -/
theorem monicProportion_quadratic_eq_one_sub_one_div_div_pow {p : ℕ+} (hp : Odd (p : ℕ)) (j : ℕ) :
    monicProportion 2 p j = (1 - 1 / (p : ℝ)) / (p : ℝ) ^ j := by
  set M := (p : ℕ) ^ (j + 1)
  -- Four is a unit modulo the odd modulus `M`.
  have h4 : IsUnit (4 : ZMod M) := by
    rw [show (4 : ZMod M) = ((2 ^ 2 : ℕ) : ZMod M) by norm_num, ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_two_left.mpr hp).pow 2 (j + 1)
  -- An integer has valuation exactly `j` when its residue modulo `M` is nonzero with
  -- representative divisible by `p ^ j`, a divisor of `M`.
  have hval (D : ℤ) : ((p : ℤ) ^ j ∣ D ∧ ¬ (p : ℤ) ^ (j + 1) ∣ D) ↔
      ((p : ℕ) ^ j ∣ (D : ZMod M).val ∧ (D : ZMod M) ≠ 0) := by
    rw [ZMod.dvd_val_intCast_iff (pow_dvd_pow _ (j.le_add_right 1)), Ne,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [M, Nat.cast_pow]
  -- These residues are the `p - 1` multiples `k p ^ j` with `0 < k < p`.
  have hcount : Nat.card {d : ZMod M // (p : ℕ) ^ j ∣ d.val ∧ d ≠ 0} = (p : ℕ) - 1 := by
    have hq : 0 < (p : ℕ) ^ j := by positivity
    have hM : 0 < M := by positivity
    have hMq : M = (p : ℕ) * (p : ℕ) ^ j := pow_succ' _ _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ZMod.card_filter_dvd_val_and_ne_zero]
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [Nat.sub_mul, one_mul]
      omega
    · rw [Nat.sub_add_cancel p.pos]
      omega
  -- Count the tuples by the residue of their discriminant modulo `M`.
  have hp1 : 1 ≤ (p : ℕ) := p.pos
  rw [monicProportion_def, Nat.card_congr (Equiv.subtypeEquivRight fun c ↦ by
      rw [hval, Polynomial.intCast_discr_monicOfCoeff_val]),
    Polynomial.natCard_subtype_discr_monicOfCoeff_two h4 fun d ↦ (p : ℕ) ^ j ∣ d.val ∧ d ≠ 0,
    Nat.card_zmod, hcount, Nat.cast_mul, Nat.cast_sub hp1]
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  push_cast [M]
  field_simp
  ring

section PairEquiv

variable {p : ℕ}

/-- The polynomial with lower coefficients `(a i).val + p * (b i).val` is the polynomial with lower
coefficients `(a i).val` plus `p` times the polynomial of degree `< n` with coefficients
`(b i).val`. -/
theorem monicOfCoeff_val_zmodSqPairEquiv [NeZero p] {n : ℕ}
    (ab : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    Polynomial.monicOfCoeff (fun i ↦ ((zmodSqPairEquiv p n ab i).val : ℤ)) =
      Polynomial.monicOfCoeff (fun i ↦ ((ab.1 i).val : ℤ)) +
        C (p : ℤ) * ((degreeLTEquiv ℤ n).symm fun i ↦ ((ab.2 i).val : ℤ) : ℤ[X]) := by
  have hc : (fun i ↦ ((zmodSqPairEquiv p n ab i).val : ℤ)) =
      (fun i ↦ ((ab.1 i).val : ℤ)) + (p : ℤ) • fun i ↦ ((ab.2 i).val : ℤ) := by
    ext i
    simp
  rw [hc, Polynomial.monicOfCoeff_eq_X_pow_add, Polynomial.monicOfCoeff_eq_X_pow_add, map_add,
    map_smul, Submodule.coe_add, Submodule.coe_smul, smul_eq_C_mul]
  ring

end PairEquiv

end TauCeti
