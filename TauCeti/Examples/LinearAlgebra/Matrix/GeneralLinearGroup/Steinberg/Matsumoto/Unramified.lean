/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Matsumoto.Unramified.DedekindDomain
public import TauCeti.NumberTheory.KTheory.Rat.AlgebraicK2

import TauCeti.NumberTheory.Padics.PadicNumbers

/-!
# Checks for the unramified subgroup of `K₂`

For the `p`-adic valuations of `ℚ` at all primes `p`:

* `{-1, -1}` is unramified;
* `{-1, p}` is ramified at `p` when `p` is odd, but `{-1, 3}` is unramified outside `3`;
* `{3, 3}` is ramified at `3`, although its two entries are equal;
* `{2, -1}` is trivial, by the Steinberg relation for `2 + (-1) = 1`.

The primes of `ℤ` give the same unramified subgroup as the `p`-adic valuations, and it is the kernel
of the total tame symbol of `ℤ`. For the empty family, and outside the set of all primes, every
class is unramified.
-/

public section

namespace TauCeti.Examples.AlgebraicK2Unramified

open AlgebraicK2 IsDedekindDomain SymbolGroup

/-- The rational number `n ≠ 0` as a unit. -/
private abbrev u (n : ℕ) [NeZero n] : ℚˣ := Units.mk0 n (Nat.cast_ne_zero.2 (NeZero.ne n))

/-- The family of the `p`-adic valuations of `ℚ`. -/
private noncomputable abbrev padic (p : Nat.Primes) : Valuation ℚ (WithZero (Multiplicative ℤ)) :=
  Rat.padicValuation p

/-- A Steinberg symbol is ramified for the `p`-adic valuations if its tame symbol at some `p`, read
in `ZMod p`, is not `1`. -/
private theorem notMem_of_ratTameHom_ne_one {a b : ℚˣ} (p : Nat.Primes)
    (h : ((ratTameHom p (symbol a b)).toMul : ZMod p) ≠ 1) :
    steinbergSymbol a b (.all _ _) ∉ unramifiedSubgroup padic := fun hab ↦ h <| by
  have h0 : ratTotalTameHom (.ofMul (steinbergSymbol a b (.all _ _))) p = 0 := by
    rw [ratTotalTameHom_apply_eq_zero_iff, toMul_ofMul]
    exact mem_unramifiedSubgroup_iff.1 hab p
  rw [ratTotalTameHom_steinbergSymbol] at h0
  rw [h0, toMul_zero, Units.val_one]

/-- The symbol `{-1, -1}` is unramified for the `p`-adic valuations. -/
theorem steinbergSymbol_neg_one_neg_one_mem_unramifiedSubgroup :
    steinbergSymbol (-1 : ℚˣ) (-1) (.refl _) ∈
      unramifiedSubgroup fun p : Nat.Primes ↦ Rat.padicValuation p :=
  steinbergSymbol_mem_unramifiedSubgroup (fun _ ↦ by simp)
    (fun _ ↦ by simp) _

example (p : Nat.Primes) (hp : (p : ℕ) ≠ 2) [NeZero (p : ℕ)] :
    steinbergSymbol (-1) (u p) (.all _ _) ∉ unramifiedSubgroup padic := by
  have := Fact.mk (p.property.two_le.lt_of_ne' hp)
  refine notMem_of_ratTameHom_ne_one p ?_
  rw [coe_ratTameHom_symbol_of_padicValRat_eq_one (by simp)
    (padicValRat.self p.property.one_lt)]
  simpa using ZMod.neg_one_ne_one (n := p)

example : steinbergSymbol (-1) (u 3) (.all _ _) ∈
    unramifiedOutside padic {⟨3, Nat.prime_three⟩} := by
  refine steinbergSymbol_mem_unramifiedOutside (fun _ _ ↦ by simp)
    (fun p hp ↦ ?_) _
  have : ¬(p : ℕ) ∣ 3 := fun h ↦ hp <| Subtype.ext <|
    (Nat.prime_dvd_prime_iff_eq p.property Nat.prime_three).1 h
  rw [Valuation.mem_unitGroup_iff_ord_eq_zero, Rat.ord_padicValuation, Units.val_mk0,
    padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd this, Nat.cast_zero]

example : steinbergSymbol (u 3) (u 3) (.all _ _) ∉ unramifiedSubgroup padic := by
  refine notMem_of_ratTameHom_ne_one ⟨3, Nat.prime_three⟩ ?_
  rw [coe_ratTameHom_symbol, Units.val_mk0, padicValRat.self (by norm_num)]
  norm_num
  decide

example : steinbergSymbol (u 2) (-1) (.all _ _) = 1 :=
  steinbergSymbol_of_add_eq_one (by norm_num)

example (x : AlgebraicK2 ℚ) :
    x ∈ unramifiedSubgroup padic ↔ totalTameHom ℤ (.ofMul x) = 0 := by
  rw [totalTameHom_eq_zero_iff, unramifiedSubgroup_padicValuation,
    unramifiedSubgroup_valuation_rat, toMul_ofMul]

example (v : Empty → Valuation ℚ (WithZero (Multiplicative ℤ))) : unramifiedSubgroup v = ⊤ := by
  simp

example : unramifiedOutside padic Set.univ = ⊤ := by simp

end TauCeti.Examples.AlgebraicK2Unramified
