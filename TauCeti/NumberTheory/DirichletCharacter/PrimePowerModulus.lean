/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Data.Nat.Totient
import TauCeti.Data.ZMod.PrincipalUnits

/-!
# Dirichlet characters modulo a prime power

Let `p` be a prime and `r ≠ 0`. The unit group `(ℤ/p^r)ˣ` has order `p^(r-1) (p-1)`, and the
units congruent to `1` modulo `p` have order dividing `p^(r-1)`
(`ZMod.pow_eq_one_of_unitsMap_eq_one`). Splitting the order of a character into its coprime
factors `p^(r-1)` and `p - 1` writes every Dirichlet character modulo `p^r` as

`χ = η · ω`,

where `η` has `p`-power order (`η^(p^(r-1)) = 1`) and `ω` is a character modulo `p`, read
modulo `p^r`. For an odd prime `ℓ` and complex characters, `ω` is a power `ω_ℓ^i` of a
Teichmüller character, and this is the decomposition `η ω_ℓ^i` of the coefficient-prime part
of a nebentypus in Ribet's removal of coefficient-prime level.

## Main results

* `DirichletCharacter.exists_pow_eq_one_and_eq_mul_changeLevel`: every Dirichlet character
  modulo `p^r` is a character of order dividing `p^(r-1)` times a character modulo `p`.

## References

* K. A. Ribet, *Report on mod ℓ representations of Gal(Qbar/Q)*, in *Motives*, Proc. Sympos.
  Pure Math. 55 (1994), proof of Theorem 2.1, Step 1.
-/

public section

namespace DirichletCharacter

variable {R : Type*} [CommMonoidWithZero R] {p r : ℕ}

/-- **A Dirichlet character modulo `p^r` is a `p`-power-order character times a character
modulo `p`.** Every `χ` modulo `p^r`, with `p` prime and `r ≠ 0`, is `η · ω` with
`η^(p^(r-1)) = 1` and `ω` a character modulo `p` read modulo `p^r`. -/
theorem exists_pow_eq_one_and_eq_mul_changeLevel (hp : p.Prime) (hr : r ≠ 0)
    (χ : DirichletCharacter R (p ^ r)) :
    ∃ (η : DirichletCharacter R (p ^ r)) (ω : DirichletCharacter R p),
      η ^ p ^ (r - 1) = 1 ∧ χ = η * changeLevel (dvd_pow_self p hr) ω := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hr
  rw [Nat.add_sub_cancel]
  set n := p ^ s
  set m := p - 1
  -- the order of `χ` divides `φ(p^r) = n m`, and `n`, `m` are coprime
  have hχ : χ ^ (n * m) = 1 := by
    rw [← Nat.totient_prime_pow_succ hp, ← ZMod.card_units_eq_totient]
    exact χ.pow_card_eq_one
  have hcop : n.Coprime m :=
    Nat.Coprime.pow_left _ <|
      (Nat.coprime_self_sub_right hp.one_lt.le).mpr (Nat.coprime_one_right p)
  have hbez : (n : ℤ) * n.gcdA m + m * n.gcdB m = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
  -- the factor `χ^(n a)` is trivial on units that are `1` modulo `p`
  have hω : FactorsThrough (χ ^ ((n : ℤ) * n.gcdA m)) p := by
    refine (factorsThrough_iff_ker_unitsMap (dvd_pow_self p hr)).mpr fun u hu ↦ ?_
    rw [MonoidHom.mem_ker, MulChar.toUnitHom_eq, ← MulChar.mulEquivToUnitHom_apply, map_zpow,
      MonoidHom.zpow_apply, zpow_mul, zpow_natCast, ← map_pow,
      ZMod.pow_eq_one_of_unitsMap_eq_one (MonoidHom.mem_ker.mp hu), map_one,
      one_zpow]
  refine ⟨χ ^ ((m : ℤ) * n.gcdB m), hω.χ₀, ?_, ?_⟩
  · rw [← zpow_natCast, ← zpow_mul, mul_comm, ← mul_assoc, zpow_mul, ← Nat.cast_mul,
      zpow_natCast, hχ, one_zpow]
  · rw [← FactorsThrough.eq_changeLevel, ← zpow_add, add_comm ((m : ℤ) * _), hbez, zpow_one]

end DirichletCharacter
