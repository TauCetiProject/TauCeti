/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo

/-!
# Ramification of a rational quaternion algebra at a prime, from integer data

The quaternion algebra `ℍ[ℚ,a,b]` is ramified at a prime `p` when the Hilbert symbol `(a, b)` over
`ℚ_p` is `-1` (`TauCeti.QuaternionAlgebra.IsRamifiedAtPrime`). Writing `a = p ^ α m` and
`b = p ^ β n` with integers `m` and `n` prime to `p`, Serre's closed formulas for the Hilbert
symbol over `ℚ_p` turn this into a finite computation with integers:

* for odd `p`, `ℍ[ℚ,a,b]` is ramified at `p` exactly when
  `(-1) ^ (α β (p - 1)/2) · (m / p) ^ β · (n / p) ^ α = -1`, in Legendre symbols;
* at `p = 2`, it is ramified exactly when
  `(m - 1)/2 · (n - 1)/2 + α (n² - 1)/8 + β (m² - 1)/8` is odd.

With the bound `TauCeti.QuaternionAlgebra.discNat_eq_of_forall_dvd_ramificationBound`, which only
asks about the primes dividing `2 · num(a) · den(a) · num(b) · den(b)`, this computes the
discriminant `D` of any explicit symbol algebra `ℍ[ℚ,a,b]` with integers `a` and `b`.

## Main results

* `TauCeti.QuaternionAlgebra.isRamifiedAtPrime_iff_of_ne_two`: ramification at an odd prime in
  Legendre symbols.
* `TauCeti.QuaternionAlgebra.isRamifiedAtPrime_two_iff`: ramification at `2` by Serre's signs.

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter III, §1.2, Theorem 1.
-/

public section

namespace TauCeti.QuaternionAlgebra

variable {a b : ℚˣ}

/-- **Ramification at an odd prime.** For an odd prime `p`, if `a = p ^ α m` and `b = p ^ β n` with
integers `m` and `n` prime to `p`, then `ℍ[ℚ,a,b]` is ramified at `p` exactly when
`(-1) ^ (α β (p - 1)/2) · (m / p) ^ β · (n / p) ^ α = -1`. -/
theorem isRamifiedAtPrime_iff_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {α β : ℕ} {m n : ℤ}
    (hm : ¬(p : ℤ) ∣ m) (hn : ¬(p : ℤ) ∣ n) (ha : (a : ℚ) = p ^ α * m)
    (hb : (b : ℚ) = p ^ β * n) :
    IsRamifiedAtPrime a b p ↔
      (-1) ^ (α * β * ((p - 1) / 2)) * legendreSym p m ^ β * legendreSym p n ^ α = -1 := by
  rw [← Padic.coe_hilbertSymbol_pow_mul_intCast_pow_mul_intCast hp α β hm hn,
    isRamifiedAtPrime_def, Units.ext_iff, Units.val_neg, Units.val_one]
  congr! <;> ext <;> simp [ha, hb]

/-- **Ramification at `2`.** If `a = 2 ^ α m` and `b = 2 ^ β n` with odd integers `m` and `n`, then
`ℍ[ℚ,a,b]` is ramified at `2` exactly when `(m - 1)/2 · (n - 1)/2 + α (n² - 1)/8 + β (m² - 1)/8`
is odd. -/
theorem isRamifiedAtPrime_two_iff {α β m n : ℤ} (hm : Odd m) (hn : Odd n)
    (ha : (a : ℚ) = 2 ^ α * m) (hb : (b : ℚ) = 2 ^ β * n) :
    IsRamifiedAtPrime a b 2 ↔
      Odd ((m - 1) / 2 * ((n - 1) / 2) + α * ((n ^ 2 - 1) / 8) + β * ((m ^ 2 - 1) / 8)) := by
  rw [isRamifiedAtPrime_def, hilbertSymbol_padicTwo_of_eq_two_zpow_mul_intCast (α := α) (β := β)
    hm hn (by simp [ha]) (by simp [hb]), ← ZMod.intCast_eq_one_iff_odd]
  generalize ((_ : ℤ) : ZMod 2) = x
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x with rfl | rfl <;> simp

end TauCeti.QuaternionAlgebra
