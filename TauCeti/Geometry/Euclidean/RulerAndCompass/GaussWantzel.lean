/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Totient.TwoPow
public import TauCeti.FieldTheory.ConstructibleField.SquareRootTower
public import TauCeti.Geometry.Euclidean.RulerAndCompass

/-!
# The theorem of Gauss and Wantzel

The regular `n`-gon with centre `0` and vertex `1` has the vertex `e^{2πi/n}` next to `1`, and the
polygon can be constructed with ruler and compass from `0` and `1` exactly when this vertex can.
The theorem of Gauss and Wantzel says that this is the case exactly when `n` is a power of two times
a product of distinct Fermat primes `2 ^ 2 ^ m + 1`.

It combines three results: ruler-and-compass constructibility is membership in
`TauCeti.constructibleField` (`TauCeti.isRulerCompassConstructible_iff`), the vertex `e^{2πi/n}` is
in `constructibleField` exactly when `φ(n)` is a power of two
(`TauCeti.exp_mem_constructibleField_iff_totient`), and `φ(n)` is a power of two exactly when `n`
has the above form (`Nat.totient_eq_two_pow_iff`).

The Fermat exponent `m = 0` is allowed, so that the equilateral triangle, with
`n = 3 = 2 ^ 2 ^ 0 + 1`, is constructible.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press, 2015, Definition 20.5, p. 231, and
  Theorem 20.13, p. 234.
* J. S. Milne, *Fields and Galois Theory*, version 5.10, 2022, Theorem 5.12, pp. 66–67.
-/

public section

namespace TauCeti

/-- **The theorem of Gauss and Wantzel**: for `n ≠ 0`, the vertex `e^{2πi/n}` of the regular
`n`-gon with centre `0` and vertex `1` is constructible with ruler and compass exactly when
`n = 2ᵏ p₁ ⋯ p_r` for distinct Fermat primes `pᵢ = 2 ^ 2 ^ mᵢ + 1`, where `mᵢ = 0` is allowed. -/
theorem isRulerCompassConstructible_exp_iff {n : ℕ} (hn : n ≠ 0) :
    IsRulerCompassConstructible (Complex.exp (2 * Real.pi * Complex.I / n)) ↔
      ∃ (k : ℕ) (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ ∃ m : ℕ, p = Nat.fermatNumber m) ∧
        n = 2 ^ k * ∏ p ∈ s, p := by
  rw [isRulerCompassConstructible_iff, exp_mem_constructibleField_iff_totient hn,
    Nat.totient_eq_two_pow_iff]

end TauCeti
