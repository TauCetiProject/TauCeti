/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.Algebra.Module.Torsion.TruncatedLength

/-!
# Checks for truncated torsion lengths

Let `TauCeti.truncatedTorsionLength R M π n` be the length of `M_tor ⧸ π ^ n M_tor`. The checks,
over `ℤ` with `π = p` a prime:

* at `n = 0` the value is `0` for every module;
* the torsion-free module `ℤ` has value `0` for every `n`, so the definition does not measure the
  free rank;
* `ℤ ⧸ p ^ a` has value `min n a`; in particular `ℤ ⧸ p²` has values `1` at `n = 1` and `2` at
  `n = 2`;
* `(ℤ ⧸ p)²` has value `2` at both `n = 1` and `n = 2`. The two modules have the same value `2` at
  `n = 2` and differ at `n = 1`, where a definition by the length of `M_tor` alone would give `2`
  for both.
-/

public section

open TauCeti

namespace TauCeti.Examples.TruncatedTorsionLength

variable {p : ℕ} [hp : Fact p.Prime]

/-- At `n = 0` every module has truncated torsion length `0`. -/
example {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (π : R) :
    truncatedTorsionLength R M π 0 = 0 := by
  simp

/-- The torsion-free module `ℤ` has truncated torsion length `0` for every `n`. -/
example (n : ℕ) : truncatedTorsionLength ℤ ℤ p n = 0 := by
  simp

/-- `ZMod (p ^ a)` is the cyclic `ℤ`-module `ℤ ⧸ (p ^ a)`, so its truncated torsion length at `p`
is `min n a`. -/
theorem truncatedTorsionLength_zmod_pow (a n : ℕ) :
    truncatedTorsionLength ℤ (ZMod (p ^ a)) p n = min n a := by
  have e : ZMod (p ^ a) ≃ₗ[ℤ] ℤ ⧸ Ideal.span {(p : ℤ) ^ a} := by
    rw [← Nat.cast_pow]
    exact (Int.quotientSpanNatEquivZMod (p ^ a)).toAddEquiv.toIntLinearEquiv.symm
  rw [e.truncatedTorsionLength_eq,
    truncatedTorsionLength_quotient_span_pow_of_irreducible
      (Nat.prime_iff_prime_int.mp hp.out).irreducible]

/-- `ℤ ⧸ p²` has truncated torsion length `1` at `n = 1`. -/
example : truncatedTorsionLength ℤ (ZMod (p ^ 2)) p 1 = 1 := by
  rw [truncatedTorsionLength_zmod_pow]
  norm_num

/-- `ℤ ⧸ p²` has truncated torsion length `2` at `n = 2`. -/
example : truncatedTorsionLength ℤ (ZMod (p ^ 2)) p 2 = 2 := by
  rw [truncatedTorsionLength_zmod_pow]
  norm_num

/-- `(ℤ ⧸ p)²` has truncated torsion length `2` for every `n ≥ 1`. -/
theorem truncatedTorsionLength_zmod_prod {n : ℕ} (hn : 1 ≤ n) :
    truncatedTorsionLength ℤ (ZMod (p ^ 1) × ZMod (p ^ 1)) p n = 2 := by
  rw [truncatedTorsionLength_prod, truncatedTorsionLength_zmod_pow, min_eq_right hn]
  norm_num

/-- `(ℤ ⧸ p)²` has truncated torsion length `2` at `n = 1`, unlike `ℤ ⧸ p²`. -/
example : truncatedTorsionLength ℤ (ZMod (p ^ 1) × ZMod (p ^ 1)) p 1 = 2 :=
  truncatedTorsionLength_zmod_prod le_rfl

/-- `(ℤ ⧸ p)²` has truncated torsion length `2` at `n = 2`, like `ℤ ⧸ p²`. -/
example : truncatedTorsionLength ℤ (ZMod (p ^ 1) × ZMod (p ^ 1)) p 2 = 2 :=
  truncatedTorsionLength_zmod_prod one_le_two

end TauCeti.Examples.TruncatedTorsionLength
