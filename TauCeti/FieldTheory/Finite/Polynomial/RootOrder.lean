/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Polynomial.Irreducible
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Frobenius exponents for polynomial roots over finite fields

Degree-bounded Frobenius fixed-point and root-of-unity bounds for roots of polynomials over a
finite field `k` with `q = Nat.card k` elements, in any reduced `k`-algebra `K`:

* `TauCeti.FiniteField.pow_natCard_pow_eq_self_of_forall_dvd`,
  `TauCeti.FiniteField.pow_natCard_pow_sub_one_eq_one_of_forall_dvd`: every root `x` of a nonzero
  `p : k[X]` of degree `≤ r` satisfies `x ^ q ^ n = x` (and `x ^ (q ^ n - 1) = 1` when
  `p.coeff 0 ≠ 0`) for any `n` divisible by every `d ∈ Set.Icc 1 r`.
* `TauCeti.FiniteField.pow_natCard_pow_factorial_sub_one_eq_one`: specialization to `n = r!`,
  showing `x ^ (q ^ r! - 1) = 1`.

## Attribution

Adapted and generalized from `New.IsLabel.root_pow_eq_one` in
`src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `cf8d57980d503952316f62ee86a46790e7d60e8c`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial

namespace TauCeti.FiniteField

section Reduced

variable {k K : Type*} [Field k] [Finite k] [Ring K] [IsReduced K] [Algebra k K]

/-- A root `x` in a reduced `k`-algebra of a nonzero `p : k[X]` of degree `≤ r` is fixed by
`q ^ n` for any `n` divisible by every `d ∈ Set.Icc 1 r`. -/
theorem pow_natCard_pow_eq_self_of_forall_dvd {p : k[X]} (hp : p ≠ 0) {x : K} (hx : aeval x p = 0)
    {r n : ℕ} (hr : p.natDegree ≤ r) (hn : ∀ d ∈ Set.Icc 1 r, d ∣ n) :
    x ^ Nat.card k ^ n = x :=
  (pow_natCard_pow_eq_self_iff_natDegree_dvd x n).mpr fun _ hf hdvd ↦
    hn _ (hf.natDegree_mem_Icc (hdvd.trans (minpoly.dvd k x hx)) hp hr)

/-- A root `x` in a reduced `k`-algebra of `p : k[X]` (`p.coeff 0 ≠ 0`, `deg ≤ r`) satisfies
`x ^ (q ^ n - 1) = 1` for any `n` divisible by every `d ∈ Set.Icc 1 r`. -/
theorem pow_natCard_pow_sub_one_eq_one_of_forall_dvd {p : k[X]} (hp0 : p.coeff 0 ≠ 0) {x : K}
    (hx : aeval x p = 0) {r n : ℕ} (hr : p.natDegree ≤ r) (hn : ∀ d ∈ Set.Icc 1 r, d ∣ n) :
    x ^ (Nat.card k ^ n - 1) = 1 :=
  (isUnit_of_aeval_eq_zero_of_isUnit_coeff_zero (isUnit_iff_ne_zero.mpr hp0) hx)
    |>.pow_sub_one_eq_one_of_pow_eq_self
      (pow_natCard_pow_eq_self_of_forall_dvd (by rintro rfl; simp at hp0) hx hr hn)

/-- A root `x` in a reduced `k`-algebra of `p : k[X]` (`p.coeff 0 ≠ 0`, `deg ≤ r`) satisfies
`x ^ (q ^ r! - 1) = 1`. -/
theorem pow_natCard_pow_factorial_sub_one_eq_one {p : k[X]} (hp0 : p.coeff 0 ≠ 0) {x : K}
    (hx : aeval x p = 0) {r : ℕ} (hr : p.natDegree ≤ r) :
    x ^ (Nat.card k ^ r.factorial - 1) = 1 :=
  pow_natCard_pow_sub_one_eq_one_of_forall_dvd hp0 hx hr fun _ hd ↦ Nat.dvd_factorial hd.1 hd.2

end Reduced

end TauCeti.FiniteField
