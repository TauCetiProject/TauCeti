/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.Polynomial.DivX
import TauCeti.Algebra.Polynomial.Irreducible
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.MinpolyOrbit
import TauCeti.FieldTheory.Finite.Polynomial.Basic
import TauCeti.NumberTheory.LcmUpto

/-!
# Frobenius exponents and annihilating polynomials for roots over finite fields

Degree-bounded Frobenius fixed-point and root-of-unity bounds for roots of polynomials over a
finite field `k` with `q = Nat.card k` elements, together with universal `Nat.lcmUpto`-exponent
annihilating polynomials for squarefree `p : k[X]`:

* `TauCeti.FiniteField.pow_natCard_pow_eq_self_of_forall_dvd`,
  `TauCeti.FiniteField.pow_natCard_pow_sub_one_eq_one_of_forall_dvd`: in any reduced `k`-algebra
  `K`, every root `x` of a nonzero `p : k[X]` of degree `≤ r` satisfies `x ^ q ^ n = x` (and
  `x ^ (q ^ n - 1) = 1` when `p.coeff 0 ≠ 0`) for any `n` divisible by every `d ∈ Set.Icc 1 r`.
* `TauCeti.FiniteField.pow_natCard_pow_lcmUpto_eq_self`,
  `TauCeti.FiniteField.pow_natCard_pow_lcmUpto_sub_one_eq_one`, and
  `TauCeti.FiniteField.pow_natCard_pow_factorial_sub_one_eq_one`: specializations to
  `n = Nat.lcmUpto r` and `n = r!`.
* `TauCeti.FiniteField.exists_mem_Icc_pow_natCard_pow_eq_self` and
  `TauCeti.FiniteField.exists_mem_Icc_pow_natCard_pow_sub_one_eq_one`: in a domain `k`-algebra `K`,
  there exists `d ∈ Set.Icc 1 r` with `x ^ q ^ d = x` (and `x ^ (q ^ d - 1) = 1` when
  `p.coeff 0 ≠ 0`).
* `TauCeti.FiniteField.dvd_X_pow_natCard_pow_sub_X_of_squarefree_of_forall_dvd`,
  `TauCeti.FiniteField.dvd_X_pow_natCard_pow_lcmUpto_sub_X_of_squarefree`, and
  `TauCeti.FiniteField.dvd_X_pow_natCard_pow_lcmUpto_sub_one_sub_one_of_squarefree`: every
  squarefree `p : k[X]` of degree `≤ r` divides `X ^ q ^ n - X` (in particular for
  `n = Nat.lcmUpto r`) and `X ^ (q ^ Nat.lcmUpto r - 1) - 1` when `p.coeff 0 ≠ 0`.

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
  pow_natCard_pow_sub_one_eq_one_of_pow_eq_self (k := k)
    (isUnit_of_aeval_eq_zero_of_coeff_zero_ne_zero hp0 hx)
    (pow_natCard_pow_eq_self_of_forall_dvd (by rintro rfl; simp at hp0) hx hr hn)

/-- A root `x` in a reduced `k`-algebra of a nonzero `p : k[X]` of degree `≤ r` is fixed by
`q ^ Nat.lcmUpto r`. -/
theorem pow_natCard_pow_lcmUpto_eq_self {p : k[X]} (hp : p ≠ 0) {x : K} (hx : aeval x p = 0)
    {r : ℕ} (hr : p.natDegree ≤ r) : x ^ Nat.card k ^ Nat.lcmUpto r = x :=
  pow_natCard_pow_eq_self_of_forall_dvd hp hx hr fun _ hd ↦ Nat.dvd_lcmUpto hd.1 hd.2

/-- A root `x` in a reduced `k`-algebra of `p : k[X]` (`p.coeff 0 ≠ 0`, `deg ≤ r`) satisfies
`x ^ (q ^ Nat.lcmUpto r - 1) = 1`. -/
theorem pow_natCard_pow_lcmUpto_sub_one_eq_one {p : k[X]} (hp0 : p.coeff 0 ≠ 0) {x : K}
    (hx : aeval x p = 0) {r : ℕ} (hr : p.natDegree ≤ r) :
    x ^ (Nat.card k ^ Nat.lcmUpto r - 1) = 1 :=
  pow_natCard_pow_sub_one_eq_one_of_forall_dvd hp0 hx hr fun _ hd ↦ Nat.dvd_lcmUpto hd.1 hd.2

/-- A root `x` in a reduced `k`-algebra of `p : k[X]` (`p.coeff 0 ≠ 0`, `deg ≤ r`) satisfies
`x ^ (q ^ r! - 1) = 1`. -/
theorem pow_natCard_pow_factorial_sub_one_eq_one {p : k[X]} (hp0 : p.coeff 0 ≠ 0) {x : K}
    (hx : aeval x p = 0) {r : ℕ} (hr : p.natDegree ≤ r) :
    x ^ (Nat.card k ^ r.factorial - 1) = 1 :=
  pow_natCard_pow_sub_one_eq_one_of_forall_dvd hp0 hx hr fun _ hd ↦ Nat.dvd_factorial hd.1 hd.2

end Reduced

section Domain

variable {k K : Type*} [Field k] [Finite k] [Ring K] [IsDomain K] [Algebra k K]

/-- Every root `x` in a domain `k`-algebra of a nonzero `p : k[X]` of degree `≤ r` satisfies
`x ^ q ^ d = x` for some `d ∈ Set.Icc 1 r`. -/
theorem exists_mem_Icc_pow_natCard_pow_eq_self {p : k[X]} (hp : p ≠ 0) {x : K} (hx : aeval x p = 0)
    {r : ℕ} (hr : p.natDegree ≤ r) : ∃ d ∈ Set.Icc 1 r, x ^ Nat.card k ^ d = x := by
  have hint : IsIntegral k x := IsAlgebraic.isIntegral ⟨p, hp, hx⟩
  exact ⟨(minpoly k x).natDegree,
    (minpoly.irreducible hint).natDegree_mem_Icc (minpoly.dvd k x hx) hp hr,
    (pow_natCard_pow_eq_self_iff_natDegree_minpoly_dvd hint).mpr dvd_rfl⟩

/-- Every root `x` in a domain `k`-algebra of `p : k[X]` (`p.coeff 0 ≠ 0`, `deg ≤ r`) satisfies
`x ^ (q ^ d - 1) = 1` for some `d ∈ Set.Icc 1 r`. -/
theorem exists_mem_Icc_pow_natCard_pow_sub_one_eq_one {p : k[X]} (hp0 : p.coeff 0 ≠ 0) {x : K}
    (hx : aeval x p = 0) {r : ℕ} (hr : p.natDegree ≤ r) :
    ∃ d ∈ Set.Icc 1 r, x ^ (Nat.card k ^ d - 1) = 1 := by
  obtain ⟨d, hd, hfix⟩ := exists_mem_Icc_pow_natCard_pow_eq_self (by rintro rfl; simp at hp0) hx hr
  exact ⟨d, hd, pow_natCard_pow_sub_one_eq_one_of_pow_eq_self (k := k)
    (isUnit_of_aeval_eq_zero_of_coeff_zero_ne_zero hp0 hx) hfix⟩

end Domain

section SquarefreeDivisibility

variable {k : Type*} [Field k] [Finite k]

/-- Squarefree `p : k[X]` of degree `≤ r` divides `X ^ q ^ n - X` for any `n` divisible by every
`d ∈ Set.Icc 1 r`. -/
theorem dvd_X_pow_natCard_pow_sub_X_of_squarefree_of_forall_dvd {p : k[X]} (hp : Squarefree p)
    {r n : ℕ} (hr : p.natDegree ≤ r) (hn : ∀ d ∈ Set.Icc 1 r, d ∣ n) :
    p ∣ X ^ Nat.card k ^ n - X :=
  (dvd_X_pow_card_pow_sub_X_iff_of_squarefree hp).mpr fun _ hf hfp ↦
    hn _ (hf.natDegree_mem_Icc hfp hp.ne_zero hr)

/-- Squarefree `p : k[X]` of degree `≤ r` divides `X ^ q ^ Nat.lcmUpto r - X`. -/
theorem dvd_X_pow_natCard_pow_lcmUpto_sub_X_of_squarefree {p : k[X]} (hp : Squarefree p) {r : ℕ}
    (hr : p.natDegree ≤ r) : p ∣ X ^ Nat.card k ^ Nat.lcmUpto r - X :=
  dvd_X_pow_natCard_pow_sub_X_of_squarefree_of_forall_dvd hp hr fun _ hd ↦
    Nat.dvd_lcmUpto hd.1 hd.2

/-- Squarefree `p : k[X]` (`p.coeff 0 ≠ 0`, `deg ≤ r`) divides `X ^ (q ^ Nat.lcmUpto r - 1) - 1`. -/
theorem dvd_X_pow_natCard_pow_lcmUpto_sub_one_sub_one_of_squarefree {p : k[X]} (hp : Squarefree p)
    (hp0 : p.coeff 0 ≠ 0) {r : ℕ} (hr : p.natDegree ≤ r) :
    p ∣ X ^ (Nat.card k ^ Nat.lcmUpto r - 1) - 1 :=
  (dvd_X_pow_card_pow_sub_one_sub_one_iff_of_squarefree hp hp0).mpr fun _ hf hfp ↦
    have h := hf.natDegree_mem_Icc hfp hp.ne_zero hr
    Nat.dvd_lcmUpto h.1 h.2

end SquarefreeDivisibility

end TauCeti.FiniteField
