/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.MinpolyOrbit
import TauCeti.FieldTheory.Finite.Polynomial.Basic

/-!
# Frobenius exponents and annihilating polynomials for roots over finite fields

Degree-bounded Frobenius fixed-point and root-of-unity bounds for roots of polynomials over a
finite field `k` with `q = Nat.card k` elements, together with universal `lcm`-exponent
annihilating polynomials for squarefree `p : k[X]`:

* `TauCeti.FiniteField.pow_card_pow_lcm_eq_self`,
  `TauCeti.FiniteField.pow_card_pow_lcm_sub_one_eq_one`, and
  `TauCeti.FiniteField.pow_card_pow_factorial_sub_one_eq_one`: in any reduced `k`-algebra `K`,
  every root `x` of a nonzero `p : k[X]` of degree `≤ r` is fixed by `q ^ L` for
  `L = (Finset.Icc 1 r).lcm id`, and when `p.coeff 0 ≠ 0` is a `(q ^ L - 1)`-th and
  `(q ^ r! - 1)`-th root of unity.
* `TauCeti.FiniteField.exists_mem_Icc_pow_card_pow_eq_self` and
  `TauCeti.FiniteField.exists_mem_Icc_pow_card_pow_sub_one_eq_one`: in a domain `k`-algebra `K`,
  there exists `d ∈ Set.Icc 1 r` with `x ^ q ^ d = x` (and `x ^ (q ^ d - 1) = 1` when
  `p.coeff 0 ≠ 0`).
* `TauCeti.FiniteField.dvd_X_pow_card_pow_lcm_sub_X_of_squarefree` and
  `TauCeti.FiniteField.dvd_X_pow_card_pow_lcm_sub_one_sub_one_of_squarefree`: every squarefree
  `p : k[X]` of degree `≤ r` divides `X ^ q ^ L - X` (and `X ^ (q ^ L - 1) - 1` when
  `p.coeff 0 ≠ 0`).

## Attribution

Adapted and generalized from `New.IsLabel.root_pow_eq_one` in
`src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `cf8d57980d503952316f62ee86a46790e7d60e8c`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial

namespace TauCeti.FiniteField

section DegreeBound

variable {k : Type*} [Field k]

/-- An irreducible factor `f` of a nonzero polynomial `p : k[X]` of degree `≤ r` has degree in
`Set.Icc 1 r`. -/
theorem _root_.Irreducible.natDegree_mem_Icc {f p : k[X]} (hf : Irreducible f) (hfp : f ∣ p)
    (hp : p ≠ 0) {r : ℕ} (hr : p.natDegree ≤ r) : f.natDegree ∈ Set.Icc 1 r :=
  ⟨hf.natDegree_pos, (natDegree_le_of_dvd hfp hp).trans hr⟩

end DegreeBound

section Reduced

variable {k K : Type*} [Field k] [Finite k] [Ring K] [IsReduced K] [Algebra k K]

/-- A root `x` in a reduced `k`-algebra of a nonzero `p : k[X]` of degree `≤ r` is fixed by
`q ^ ((Finset.Icc 1 r).lcm id)`. -/
theorem pow_card_pow_lcm_eq_self {p : k[X]} (hp : p ≠ 0) {x : K} (hx : aeval x p = 0)
    {r : ℕ} (hr : p.natDegree ≤ r) : x ^ Nat.card k ^ ((Finset.Icc 1 r).lcm id) = x :=
  (pow_natCard_pow_eq_self_iff_natDegree_dvd x _).mpr fun _ hf hdvd ↦
    Finset.dvd_lcm (Finset.mem_Icc.mpr
      (Set.mem_Icc.mp (hf.natDegree_mem_Icc (hdvd.trans (minpoly.dvd k x hx)) hp hr)))

/-- A root `x` in a reduced `k`-algebra of `p : k[X]` (`p.coeff 0 ≠ 0`, `deg ≤ r`) satisfies
`x ^ (q ^ ((Finset.Icc 1 r).lcm id) - 1) = 1`. -/
theorem pow_card_pow_lcm_sub_one_eq_one {p : k[X]} (hp0 : p.coeff 0 ≠ 0) {x : K}
    (hx : aeval x p = 0) {r : ℕ} (hr : p.natDegree ≤ r) :
    x ^ (Nat.card k ^ ((Finset.Icc 1 r).lcm id) - 1) = 1 :=
  pow_card_pow_sub_one_eq_one_of_pow_eq_self (k := k) (isUnit_of_aeval_eq_zero hp0 hx)
    (pow_card_pow_lcm_eq_self (fun h ↦ hp0 (by simp [h])) hx hr)

/-- A root `x` in a reduced `k`-algebra of `p : k[X]` (`p.coeff 0 ≠ 0`, `deg ≤ r`) satisfies
`x ^ (q ^ r! - 1) = 1`. -/
theorem pow_card_pow_factorial_sub_one_eq_one {p : k[X]} (hp0 : p.coeff 0 ≠ 0) {x : K}
    (hx : aeval x p = 0) {r : ℕ} (hr : p.natDegree ≤ r) :
    x ^ (Nat.card k ^ r.factorial - 1) = 1 :=
  pow_card_pow_sub_one_eq_one_of_pow_eq_self (k := k) (isUnit_of_aeval_eq_zero hp0 hx) <|
    (pow_natCard_pow_eq_self_iff_natDegree_dvd x _).mpr fun _ hf hdvd ↦
      have h := hf.natDegree_mem_Icc (hdvd.trans (minpoly.dvd k x hx))
        (fun h ↦ hp0 (by simp [h])) hr
      Nat.dvd_factorial h.left h.right

end Reduced

section Domain

variable {k K : Type*} [Field k] [Finite k] [Ring K] [IsDomain K] [Algebra k K]

/-- Every root `x` in a domain `k`-algebra of a nonzero `p : k[X]` of degree `≤ r` satisfies
`x ^ q ^ d = x` for some `d ∈ Set.Icc 1 r`. -/
theorem exists_mem_Icc_pow_card_pow_eq_self {p : k[X]} (hp : p ≠ 0) {x : K} (hx : aeval x p = 0)
    {r : ℕ} (hr : p.natDegree ≤ r) : ∃ d ∈ Set.Icc 1 r, x ^ Nat.card k ^ d = x := by
  have hint : IsIntegral k x := IsAlgebraic.isIntegral ⟨p, hp, hx⟩
  exact ⟨(minpoly k x).natDegree,
    (minpoly.irreducible hint).natDegree_mem_Icc (minpoly.dvd k x hx) hp hr,
    (pow_card_pow_eq_self_iff_natDegree_minpoly_dvd hint).mpr dvd_rfl⟩

/-- Every root `x` in a domain `k`-algebra of `p : k[X]` (`p.coeff 0 ≠ 0`, `deg ≤ r`) satisfies
`x ^ (q ^ d - 1) = 1` for some `d ∈ Set.Icc 1 r`. -/
theorem exists_mem_Icc_pow_card_pow_sub_one_eq_one {p : k[X]} (hp0 : p.coeff 0 ≠ 0) {x : K}
    (hx : aeval x p = 0) {r : ℕ} (hr : p.natDegree ≤ r) :
    ∃ d ∈ Set.Icc 1 r, x ^ (Nat.card k ^ d - 1) = 1 := by
  have hp : p ≠ 0 := fun h ↦ hp0 (by simp [h])
  have hint : IsIntegral k x := IsAlgebraic.isIntegral ⟨p, hp, hx⟩
  exact ⟨(minpoly k x).natDegree,
    (minpoly.irreducible hint).natDegree_mem_Icc (minpoly.dvd k x hx) hp hr,
    pow_card_pow_sub_one_eq_one_of_natDegree_minpoly_dvd hint
      (isUnit_of_aeval_eq_zero hp0 hx).ne_zero dvd_rfl⟩

end Domain

section SquarefreeDivisibility

variable {k : Type*} [Field k] [Finite k]

/-- Squarefree `p : k[X]` of degree `≤ r` divides `X ^ q ^ ((Finset.Icc 1 r).lcm id) - X`. -/
theorem dvd_X_pow_card_pow_lcm_sub_X_of_squarefree {p : k[X]} (hp : Squarefree p) {r : ℕ}
    (hr : p.natDegree ≤ r) : p ∣ X ^ Nat.card k ^ ((Finset.Icc 1 r).lcm id) - X :=
  (dvd_X_pow_card_pow_sub_X_iff_of_squarefree hp).mpr fun _ hf hfp ↦
    Finset.dvd_lcm (Finset.mem_Icc.mpr (Set.mem_Icc.mp (hf.natDegree_mem_Icc hfp hp.ne_zero hr)))

/-- Squarefree `p : k[X]` (`p.coeff 0 ≠ 0`, `deg ≤ r`) divides `X ^ (q ^ L - 1) - 1` for
`L = (Finset.Icc 1 r).lcm id`. -/
theorem dvd_X_pow_card_pow_lcm_sub_one_sub_one_of_squarefree {p : k[X]} (hp : Squarefree p)
    (hp0 : p.coeff 0 ≠ 0) {r : ℕ} (hr : p.natDegree ≤ r) :
    p ∣ X ^ (Nat.card k ^ ((Finset.Icc 1 r).lcm id) - 1) - 1 :=
  (dvd_X_pow_card_pow_sub_one_sub_one_iff_of_squarefree hp hp0).mpr fun _ hf hfp ↦
    Finset.dvd_lcm (Finset.mem_Icc.mpr (Set.mem_Icc.mp (hf.natDegree_mem_Icc hfp hp.ne_zero hr)))

end SquarefreeDivisibility

end TauCeti.FiniteField
