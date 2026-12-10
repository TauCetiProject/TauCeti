/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import TauCeti.FieldTheory.Finite.Minpoly.Orbit

/-!
# Irreducible polynomials with a common root over finite fields

Let `k` be a finite field with `q` elements, `k'` a finite extension of `k` with `q'` elements,
and `x` a root in a ring `K` of an irreducible `P` over `k`. The Frobenius orbit of `x` has
minimal period `deg P`. An irreducible `Q` over `k'` with the same root has degree
`deg P / gcd (deg P) [k' : k]`, and `deg Q ∣ n` exactly when `deg P ∣ [k' : k] * n`.

Every root of `P` is some `x ^ q ^ i` with `i < deg P`. Suppose that every root of `P` is
conjugate over `k'` to one of `x ^ q ^ a j` (`j < g`, `a j < deg P`), by an exponent
`q' ^ v` with `v < f`, where `[k' : k] * f = deg P * s`. Then the powers `F ^ (a j + deg P * i)`
(`i < s`) of the Frobenius `F` of `k'` over `k` exhaust `Gal(k'/k)`, and they run through it once
when `g * f = deg P`. This is the bookkeeping that matches the factors of `P` over `k'` with the
cosets of `Gal(k'/k)` in the Shintani lift of label characters.

## Main results

* `TauCeti.FiniteField.minimalPeriod_pow_card_of_aeval_eq_zero`: the minimal period is `deg P`.
* `TauCeti.FiniteField.natDegree_eq_div_gcd_of_aeval_eq_zero`,
  `TauCeti.FiniteField.natDegree_dvd_iff_of_aeval_eq_zero`: degrees of irreducible polynomials
  with a common root.
* `TauCeti.FiniteField.exists_pow_card_pow_eq_of_aeval_eq_zero`: every root is in the orbit.
* `TauCeti.FiniteField.surjective_frobeniusAlgEquivOfAlgebraic_pow_of_roots`,
  `TauCeti.FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow_of_roots`: the Frobenius powers
  attached to the roots exhaust `Gal(k'/k)`.

## References

* Adapted from `New.natDegree_eq_div_gcd_of_common_root` and `New.exists_pow_card_pow_eq_of_root`
  in `grh/src/Lib/General/NumberTheory/FrobeniusOrbits.lean`, and from
  `New.natDegree_dvd_iff_of_common_root` and the Frobenius lemmas of
  `New.exists_isChar_descendsTo_labelChar` in
  `grh/src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean` of [lsernau/grh-lean][short-proof].
  Here the degree `[k'(x) : k']` is replaced by any `f`.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean
-/

public section

open Polynomial Module

namespace TauCeti.FiniteField

variable {k K : Type*} [Field k] [Fintype k] {P : k[X]}

section Ring

variable [Ring K] [Nontrivial K] [Algebra k K]

/-- The Frobenius orbit of a root of an irreducible polynomial has minimal period its degree. -/
theorem minimalPeriod_pow_card_of_aeval_eq_zero (hP : Irreducible P) {x : K}
    (hx : aeval x P = 0) :
    Function.minimalPeriod (fun y : K ↦ y ^ Fintype.card k) x = P.natDegree := by
  rw [← Nat.dvd_right_iff_eq]
  intro n
  simpa only [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt,
    Function.IsFixedPt, pow_iterate] using pow_card_pow_eq_self_iff hP hx (n := n)

variable (k' : Type*) [Field k'] [Finite k'] [Algebra k k'] [Algebra k' K]

omit [Fintype k] in
/-- An irreducible `Q` over a finite extension `k'` with a root in common with the irreducible `P`
over `k` has degree `deg P / gcd (deg P) [k' : k]`. -/
theorem natDegree_eq_div_gcd_of_aeval_eq_zero [Finite k] {Q : k'[X]} (hP : Irreducible P)
    (hQ : Irreducible Q) {x : K} (hxP : aeval x P = 0) (hxQ : aeval x Q = 0) :
    Q.natDegree = P.natDegree / Nat.gcd P.natDegree (finrank k k') := by
  have := Fintype.ofFinite k
  have := Fintype.ofFinite k'
  have h_iterate :
      (fun y : K ↦ y ^ Fintype.card k)^[finrank k k'] = fun y ↦ y ^ Fintype.card k' := by
    funext y
    rw [pow_iterate, ← card_eq_pow_finrank (K := k) (V := k')]
  rw [← minimalPeriod_pow_card_of_aeval_eq_zero hQ hxQ, ← h_iterate,
    Function.minimalPeriod_iterate_eq_div_gcd finrank_pos.ne',
    minimalPeriod_pow_card_of_aeval_eq_zero hP hxP]

omit [Fintype k] in
/-- For irreducible `P` over `k` and `Q` over `k'` with a common root,
`deg Q ∣ n ↔ deg P ∣ [k' : k] * n`: both say that the root is fixed by `y ↦ y ^ q' ^ n`. -/
theorem natDegree_dvd_iff_of_aeval_eq_zero [Finite k] {Q : k'[X]} (hP : Irreducible P)
    (hQ : Irreducible Q) {x : K} (hxP : aeval x P = 0) (hxQ : aeval x Q = 0) (n : ℕ) :
    Q.natDegree ∣ n ↔ P.natDegree ∣ finrank k k' * n := by
  have := Fintype.ofFinite k
  have := Fintype.ofFinite k'
  rw [← pow_card_pow_eq_self_iff hQ hxQ, ← pow_card_pow_eq_self_iff hP hxP, Nat.pow_mul,
    ← card_eq_pow_finrank (K := k) (V := k')]

end Ring

section Domain

variable [CommRing K] [IsDomain K] [Algebra k K]

/-- Every root of the irreducible `P` is `x ^ q ^ i` for some `i < deg P`, `x` a root. -/
theorem exists_pow_card_pow_eq_of_aeval_eq_zero (hP : Irreducible P) {x y : K}
    (hx : aeval x P = 0) (hy : aeval y P = 0) :
    ∃ i < P.natDegree, x ^ Fintype.card k ^ i = y := by
  simpa [aroots_eq_map_pow_card_pow hP hx] using mem_aroots.2 ⟨hP.ne_zero, hy⟩

end Domain

section Galois

variable [Field K] [Algebra k K] {k' : Type*} [Field k'] [Fintype k'] [Algebra k k']
  [Algebra k' K] [IsScalarTower k k' K]

/-- Let `x` be a root of the irreducible `P` over `k`, and let every root of `P` be conjugate
over `k'` to some `x ^ q ^ a j` (`a j < deg P`) by an exponent `q' ^ v` with `v < f`. If
`[k' : k] * f = deg P * s`, the powers `F ^ (a j + deg P * i)`, `i < s`, of the Frobenius `F` of
`k'` over `k` exhaust `Gal(k'/k)`. -/
theorem surjective_frobeniusAlgEquivOfAlgebraic_pow_of_roots (hP : Irreducible P) {x : K}
    (hx : aeval x P = 0) {g s f : ℕ} {a : Fin g → ℕ}
    (roots : ∀ z : K, aeval z (P.map (algebraMap k k')) = 0 →
      ∃ j : Fin g, ∃ v < f, a j < P.natDegree ∧
        z ^ Fintype.card k' ^ v = x ^ Fintype.card k ^ a j)
    (hs : finrank k k' * f = P.natDegree * s) :
    Function.Surjective fun i : Fin g × Fin s ↦
      _root_.FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ (a i.1 + P.natDegree * i.2) := by
  refine (_root_.FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k k').2.forall.mpr
    fun u ↦ ?_
  -- The root `x ^ q ^ u` of `P` is conjugate over `k'` to some `x ^ q ^ a j`.
  have h_root : aeval (x ^ Fintype.card k ^ (u : ℕ)) (P.map (algebraMap k k')) = 0 := by
    rw [aeval_map_algebraMap]
    simpa only [Nat.card_eq_fintype_card] using aeval_pow_card_pow_eq_zero hx (u : ℕ)
  obtain ⟨j, v, hv, a_lt, h_conj⟩ := roots _ h_root
  have h_mod : ((u : ℕ) + finrank k k' * v) % P.natDegree = a j := by
    rw [card_eq_pow_finrank (K := k) (V := k'), ← pow_mul, ← pow_mul, ← pow_add,
      pow_card_pow_eq_pow_card_pow_iff hP hx] at h_conj
    exact Nat.mod_eq_of_modEq h_conj a_lt
  have h_bound : (u : ℕ) + finrank k k' * v < P.natDegree * s := by
    have := u.isLt
    nlinarith
  have h_exp : a j + P.natDegree * (((u : ℕ) + finrank k k' * v) / P.natDegree) =
      u + finrank k k' * v := by
    rw [← h_mod, Nat.mod_add_div]
  refine ⟨(j, ⟨_, Nat.div_lt_of_lt_mul h_bound⟩), ?_⟩
  ext y
  simp [h_exp, pow_add, pow_mul, _root_.FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
    ← card_eq_pow_finrank, _root_.FiniteField.pow_card_pow]

/-- Under the hypotheses of `surjective_frobeniusAlgEquivOfAlgebraic_pow_of_roots`, if moreover
`g * f = deg P`, the powers `F ^ (a j + deg P * i)` run through `Gal(k'/k)` exactly once. -/
theorem bijective_frobeniusAlgEquivOfAlgebraic_pow_of_roots (hP : Irreducible P) {x : K}
    (hx : aeval x P = 0) {g s f : ℕ} {a : Fin g → ℕ}
    (roots : ∀ z : K, aeval z (P.map (algebraMap k k')) = 0 →
      ∃ j : Fin g, ∃ v < f, a j < P.natDegree ∧
        z ^ Fintype.card k' ^ v = x ^ Fintype.card k ^ a j)
    (hg : g * f = P.natDegree) (hs : finrank k k' * f = P.natDegree * s) :
    Function.Bijective fun i : Fin g × Fin s ↦
      _root_.FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ (a i.1 + P.natDegree * i.2) := by
  -- Both sides have `g * s = [k' : k]` elements.
  refine (surjective_frobeniusAlgEquivOfAlgebraic_pow_of_roots hP hx roots
    hs).bijective_of_nat_card_le ?_
  rw [IsGalois.card_aut_eq_finrank, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have hf : 0 < f := Nat.pos_of_ne_zero fun h ↦ hP.natDegree_pos.ne' (by simp [← hg, h])
  nlinarith

end Galois

end TauCeti.FiniteField
