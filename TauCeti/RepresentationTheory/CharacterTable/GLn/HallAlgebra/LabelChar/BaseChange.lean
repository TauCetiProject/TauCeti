/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.Minpoly.BaseChange
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Basic
import TauCeti.FieldTheory.Finite.Minpoly.Orbit

/-!
# Base change of Green's label characters along finite field extensions

Let `k ⊆ k'` be finite fields of degree `l = [k' : k]`, let `K` be a field extending `k'` with
multiplicative character `T : MulChar K ℂ`, and let `P ∈ k[X]` be irreducible of degree `m` with
`P(0) ≠ 0` and root `x ∈ K`. Put `d = gcd(m, l)`.

This file describes the base-changed label character `Ξ_{P'} = labelChar (k := k') T (P.map _)`
in the Hall algebra `HallAlgebra k'`:

* `Ξ_{P'}` factors as the product of the `d` cuspidal functions
  `greenTau (k := k') T (minpoly k' (x ^ |k| ^ i))` for `0 ≤ i < d`
  (`TauCeti.HallAlgebra.labelChar_map_eq_prod_greenTau_minpoly_pow_card_pow`).
* Each factor `τ_{P_i}` has rank `m / d` and is attached to the norm-and-Frobenius character
  `z ↦ θ_P(z ^ ∑_{j < l / d} (|k|^m)^j) ^ (|k|^i)`
  (`TauCeti.HallAlgebra.greenTau_minpoly_pow_card_pow`).
* In the inert case `gcd(m, l) = 1` (`d = 1`), `Ξ_{P'} = τ_{P'}`
  (`TauCeti.HallAlgebra.labelChar_map_eq_greenTau_of_coprime_finrank`) is attached to the
  norm-lifted character `z ↦ θ_P(z ^ ∑_{j < l} (|k|^m)^j)`
  (`TauCeti.HallAlgebra.greenTau_map_eq_rankPart_greenCuspidal_norm`).
* In the split case `l ∣ m` (`d = l`), each factor `τ_{P_i}` has rank `m / l` and is formed over
  the same cardinality `Q = |k|^m` from the Frobenius-conjugate character `θ_P ^ (|k|^i)`
  (`TauCeti.HallAlgebra.greenTau_minpoly_pow_card_pow_of_dvd`).

## Main results

* `TauCeti.HallAlgebra.labelChar_map_eq_greenTau_of_coprime_finrank`: `Ξ_{P'} = τ_{P'}` when
  `Nat.Coprime P.natDegree (Module.finrank k k')`.
* `TauCeti.HallAlgebra.labelChar_map_eq_prod_greenTau_minpoly_pow_card_pow`: factorization of
  `labelChar T (P.map _)` into `gcd(deg P, [k' : k])` Green cuspidal functions.
* `TauCeti.HallAlgebra.greenTau_minpoly_pow_card_pow`: general-`gcd` character identification for
  each factor `τ_{minpoly k' (x ^ |k| ^ i)}`.
* `TauCeti.HallAlgebra.greenTau_map_eq_rankPart_greenCuspidal_norm`: inert-case corollary (`d = 1`).
* `TauCeti.HallAlgebra.greenTau_minpoly_pow_card_pow_of_dvd`: split-case corollary (`l ∣ m`).

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan **28** (1976), 396–414.
* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. **80**
  (1955), 402–447.
-/

public section

open Polynomial TauCeti.FiniteField
open scoped BigOperators

namespace TauCeti.HallAlgebra

variable {k k' K : Type*} [Field k] [Finite k] [Field k'] [Finite k'] [Algebra k k']
  [Field K] [Algebra k' K]

/-- In the inert case `Nat.Coprime P.natDegree (Module.finrank k k')`, the base-changed label
character `Ξ_{P'}` is the single Green cuspidal function `τ_{P'}`. -/
theorem labelChar_map_eq_greenTau_of_coprime_finrank (T : MulChar K ℂ) {P : k[X]}
    (hP : Irreducible P) (hcop : Nat.Coprime P.natDegree (Module.finrank k k')) :
    labelChar (k := k') T (P.map (algebraMap k k')) =
      greenTau (k := k') T (P.map (algebraMap k k')) :=
  labelChar_eq_greenTau T (hP.map_of_coprime_finrank hcop)

variable [Algebra k K] [IsScalarTower k k' K]

/-- Over a finite field extension `k'/k`, the base-changed label character of an irreducible
`P ∈ k[X]` with root `x ∈ K` factors as the product of the `gcd(deg P, [k' : k])` Green cuspidal
functions `greenTau T (minpoly k' (x ^ |k| ^ i))`. -/
theorem labelChar_map_eq_prod_greenTau_minpoly_pow_card_pow (T : MulChar K ℂ) {P : k[X]}
    (hP : Irreducible P) {x : K} (hx : aeval x P = 0) :
    labelChar (k := k') T (P.map (algebraMap k k')) =
      ∏ i : Fin (Nat.gcd P.natDegree (Module.finrank k k')),
        greenTau (k := k') T (minpoly k' (x ^ (Nat.card k ^ (i : ℕ)))) := by
  classical
  have : Module.Finite k k' := Module.Finite.of_finite
  have hPm : (normalize P).Monic := monic_normalize hP.ne_zero
  have hP_norm : Irreducible (normalize P) := (associated_normalize P).irreducible hP
  have hx_norm : aeval x (normalize P) = 0 := by
    rw [normalize_apply, aeval_mul, hx, zero_mul]
  have hmul : (normalize P).map (algebraMap k k') =
      C (algebraMap k k' (normUnit P.leadingCoeff : k)) * P.map (algebraMap k k') := by
    rw [normalize_apply, Polynomial.map_mul, coe_normUnit, Polynomial.map_C, mul_comm]
  have hlc : algebraMap k k' (normUnit P.leadingCoeff : k) ≠ 0 := by
    simp [Units.ne_zero]
  have hmap := hP_norm.map_eq_prod_minpoly_pow_card_pow (k' := k') hPm hx_norm
  rw [natDegree_normalize] at hmap
  rw [← labelChar_C_mul T hlc, ← hmul, hmap, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact labelChar_eq_greenTau T (minpoly.irreducible (IsIntegral.tower_top (R := k)
    (IsAlgebraic.isIntegral ⟨P, hP.ne_zero, aeval_pow_card_pow_eq_zero hx i⟩)))

/-- General-`gcd` character identification for each irreducible factor `minpoly k' (x ^ |k| ^ i)`
of `P.map (algebraMap k k')`: with `d = gcd(deg P, [k' : k])`, its Green cuspidal function has
rank `deg P / d` and is attached to the norm-and-Frobenius character
`z ↦ θ_P(z ^ ∑_{j < [k' : k] / d} (|k| ^ deg P) ^ j) ^ (|k| ^ i)`. -/
theorem greenTau_minpoly_pow_card_pow (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P)
    (hP0 : P.coeff 0 ≠ 0) {x : K} (hx : aeval x P = 0) (i : ℕ) :
    greenTau (k := k') T (minpoly k' (x ^ (Nat.card k ^ i))) =
      (-1 : ℂ) ^ (P.natDegree / Nat.gcd P.natDegree (Module.finrank k k')) •
        rankPart (P.natDegree / Nat.gcd P.natDegree (Module.finrank k k'))
          (greenCuspidal (k := k') K fun z : K ↦
            T.thetaChar (Nat.card k ^ P.natDegree - 1) x
              (z ^ ∑ j ∈ Finset.range
                (Module.finrank k k' / Nat.gcd P.natDegree (Module.finrank k k')),
                (Nat.card k ^ P.natDegree) ^ j) ^ (Nat.card k ^ i)) := by
  have : Module.Finite k k' := Module.Finite.of_finite
  set m := P.natDegree
  set l := Module.finrank k k'
  set d := Nat.gcd m l
  have hx_i : aeval (x ^ (Nat.card k ^ i)) P = 0 := aeval_pow_card_pow_eq_zero hx i
  have hQ_irr : Irreducible (minpoly k' (x ^ (Nat.card k ^ i))) :=
    minpoly.irreducible (IsIntegral.tower_top (R := k)
      (IsAlgebraic.isIntegral ⟨P, hP.ne_zero, hx_i⟩))
  have hdeg : (minpoly k' (x ^ (Nat.card k ^ i))).natDegree = m / d :=
    hP.natDegree_minpoly_baseChange hx_i
  have hr_pos : 0 < l / d :=
    Nat.div_pos (Nat.le_of_dvd Module.finrank_pos (Nat.gcd_dvd_right m l))
      (Nat.gcd_pos_of_pos_left l hP.natDegree_pos)
  have hcard : Nat.card k' ^ (m / d) = (Nat.card k ^ m) ^ (l / d) := by
    rw [← hdeg, hP.card_pow_natDegree_minpoly hx i, ← pow_mul,
      ← Nat.mul_div_assoc m (Nat.gcd_dvd_right m l), Nat.lcm]
  have hQ : 2 ≤ Nat.card k ^ m := Nat.one_lt_pow hP.natDegree_pos.ne' Finite.one_lt_card
  have hx_pow : x ^ (Nat.card k ^ m - 1) = 1 := hP.pow_card_pow_natDegree_sub_one_eq_one hx hP0
  rw [greenTau_eq T hQ_irr (minpoly.aeval k' _), hdeg]
  congr 1
  refine rankPart_greenCuspidal_congr ?_ fun z _ hz_pow ↦ ?_
  · have hsum_pos : 0 < ∑ j ∈ Finset.range (l / d), (Nat.card k ^ m) ^ j :=
      Finset.sum_pos (fun _ _ ↦ pow_pos (pow_pos Nat.card_pos _) _)
        (Finset.nonempty_range_iff.mpr hr_pos.ne')
    rw [MulChar.map_zero, zero_pow hsum_pos.ne', MulChar.map_zero,
      zero_pow (pow_ne_zero i Nat.card_pos.ne')]
  · rw [hcard] at hz_pow ⊢
    exact T.thetaChar_eq_apply_norm_pow hQ hr_pos.ne' (Nat.card k ^ i) hx_pow hz_pow

/-- In the inert case `Nat.Coprime P.natDegree (Module.finrank k k')`, the base-changed Green
cuspidal function `τ_{P'}` is attached to the norm-lifted character
`z ↦ θ_P(z ^ ∑_{j < [k' : k]} (|k| ^ deg P) ^ j)`. -/
theorem greenTau_map_eq_rankPart_greenCuspidal_norm (T : MulChar K ℂ) {P : k[X]}
    (hP : Irreducible P) (hP0 : P.coeff 0 ≠ 0)
    (hcop : Nat.Coprime P.natDegree (Module.finrank k k')) {x : K} (hx : aeval x P = 0) :
    greenTau (k := k') T (P.map (algebraMap k k')) =
      (-1 : ℂ) ^ P.natDegree • rankPart P.natDegree (greenCuspidal (k := k') K fun z : K ↦
        T.thetaChar (Nat.card k ^ P.natDegree - 1) x
          (z ^ ∑ j ∈ Finset.range (Module.finrank k k'), (Nat.card k ^ P.natDegree) ^ j)) := by
  classical
  have hP_norm : Irreducible (normalize P) := (associated_normalize P).irreducible hP
  have hx_norm : aeval x (normalize P) = 0 := by
    rw [normalize_apply, aeval_mul, hx, zero_mul]
  have hmap := hP_norm.map_eq_minpoly_of_coprime_finrank (k' := k') (monic_normalize hP.ne_zero)
    (by rwa [natDegree_normalize]) hx_norm
  have hgen := greenTau_minpoly_pow_card_pow (k' := k') T hP hP0 hx 0
  rw [hcop.gcd_eq_one, Nat.div_one, Nat.div_one, pow_zero, pow_one] at hgen
  simp only [pow_one] at hgen
  have hnorm_eq : normalize (P.map (algebraMap k k')) =
      normalize ((normalize P).map (algebraMap k k')) :=
    normalize_eq_normalize_iff.mpr
      ((associated_normalize P).map (mapRingHom (algebraMap k k'))).dvd_dvd
  rw [← greenTau_normalize (k := k') T, hnorm_eq, greenTau_normalize, hmap, hgen]

/-- In the split case `Module.finrank k k' ∣ P.natDegree`, each irreducible factor
`minpoly k' (x ^ |k| ^ i)` of `P.map (algebraMap k k')` gives the Green cuspidal function of rank
`P.natDegree / [k' : k]` attached to the Frobenius-conjugate character
`(T.thetaChar (|k| ^ deg P - 1) x) ^ (|k| ^ i)`. -/
theorem greenTau_minpoly_pow_card_pow_of_dvd (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P)
    (hP0 : P.coeff 0 ≠ 0) (hdvd : Module.finrank k k' ∣ P.natDegree) {x : K} (hx : aeval x P = 0)
    (i : ℕ) :
    greenTau (k := k') T (minpoly k' (x ^ (Nat.card k ^ i))) =
      (-1 : ℂ) ^ (P.natDegree / Module.finrank k k') •
        rankPart (P.natDegree / Module.finrank k k') (greenCuspidal (k := k') K
          ⇑((T.thetaChar (Nat.card k ^ P.natDegree - 1) x) ^ (Nat.card k ^ i))) := by
  have : Module.Finite k k' := Module.Finite.of_finite
  have hgen := greenTau_minpoly_pow_card_pow (k' := k') T hP hP0 hx i
  rw [Nat.gcd_eq_right hdvd, Nat.div_self Module.finrank_pos] at hgen
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, pow_one] at hgen
  rw [hgen]
  congr 1
  refine rankPart_greenCuspidal_congr ?_ fun z hz _ ↦ ?_
  · rw [MulChar.map_zero, zero_pow (pow_ne_zero i Nat.card_pos.ne'), MulChar.map_zero]
  · rw [← (IsUnit.mk0 z hz).unit_spec, MulChar.pow_apply_coe]

end TauCeti.HallAlgebra
