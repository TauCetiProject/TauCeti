/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.MinpolyBaseChange
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Basic
import TauCeti.FieldTheory.Finite.MinpolyOrbit

/-!
# Base change of Green's label characters along finite field extensions

Let `k ⊆ k'` be finite fields of degree `l = [k' : k]`, let `K` be a field extending `k'` with
multiplicative character `T : MulChar K ℂ`, and let `P ∈ k[X]` be monic irreducible of degree `m`
with `P(0) ≠ 0` and root `x ∈ K`.

This file describes the base-changed label character `Ξ_{P'} = labelChar (k := k') T (P.map _)`
in the Hall algebra `HallAlgebra k'`:

* In general, `Ξ_{P'}` factors as the product of the `d = gcd(m, l)` cuspidal functions
  `greenTau (k := k') T (minpoly k' (x ^ |k| ^ i))` for `0 ≤ i < d`
  (`TauCeti.HallAlgebra.labelChar_map_of_irreducible`).
* In the inert case `gcd(m, l) = 1` (e.g. `l` prime and `l ∤ m`), `P'` stays irreducible so
  `Ξ_{P'} = τ_{P'}` (`TauCeti.HallAlgebra.labelChar_map_eq_greenTau_of_coprime_finrank`), and
  `τ_{P'}` is attached to the norm-lifted character `z ↦ θ_P(z ^ ∑_{i < l} (|k|^m)^i)`
  (`TauCeti.HallAlgebra.greenTau_map_eq_rankPart_greenCuspidal_norm`).
* In the split case `l ∣ m`, `Ξ_{P'}` is the product of `l` cuspidal functions `τ_{P_i}` of degree
  `m / l` (`0 ≤ i < l`), each formed with the same cardinality `Q = |k|^m` and attached to the
  Frobenius-conjugate character `θ_P ^ (|k|^i)`
  (`TauCeti.HallAlgebra.greenTau_minpoly_pow_card_pow_of_dvd`).

## Main results

* `TauCeti.HallAlgebra.labelChar_map_eq_greenTau_of_coprime_finrank`: `Ξ_{P'} = τ_{P'}` when
  `Nat.Coprime P.natDegree (Module.finrank k k')`.
* `TauCeti.HallAlgebra.labelChar_map_of_irreducible`: factorization of `labelChar T (P.map _)`
  into `gcd(deg P, [k' : k])` Green cuspidal functions.
* `TauCeti.HallAlgebra.greenTau_map_eq_rankPart_greenCuspidal_norm`: in the inert case, `τ_{P'}`
  is formed from the norm-lifted character `θ_P ∘ N`.
* `TauCeti.HallAlgebra.greenTau_minpoly_pow_card_pow_of_dvd`: in the split case `l ∣ m`, each
  factor `τ_{P_i}` is formed from the Frobenius conjugate `θ_P ^ (|k|^i)`.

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
theorem labelChar_map_of_irreducible (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : aeval x P = 0) :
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
    ⟨normalize P, hPm, aeval_pow_card_pow_eq_zero hx_norm i⟩))

/-- In the inert case `Nat.Coprime P.natDegree (Module.finrank k k')`, the base-changed Green
cuspidal function `τ_{P'}` is attached to the norm-lifted character
`z ↦ θ_P(z ^ ∑_{i < [k' : k]} (|k| ^ deg P) ^ i)`. -/
theorem greenTau_map_eq_rankPart_greenCuspidal_norm (T : MulChar K ℂ) {P : k[X]}
    (hP : Irreducible P) (hP0 : P.coeff 0 ≠ 0)
    (hcop : Nat.Coprime P.natDegree (Module.finrank k k')) {x : K} (hx : aeval x P = 0) :
    greenTau (k := k') T (P.map (algebraMap k k')) =
      (-1 : ℂ) ^ P.natDegree • rankPart P.natDegree (greenCuspidal (k := k') K fun z : K ↦
        T.thetaChar (Nat.card k ^ P.natDegree - 1) x
          (z ^ ∑ i ∈ Finset.range (Module.finrank k k'), (Nat.card k ^ P.natDegree) ^ i)) := by
  have : Module.Finite k k' := Module.Finite.of_finite
  have := Fintype.ofFinite k
  have := Fintype.ofFinite k'
  have hP' : Irreducible (P.map (algebraMap k k')) := hP.map_of_coprime_finrank hcop
  have hx' : aeval x (P.map (algebraMap k k')) = 0 := by rwa [aeval_map_algebraMap]
  have hdeg : (P.map (algebraMap k k')).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (algebraMap k k').injective P
  have hcard : Nat.card k' ^ P.natDegree = (Nat.card k ^ P.natDegree) ^ Module.finrank k k' := by
    rw [Module.natCard_eq_pow_finrank (K := k) (V := k'), ← pow_mul, mul_comm, pow_mul]
  have hQ : 2 ≤ Nat.card k ^ P.natDegree :=
    Nat.one_lt_pow hP.natDegree_pos.ne' Finite.one_lt_card
  have hx_pow : x ^ (Nat.card k ^ P.natDegree - 1) = 1 :=
    hP.pow_card_pow_natDegree_sub_one_eq_one hx hP0
  rw [greenTau_eq T hP' hx', hdeg]
  congr 1
  ext c
  rw [← SimilarityClass.ofEnd_rep c, rankPart_apply, rankPart_apply, SimilarityClass.dim_ofEnd,
    Module.finrank_fin_fun]
  by_cases hc : c.dim = P.natDegree
  · simp only [hc, ↓reduceIte]
    refine (greenCuspidal_ofEnd_eq_mul (a := 1) fun z _ hz_fix ↦ ?_).trans (one_mul _)
    by_cases hz : z = 0
    · have hsum_pos :
          0 < ∑ i ∈ Finset.range (Module.finrank k k'), (Nat.card k ^ P.natDegree) ^ i :=
        Finset.sum_pos (fun _ _ ↦ pow_pos (pow_pos Nat.card_pos _) _)
          (Finset.nonempty_range_iff.mpr Module.finrank_pos.ne')
      rw [hz, zero_pow hsum_pos.ne', MulChar.map_zero, MulChar.map_zero, mul_zero]
    · have hz_fix' : z ^ Nat.card k' ^ P.natDegree = z := by
        simpa [Module.finrank_fin_fun, Nat.card_eq_fintype_card, hc] using hz_fix
      have hcard_pos : 1 ≤ Nat.card k' ^ P.natDegree :=
        Nat.one_le_pow _ _ Nat.card_pos
      have hz_pow : z ^ ((Nat.card k ^ P.natDegree) ^ Module.finrank k k' - 1) = 1 := by
        rw [← hcard]
        exact mul_left_cancel₀ hz (by
          rw [← pow_succ', Nat.sub_add_cancel hcard_pos, hz_fix', mul_one])
      rw [one_mul, hcard]
      simpa using T.thetaChar_eq_apply_norm_pow hQ Module.finrank_pos.ne' 1 hx_pow hz_pow
  · simp only [hc, ↓reduceIte]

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
  classical
  have : Module.Finite k k' := Module.Finite.of_finite
  have := Fintype.ofFinite k
  have := Fintype.ofFinite k'
  have hx_i : aeval (x ^ (Nat.card k ^ i)) P = 0 := aeval_pow_card_pow_eq_zero hx i
  have hQ_irr : Irreducible (minpoly k' (x ^ (Nat.card k ^ i))) :=
    minpoly.irreducible (IsIntegral.tower_top (R := k)
      ⟨normalize P, monic_normalize hP.ne_zero,
        by rw [normalize_apply, eval₂_mul, ← aeval_def, hx_i, zero_mul]⟩)
  have hdeg : (minpoly k' (x ^ (Nat.card k ^ i))).natDegree =
      P.natDegree / Module.finrank k k' := by
    rw [hP.natDegree_minpoly_baseChange hx_i, Nat.gcd_eq_right hdvd]
  have hcard : Nat.card k' ^ (minpoly k' (x ^ (Nat.card k ^ i))).natDegree =
      Nat.card k ^ P.natDegree :=
    hP.card_pow_natDegree_minpoly_eq_of_dvd hdvd hx i
  have hQ : 2 ≤ Nat.card k ^ P.natDegree :=
    Nat.one_lt_pow hP.natDegree_pos.ne' Finite.one_lt_card
  have hx_pow : x ^ (Nat.card k ^ P.natDegree - 1) = 1 :=
    hP.pow_card_pow_natDegree_sub_one_eq_one hx hP0
  rw [greenTau_eq T hQ_irr (minpoly.aeval k' _), hcard, hdeg]
  congr 1
  ext c
  rw [← SimilarityClass.ofEnd_rep c, rankPart_apply, rankPart_apply, SimilarityClass.dim_ofEnd,
    Module.finrank_fin_fun]
  by_cases hc : c.dim = P.natDegree / Module.finrank k k'
  · simp only [hc, ↓reduceIte]
    refine (greenCuspidal_ofEnd_eq_mul (a := 1) fun z _ hz_fix ↦ ?_).trans (one_mul _)
    by_cases hz : z = 0
    · simp [hz, MulChar.map_zero]
    · have hz_fix' : z ^ Nat.card k ^ P.natDegree = z := by
        rw [← hcard, hdeg]
        simpa [Module.finrank_fin_fun, Nat.card_eq_fintype_card, hc] using hz_fix
      have hz_pow : z ^ (Nat.card k ^ P.natDegree - 1) = 1 :=
        mul_left_cancel₀ hz (by
          rw [← pow_succ', Nat.sub_add_cancel (by omega), hz_fix', mul_one])
      rw [one_mul, T.thetaChar_pow_apply_eq_apply_pow (Nat.sub_ne_zero_of_lt hQ) hx_pow hz_pow,
        ← (IsUnit.mk0 z hz).unit_spec, MulChar.pow_apply_coe, map_pow]
  · simp only [hc, ↓reduceIte]

end TauCeti.HallAlgebra
