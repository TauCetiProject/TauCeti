/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Minpoly.Field
public import TauCeti.FieldTheory.Minpoly.BaseChange
import TauCeti.Data.Nat.GCD
import TauCeti.FieldTheory.Finite.Minpoly.Orbit
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# Base change of irreducible polynomials over finite fields

Let `k'` be a finite field and `k` a subfield, with `l = [k' : k]`, and let `P ∈ k[X]` be
irreducible of degree `m` with a root `x` in a semiring `K` over `k`, which outside the Frobenius
coset lemmas is also an algebra over `k'`. The results on minimal polynomials take `K` to be a
domain, while those on common roots and Frobenius cosets only ask it to be nontrivial; the
compatible tower `k → k' → K` is needed only for the two factorisation theorems. Put
`d = gcd(m, l)`.

Over `k'`, the minimal polynomial of `x` has degree `m / d`
(`Irreducible.natDegree_minpoly_baseChange`), the `d` polynomials
`minpoly k' (x ^ |k| ^ i)` (`0 ≤ i < d`) are pairwise distinct
(`Irreducible.minpoly_pow_card_pow_injective`), their product multiplied by `C P.leadingCoeff` is
`P.map (algebraMap k k')` (`Irreducible.map_eq_C_leadingCoeff_mul_prod_minpoly_pow_card_pow`,
and `Irreducible.map_eq_prod_minpoly_pow_card_pow` for monic `P`), and each generates a field of
cardinality `|k'| ^ (m / d) = |k| ^ lcm(m, l)` (`Irreducible.card_pow_natDegree_minpoly`).

Applied to the minimal polynomial of a primitive element, this gives the degree of a compositum
over a finite field: if `K` is generated over the image of an extension `E / k` by the image of
`k'`, then `[K : k'] = [E : k] / gcd([E : k], l)`.

## Main results

* `Irreducible.natDegree_dvd_iff_of_aeval_eq_zero`,
  `Irreducible.natDegree_eq_div_gcd_of_aeval_eq_zero`:
  any irreducible `Q ∈ k'[X]` with a root in common with `P` in a nontrivial ring has
  `deg Q ∣ n ↔ m ∣ l * n` and `deg Q = m / gcd(m, l)`.
* `Irreducible.natDegree_minpoly_baseChange`: `(minpoly k' x).natDegree = P.natDegree / gcd(m, l)`.
* `Irreducible.minpoly_pow_card_pow_injective`: `i ↦ minpoly k' (x ^ |k| ^ i)` is injective on
  `Fin (gcd(m, l))`.
* `Irreducible.map_eq_C_leadingCoeff_mul_prod_minpoly_pow_card_pow` and
  `Irreducible.map_eq_prod_minpoly_pow_card_pow`: factorization of `P.map (algebraMap k k')` into
  the `gcd(m, l)` minimal polynomials `minpoly k' (x ^ |k| ^ i)`.
* `Irreducible.card_pow_natDegree_minpoly`: `|k'| ^ deg(minpoly k' x) = |k| ^ lcm(m, l)`.
* `Irreducible.card_pow_natDegree_minpoly_eq_of_dvd`: `|k'| ^ deg(minpoly k' x) = |k| ^ m`
  when `Module.finrank k k' ∣ P.natDegree`.
* `Irreducible.surjective_frobeniusAlgEquivOfAlgebraic_pow_of_roots`,
  `Irreducible.bijective_frobeniusAlgEquivOfAlgebraic_pow_of_roots`: if every root of `P` is
  conjugate over `k'` to some `x ^ |k| ^ a j` by an exponent `|k'| ^ v` with `v < f`, and
  `l * f = m * s`, the powers `F ^ (a j + m * i)` (`i < s`) of the Frobenius `F` of `k'/k`
  exhaust `Gal(k'/k)`, once each when `g * f = m`. They are used to compare the irreducible
  factors of `P` over `k'` with the cosets of `⟨F ^ m⟩` in `Gal(k'/k)`.
* `TauCeti.FiniteField.finrank_eq_div_gcd_of_adjoin_range_eq_top`: if `K` is generated over `E`
  by the image of `k'`, then `[K : k'] = [E : k] / gcd([E : k], [k' : k])`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press (1997),
  Theorem 3.46.
* The common-root degree lemmas and the Frobenius coset lemmas are adapted from
  `New.natDegree_eq_div_gcd_of_common_root` in
  `grh/src/Lib/General/NumberTheory/FrobeniusOrbits.lean`, and from
  `New.natDegree_dvd_iff_of_common_root` and the Frobenius lemmas of
  `New.exists_isChar_descendsTo_labelChar` in
  `grh/src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean`, of lsernau/grh-lean (`72fead1`,
  Apache 2.0, Copyright 2026 Anthropic PBC). There the degree `[k'(x) : k']` appears in the root
  hypothesis; here it is any `f`.
-/

public section

open Polynomial TauCeti.FiniteField
open scoped BigOperators

namespace Irreducible

section CommonRoot

variable {k k' K : Type*} [Field k] [Field k'] [Finite k'] [Algebra k k']
  [Semiring K] [Nontrivial K] [Algebra k K] [Algebra k' K]

/-- For irreducible `P` over `k` and `Q` over `k'` with a common root,
`deg Q ∣ n ↔ deg P ∣ [k' : k] * n`: both say that the root is fixed by `y ↦ y ^ |k'| ^ n`. -/
theorem natDegree_dvd_iff_of_aeval_eq_zero {P : k[X]} (hP : Irreducible P) {Q : k'[X]}
    (hQ : Irreducible Q) {x : K} (hxP : aeval x P = 0) (hxQ : aeval x Q = 0) (n : ℕ) :
    Q.natDegree ∣ n ↔ P.natDegree ∣ Module.finrank k k' * n := by
  have : Finite k := .of_injective _ (algebraMap k k').injective
  have := Fintype.ofFinite k
  have := Fintype.ofFinite k'
  -- A semiring which is an algebra over a field is a ring.
  let := Algebra.semiringToRing k (A := K)
  rw [← pow_card_pow_eq_self_iff hQ hxQ, Module.card_eq_pow_finrank (K := k) (V := k'),
    ← pow_mul, pow_card_pow_eq_self_iff hP hxP]

/-- Irreducible `P` over `k` and `Q` over `k'` with a common root have
`deg Q = deg P / gcd (deg P) [k' : k]`. -/
theorem natDegree_eq_div_gcd_of_aeval_eq_zero {P : k[X]} (hP : Irreducible P) {Q : k'[X]}
    (hQ : Irreducible Q) {x : K} (hxP : aeval x P = 0) (hxQ : aeval x Q = 0) :
    Q.natDegree = P.natDegree / Nat.gcd P.natDegree (Module.finrank k k') := by
  have hiff (n : ℕ) :
      Q.natDegree ∣ n ↔ P.natDegree / Nat.gcd P.natDegree (Module.finrank k k') ∣ n := by
    rw [hP.natDegree_dvd_iff_of_aeval_eq_zero hQ hxP hxQ,
      Nat.dvd_mul_left_iff_div_gcd_dvd hP.natDegree_pos.ne']
  exact Nat.dvd_antisymm ((hiff _).mpr dvd_rfl) ((hiff _).mp dvd_rfl)

end CommonRoot

section MinimalPolynomial

variable {k k' K : Type*} [Field k] [Field k'] [Finite k'] [Algebra k k']

variable [Ring K] [IsDomain K] [Algebra k K] [Algebra k' K]

/-- Over a finite field extension `k'/k`, a root `x ∈ K` of an irreducible polynomial `P ∈ k[X]`
has `k'`-minimal polynomial of degree `P.natDegree / gcd(P.natDegree, [k' : k])`. -/
theorem natDegree_minpoly_baseChange {P : k[X]} (hP : Irreducible P) {x : K}
    (hx : aeval x P = 0) :
    (minpoly k' x).natDegree = P.natDegree / Nat.gcd P.natDegree (Module.finrank k k') :=
  have : Finite k := .of_injective _ (algebraMap k k').injective
  hP.natDegree_eq_div_gcd_of_aeval_eq_zero
    (minpoly.irreducible (isIntegral_of_aeval_eq_zero hP.ne_zero k' hx)) hx
    (minpoly.aeval k' x)

/-- For any root `x ∈ K` of an irreducible `P ∈ k[X]`, `minpoly k' x` generates a field of
cardinality `|k| ^ lcm(deg P, [k' : k])`. -/
theorem card_pow_natDegree_minpoly {P : k[X]} (hP : Irreducible P) {x : K} (hx : aeval x P = 0) :
    Nat.card k' ^ (minpoly k' x).natDegree =
      Nat.card k ^ Nat.lcm P.natDegree (Module.finrank k k') := by
  rw [hP.natDegree_minpoly_baseChange hx, Module.natCard_eq_pow_finrank (K := k) (V := k'),
    ← pow_mul, Nat.gcd_comm, Nat.mul_div_gcd_eq_lcm, Nat.lcm_comm]

/-- When `[k' : k] ∣ deg P`, for any root `x ∈ K` of `P`, `minpoly k' x` generates a field of
the same cardinality `|k| ^ deg P`. -/
theorem card_pow_natDegree_minpoly_eq_of_dvd {P : k[X]} (hP : Irreducible P)
    (hdvd : Module.finrank k k' ∣ P.natDegree) {x : K} (hx : aeval x P = 0) :
    Nat.card k' ^ (minpoly k' x).natDegree = Nat.card k ^ P.natDegree := by
  rw [hP.card_pow_natDegree_minpoly hx, Nat.lcm_eq_left hdvd]

/-- For an irreducible polynomial `P ∈ k[X]` with root `x ∈ K`, the map
`i ↦ minpoly k' (x ^ |k| ^ i)` is injective on `Fin (gcd(deg P, [k' : k]))`. -/
theorem minpoly_pow_card_pow_injective {P : k[X]} (hP : Irreducible P) {x : K}
    (hx : aeval x P = 0) :
    Function.Injective fun i : Fin (Nat.gcd P.natDegree (Module.finrank k k')) ↦
      minpoly k' (x ^ (Nat.card k ^ (i : ℕ))) := by
  have : Finite k := .of_injective _ (algebraMap k k').injective
  have := Fintype.ofFinite k
  have := Fintype.ofFinite k'
  intro i j hij
  dsimp only at hij
  -- The conjugates of `x` live in the commutative domain `k'[x]`, even when `K` is not commutative.
  let y : Algebra.adjoin k' ({x} : Set K) := ⟨x, Algebra.self_mem_adjoin_singleton k' x⟩
  have hmin (n : ℕ) : minpoly k' (y ^ n) = minpoly k' (x ^ n) :=
    (minpoly.algHom_eq (Algebra.adjoin k' ({x} : Set K)).val Subtype.val_injective (y ^ n)).symm
  have hQ_i : Irreducible (minpoly k' (y ^ (Nat.card k ^ (i : ℕ)))) := by
    rw [hmin]
    exact minpoly.irreducible
      (isIntegral_of_aeval_eq_zero hP.ne_zero k' (aeval_pow_card_pow_eq_zero hx i))
  have hmem : y ^ (Nat.card k ^ (j : ℕ)) ∈
      (minpoly k' (y ^ (Nat.card k ^ (i : ℕ)))).aroots (Algebra.adjoin k' ({x} : Set K)) := by
    rw [mem_aroots]
    refine ⟨hQ_i.ne_zero, ?_⟩
    rw [hmin, hij, ← hmin]
    exact minpoly.aeval k' _
  rw [aroots_eq_map_pow_card_pow hQ_i (minpoly.aeval k' _), Multiset.mem_map] at hmem
  obtain ⟨r, -, hr⟩ := hmem
  replace hr := congrArg Subtype.val hr
  simp only [SubmonoidClass.coe_pow, y] at hr
  rw [Module.card_eq_pow_finrank (K := k) (V := k'), Nat.card_eq_fintype_card, ← pow_mul,
    ← pow_mul, ← pow_add, pow_card_pow_eq_pow_card_pow_iff hP hx] at hr
  have hmod : (i : ℕ) ≡ (j : ℕ) [MOD Nat.gcd P.natDegree (Module.finrank k k')] := by
    have h1 := hr.of_dvd (Nat.gcd_dvd_left P.natDegree (Module.finrank k k'))
    have h2 : Module.finrank k k' * r ≡ 0 [MOD Nat.gcd P.natDegree (Module.finrank k k')] :=
      Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right P.natDegree (Module.finrank k k')) r)
    simpa using (Nat.ModEq.add_left (i : ℕ) h2).symm.trans h1
  exact Fin.ext (by
    rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
    exact hmod)

variable [IsScalarTower k k' K]

/-- Over a finite field extension `k'/k`, a monic irreducible polynomial `P ∈ k[X]` with root
`x ∈ K` factors in `k'[X]` as the product of the `gcd(deg P, [k' : k])` distinct minimal
polynomials `minpoly k' (x ^ |k| ^ i)`. -/
theorem map_eq_prod_minpoly_pow_card_pow {P : k[X]} (hP : Irreducible P) (hPm : P.Monic) {x : K}
    (hx : aeval x P = 0) :
    P.map (algebraMap k k') =
      ∏ i : Fin (Nat.gcd P.natDegree (Module.finrank k k')),
        minpoly k' (x ^ (Nat.card k ^ (i : ℕ))) := by
  have : Finite k := .of_injective _ (algebraMap k k').injective
  set d := Nat.gcd P.natDegree (Module.finrank k k')
  let Q : Fin d → k'[X] := fun i ↦ minpoly k' (x ^ (Nat.card k ^ (i : ℕ)))
  have hQ_int (i : Fin d) : IsIntegral k' (x ^ (Nat.card k ^ (i : ℕ))) :=
    isIntegral_tower_top_of_aeval_eq_zero hP.ne_zero (aeval_pow_card_pow_eq_zero hx i)
  have hQ_irr (i : Fin d) : Irreducible (Q i) := minpoly.irreducible (hQ_int i)
  have hQ_monic (i : Fin d) : (Q i).Monic := minpoly.monic (hQ_int i)
  have hQ_dvd (i : Fin d) : Q i ∣ P.map (algebraMap k k') :=
    minpoly.dvd k' _ (by rw [aeval_map_algebraMap]; exact aeval_pow_card_pow_eq_zero hx i)
  have hprod_dvd : (∏ i : Fin d, Q i) ∣ P.map (algebraMap k k') := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) (fun i _ ↦ hQ_dvd i)
    refine (hQ_irr i).coprime_iff_not_dvd.mpr fun h ↦ hij ?_
    have hassoc := (hQ_irr i).associated_of_dvd (hQ_irr j) h
    exact hP.minpoly_pow_card_pow_injective hx
      (eq_of_monic_of_associated (hQ_monic i) (hQ_monic j) hassoc)
  have hdeg : (∏ i : Fin d, Q i).natDegree = (P.map (algebraMap k k')).natDegree := by
    rw [natDegree_prod_of_monic _ _ (fun i _ ↦ hQ_monic i),
      natDegree_map_eq_of_injective (algebraMap k k').injective]
    simp only [Q, hP.natDegree_minpoly_baseChange (aeval_pow_card_pow_eq_zero hx _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  exact eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun i _ ↦ hQ_monic i)
    (hPm.map _) hprod_dvd hdeg.ge

/-- Non-monic version of `Irreducible.map_eq_prod_minpoly_pow_card_pow`: any irreducible
`P ∈ k[X]` with root `x ∈ K` factors over `k'` as `C P.leadingCoeff` times the product of the
`gcd(deg P, [k' : k])` distinct minimal polynomials `minpoly k' (x ^ |k| ^ i)`. -/
theorem map_eq_C_leadingCoeff_mul_prod_minpoly_pow_card_pow {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : aeval x P = 0) :
    P.map (algebraMap k k') =
      C (algebraMap k k' P.leadingCoeff) *
        ∏ i : Fin (Nat.gcd P.natDegree (Module.finrank k k')),
          minpoly k' (x ^ (Nat.card k ^ (i : ℕ))) := by
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP.ne_zero
  have hQ_aeval : aeval x (P * C P.leadingCoeff⁻¹) = 0 := by rw [map_mul, hx, zero_mul]
  have hmap := (irreducible_mul_leadingCoeff_inv.mpr hP).map_eq_prod_minpoly_pow_card_pow (k' := k')
    (monic_mul_leadingCoeff_inv hP.ne_zero) hQ_aeval
  rw [natDegree_mul_leadingCoeff_inv P hP.ne_zero] at hmap
  rw [← hmap, Polynomial.map_mul, Polynomial.map_C, mul_left_comm, ← C_mul, ← map_mul,
    mul_inv_cancel₀ hlc, map_one, C_1, mul_one]

end MinimalPolynomial

section FrobeniusCoset

variable {k k' K : Type*} [Field k] [Fintype k] [Field k'] [Fintype k'] [Algebra k k']
  [Semiring K] [Nontrivial K] [Algebra k K]

/-- Let `x` be a root of the irreducible `P` over `k`, and let every root of `P` be conjugate
over `k'` to some `x ^ |k| ^ a j` (`a j < deg P`) by an exponent `|k'| ^ v` with `v < f`. If
`[k' : k] * f = deg P * s`, the powers `F ^ (a j + deg P * i)`, `i < s`, of the Frobenius `F` of
`k'` over `k` exhaust `Gal(k'/k)`. -/
theorem surjective_frobeniusAlgEquivOfAlgebraic_pow_of_roots {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : aeval x P = 0) {g s f : ℕ} {a : Fin g → ℕ}
    (roots : ∀ z : K, aeval z P = 0 →
      ∃ j : Fin g, ∃ v < f, a j < P.natDegree ∧ z ^ Fintype.card k' ^ v = x ^ Fintype.card k ^ a j)
    (hs : Module.finrank k k' * f = P.natDegree * s) :
    Function.Surjective fun i : Fin g × Fin s ↦
      FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ (a i.1 + P.natDegree * i.2) := by
  refine (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k k').2.forall.mpr fun u ↦ ?_
  -- A semiring which is an algebra over a field is a ring.
  let := Algebra.semiringToRing k (A := K)
  -- The root `x ^ q ^ u` of `P` is conjugate over `k'` to some `x ^ q ^ a j`.
  have h_root : aeval (x ^ Fintype.card k ^ (u : ℕ)) P = 0 := by
    simpa only [Nat.card_eq_fintype_card] using aeval_pow_card_pow_eq_zero hx (u : ℕ)
  obtain ⟨j, v, hv, a_lt, h_conj⟩ := roots _ h_root
  have h_mod : ((u : ℕ) + Module.finrank k k' * v) % P.natDegree = a j := by
    rw [Module.card_eq_pow_finrank (K := k) (V := k'), ← pow_mul, ← pow_mul, ← pow_add,
      pow_card_pow_eq_pow_card_pow_iff hP hx] at h_conj
    exact Nat.mod_eq_of_modEq h_conj a_lt
  have h_bound : (u : ℕ) + Module.finrank k k' * v < P.natDegree * s := by
    have := u.isLt
    nlinarith
  have h_exp : a j + P.natDegree * (((u : ℕ) + Module.finrank k k' * v) / P.natDegree) =
      u + Module.finrank k k' * v := by
    rw [← h_mod, Nat.mod_add_div]
  refine ⟨(j, ⟨_, Nat.div_lt_of_lt_mul h_bound⟩), ?_⟩
  -- `F ^ [k' : k] = 1`, so `F ^ (u + [k' : k] * v) = F ^ u`
  have hF : FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ Module.finrank k k' = 1 := by
    rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
    exact pow_orderOf_eq_one _
  dsimp only
  rw [h_exp, pow_add, pow_mul, hF, one_pow, mul_one]

/-- Under the hypotheses of `Irreducible.surjective_frobeniusAlgEquivOfAlgebraic_pow_of_roots`,
if moreover `g * f = deg P`, the powers `F ^ (a j + deg P * i)` run through `Gal(k'/k)` exactly
once. -/
theorem bijective_frobeniusAlgEquivOfAlgebraic_pow_of_roots {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : aeval x P = 0) {g s f : ℕ} {a : Fin g → ℕ}
    (roots : ∀ z : K, aeval z P = 0 →
      ∃ j : Fin g, ∃ v < f, a j < P.natDegree ∧ z ^ Fintype.card k' ^ v = x ^ Fintype.card k ^ a j)
    (hg : g * f = P.natDegree) (hs : Module.finrank k k' * f = P.natDegree * s) :
    Function.Bijective fun i : Fin g × Fin s ↦
      FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ (a i.1 + P.natDegree * i.2) := by
  refine (hP.surjective_frobeniusAlgEquivOfAlgebraic_pow_of_roots hx roots
    hs).bijective_of_nat_card_le ?_
  rw [IsGalois.card_aut_eq_finrank, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have hf : 0 < f := Nat.pos_of_ne_zero fun h ↦ hP.natDegree_pos.ne' (by simp [← hg, h])
  -- `[k' : k] * f = deg P * s = g * s * f`, and `f > 0` cancels
  refine (Nat.eq_of_mul_eq_mul_right hf ?_).le
  rw [hs, ← hg]
  ring

end FrobeniusCoset

end Irreducible

namespace TauCeti.FiniteField

variable {k k' E K : Type*} [Field k] [Field k'] [Finite k'] [Field E] [Field K]
  [Algebra k k'] [Algebra k E] [Algebra k K] [Algebra k' K] [Algebra E K]
  [IsScalarTower k k' K] [IsScalarTower k E K]

/-- **The degree of a compositum of finite fields**: if a field `K` is generated over the image
of an extension `E` of a finite field `k` by the image of a finite extension `k'` of `k`, then
`[K : k'] = [E : k] / gcd([E : k], [k' : k])`, so that `[K : k] = lcm([E : k], [k' : k])`. When
`E / k` is infinite both sides are `0`. -/
theorem finrank_eq_div_gcd_of_adjoin_range_eq_top
    (h : IntermediateField.adjoin E (Set.range (algebraMap k' K)) = ⊤) :
    Module.finrank k' K =
      Module.finrank k E / Nat.gcd (Module.finrank k E) (Module.finrank k k') := by
  have : Finite k := Finite.of_injective _ (algebraMap k k').injective
  have : Module.Finite k k' := Module.Finite.of_finite
  by_cases hE : FiniteDimensional k E
  swap
  · -- `E` embeds into `K`, so `K` is infinite over `k` and hence over `k'`.
    have hK : ¬FiniteDimensional k' K := fun _ ↦ hE <|
      have : Module.Finite k K := Module.Finite.trans k' K
      Module.Finite.of_injective (IsScalarTower.toAlgHom k E K).toLinearMap
        (algebraMap E K).injective
    rw [Module.finrank_of_not_finite hE, Module.finrank_of_not_finite hK, Nat.zero_div]
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k E
  have hαi : IsIntegral k α := .of_finite k α
  set x := algebraMap E K α
  have hx : aeval x (minpoly k α) = 0 := by
    rw [aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have hxi : IsIntegral k' x :=
    ((hαi.map (IsScalarTower.toAlgHom k E K)).tower_top : IsIntegral k' x)
  -- `K` is generated over `k'` by the single element `x`, the image of a primitive element of `E`.
  have htop : IntermediateField.adjoin k' {x} = ⊤ := by
    -- Swap the roles of `E` and `k'` through the compositum `E ⊔ k' = K`, then cut the
    -- generators of `E / k` down to `α`.
    have h' := (AlgHom.adjoin_range_eq_top_iff_fieldRange_sup_fieldRange_eq_top (E := E)
      (IsScalarTower.toAlgHom k k' K)).mp h
    rwa [sup_comm, ← AlgHom.adjoin_range_eq_top_iff_fieldRange_sup_fieldRange_eq_top,
      (IsScalarTower.toAlgHom k E K).adjoin_range_eq_adjoin_image hα, Set.image_singleton] at h'
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hxi,
    (minpoly.irreducible hαi).natDegree_minpoly_baseChange hx,
    ← IntermediateField.adjoin.finrank hαi, hα, IntermediateField.finrank_top']

end TauCeti.FiniteField
