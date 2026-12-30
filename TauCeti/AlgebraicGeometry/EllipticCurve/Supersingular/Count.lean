/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular.JInvariant
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.JInvariant
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Supersingular
import TauCeti.Data.Set.Card
import TauCeti.NumberTheory.LegendreSymbol.Three
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Basic

/-!
# The number of supersingular j-invariants

Let `K` be a separably closed field of characteristic `p ≥ 5`. The supersingular `j`-invariants
over `K` are the values of `j(λ) = 256 (λ² - λ + 1)³ / (λ² (1 - λ)²)` at the roots of the Legendre
Hasse polynomial `H`, which has degree `(p - 1) / 2` and distinct roots. Supersingularity depends
only on `j`, so the roots of `H` are a union of fibres of `λ ↦ j(λ)`. These fibres have six
elements, except for two above `j = 0` and three above `j = 1728`. If `s` is the number of
supersingular `j`-invariants, and `d` and `e` are `1` or `0` according to whether `0` and `1728`
are supersingular, then

`p - 1 = 12 (s - d - e) + 4 d + 6 e`.

Modulo `12` this equation determines `d` and `e`: `j = 0` is supersingular exactly when
`p ≡ 2 (mod 3)`, and `j = 1728` exactly when `p ≡ 3 (mod 4)`. These two criteria hold over every
field of characteristic `p`, since supersingularity can be tested over an extension. The resulting
number of supersingular `j`-invariants is `⌊p / 12⌋`, `⌊p / 12⌋ + 1` or `⌊p / 12⌋ + 2`.

## Main results

* `TauCeti.sub_one_eq_twelve_mul_ncard_supersingularJInvariants_sdiff_add`: the equation above.
* `TauCeti.zero_mem_supersingularJInvariants_iff` and
  `TauCeti.ofNat_1728_mem_supersingularJInvariants_iff`: when `0` and `1728` are supersingular,
  with the forms `WeierstrassCurve.isSupersingular_iff_of_j_eq_zero` and
  `WeierstrassCurve.isSupersingular_iff_of_j_eq_1728` for a given curve.
* `TauCeti.ncard_supersingularJInvariants`: the number of supersingular `j`-invariants in terms of
  `p` modulo `12`, for every prime `p`.
* `TauCeti.twelve_mul_ncard_supersingularJInvariants`: the same number in terms of the Legendre
  symbols of `-3` and `-1` modulo `p`, for every odd prime `p`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], V.4.1(c), and V.4.4, V.4.5
  for `j = 0` and `j = 1728`.
* J.-I. Igusa, *Class number of a definite quaternion with prime discriminant*, Proc. Nat. Acad.
  Sci. U.S.A. 44 (1958), 312–314.
* A. Burungale, S. Kobayashi and K. Ota, *Rubin's conjecture on local units in the anticyclotomic
  tower at inert primes*, Ann. of Math. 194 (2021), proof of Lemma 5.2.
-/

public section

open Polynomial WeierstrassCurve

namespace TauCeti

variable (K : Type*) [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- A root of the Hasse polynomial is an admissible Legendre parameter whose `j`-invariant is
supersingular. -/
private theorem eval_legendreHassePolynomial_eq_zero_iff (hp2 : p ≠ 2) {l : K} :
    (legendreHassePolynomial K ((p - 1) / 2)).eval l = 0 ↔ l ≠ 0 ∧ l ≠ 1 ∧
      256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (1 - l) ^ 2) ∈ supersingularJInvariants K p := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero (by rwa [ringChar.eq K p])
  have key (hl : l ≠ 0 ∧ l ≠ 1) : (legendreHassePolynomial K ((p - 1) / 2)).eval l = 0 ↔
      256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (1 - l) ^ 2) ∈ supersingularJInvariants K p := by
    have : (legendre l).IsElliptic := (isElliptic_legendre_iff_ne_zero l h2).mpr hl
    rw [← legendre_j, ← isSupersingular_iff_j_mem_supersingularJInvariants,
      isSupersingular_legendre_iff_eval_legendreHassePolynomial_eq_zero l hp2]
  refine ⟨fun h ↦ ?_, fun ⟨h₀, h₁, h⟩ ↦ (key ⟨h₀, h₁⟩).mpr h⟩
  have hl := ne_zero_and_ne_one_of_eval_legendreHassePolynomial_eq_zero h
  exact ⟨hl.1, hl.2, (key hl).mp h⟩

omit hp in
/-- In characteristic at least `5` the numbers `2`, `3` and `1728 = 2 ^ 6 * 3 ^ 3` are nonzero. -/
private theorem two_ne_zero_and_three_ne_zero_and_1728_ne_zero (hp5 : 5 ≤ p) :
    (2 : K) ≠ 0 ∧ (3 : K) ≠ 0 ∧ (1728 : K) ≠ 0 := by
  have h2 : (2 : K) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff K p 2).not.mpr
      (Nat.not_dvd_of_pos_of_lt two_pos (by omega))
  have h3 : (3 : K) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff K p 3).not.mpr
      (Nat.not_dvd_of_pos_of_lt three_pos (by omega))
  refine ⟨h2, h3, ?_⟩
  rw [show (1728 : K) = 2 ^ 6 * 3 ^ 3 by norm_num]
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)

/-- Counting the roots of the Hasse polynomial by their `j`-invariants. -/
private theorem half_sub_one_eq_sum [IsSepClosed K] [DecidableEq K] (hp5 : 5 ≤ p) :
    (p - 1) / 2 = ∑ j ∈ (finite_supersingularJInvariants K (p := p)).toFinset,
      if j = 0 then 2 else if j = 1728 then 3 else 6 := by
  obtain ⟨h2, h3, -⟩ := two_ne_zero_and_three_ne_zero_and_1728_ne_zero K hp5
  have hp2 : p ≠ 2 := by omega
  set H := legendreHassePolynomial K ((p - 1) / 2)
  have hsep : H.Separable := separable_legendreHassePolynomial p
  have hmem (l : K) : l ∈ H.roots.toFinset ↔ H.eval l = 0 := by
    rw [Multiset.mem_toFinset, mem_roots (monic_legendreHassePolynomial _).ne_zero, IsRoot.def]
  -- the roots are distinct, and there are as many as the degree
  have hcard : H.roots.toFinset.card = (p - 1) / 2 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      ← (IsSepClosed.splits_of_separable H hsep).natDegree_eq_card_roots,
      natDegree_legendreHassePolynomial]
  rw [← hcard, Finset.card_eq_sum_card_fiberwise
    (f := fun l : K ↦ 256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (1 - l) ^ 2))
    (t := (finite_supersingularJInvariants K (p := p)).toFinset) fun l hl ↦ by
      simpa using ((eval_legendreHassePolynomial_eq_zero_iff K hp2).mp ((hmem l).mp hl)).2.2]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Set.Finite.mem_toFinset] at hj
  -- the fibre above a supersingular `j` consists of roots
  obtain ⟨l, hl, hlj⟩ := (supersingularJInvariants_eq_image_legendreHassePolynomial K hp2).subset hj
  obtain ⟨h₀, h₁⟩ := ne_zero_and_ne_one_of_eval_legendreHassePolynomial_eq_zero hl
  have : (legendre l).IsElliptic := (isElliptic_legendre_iff_ne_zero l h2).mpr ⟨h₀, h₁⟩
  rw [← ncard_setOf_legendre_j_eq h3 ((legendre_j l).trans hlj), ← Set.ncard_coe_finset]
  congr 1
  ext m
  rw [Finset.mem_coe, Finset.mem_filter, hmem, eval_legendreHassePolynomial_eq_zero_iff K hp2]
  constructor
  · rintro ⟨⟨hm₀, hm₁, _⟩, hm⟩
    have : (legendre m).IsElliptic := (isElliptic_legendre_iff_ne_zero m h2).mpr ⟨hm₀, hm₁⟩
    exact ⟨this, (legendre_j m).trans hm⟩
  · rintro ⟨hm, hmj⟩
    obtain ⟨hm₀, hm₁⟩ := (isElliptic_legendre_iff_ne_zero m h2).mp hm
    rw [legendre_j] at hmj
    exact ⟨⟨hm₀, hm₁, hmj ▸ hj⟩, hmj⟩

open scoped Classical in
/-- **Counting supersingular `j`-invariants.** Over a separably closed field of characteristic
`p ≥ 5`, let `d` and `e` be `1` or `0` according to whether `0` and `1728` are supersingular
`j`-invariants, and let `n` be the number of the other ones. Then `p - 1 = 12 n + 4 d + 6 e`. -/
theorem sub_one_eq_twelve_mul_ncard_supersingularJInvariants_sdiff_add [IsSepClosed K]
    (hp5 : 5 ≤ p) :
    p - 1 = 12 * (supersingularJInvariants K p \ {0, 1728}).ncard +
      4 * (if (0 : K) ∈ supersingularJInvariants K p then 1 else 0) +
      6 * (if (1728 : K) ∈ supersingularJInvariants K p then 1 else 0) := by
  obtain ⟨-, -, h1728⟩ := two_ne_zero_and_three_ne_zero_and_1728_ne_zero K hp5
  set S := (finite_supersingularJInvariants K (p := p)).toFinset
  have hmem (j : K) : j ∈ S ↔ j ∈ supersingularJInvariants K p := Set.Finite.mem_toFinset _
  have hdiff : (supersingularJInvariants K p \ {0, 1728}).ncard =
      ∑ j ∈ S, if ¬(j = 0 ∨ j = 1728) then 1 else 0 := by
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]
    congr 1
    ext j
    simp only [Finset.coe_filter, hmem, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
  have hsum : (p - 1) / 2 = 6 * (∑ j ∈ S, if ¬(j = 0 ∨ j = 1728) then 1 else 0) +
      2 * (∑ j ∈ S, if j = 0 then 1 else 0) + 3 * (∑ j ∈ S, if j = 1728 then 1 else 0) := by
    rw [half_sub_one_eq_sum K hp5, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases eq_or_ne j 0 with rfl | h₀
    · simp [h1728.symm]
    · rcases eq_or_ne j 1728 with rfl | h₁ <;> simp [*]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', ← hdiff] at hsum
  simp only [hmem] at hsum
  obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two (by omega)
  omega

variable {K} in
/-- **`j = 0` is supersingular exactly when `p ≡ 2 (mod 3)`**, over any field of characteristic
`p ≠ 3`. In characteristic `3` it is the only supersingular `j`-invariant. -/
theorem zero_mem_supersingularJInvariants_iff (hp3 : p ≠ 3) :
    (0 : K) ∈ supersingularJInvariants K p ↔ p % 3 = 2 := by
  by_cases hp2 : p = 2
  · subst hp2
    simp [supersingularJInvariants_eq_singleton_of_char_two]
  have hp5 : 5 ≤ p := hp.out.five_le_of_ne_two_of_ne_three hp2 hp3
  rw [← algebraMap_mem_supersingularJInvariants_iff (AlgebraicClosure K), map_zero]
  have h := sub_one_eq_twelve_mul_ncard_supersingularJInvariants_sdiff_add (AlgebraicClosure K) hp5
  split_ifs at h <;> simp only [*, true_iff, false_iff] <;> omega

variable {K} in
/-- **`j = 1728` is supersingular exactly when `p ≡ 3 (mod 4)`**, over any field of characteristic
`p ≠ 2`. In characteristic `2` it is the only supersingular `j`-invariant, as `1728 = 0`. -/
theorem ofNat_1728_mem_supersingularJInvariants_iff (hp2 : p ≠ 2) :
    (1728 : K) ∈ supersingularJInvariants K p ↔ p % 4 = 3 := by
  by_cases hp3 : p = 3
  · subst hp3
    have : (1728 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 3 1728).mpr (by decide)
    simp [supersingularJInvariants_eq_singleton_of_char_three, this]
  have hp5 : 5 ≤ p := hp.out.five_le_of_ne_two_of_ne_three hp2 hp3
  rw [← algebraMap_mem_supersingularJInvariants_iff (AlgebraicClosure K), map_ofNat]
  have h := sub_one_eq_twelve_mul_ncard_supersingularJInvariants_sdiff_add (AlgebraicClosure K) hp5
  have hmod := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  split_ifs at h <;> simp only [*, true_iff, false_iff] <;> omega

variable {K} in
/-- An elliptic curve with `j = 0` in characteristic `p ≠ 3` is supersingular exactly when
`p ≡ 2 (mod 3)`. -/
theorem _root_.WeierstrassCurve.isSupersingular_iff_of_j_eq_zero {W : WeierstrassCurve K}
    [W.IsElliptic] (hj : W.j = 0) (hp3 : p ≠ 3) : W.IsSupersingular p ↔ p % 3 = 2 := by
  rw [isSupersingular_iff_j_mem_supersingularJInvariants, hj,
    zero_mem_supersingularJInvariants_iff hp3]

variable {K} in
/-- An elliptic curve with `j = 1728` in characteristic `p ≠ 2` is supersingular exactly when
`p ≡ 3 (mod 4)`. -/
theorem _root_.WeierstrassCurve.isSupersingular_iff_of_j_eq_1728 {W : WeierstrassCurve K}
    [W.IsElliptic] (hj : W.j = 1728) (hp2 : p ≠ 2) : W.IsSupersingular p ↔ p % 4 = 3 := by
  rw [isSupersingular_iff_j_mem_supersingularJInvariants, hj,
    ofNat_1728_mem_supersingularJInvariants_iff hp2]

/-- **The number of supersingular `j`-invariants** (Silverman V.4.1(c)). Over a separably closed
field of prime characteristic `p` it is `⌊p / 12⌋` if `p ≡ 1`, `⌊p / 12⌋ + 2` if `p ≡ 11`, and
`⌊p / 12⌋ + 1` otherwise, that is if `p` is `2` or `3` or if `p ≡ 5` or `p ≡ 7` modulo `12`. -/
theorem ncard_supersingularJInvariants [IsSepClosed K] :
    (supersingularJInvariants K p).ncard =
      p / 12 + if p % 12 = 1 then 0 else if p % 12 = 11 then 2 else 1 := by
  classical
  by_cases hp2 : p = 2
  · subst hp2
    simp [supersingularJInvariants_eq_singleton_of_char_two]
  by_cases hp3 : p = 3
  · subst hp3
    simp [supersingularJInvariants_eq_singleton_of_char_three]
  have hp5 : 5 ≤ p := hp.out.five_le_of_ne_two_of_ne_three hp2 hp3
  obtain ⟨-, -, h1728⟩ := two_ne_zero_and_three_ne_zero_and_1728_ne_zero K hp5
  have h := sub_one_eq_twelve_mul_ncard_supersingularJInvariants_sdiff_add K hp5
  rw [Set.ncard_eq_ncard_sdiff_pair_add h1728.symm (finite_supersingularJInvariants K)]
  simp only [zero_mem_supersingularJInvariants_iff (K := K) hp3,
    ofNat_1728_mem_supersingularJInvariants_iff (K := K) hp2] at h ⊢
  split_ifs at h ⊢ <;> omega

/-- **The number of supersingular `j`-invariants, by Legendre symbols.** Over a separably closed
field of odd characteristic `p` it is `(p + 6 - 4 (-3 / p) - 3 (-1 / p)) / 12`. In characteristic
`2` the formula fails: there is one supersingular `j`-invariant, and the symbols are both `1`. -/
theorem twelve_mul_ncard_supersingularJInvariants [IsSepClosed K] (hp2 : p ≠ 2) :
    12 * ((supersingularJInvariants K p).ncard : ℤ) =
      p + 6 - 4 * legendreSym p (-3) - 3 * legendreSym p (-1) := by
  by_cases hp3 : p = 3
  · subst hp3
    have h0 : legendreSym 3 (-3) = 0 := by
      rw [legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
      norm_num
    have h1 : legendreSym 3 (-1) = -1 := by rw [legendreSym.at_neg_one hp2]; decide
    simp [supersingularJInvariants_eq_singleton_of_char_three, h0, h1]
  have h3 : legendreSym p (-3) = legendreSym 3 p := by
    simpa using Multiquadratic.legendreSym_oddPrimeDiscriminant_eq_legendreSym (p := 3) (q := p)
      (by norm_num) hp2
  have hodd := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have hmod : p % 3 ≠ 0 := fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp
    (Nat.dvd_of_mod_eq_zero h)).symm
  rw [ncard_supersingularJInvariants K, h3, legendreSym_three_natCast,
    legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four]
  push_cast
  split_ifs <;> omega

end TauCeti
