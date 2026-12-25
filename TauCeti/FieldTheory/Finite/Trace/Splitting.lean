/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.Trace.Basic
import TauCeti.RingTheory.AdjoinRoot.Card
import TauCeti.RingTheory.AdjoinRoot.Factors

/-!
# Equal-degree splitting in characteristic two: the trace polynomial

This is the splitting step of Cantor and Zassenhaus in characteristic two. Let `K` be a finite
field with `q` elements and `g ∈ K[X]` irreducible with `q ^ deg g = 2 ^ m`. For every polynomial
`a`, the class of `T a = ∑_{i < m} a ^ (2 ^ i)` modulo `g` is the absolute trace of the class of
`a` in the field `K[X] ⧸ (g)` with `2 ^ m` elements, so exactly one of `g ∣ T a` and
`g ∣ T a + 1` holds. For a squarefree `f` whose `r` irreducible factors `g` all have
`q ^ deg g = 2 ^ m`, the Chinese remainder theorem makes the `2 ^ r` patterns of factors dividing
`T a` equally frequent among the `q ^ deg f` polynomials `a` of degree less than `deg f`.

## Main results

* `Polynomial.xor_dvd_sum_pow_two_pow`: the trace dichotomy, `g ∣ T a` or `g ∣ T a + 1`, and not
  both.
* `Polynomial.ncard_trace_pattern_mul_two_pow`: equidistribution of the patterns.

## Implementation notes

For the equidistribution, reduction modulo `f` followed by the Chinese remainder theorem is a
bijection from the polynomials of degree less than `deg f` onto the product of the fields
`K[X] ⧸ (g)`, and the condition on `a` is a product of conditions on its components, one fibre of
the trace in each.

## Hypotheses

In the equidistribution `f` need not be monic; the condition `q ^ deg g = 2 ^ m` for every
irreducible factor `g` says that all factors have one degree `d` with `q ^ d = 2 ^ m`. Neither
statement assumes `K` finite or of characteristic two: an irreducible `g` has positive degree, so
`q ^ deg g = 2 ^ m` forces `K` to be finite of characteristic two.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013, Exercise 14.16, pp. 423–424.
* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, version 2, 2008,
  §20.4.2, (20.4), p. 532.
-/

public section

open Finset Polynomial UniqueFactorizationMonoid

namespace Polynomial

variable {K : Type*} [Field K] {m : ℕ}

/-- **The trace dichotomy.** Let `g` be irreducible over `K` with `Nat.card K ^ deg g = 2 ^ m`,
and `T = ∑_{i < m} a ^ (2 ^ i)` for a polynomial `a`. Then exactly one of `g ∣ T` and
`g ∣ T + 1` holds. -/
theorem xor_dvd_sum_pow_two_pow {g : K[X]} (hg : Irreducible g)
    (hm : Nat.card K ^ g.natDegree = 2 ^ m) (a : K[X]) :
    Xor (g ∣ ∑ i ∈ range m, a ^ 2 ^ i) (g ∣ (∑ i ∈ range m, a ^ 2 ^ i) + 1) := by
  have : Fact (Irreducible g) := ⟨hg⟩
  have hF := (AdjoinRoot.natCard_eq_pow_natDegree
    (leadingCoeff_ne_zero.mpr hg.ne_zero).isUnit).trans hm
  have := TauCeti.FiniteField.charP_of_natCard_eq_prime_pow hF
  have h := TauCeti.FiniteField.sum_pow_two_pow_eq_zero_or_eq_one hF (AdjoinRoot.mk g a)
  simp only [← AdjoinRoot.mk_eq_zero, map_add, map_one, map_sum, map_pow]
  rcases h with h | h <;> simp [h, Xor, CharTwo.add_self_eq_zero]

variable [DecidableEq K]

/-- **Equidistribution of the trace patterns.** Let `f` be squarefree over `K` with `r` normalized
irreducible factors `g`, each with `Nat.card K ^ deg g = 2 ^ m`, and let `S` be any set of
polynomials. The number of polynomials `a` of degree less than `deg f` for which the factors of `f`
dividing `T = ∑_{i < m} a ^ (2 ^ i)` are exactly those in `S`, multiplied by `2 ^ r`, is
`Nat.card K ^ deg f`. -/
theorem ncard_trace_pattern_mul_two_pow {f : K[X]} (hsq : Squarefree f)
    (hm : ∀ g ∈ normalizedFactors f, Nat.card K ^ g.natDegree = 2 ^ m) (S : Set K[X]) :
    {a : K[X] | a.degree < f.natDegree ∧ ∀ g ∈ normalizedFactors f,
        (g ∣ ∑ i ∈ range m, a ^ 2 ^ i ↔ g ∈ S)}.ncard * 2 ^ (normalizedFactors f).card =
      Nat.card K ^ f.natDegree := by
  classical
  have hf := hsq.ne_zero
  have := Factors.finite hf
  let := Fintype.ofFinite f.Factors
  have hF (p : f.Factors) : Nat.card (AdjoinRoot (p : K[X])) = 2 ^ m :=
    (AdjoinRoot.natCard_eq_pow_natDegree_of_monic p.monic).trans
      (hm p ((Polynomial.mem_normalizedFactors_iff hf).mpr p.property))
  -- The pattern at a factor `p` is the value, `0` or `1`, of the trace of the class of `a`.
  let s (p : f.Factors) : Set (AdjoinRoot (p : K[X])) :=
    {x | ∑ i ∈ range m, x ^ 2 ^ i = if (p : K[X]) ∈ S then 0 else 1}
  have key (p : f.Factors) (a : K[X]) : ((p : K[X]) ∣ ∑ i ∈ range m, a ^ 2 ^ i ↔ (p : K[X]) ∈ S) ↔
      AdjoinRoot.mk (p : K[X]) a ∈ s p := by
    simp only [s, Set.mem_ofPred_eq, ← AdjoinRoot.mk_eq_zero, map_sum, map_pow]
    rcases TauCeti.FiniteField.sum_pow_two_pow_eq_zero_or_eq_one (hF p) (AdjoinRoot.mk _ a)
      with h | h <;> by_cases hpS : (p : K[X]) ∈ S <;> simp [h, hpS]
  have hset : {a : K[X] | a.degree < f.natDegree ∧ ∀ g ∈ normalizedFactors f,
      (g ∣ ∑ i ∈ range m, a ^ 2 ^ i ↔ g ∈ S)} =
      {a : K[X] | a.degree < f.natDegree ∧ ∀ p : f.Factors, AdjoinRoot.mk (p : K[X]) a ∈ s p} := by
    ext a
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ⟨fun h p ↦ (key p a).mp (h p ?_), fun h g hg ↦ ?_⟩
    · exact (Polynomial.mem_normalizedFactors_iff hf).mpr p.property
    · exact (key ⟨g, (Polynomial.mem_normalizedFactors_iff hf).mp hg⟩ a).mpr (h _)
  have hcard : (normalizedFactors f).card = Fintype.card f.Factors := by
    rw [Factors.normalizedFactors_eq_map_univ_val hsq, Multiset.card_map, Finset.card_val,
      Finset.card_univ]
  rw [hset, AdjoinRoot.ncard_degree_lt_forall_mk_mem hsq, hcard, ← Finset.card_univ,
    ← prod_const, ← prod_mul_distrib,
    ← AdjoinRoot.natCard_eq_pow_natDegree (leadingCoeff_ne_zero.mpr hf).isUnit,
    Nat.card_congr (AdjoinRoot.equivPiFactors hf hsq).toEquiv, Nat.card_pi]
  refine prod_congr rfl fun p _ ↦ ?_
  rw [hF]
  exact TauCeti.FiniteField.ncard_sum_pow_pow_eq_mul (hF p)
    (by split_ifs <;> simp)

/-- The special case of the equidistribution for a monic squarefree `f` with all irreducible
factors of one degree `d`, where `Nat.card K ^ d = 2 ^ m`. -/
example {f : K[X]} {d : ℕ} (_hf : f.Monic) (hsq : Squarefree f)
    (hdeg : ∀ g ∈ normalizedFactors f, g.natDegree = d) (hm : Nat.card K ^ d = 2 ^ m)
    (S : Set K[X]) :
    {a : K[X] | a.degree < f.natDegree ∧ ∀ g ∈ normalizedFactors f,
        (g ∣ ∑ i ∈ range m, a ^ 2 ^ i ↔ g ∈ S)}.ncard * 2 ^ (normalizedFactors f).card =
      Nat.card K ^ f.natDegree :=
  ncard_trace_pattern_mul_two_pow hsq (fun g hg ↦ hdeg g hg ▸ hm) S

/-- Over `𝔽₂`, with `f = X (X + 1)` and `m = 1`, so that `T = a`, each of the four patterns is
taken by exactly one of the four polynomials of degree less than two. -/
example (S : Set (ZMod 2)[X]) :
    {a : (ZMod 2)[X] | a.degree < (X * (X + 1) : (ZMod 2)[X]).natDegree ∧
      ∀ g ∈ normalizedFactors (X * (X + 1) : (ZMod 2)[X]), (g ∣ a ↔ g ∈ S)}.ncard = 1 := by
  have hX1 : Irreducible (X + 1 : (ZMod 2)[X]) := irreducible_of_degree_eq_one (by compute_degree!)
  have hnf : normalizedFactors (X * (X + 1) : (ZMod 2)[X]) = {X} + {X + 1} := by
    rw [normalizedFactors_mul X_ne_zero hX1.ne_zero, normalizedFactors_irreducible irreducible_X,
      normalizedFactors_irreducible hX1, monic_X.normalize_eq_self,
      (by monicity! : (X + 1 : (ZMod 2)[X]).Monic).normalize_eq_self]
  have hsq : Squarefree (X * (X + 1) : (ZMod 2)[X]) :=
    squarefree_mul_iff.mpr ⟨IsCoprime.isRelPrime ⟨-1, 1, by ring⟩, irreducible_X.squarefree,
      hX1.squarefree⟩
  have h := ncard_trace_pattern_mul_two_pow (m := 1) hsq (fun g hg ↦ by
    simp only [hnf, Multiset.mem_add, Multiset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp) S
  have hd : (X * (X + 1) : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  rw [hnf, hd, Nat.card_zmod] at h
  rw [hnf, hd]
  simpa [sum_range_succ] using h

/-- Over a field with four elements, with `m = 2`, the trace dichotomy for a linear `g` reads
`g ∣ a + a ^ 2` or `g ∣ a + a ^ 2 + 1`, and not both. -/
example {L : Type*} [Field L] (hL : Nat.card L = 4) {g : L[X]} (hg : g.degree = 1) (a : L[X]) :
    Xor (g ∣ a + a ^ 2) (g ∣ a + a ^ 2 + 1) := by
  have h := xor_dvd_sum_pow_two_pow (m := 2) (irreducible_of_degree_eq_one hg)
    (by rw [hL, natDegree_eq_of_degree_eq_some hg]; norm_num) a
  simpa [sum_range_succ] using h

/-- The length `m` must match: over `𝔽₂`, for `g = X ^ 3 + X + 1` and `m = 2`, the class of `X`
has `X + X ^ 2` congruent to neither `0` nor `1` modulo `g`. -/
example : ¬ (X ^ 3 + X + 1 : (ZMod 2)[X]) ∣ X + X ^ 2 ∧
    ¬ (X ^ 3 + X + 1 : (ZMod 2)[X]) ∣ X + X ^ 2 + 1 := by
  have h1 : (X + X ^ 2 : (ZMod 2)[X]).degree = 2 := by compute_degree!
  have h2 : (X + X ^ 2 + 1 : (ZMod 2)[X]).degree = 2 := by compute_degree!
  have h3 : (X ^ 3 + X + 1 : (ZMod 2)[X]).degree = 3 := by compute_degree!
  constructor
  · exact not_dvd_of_degree_lt (by rintro h; simp [h] at h1) (by rw [h1, h3]; decide)
  · exact not_dvd_of_degree_lt (by rintro h; simp [h] at h2) (by rw [h2, h3]; decide)

end Polynomial
