/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Basic
public import TauCeti.NumberTheory.WeilPolynomial.Symmetric
import TauCeti.Algebra.BigOperators.Multiset.DivStable
import TauCeti.Algebra.Polynomial.Map.Multiplicity
import TauCeti.Analysis.Complex.Polynomial.Conjugation
import TauCeti.NumberTheory.WeilPolynomial.Reciprocal
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# The real roots `±√q` of Weil polynomials

Every complex root of a Weil `q`-polynomial `P` has modulus `√q`, so its real roots are `√q` and
`-√q` (`TauCeti.IsWeilPolynomial.eq_sqrt_or_eq_neg_sqrt_of_mem_aroots`). This file develops the
dictionary between these real roots and the arithmetic of `P`.

* **Irreducible Weil polynomials with a real root**
  (`TauCeti.isWeilPolynomial_and_irreducible_and_exists_aeval_eq_zero_iff`): they are `X - m` with
  `m ^ 2 = q`, which requires `q` to be a square, and `X ^ 2 - q` when `q` is not a square.
* **The sign of the constant term** (`TauCeti.IsWeilPolynomial.coeff_zero_eq`): if `P` has degree
  `n` and `√q` is a root of multiplicity `m`, then `P(0) = (-1) ^ m * √q ^ n`. A pair of complex
  conjugate roots `α`, `conj α = q / α` contributes `q` to `P(0) = ∏ (-α)`, a root `-√q`
  contributes `√q` and a root `√q` contributes `-√q`. The same computation applies to any
  `P ∈ ℤ[X]` with nonzero constant term whose roots are stable under `α ↦ q / α`
  (`TauCeti.coeff_zero_eq_of_aroots_map_div`); the roots of a Weil polynomial are
  (`TauCeti.IsWeilPolynomial.aroots_map_div`).
* **Symmetry** (`TauCeti.IsWeilPolynomial.isWeilSymmetric_iff`): a Weil `q`-polynomial satisfies
  the functional equation `TauCeti.IsWeilSymmetric q g` exactly when it has degree `2 g` and its
  root `√q` has even multiplicity. For `0 < q`, in every `q`-symmetric polynomial both real roots
  `√q` and `-√q` have even multiplicity (`TauCeti.IsWeilSymmetric.even_count_aroots_sqrt`,
  `TauCeti.IsWeilSymmetric.even_count_aroots_neg_sqrt`). For instance `(X ^ 2 - 2) ^ 2` is a
  `2`-symmetric Weil polynomial, while `(X ^ 2 - 2) * (X ^ 2 - 2 X + 2)` is a Weil `2`-polynomial
  of degree `4` that is not symmetric: its roots `±√2` are simple.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. ÉNS (4) 2 (1969), 521–560,
  Chapter 2, pp. 527–528.
-/

public section

namespace TauCeti

open Polynomial

variable {q : ℕ} {P : ℤ[X]}

/-- A real root of a Weil `q`-polynomial is `√q` or `-√q`. -/
theorem IsWeilPolynomial.eq_sqrt_or_eq_neg_sqrt_of_mem_aroots (hP : IsWeilPolynomial q P)
    {x : ℝ} (hx : x ∈ P.aroots ℝ) : x = Real.sqrt q ∨ x = -Real.sqrt q := by
  have hz : (x : ℂ) ∈ P.aroots ℂ := by
    rw [mem_aroots] at hx ⊢
    exact ⟨hx.1, by rw [← ofReal_aeval, hx.2, Complex.ofReal_zero]⟩
  have h := hP.norm_eq_of_mem_aroots hz
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  exact (abs_eq (Real.sqrt_nonneg _)).1 h

/-- The product of the complex roots of `P ∈ ℤ[X]`, when they are nonzero and stable under
`α ↦ q / α`, and the parity of the number of those other than `±√q`, in terms of the real root
multiplicities (`Multiset.prod_eq_neg_one_pow_count_mul_pow_card_of_map_div_eq`,
`Multiset.even_card_sub_count_sub_count_of_map_div_eq`). -/
private theorem prod_aroots_eq_and_even_of_aroots_map_div (hP0 : P.coeff 0 ≠ 0)
    (hP : (P.aroots ℂ).map ((q : ℂ) / ·) = P.aroots ℂ) :
    (P.aroots ℂ).prod =
        (-1) ^ (P.aroots ℝ).count (-Real.sqrt q) * (Real.sqrt q : ℂ) ^ P.natDegree ∧
      Even ((P.natDegree : ℤ) - (P.aroots ℝ).count (Real.sqrt q) -
        (P.aroots ℝ).count (-Real.sqrt q)) := by
  classical
  have hss : (Real.sqrt q : ℂ) * Real.sqrt q = q := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
  have h0 : (0 : ℂ) ∉ P.aroots ℂ := fun h ↦ hP0 <| by
    have h' := (mem_aroots.1 h).2
    rwa [← coeff_zero_eq_aeval_zero', algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at h'
  have hprod := Multiset.prod_eq_neg_one_pow_count_mul_pow_card_of_map_div_eq hss hP h0
  have hpar := Multiset.even_card_sub_count_sub_count_of_map_div_eq two_ne_zero hss hP h0
  rw [← Complex.ofReal_neg, ← Complex.coe_algebraMap, count_aroots_algebraMap,
    IsAlgClosed.card_aroots_eq_natDegree] at hprod
  rw [← Complex.ofReal_neg, ← Complex.coe_algebraMap, count_aroots_algebraMap,
    count_aroots_algebraMap, IsAlgClosed.card_aroots_eq_natDegree] at hpar
  exact ⟨hprod, hpar⟩

/-- **The constant term of a polynomial whose roots are stable under `α ↦ q / α`.** Let `P ∈ ℤ[X]`
have nonzero constant term and complex roots stable under `α ↦ q / α`, counted with multiplicity.
Then `P(0) = (-1) ^ m * √q ^ n * a_n`, where `n` is the degree of `P`, `a_n` its leading coefficient
and `m` the multiplicity of the real root `√q`. -/
theorem coeff_zero_eq_of_aroots_map_div (hP0 : P.coeff 0 ≠ 0)
    (hP : (P.aroots ℂ).map ((q : ℂ) / ·) = P.aroots ℂ) :
    (P.coeff 0 : ℝ) =
      (-1) ^ (P.aroots ℝ).count (Real.sqrt q) * Real.sqrt q ^ P.natDegree * P.leadingCoeff := by
  obtain ⟨hprod, hpar⟩ := prod_aroots_eq_and_even_of_aroots_map_div hP0 hP
  -- `n ≡ m + m'` modulo `2`, where `m'` is the multiplicity of `-√q`
  have hsign : ((-1 : ℂ) ^ P.natDegree * (-1) ^ (P.aroots ℝ).count (-Real.sqrt q)) =
      (-1) ^ (P.aroots ℝ).count (Real.sqrt q) := by
    obtain ⟨k, hk⟩ := hpar
    rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := Multiset.count _ _)]
    congr 1
    omega
  have hcoeff : ((P.coeff 0 : ℝ) : ℂ) =
      (-1) ^ P.natDegree * (P.leadingCoeff : ℂ) * (P.aroots ℂ).prod := by
    have h :=
      (IsAlgClosed.splits (P.map (algebraMap ℤ ℂ))).coeff_zero_eq_leadingCoeff_mul_prod_roots
    rw [coeff_map, natDegree_map_eq_of_injective (RingHom.injective_int _),
      leadingCoeff_map_of_injective (RingHom.injective_int _), ← aroots_def] at h
    simpa using h
  apply Complex.ofReal_injective
  rw [hcoeff, hprod]
  push_cast
  linear_combination ((Real.sqrt q : ℂ) ^ P.natDegree * (P.leadingCoeff : ℂ)) * hsign

/-- The complex roots of a Weil `q`-polynomial are stable under `α ↦ q / α`, counted with
multiplicity: for `0 < q`, `q / α` is the complex conjugate of `α`, and complex conjugation permutes
the roots; for `q = 0` every root is `0 = 0 / 0`. -/
theorem IsWeilPolynomial.aroots_map_div (hP : IsWeilPolynomial q P) :
    (P.aroots ℂ).map ((q : ℂ) / ·) = P.aroots ℂ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · obtain ⟨n, rfl⟩ := isWeilPolynomial_zero_iff_exists_eq_X_pow.1 hP
    simp [Multiset.map_nsmul]
  have hconj : (P.aroots ℂ).map ((q : ℂ) / ·) = (P.aroots ℂ).map (starRingEnd ℂ) := by
    refine Multiset.map_congr rfl fun z hz ↦ ?_
    have hz0 : z ≠ 0 := hP.ne_zero_of_mem_aroots hq hz
    rw [div_eq_iff hz0, mul_comm, Complex.mul_conj', hP.norm_eq_of_mem_aroots hz]
    norm_cast
    exact (Real.sq_sqrt (Nat.cast_nonneg q)).symm
  have h := map_conj_aroots (P.map (algebraMap ℤ ℝ))
  rw [aroots_map] at h
  rw [hconj, h]

/-- **The sign of the constant term of a Weil polynomial.** The constant term of a Weil
`q`-polynomial `P` of degree `n` is `(-1) ^ m * √q ^ n`, where `m` is the multiplicity of the real
root `√q`: a conjugate pair `α`, `conj α` of non-real roots contributes `α * conj α = q`, a root
`-√q` contributes `√q` and a root `√q` contributes `-√q` to `P(0) = ∏ (-α)`. -/
theorem IsWeilPolynomial.coeff_zero_eq (hP : IsWeilPolynomial q P) :
    (P.coeff 0 : ℝ) = (-1) ^ (P.aroots ℝ).count (Real.sqrt q) * Real.sqrt q ^ P.natDegree := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · obtain ⟨n, rfl⟩ := isWeilPolynomial_zero_iff_exists_eq_X_pow.1 hP
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [coeff_X_pow, hn.ne, zero_pow hn.ne']
  have hP0 : P.coeff 0 ≠ 0 := fun h ↦ by
    have := hP.coeff_zero_sq
    rw [h, zero_pow two_ne_zero] at this
    exact pow_ne_zero _ (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0) this.symm
  rw [coeff_zero_eq_of_aroots_map_div hP0 hP.aroots_map_div, hP.monic.leadingCoeff,
    Int.cast_one, mul_one]

/-- In a `q`-symmetric polynomial with `0 < q`, the real root `√q` has even multiplicity. (For
`q = 0` this fails: `X ^ 4 + X` is `0`-symmetric of genus `2` with the simple root `0`.) -/
theorem IsWeilSymmetric.even_count_aroots_sqrt (hq : 0 < q) {g : ℕ} (hP : IsWeilSymmetric q g P) :
    Even ((P.aroots ℝ).count (Real.sqrt q)) := by
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  have hq0 : (q : ℤ) ^ g ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne')
  have hc := coeff_zero_eq_of_aroots_map_div (hP.coeff_zero_eq ▸ mul_ne_zero hq0 hlc)
    (hP.aroots_map_div (by exact_mod_cast hq.ne'))
  rw [hP.coeff_zero_eq, hP.natDegree_eq, pow_mul, Real.sq_sqrt (Nat.cast_nonneg q)] at hc
  push_cast at hc
  refine (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).1 ?_
  have hne : (q : ℝ) ^ g * (P.leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast mul_ne_zero hq0 hlc
  exact (mul_eq_right₀ hne).1 (by linear_combination -hc)

/-- In a `q`-symmetric polynomial with `0 < q`, the real root `-√q` has even multiplicity. -/
theorem IsWeilSymmetric.even_count_aroots_neg_sqrt (hq : 0 < q) {g : ℕ}
    (hP : IsWeilSymmetric q g P) : Even ((P.aroots ℝ).count (-Real.sqrt q)) := by
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  have hq0 : (q : ℤ) ^ g ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne')
  have hpar := (prod_aroots_eq_and_even_of_aroots_map_div
    (hP.coeff_zero_eq ▸ mul_ne_zero hq0 (leadingCoeff_ne_zero.2 hP0))
    (hP.aroots_map_div (by exact_mod_cast hq.ne'))).2
  rw [hP.natDegree_eq] at hpar
  obtain ⟨k, hk⟩ := hP.even_count_aroots_sqrt hq
  obtain ⟨l, hl⟩ := hpar
  exact ⟨(P.aroots ℝ).count (-Real.sqrt q) / 2, by omega⟩

/-- **Symmetry of a Weil polynomial is decided by its real roots.** A Weil `q`-polynomial is
`q`-symmetric of genus `g` exactly when it has degree `2 g` and its real root `√q` has even
multiplicity. -/
theorem IsWeilPolynomial.isWeilSymmetric_iff (hP : IsWeilPolynomial q P) {g : ℕ} :
    IsWeilSymmetric q g P ↔ P.natDegree = 2 * g ∧ Even ((P.aroots ℝ).count (Real.sqrt q)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · obtain ⟨n, rfl⟩ := isWeilPolynomial_zero_iff_exists_eq_X_pow.1 hP
    simp only [isWeilSymmetric_iff, natDegree_X_pow, aroots_X_pow, Nat.cast_zero, Real.sqrt_zero]
    refine and_congr_right fun hn ↦ ?_
    subst hn
    simp only [Multiset.count_nsmul, Multiset.count_singleton_self, mul_one, even_two_mul,
      iff_true]
    intro j hj
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · obtain rfl : j = 0 := by omega
      simp
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [coeff_X_pow, hg.ne', zero_pow hg.ne']
    · simp [zero_pow hj0.ne', zero_pow hg.ne']
  refine ⟨fun hs ↦ ⟨hs.natDegree_eq, hs.even_count_aroots_sqrt hq⟩, fun ⟨hd, he⟩ ↦ ?_⟩
  refine (isWeilSymmetric_iff_aroots_map_div (K := ℂ) hq hd).2 ⟨?_, hP.aroots_map_div⟩
  have hc := hP.coeff_zero_eq
  rw [hd, pow_mul, Real.sq_sqrt (Nat.cast_nonneg q), he.neg_one_pow, one_mul] at hc
  rw [hP.monic.leadingCoeff, mul_one]
  exact_mod_cast hc

/-- The linear polynomial `X - m` is a Weil `q`-polynomial exactly when `m ^ 2 = q`. -/
theorem isWeilPolynomial_X_sub_C_iff {m : ℤ} : IsWeilPolynomial q (X - C m) ↔ m ^ 2 = q := by
  refine ⟨fun hP ↦ ?_, fun hm ↦ ⟨monic_X_sub_C m, fun z hz ↦ ?_⟩⟩
  · have h := hP.coeff_zero_sq
    rw [natDegree_X_sub_C, pow_one] at h
    simpa using h
  rw [aroots_X_sub_C, Multiset.mem_singleton] at hz
  subst hz
  rw [algebraMap_int_eq, eq_intCast, Complex.norm_intCast, ← Real.sqrt_sq_eq_abs]
  congr 1
  exact_mod_cast hm

/-- The polynomial `X ^ 2 - q` is a Weil `q`-polynomial. -/
theorem isWeilPolynomial_X_sq_sub_C (q : ℕ) : IsWeilPolynomial q (X ^ 2 - C (q : ℤ)) := by
  refine ⟨monic_X_pow_sub_C _ two_ne_zero, fun z hz ↦ ?_⟩
  have hz2 : z ^ 2 = q := by
    simpa [sub_eq_zero] using (mem_aroots.1 hz).2
  rw [← Real.sqrt_sq (norm_nonneg z), ← norm_pow, hz2, Complex.norm_natCast]

/-- **Irreducible Weil polynomials with a real root.** An irreducible Weil `q`-polynomial with a
real root is either `X - m` with `m ^ 2 = q` (so `m = ±√q` and `q` is a square), or `X ^ 2 - q`
with `q` not a square; conversely, these are irreducible Weil `q`-polynomials with a real root. -/
theorem isWeilPolynomial_and_irreducible_and_exists_aeval_eq_zero_iff :
    (IsWeilPolynomial q P ∧ Irreducible P ∧ ∃ x : ℝ, aeval x P = 0) ↔
      (∃ m : ℤ, m ^ 2 = q ∧ P = X - C m) ∨ (¬IsSquare q ∧ P = X ^ 2 - C (q : ℤ)) := by
  have hmon : (X ^ 2 - C (q : ℤ)).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hirr : Irreducible (X ^ 2 - C (q : ℤ)) ↔ ¬IsSquare q := by
    rw [hmon.irreducible_iff_irreducible_map_fraction_map (K := ℚ), Polynomial.map_sub,
      Polynomial.map_pow, map_X, map_C, irreducible_X_sq_sub_C_iff_not_isSquare]
    simp [Rat.isSquare_natCast_iff]
  constructor
  · rintro ⟨hP, hPirr, x, hx⟩
    have hx2 : x ^ 2 = q := by
      rcases hP.eq_sqrt_or_eq_neg_sqrt_of_mem_aroots (mem_aroots.2 ⟨hP.monic.ne_zero, hx⟩)
        with rfl | rfl <;> simp
    -- `P` is associated to the minimal polynomial of `x` over `ℤ`, which divides `X ^ 2 - q`
    have hint : IsIntegral ℤ x := ⟨P, hP.monic, hx⟩
    have hdvd : P ∣ X ^ 2 - C (q : ℤ) :=
      ((minpoly.irreducible hint).associated_of_dvd hPirr
        (minpoly.isIntegrallyClosed_dvd hint hx)).symm.dvd.trans
        (minpoly.isIntegrallyClosed_dvd hint (by simp [hx2]))
    have hdeg2 : (X ^ 2 - C (q : ℤ)).natDegree = 2 := natDegree_X_pow_sub_C _
    have hle : P.natDegree ≤ 2 := hdeg2 ▸ natDegree_le_of_dvd hdvd hmon.ne_zero
    have hpos : 0 < P.natDegree :=
      hP.monic.natDegree_pos.2 fun h ↦ hPirr.not_isUnit (h ▸ isUnit_one)
    rcases (by omega : P.natDegree = 1 ∨ P.natDegree = 2) with h1 | h2
    · have hP1 : P = X - C (-P.coeff 0) := by
        rw [map_neg, sub_neg_eq_add]
        exact hP.monic.eq_X_add_C h1
      refine Or.inl ⟨-P.coeff 0, ?_, hP1⟩
      have hxm : x = ((-P.coeff 0 : ℤ) : ℝ) := by
        rw [hP1] at hx
        simpa [eq_neg_iff_add_eq_zero] using hx
      have h := hx2
      rw [hxm] at h
      exact_mod_cast h
    · have hPeq : P = X ^ 2 - C (q : ℤ) :=
        (eq_of_monic_of_dvd_of_natDegree_le hP.monic hmon hdvd
          (by rw [hdeg2, h2])).symm
      exact Or.inr ⟨hirr.1 (hPeq ▸ hPirr), hPeq⟩
  · rintro (⟨m, hm, rfl⟩ | ⟨hq, rfl⟩)
    · exact ⟨isWeilPolynomial_X_sub_C_iff.2 hm, irreducible_X_sub_C m, m, by simp⟩
    · exact ⟨isWeilPolynomial_X_sq_sub_C q, hirr.2 hq, Real.sqrt q, by simp⟩

end TauCeti
