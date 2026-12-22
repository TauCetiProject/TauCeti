/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.NumberTheory.WeilPolynomial.Basic
public import TauCeti.NumberTheory.WeilPolynomial.Symmetric
import TauCeti.Algebra.BigOperators.Multiset.DivStable
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.Analysis.Complex.Polynomial.Conjugation

/-!
# Reciprocal roots of symmetric Weil polynomials

The functional equation `q ^ j * a_j = q ^ g * a_{2g - j}` of a `q`-symmetric polynomial
`P = ∑ a_j T^j` of genus `g` (`TauCeti.IsWeilSymmetric`) says that `T ^ (2 g) * P(q / T)` is
`q ^ g * P(T)`. The operation `P ↦ T ^ (2 g) * P(q / T)` acts on roots by `α ↦ q / α`, so the
roots of a symmetric polynomial come in pairs `α`, `q / α`, counted with multiplicity. For the Weil
polynomial of a curve over `𝔽_q` these are the pairs `α`, `conj α` of Frobenius eigenvalues.

The polynomial `T ^ (2 g) * P(q / T)` is `P.reverse.scaleRoots q`: Mathlib's reversal followed by
rescaling of the roots. This presentation needs `P.coeff 0 ≠ 0`, so that `P.reverse` still has
degree `2 g`; for `0 < q` this holds for every nonzero symmetric `P`. The same identity, evaluated
at `T = x` with `x * y = q` in any commutative ring, is
`TauCeti.IsWeilSymmetric.pow_mul_aeval_eq`.

## Main statements

* `TauCeti.IsWeilSymmetric.reflect_comp_C_mul_X`: for `P` symmetric of genus `g`,
  `(P(q T)).reflect (2 g) = q ^ g * P(T)`, with no hypothesis on `P.coeff 0`.
* `TauCeti.isWeilSymmetric_iff_scaleRoots_reverse`: if `P.coeff 0 ≠ 0`, then `P` is `q`-symmetric
  of genus `g` exactly when it has degree `2 g` and `P.reverse.scaleRoots q = C (q ^ g) * P`.
* `TauCeti.IsWeilSymmetric.aroots_map_div`: over a field `K` in which `q` is nonzero, the root
  multiset `P.aroots K` of a symmetric polynomial `P` is stable under `α ↦ q / α`.
* `TauCeti.isWeilSymmetric_iff_aroots_map_div`: over an algebraically closed field of
  characteristic zero and for `0 < q`, a polynomial `P` of degree `2 g` is `q`-symmetric of genus
  `g` exactly when `P.coeff 0 = q ^ g * P.leadingCoeff` and `P.aroots K` is stable under
  `α ↦ q / α`. For monic `P` the first condition says that the constant term is `q ^ g`.
* `TauCeti.IsWeilPolynomial.coeff_zero_eq_neg_one_pow_mul_sqrt_pow`: the constant term of a Weil
  `q`-polynomial is `(-1) ^ m * √q ^ P.natDegree`, where `m` is the multiplicity of `√q`.
* `TauCeti.IsWeilPolynomial.isWeilSymmetric_iff_even_count_aroots_sqrt` and
  `TauCeti.IsWeilPolynomial.isWeilSymmetric_iff_even_count_aroots_neg_sqrt`: a Weil
  `q`-polynomial of degree `2 g` is `q`-symmetric of genus `g` exactly when the multiplicity of
  `√q`, equivalently of `-√q`, is even.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. ÉNS (4) 2 (1969), 521–560,
  Chapter 2, pp. 527–528.
-/

public section

namespace TauCeti

open Polynomial

variable {q g : ℕ} {P : ℤ[X]}

/-- **The functional equation as a reflection.** For `P` symmetric of genus `g`, the reflection
`(P(q T)).reflect (2 g)` is `q ^ g * P(T)`, that is, `T ^ (2 g) * P(q / T) = q ^ g * P(T)`. Unlike
`P.reverse.scaleRoots q`, this form needs no hypothesis on `P.coeff 0`, and it commutes with
reduction to a field even when the degree drops. -/
theorem IsWeilSymmetric.reflect_comp_C_mul_X (hP : IsWeilSymmetric q g P) :
    (P.comp (C (q : ℤ) * X)).reflect (2 * g) = C ((q : ℤ) ^ g) * P := by
  ext k
  rw [coeff_reflect, comp_C_mul_X_coeff, coeff_C_mul]
  rcases le_or_gt k (2 * g) with hk | hk
  · rw [revAt_le hk, mul_comm, hP.pow_mul_coeff (Nat.sub_le _ _), Nat.sub_sub_self hk]
  · rw [revAt_eq_self_of_lt hk, coeff_eq_zero_of_natDegree_lt (hP.natDegree_eq ▸ hk), zero_mul,
      mul_zero]

/-- **The functional equation as a polynomial identity.** If `P.coeff 0 ≠ 0`, then `P` is
`q`-symmetric of genus `g` exactly when it has degree `2 g` and
`P.reverse.scaleRoots q = C (q ^ g) * P`, that is, `T ^ (2 g) * P(q / T) = q ^ g * P(T)`. -/
theorem isWeilSymmetric_iff_scaleRoots_reverse (h0 : P.coeff 0 ≠ 0) :
    IsWeilSymmetric q g P ↔
      P.natDegree = 2 * g ∧ P.reverse.scaleRoots (q : ℤ) = C ((q : ℤ) ^ g) * P := by
  rw [isWeilSymmetric_iff, scaleRoots_reverse_eq_reflect_comp_C_mul_X _ _ h0]
  refine and_congr_right fun hd ↦ ⟨fun h ↦ ?_, fun h j hj ↦ ?_⟩
  · rw [hd]
    exact (isWeilSymmetric_iff.2 ⟨hd, h⟩).reflect_comp_C_mul_X
  · -- compare the coefficients of `X ^ (2 g - j)`
    have hj' := congrArg (fun p : ℤ[X] ↦ p.coeff (2 * g - j)) h
    simp only [hd, coeff_reflect, comp_C_mul_X_coeff, coeff_C_mul, revAt_le (Nat.sub_le _ _),
      Nat.sub_sub_self hj] at hj'
    rw [mul_comm, hj']

/-- **The roots of a symmetric polynomial come in pairs `α`, `q / α`.** Over a field `K` in which
`q` is nonzero, the root multiset of a `q`-symmetric polynomial `P` in `K` is stable under
`α ↦ q / α`, counted with multiplicity. The image of `P` in `K[X]` may drop degree, or vanish. -/
theorem IsWeilSymmetric.aroots_map_div {K : Type*} [Field K] (hq : (q : K) ≠ 0)
    (hP : IsWeilSymmetric q g P) : (P.aroots K).map ((q : K) / ·) = P.aroots K := by
  classical
  have hidK : ((P.map (algebraMap ℤ K)).comp (C (q : K) * X)).reflect (2 * g) =
      C ((q : K) ^ g) * P.map (algebraMap ℤ K) := by
    simpa [← reflect_map, Polynomial.map_comp] using
      congrArg (map (algebraMap ℤ K)) hP.reflect_comp_C_mul_X
  have hN : ((P.map (algebraMap ℤ K)).comp (C (q : K) * X)).natDegree ≤ 2 * g := by
    rw [natDegree_comp, natDegree_C_mul_X _ hq, mul_one]
    exact natDegree_map_le.trans hP.natDegree_eq.le
  -- the multiplicities of `P` at `a` and at `q / a` agree
  have hmult (a : K) : (P.map (algebraMap ℤ K)).rootMultiplicity ((q : K) / a) =
      (P.map (algebraMap ℤ K)).rootMultiplicity a := by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [div_zero]
    have hcomp := (P.map (algebraMap ℤ K)).rootMultiplicity_comp_C_mul_X_add_C _ 0 a⁻¹ hq.isUnit
    rw [C_0, add_zero, add_zero] at hcomp
    rw [div_eq_mul_inv, ← hcomp, ← rootMultiplicity_reflect_eq_inv _ hN ha, hidK,
      rootMultiplicity_C_mul (pow_ne_zero g hq)]
  rw [Multiset.map_div_eq_self_iff hq]
  simpa only [aroots_def, count_roots] using hmult

/-- **The reciprocal-root criterion for symmetry.** Over an algebraically closed field `K` of
characteristic zero and for `0 < q`, a polynomial `P` of degree `2 g` is `q`-symmetric of genus
`g` exactly when its constant term is `q ^ g` times its leading coefficient and its root multiset
in `K` is stable under `α ↦ q / α`. -/
theorem isWeilSymmetric_iff_aroots_map_div {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (hq : 0 < q) (hd : P.natDegree = 2 * g) :
    IsWeilSymmetric q g P ↔
      P.coeff 0 = (q : ℤ) ^ g * P.leadingCoeff ∧ (P.aroots K).map ((q : K) / ·) = P.aroots K := by
  classical
  rcases eq_or_ne P 0 with rfl | hP0
  · simp [isWeilSymmetric_iff, ← hd]
  have hqK : (q : K) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  refine ⟨fun hP ↦ ⟨hP.coeff_zero_eq, hP.aroots_map_div hqK⟩, fun ⟨hc, hr⟩ ↦ ?_⟩
  have hc0 : P.coeff 0 ≠ 0 := hc ▸ mul_ne_zero (by positivity) (leadingCoeff_ne_zero.2 hP0)
  refine (isWeilSymmetric_iff_scaleRoots_reverse hc0).2 ⟨hd, map_injective (algebraMap ℤ K)
    (RingHom.injective_int _) ?_⟩
  have hinj := RingHom.injective_int (algebraMap ℤ K)
  have hc0K : (P.map (algebraMap ℤ K)).coeff 0 ≠ 0 := by
    rwa [coeff_map, map_ne_zero_iff _ hinj]
  -- reduction to `K` keeps the leading and constant coefficients, so it commutes with reversal and
  -- rescaling; both sides then split over `K`, with the same roots and leading coefficient
  rw [map_scaleRoots_reverse _ _ ((map_ne_zero_iff _ hinj).2 (leadingCoeff_ne_zero.2 hP0))
    ((map_ne_zero_iff _ hinj).2 (trailingCoeff_ne_zero.2 hP0)), map_natCast, Polynomial.map_mul,
    map_C, map_pow, map_natCast]
  refine (IsAlgClosed.splits _).eq_of_roots_eq_of_leadingCoeff_eq (IsAlgClosed.splits _) ?_ ?_
  · ext a
    have hr' := (Multiset.map_div_eq_self_iff hqK).1 hr a
    rw [aroots_def, count_roots, count_roots] at hr'
    rw [count_roots, count_roots, rootMultiplicity_C_mul (pow_ne_zero _ hqK),
      rootMultiplicity_scaleRoots_reverse_of_coeff_zero_ne_zero _ hqK hc0K, hr']
  · rw [leadingCoeff_scaleRoots, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero hc0K,
      leadingCoeff_C_mul_of_isUnit (pow_ne_zero _ hqK).isUnit,
      leadingCoeff_map_of_injective hinj, coeff_map, hc, map_mul, map_pow, map_natCast]

/-- The real roots of a Weil `q`-polynomial, with multiplicity: each is `√q` or `-√q`. -/
private theorem IsWeilPolynomial.aroots_real_eq_replicate_add (hP : IsWeilPolynomial q P) :
    P.aroots ℝ = Multiset.replicate ((P.aroots ℝ).count √q) √q +
      Multiset.replicate (Multiset.card (P.aroots ℝ) - (P.aroots ℝ).count √q) (-√q) := by
  have h (x : ℝ) (hx : x ∈ (P.aroots ℝ).filter fun x ↦ ¬x = √q) : x = -√q := by
    obtain ⟨hx, hne⟩ := Multiset.mem_filter.1 hx
    have hz : (x : ℂ) ∈ P.aroots ℂ := by
      rw [mem_aroots] at hx ⊢
      exact ⟨hx.1, by rw [← ofReal_aeval, hx.2, Complex.ofReal_zero]⟩
    have habs := hP.norm_eq_of_mem_aroots hz
    rw [Complex.norm_real, Real.norm_eq_abs, abs_eq (Real.sqrt_nonneg _)] at habs
    exact habs.resolve_left hne
  have hsplit := Multiset.filter_add_not (fun x ↦ x = √q) (P.aroots ℝ)
  rw [Multiset.filter_eq'] at hsplit
  conv_lhs => rw [← hsplit]
  refine congrArg _ (Multiset.eq_replicate.2 ⟨?_, h⟩)
  have hcard := congrArg Multiset.card hsplit
  rw [Multiset.card_add, Multiset.card_replicate] at hcard
  omega

/-- **The sign of the constant term of a Weil polynomial.** The constant term of a Weil
`q`-polynomial `P` is `(-1) ^ m * √q ^ P.natDegree`, where `m` is the multiplicity of the root
`√q`. -/
theorem IsWeilPolynomial.coeff_zero_eq_neg_one_pow_mul_sqrt_pow (hP : IsWeilPolynomial q P) :
    (P.coeff 0 : ℝ) = (-1) ^ (P.aroots ℝ).count √q * √q ^ P.natDegree := by
  set Q := P.map (algebraMap ℤ ℝ) with hQ
  set U := (Q.aroots ℂ).filter fun z ↦ 0 < z.im with hU
  have hQr : Q.aroots ℝ = P.aroots ℝ := aroots_map ..
  have hQc : Q.aroots ℂ = P.aroots ℂ := aroots_map ..
  have hdeg : P.natDegree = 2 * Multiset.card U + Multiset.card (P.aroots ℝ) := by
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℝ)), ← hQ,
      natDegree_eq_two_mul_card_filter_im_pos_add_card_filter_im_eq_zero Q, ← hU,
      filter_im_eq_zero_aroots, Multiset.card_map, hQr]
  -- the non-real roots pair off with their conjugates, and each pair has product `q`
  have hpair : U.prod * (U.map (starRingEnd ℂ)).prod = (q : ℂ) ^ Multiset.card U := by
    have h : ∀ z ∈ U, z * starRingEnd ℂ z = (q : ℂ) := fun z hz ↦ by
      have hz' : z ∈ P.aroots ℂ := hQc ▸ Multiset.mem_of_mem_filter hz
      rw [Complex.mul_conj', hP.norm_eq_of_mem_aroots hz', ← Complex.ofReal_pow,
        Real.sq_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
    conv_lhs => enter [1, 1]; rw [← Multiset.map_id' U]
    rw [← Multiset.prod_map_mul, Multiset.map_congr rfl h, Multiset.map_const',
      Multiset.prod_replicate]
  have hcoeff : (P.coeff 0 : ℝ) =
      (-1) ^ P.natDegree * ((q : ℝ) ^ Multiset.card U * (P.aroots ℝ).prod) := by
    apply Complex.ofReal_injective
    have h := (IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic
      (hP.monic.map (algebraMap ℤ ℂ))
    rw [coeff_map, hP.monic.natDegree_map, ← aroots_def, ← hQc, aroots_eq_filter_add, ← hU,
      filter_im_eq_zero_aroots, Multiset.prod_add, Multiset.prod_add, mul_right_comm, hpair,
      hQr] at h
    simpa [← Complex.ofRealHom_eq_coe, map_multiset_prod] using h
  have hle := Multiset.count_le_card √q (P.aroots ℝ)
  rw [hcoeff]
  conv_lhs => enter [2, 2, 1]; rw [hP.aroots_real_eq_replicate_add]
  have hsq : (q : ℝ) = √q ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg q)).symm
  conv_lhs => enter [2, 1, 1]; rw [hsq]
  set a := (P.aroots ℝ).count √q
  set c := Multiset.card (P.aroots ℝ)
  have hsign : (-1 : ℝ) ^ P.natDegree * (-1) ^ (c - a) = (-1) ^ a := by
    rw [← pow_add, show P.natDegree + (c - a) = a + 2 * (Multiset.card U + (c - a)) by omega,
      pow_add, (even_two_mul _).neg_one_pow, mul_one]
  have hpow : √q ^ P.natDegree = (√q ^ 2) ^ Multiset.card U * (√q ^ a * √q ^ (c - a)) := by
    rw [← pow_mul, ← pow_add, ← pow_add, show 2 * Multiset.card U + (a + (c - a)) =
      P.natDegree by omega]
  rw [Multiset.prod_add, Multiset.prod_replicate, Multiset.prod_replicate, neg_pow √q, ← hsign,
    hpow]
  ring

/-- A Weil `q`-polynomial of degree `2 g` is `q`-symmetric of genus `g` exactly when its constant
term is `q ^ g`. -/
theorem IsWeilPolynomial.isWeilSymmetric_iff_coeff_zero_eq (hP : IsWeilPolynomial q P)
    (hd : P.natDegree = 2 * g) : IsWeilSymmetric q g P ↔ P.coeff 0 = (q : ℤ) ^ g := by
  refine ⟨fun h ↦ h.coeff_zero_of_monic hP.monic, fun h ↦ ?_⟩
  rcases q.eq_zero_or_pos with rfl | hq
  · obtain ⟨n, rfl⟩ := isWeilPolynomial_zero_iff_exists_eq_X_pow.1 hP
    obtain rfl : n = 2 * g := (natDegree_X_pow n).symm.trans hd
    refine isWeilSymmetric_iff.2 ⟨hd, fun j hj ↦ ?_⟩
    rcases eq_or_ne g 0 with rfl | hg
    · obtain rfl : j = 0 := by omega
      simp
    · rcases eq_or_ne j (2 * g) with rfl | hj' <;> simp [coeff_X_pow, *]
  · refine (isWeilSymmetric_iff_aroots_map_div (K := ℂ) hq hd).2
      ⟨by rw [h, hP.monic.leadingCoeff, mul_one], ?_⟩
    -- on the circle of radius `√q`, the map `α ↦ q / α` is complex conjugation
    have hconj : (P.aroots ℂ).map (starRingEnd ℂ) = P.aroots ℂ := by
      simpa only [aroots_map] using map_conj_aroots (P.map (algebraMap ℤ ℝ))
    refine (Multiset.map_congr rfl fun z hz ↦ ?_).trans hconj
    rw [div_eq_iff (hP.ne_zero_of_mem_aroots hq hz), mul_comm, Complex.mul_conj',
      hP.norm_eq_of_mem_aroots hz, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q),
      Complex.ofReal_natCast]

/-- **Symmetry is the parity of the multiplicity of `√q`.** A Weil `q`-polynomial of degree `2 g`
is `q`-symmetric of genus `g` exactly when `√q` is a root of even multiplicity. -/
theorem IsWeilPolynomial.isWeilSymmetric_iff_even_count_aroots_sqrt (hP : IsWeilPolynomial q P)
    (hd : P.natDegree = 2 * g) :
    IsWeilSymmetric q g P ↔ Even ((P.aroots ℝ).count √q) := by
  rw [hP.isWeilSymmetric_iff_coeff_zero_eq hd, ← Int.cast_inj (α := ℝ),
    hP.coeff_zero_eq_neg_one_pow_mul_sqrt_pow, hd, pow_mul, Real.sq_sqrt (Nat.cast_nonneg q),
    Int.cast_pow, Int.cast_natCast]
  rcases eq_or_ne ((q : ℝ) ^ g) 0 with h0 | h0
  · -- here `q = 0`, so all real roots are `√q`, and their number has the parity of the degree
    obtain rfl : q = 0 := by exact_mod_cast eq_zero_of_pow_eq_zero h0
    have hreal := congrArg (Multiset.count (√(0 : ℕ))) hP.aroots_real_eq_replicate_add
    have hc := (even_card_aroots_real_iff P).2 (hd ▸ even_two_mul g)
    simp only [h0, mul_zero, true_iff]
    simp only [Nat.cast_zero, Real.sqrt_zero, neg_zero, Multiset.count_add,
      Multiset.count_replicate_self] at hreal ⊢
    have hle := Multiset.count_le_card (0 : ℝ) (P.aroots ℝ)
    rwa [show (P.aroots ℝ).count 0 = Multiset.card (P.aroots ℝ) by omega]
  · rw [mul_eq_right₀ h0, neg_one_pow_eq_one_iff_even (by norm_num)]

/-- In a Weil `q`-polynomial of even degree, the multiplicities of the roots `-√q` and `√q` have
the same parity. -/
theorem IsWeilPolynomial.even_count_aroots_neg_sqrt_iff (hP : IsWeilPolynomial q P)
    (hd : Even P.natDegree) :
    Even ((P.aroots ℝ).count (-√q)) ↔ Even ((P.aroots ℝ).count √q) := by
  rcases eq_or_ne (-√q) √q with h | h
  · rw [h]
  have hc := (even_card_aroots_real_iff P).2 hd
  have hcount := congrArg (Multiset.count (-√q)) hP.aroots_real_eq_replicate_add
  rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right h.symm, zero_add,
    Multiset.count_replicate_self] at hcount
  rw [hcount, Nat.even_sub (Multiset.count_le_card _ _), iff_true_left hc]

/-- A Weil `q`-polynomial of degree `2 g` is `q`-symmetric of genus `g` exactly when `-√q` is a
root of even multiplicity. -/
theorem IsWeilPolynomial.isWeilSymmetric_iff_even_count_aroots_neg_sqrt
    (hP : IsWeilPolynomial q P) (hd : P.natDegree = 2 * g) :
    IsWeilSymmetric q g P ↔ Even ((P.aroots ℝ).count (-√q)) := by
  rw [hP.isWeilSymmetric_iff_even_count_aroots_sqrt hd,
    hP.even_count_aroots_neg_sqrt_iff (hd ▸ even_two_mul g)]

end TauCeti
