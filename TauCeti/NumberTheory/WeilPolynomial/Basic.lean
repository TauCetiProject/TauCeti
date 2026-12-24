/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.NumberTheory.WeilNumber.Embedding
import TauCeti.Analysis.Complex.Polynomial.Conjugation

/-!
# Weil polynomials

An `IsWeilPolynomial q P` is a monic integer polynomial whose complex roots have modulus
`Real.sqrt q`. Monicity gives nonvanishing via `Polynomial.Monic.ne_zero` and integrality
of the roots via `IsWeilPolynomial.isIntegral_of_mem_aroots`. For `1 ≤ q`, the roots
are nonzero by `IsWeilPolynomial.ne_zero_of_mem_aroots`. Over `ℂ` the polynomial splits, and
`IsAlgClosed.card_aroots_eq_natDegree` counts its roots with multiplicity.

For `1 < q`, `isWeilPolynomial_iff_isWeilNumber_of_one_lt` expresses the modulus condition
in terms of the weight-one case of `IsWeilNumber`.

For `q ≠ 0` the constant term is nonzero (`IsWeilPolynomial.coeff_zero_ne_zero`), and hence
`P.natTrailingDegree = 0` (`IsWeilPolynomial.natTrailingDegree_eq_zero`).

Weil `q`-polynomials are closed under products (`IsWeilPolynomial.mul`,
`isWeilPolynomial_multiset_prod`) and under passing to monic divisors in `ℤ[X]`
(`IsWeilPolynomial.of_dvd`). The norms of the complex roots, counted with multiplicity, are
`P.natDegree` copies of `√q` (`IsWeilPolynomial.map_norm_roots_map`). Hence the modulus is
recovered from the constant term, `(P.coeff 0) ^ 2 = q ^ P.natDegree`
(`IsWeilPolynomial.coeff_zero_sq`), so a Weil polynomial of positive degree determines `q`
(`IsWeilPolynomial.unique`). More generally, the coefficient of `X ^ j` is bounded by
`binomial(n, j) * √q ^ (n - j)`, where `n = P.natDegree` (`IsWeilPolynomial.abs_coeff_le`), and
in integers `(P.coeff j) ^ 2 ≤ binomial(n, j) ^ 2 * q ^ (n - j)`
(`IsWeilPolynomial.coeff_sq_le`). The Mahler measure is computed in
`TauCeti.NumberTheory.WeilPolynomial.MahlerMeasure`, and the finiteness of the Weil polynomials
of each degree in `TauCeti.NumberTheory.WeilPolynomial.Finiteness`.
For `q = 0` the Weil polynomials are exactly the powers of `X`
(`isWeilPolynomial_zero_iff_exists_eq_X_pow`); the case `q = 1` is Kronecker's theorem, in
`TauCeti.NumberTheory.WeilPolynomial.Cyclotomic`.
In particular `X` is the only irreducible Weil `0`-polynomial
(`IsWeilPolynomial.eq_X_of_irreducible`).
A real root of a Weil `q`-polynomial is `±√q` (`IsWeilPolynomial.eq_sqrt_or_eq_neg_sqrt`), and for
`0 < n` the binomial `X ^ n - r` is a Weil `q`-polynomial exactly when `r ^ 2 = q ^ n`
(`isWeilPolynomial_X_pow_sub_intCast_iff`).

The complex roots of a Weil `q`-polynomial are stable under `α ↦ q / α`, counted with multiplicity
(`IsWeilPolynomial.aroots_map_div`).

-/

public section

open Polynomial

namespace TauCeti

/-- A Weil `q`-polynomial is a monic polynomial over `ℤ` all of whose complex roots have
absolute value `Real.sqrt q`. The parameter `q` may be any natural number. -/
structure IsWeilPolynomial (q : ℕ) (P : ℤ[X]) : Prop where
  /-- A Weil polynomial is monic, hence nonzero. -/
  monic : P.Monic
  /-- All complex roots of a Weil `q`-polynomial have modulus `Real.sqrt q`. -/
  norm_eq_of_mem_aroots ⦃z : ℂ⦄ : z ∈ P.aroots ℂ → ‖z‖ = Real.sqrt q

-- Intentionally not `@[simp]`: preserve the named predicate for use with its API.
/-- A polynomial is a Weil `q`-polynomial exactly when it is monic and its complex roots
all have modulus `Real.sqrt q`. -/
theorem isWeilPolynomial_iff {q : ℕ} {P : ℤ[X]} :
    IsWeilPolynomial q P ↔ P.Monic ∧ ∀ z ∈ P.aroots ℂ, ‖z‖ = Real.sqrt q := by
  constructor
  · intro h
    exact ⟨h.monic, h.norm_eq_of_mem_aroots⟩
  · rintro ⟨hmonic, hnorm⟩
    exact ⟨hmonic, hnorm⟩

/-- Every complex root of a Weil polynomial is integral over `ℤ`. -/
theorem IsWeilPolynomial.isIntegral_of_mem_aroots {q : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) {z : ℂ} (hz : z ∈ P.aroots ℂ) : IsIntegral ℤ z :=
  ⟨P, hP.monic, (mem_aroots.mp hz).2⟩

/-- If `1 ≤ q`, every complex root of a Weil `q`-polynomial is nonzero. -/
theorem IsWeilPolynomial.ne_zero_of_mem_aroots {q : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) (hq : 1 ≤ q) {z : ℂ} (hz : z ∈ P.aroots ℂ) : z ≠ 0 := by
  have hqReal : (0 : ℝ) < q := by exact_mod_cast Nat.succ_le_iff.mp hq
  apply norm_pos_iff.mp
  rw [hP.norm_eq_of_mem_aroots hz]
  exact Real.sqrt_pos.mpr hqReal

/-- For `1 < q`, a polynomial over `ℤ` is a Weil `q`-polynomial if and only if it is
monic and all its complex roots are Weil numbers of weight `1`. -/
theorem isWeilPolynomial_iff_isWeilNumber_of_one_lt {q : ℕ} (hq : 1 < q) {P : ℤ[X]} :
    IsWeilPolynomial q P ↔ P.Monic ∧ ∀ z ∈ P.aroots ℂ, IsWeilNumber (q : ℝ) 1 z := by
  have hqReal : (1 : ℝ) < q := by exact_mod_cast hq
  have hsqrt : Real.sqrt q = (q : ℝ) ^ (((1 : ℤ) : ℝ) / 2) := by
    rw [Int.cast_one, Real.sqrt_eq_rpow]
  have hroots : (∀ z ∈ P.aroots ℂ, IsWeilNumber (q : ℝ) 1 z) ↔
      ∀ z ∈ P.aroots ℂ, ‖z‖ = Real.sqrt q := by
    simpa only [aroots_map, ← hsqrt] using
      (forall_isWeilNumber_mem_aroots_iff_of_rat (K := ℂ) (n := 1) hqReal
        (P.map (algebraMap ℤ ℚ)))
  exact ⟨fun h ↦ ⟨h.monic, hroots.mpr h.norm_eq_of_mem_aroots⟩,
    fun ⟨hP, hnorm⟩ ↦ ⟨hP, hroots.mp hnorm⟩⟩

/-- The polynomial `1` is a Weil `q`-polynomial for every `q`: it has no roots. -/
@[simp]
theorem isWeilPolynomial_one (q : ℕ) : IsWeilPolynomial q 1 :=
  ⟨monic_one, by simp⟩

/-- A product of Weil `q`-polynomials is a Weil `q`-polynomial. -/
theorem IsWeilPolynomial.mul {q : ℕ} {P Q : ℤ[X]} (hP : IsWeilPolynomial q P)
    (hQ : IsWeilPolynomial q Q) : IsWeilPolynomial q (P * Q) := by
  refine ⟨hP.monic.mul hQ.monic, fun z hz ↦ ?_⟩
  rw [aroots_mul (hP.monic.mul hQ.monic).ne_zero, Multiset.mem_add] at hz
  exact hz.elim (hP.norm_eq_of_mem_aroots ·) (hQ.norm_eq_of_mem_aroots ·)

/-- A finite product of Weil `q`-polynomials is a Weil `q`-polynomial. -/
theorem isWeilPolynomial_multiset_prod {q : ℕ} {s : Multiset ℤ[X]}
    (hs : ∀ P ∈ s, IsWeilPolynomial q P) : IsWeilPolynomial q s.prod :=
  Multiset.prod_induction _ s (fun _ _ ↦ IsWeilPolynomial.mul) (isWeilPolynomial_one q) hs

/-- A monic divisor in `ℤ[X]` of a Weil `q`-polynomial is a Weil `q`-polynomial. -/
theorem IsWeilPolynomial.of_dvd {q : ℕ} {P Q : ℤ[X]} (hP : IsWeilPolynomial q P)
    (hQ : Q.Monic) (hQP : Q ∣ P) : IsWeilPolynomial q Q := by
  refine ⟨hQ, fun z hz ↦ hP.norm_eq_of_mem_aroots ?_⟩
  rw [aroots_def] at hz ⊢
  exact Multiset.mem_of_le (roots.le_of_dvd ((hP.monic.map _).ne_zero) (map_dvd _ hQP)) hz

/-- The norms of the complex roots of a Weil `q`-polynomial `P`, counted with multiplicity, are
`P.natDegree` copies of `Real.sqrt q`. -/
theorem IsWeilPolynomial.map_norm_roots_map {q : ℕ} {P : ℤ[X]} (hP : IsWeilPolynomial q P) :
    (P.map (Int.castRingHom ℂ)).roots.map (‖·‖) =
      Multiset.replicate P.natDegree (Real.sqrt q) := by
  refine Multiset.eq_replicate.mpr ⟨by simp [IsAlgClosed.card_roots_map_eq_natDegree_of_injective
    P (RingHom.injective_int (Int.castRingHom ℂ))], ?_⟩
  simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact fun z hz ↦ hP.norm_eq_of_mem_aroots (by rwa [aroots_def, algebraMap_int_eq])

/-- The square of the constant term of a Weil `q`-polynomial is `q ^ P.natDegree`. -/
theorem IsWeilPolynomial.coeff_zero_sq {q : ℕ} {P : ℤ[X]} (hP : IsWeilPolynomial q P) :
    P.coeff 0 ^ 2 = (q : ℤ) ^ P.natDegree := by
  have hnorm : ‖(P.coeff 0 : ℂ)‖ = Real.sqrt q ^ P.natDegree := by
    have hmap : (P.coeff 0 : ℂ) = (P.map (Int.castRingHom ℂ)).coeff 0 := by simp [coeff_map]
    rw [hmap, (IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic (hP.monic.map _),
      norm_mul, Multiset.norm_prod, hP.map_norm_roots_map]
    simp
  have hsq : ((P.coeff 0 : ℤ) : ℝ) ^ 2 = (q : ℝ) ^ P.natDegree := by
    rw [← sq_abs, ← Complex.norm_intCast, hnorm, pow_right_comm]
    simp
  exact_mod_cast hsq

/-- **Coefficient bounds for Weil polynomials.** The coefficient of `X ^ j` in a Weil
`q`-polynomial `P` of degree `n` has absolute value at most `√q ^ (n - j) * binomial(n, j)`.
For `j ≤ n` the coefficient is, up to sign, the elementary symmetric function of degree `n - j`
in the `n` complex roots, which all have modulus `√q`; for `j > n` both sides are `0`. -/
theorem IsWeilPolynomial.abs_coeff_le {q : ℕ} {P : ℤ[X]} (hP : IsWeilPolynomial q P) (j : ℕ) :
    |(P.coeff j : ℝ)| ≤ Real.sqrt q ^ (P.natDegree - j) * P.natDegree.choose j := by
  have h := coeff_le_of_roots_le (f := Int.castRingHom ℂ) j hP.monic (IsAlgClosed.splits _)
    fun z hz ↦ (hP.norm_eq_of_mem_aroots (by rwa [aroots_def, algebraMap_int_eq])).le
  rwa [coeff_map, eq_intCast, Complex.norm_intCast] at h

/-- **Coefficient bounds for Weil polynomials, in integers.** The coefficients of a Weil
`q`-polynomial `P` of degree `n` satisfy `(P.coeff j) ^ 2 ≤ binomial(n, j) ^ 2 * q ^ (n - j)`.
For `j = 0` this is an equality (`IsWeilPolynomial.coeff_zero_sq`). -/
theorem IsWeilPolynomial.coeff_sq_le {q : ℕ} {P : ℤ[X]} (hP : IsWeilPolynomial q P) (j : ℕ) :
    P.coeff j ^ 2 ≤ (P.natDegree.choose j : ℤ) ^ 2 * (q : ℤ) ^ (P.natDegree - j) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (hP.abs_coeff_le j) 2
  rw [sq_abs, mul_pow, pow_right_comm, Real.sq_sqrt (Nat.cast_nonneg q), mul_comm] at h
  exact_mod_cast h

/-- A real root of a Weil `q`-polynomial is `Real.sqrt q` or `-Real.sqrt q`. -/
theorem IsWeilPolynomial.eq_sqrt_or_eq_neg_sqrt {q : ℕ} {P : ℤ[X]} (hP : IsWeilPolynomial q P)
    {x : ℝ} (hx : aeval x P = 0) : x = Real.sqrt q ∨ x = -Real.sqrt q := by
  have hmem : (x : ℂ) ∈ P.aroots ℂ := by
    refine mem_aroots.mpr ⟨hP.monic.ne_zero, ?_⟩
    rw [← ofReal_aeval, hx, Complex.ofReal_zero]
  have hnorm := hP.norm_eq_of_mem_aroots hmem
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact eq_or_eq_neg_of_abs_eq hnorm

/-- For `0 < n`, the binomial `X ^ n - r` is a Weil `q`-polynomial exactly when
`r ^ 2 = q ^ n`. -/
theorem isWeilPolynomial_X_pow_sub_intCast_iff {q n : ℕ} (hn : 0 < n) {r : ℤ} :
    IsWeilPolynomial q (X ^ n - (r : ℤ[X])) ↔ r ^ 2 = (q : ℤ) ^ n := by
  rw [← eq_intCast (C : ℤ →+* ℤ[X]) r]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨monic_X_pow_sub_C r hn.ne', fun z hz ↦ ?_⟩⟩
  · have h0 := h.coeff_zero_sq
    rwa [natDegree_X_pow_sub_C, coeff_sub, coeff_X_pow, ite_eq_right hn.ne, coeff_C_zero, zero_sub,
      neg_sq] at h0
  have hzr : z ^ n = r := by simpa [sub_eq_zero] using (mem_aroots.mp hz).2
  have hr : (r : ℝ) ^ 2 = (q : ℝ) ^ n := by exact_mod_cast h
  rw [← pow_left_inj₀ (norm_nonneg z) (Real.sqrt_nonneg q) (mul_ne_zero hn.ne' two_ne_zero),
    pow_mul, ← norm_pow, hzr, Complex.norm_intCast, sq_abs, hr, pow_mul',
    Real.sq_sqrt (Nat.cast_nonneg q)]

/-- The linear polynomial `X - r` is a Weil `q`-polynomial exactly when `r ^ 2 = q`. -/
@[simp]
theorem isWeilPolynomial_X_sub_intCast_iff {q : ℕ} {r : ℤ} :
    IsWeilPolynomial q (X - (r : ℤ[X])) ↔ r ^ 2 = q := by
  simpa using isWeilPolynomial_X_pow_sub_intCast_iff (q := q) (r := r) one_pos

/-- The linear polynomial `X + s` is a Weil `q`-polynomial exactly when `s ^ 2 = q`. -/
@[simp]
theorem isWeilPolynomial_X_add_intCast_iff {q : ℕ} {s : ℤ} :
    IsWeilPolynomial q (X + (s : ℤ[X])) ↔ s ^ 2 = q := by
  simpa using isWeilPolynomial_X_sub_intCast_iff (q := q) (r := -s)

/-- The polynomial `X` is a Weil `q`-polynomial exactly when `q = 0`. -/
@[simp]
theorem isWeilPolynomial_X_iff {q : ℕ} : IsWeilPolynomial q X ↔ q = 0 := by
  have h := isWeilPolynomial_X_sub_intCast_iff (q := q) (r := 0)
  rw [Int.cast_zero, sub_zero, zero_pow two_ne_zero] at h
  rw [h]
  omega

/-- The polynomial `X ^ 2 - q` is a Weil `q`-polynomial. -/
@[simp]
theorem isWeilPolynomial_X_sq_sub_natCast (q : ℕ) :
    IsWeilPolynomial q (X ^ 2 - (q : ℤ[X])) := by
  simpa using (isWeilPolynomial_X_pow_sub_intCast_iff (q := q) (r := q) two_pos).mpr rfl

/-- A Weil polynomial of positive degree determines its modulus `q`. -/
theorem IsWeilPolynomial.unique {q q' : ℕ} {P : ℤ[X]} (hP : IsWeilPolynomial q P)
    (hP' : IsWeilPolynomial q' P) (hdeg : 0 < P.natDegree) : q = q' := by
  have h : (q : ℤ) ^ P.natDegree = (q' : ℤ) ^ P.natDegree := hP.coeff_zero_sq ▸ hP'.coeff_zero_sq
  exact Nat.pow_left_injective hdeg.ne' (by exact_mod_cast h)

/-- The constant term of a Weil `q`-polynomial is nonzero when `q` is. -/
theorem IsWeilPolynomial.coeff_zero_ne_zero {q : ℕ} {P : ℤ[X]} (hP : IsWeilPolynomial q P)
    (hq : q ≠ 0) : P.coeff 0 ≠ 0 := fun h ↦
  pow_ne_zero P.natDegree (Int.natCast_ne_zero.mpr hq) (by simpa [h] using hP.coeff_zero_sq.symm)

/-- A Weil `q`-polynomial with `q ≠ 0` has trailing degree `0`. -/
theorem IsWeilPolynomial.natTrailingDegree_eq_zero {q : ℕ} {P : ℤ[X]} (hP : IsWeilPolynomial q P)
    (hq : q ≠ 0) : P.natTrailingDegree = 0 :=
  natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (by simpa using hP.coeff_zero_ne_zero hq)

/-- The Weil `0`-polynomials are exactly the powers of `X`. -/
theorem isWeilPolynomial_zero_iff_exists_eq_X_pow {P : ℤ[X]} :
    IsWeilPolynomial 0 P ↔ ∃ n : ℕ, P = X ^ n := by
  refine ⟨fun hP ↦ ⟨P.natDegree, ?_⟩, ?_⟩
  · have hroots : (P.map (Int.castRingHom ℂ)).roots =
        Multiset.replicate P.natDegree 0 := by
      simpa [Multiset.eq_replicate] using hP.map_norm_roots_map
    apply map_injective _ (RingHom.injective_int (Int.castRingHom ℂ))
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (hP.monic.map _), hroots]
    simp
  · rintro ⟨n, rfl⟩
    exact ⟨monic_X_pow n, by simp⟩

/-- Every power of `X` is a Weil `0`-polynomial. -/
@[simp]
theorem isWeilPolynomial_zero_X_pow (n : ℕ) : IsWeilPolynomial 0 (X ^ n) :=
  isWeilPolynomial_zero_iff_exists_eq_X_pow.mpr ⟨n, rfl⟩

/-- An irreducible Weil `0`-polynomial is `X`. -/
theorem IsWeilPolynomial.eq_X_of_irreducible {P : ℤ[X]} (hP : IsWeilPolynomial 0 P)
    (hirr : Irreducible P) : P = X := by
  obtain ⟨n, rfl⟩ := isWeilPolynomial_zero_iff_exists_eq_X_pow.mp hP
  obtain rfl : n = 1 := by_contra fun hn ↦ not_irreducible_pow hn hirr
  exact pow_one X

/-- The complex roots of a Weil `q`-polynomial are stable under `α ↦ q / α`, counted with
multiplicity: for `0 < q`, `q / α` is the complex conjugate of `α`, and complex conjugation permutes
the roots; for `q = 0` every root is `0 = 0 / 0`. -/
theorem IsWeilPolynomial.aroots_map_div {q : ℕ} {P : ℤ[X]} (hP : IsWeilPolynomial q P) :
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

end TauCeti
