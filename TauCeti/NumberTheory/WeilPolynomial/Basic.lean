/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Polynomial.BudanFourier
import TauCeti.Analysis.Complex.Polynomial.Conjugation
import TauCeti.NumberTheory.WeilNumber.Embedding

/-!
# Weil polynomials

An `IsWeilPolynomial q P` is a monic integer polynomial whose complex roots have modulus
`Real.sqrt q`. Monicity gives nonvanishing via `Polynomial.Monic.ne_zero` and integrality
of the roots via `IsWeilPolynomial.isIntegral_of_mem_aroots`. For `1 ≤ q`, the roots
are nonzero by `IsWeilPolynomial.ne_zero_of_mem_aroots`. Over `ℂ` the polynomial splits, and
`IsAlgClosed.card_aroots_eq_natDegree` counts its roots with multiplicity.

For `1 < q`, `isWeilPolynomial_iff_isWeilNumber_of_one_lt` expresses the modulus condition
in terms of the weight-one case of `IsWeilNumber`.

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
The real roots of a Weil polynomial are copies of `√q` and `-√q`
(`IsWeilPolynomial.aroots_real_eq_replicate_add`), and the product of the complex roots is the
product of the real roots times a power of `q`
(`IsWeilPolynomial.exists_prod_aroots_eq`). The constant term is
`(-1) ^ m * √q ^ n`, where `m` is the multiplicity of `√q` as a root of `P`
(`IsWeilPolynomial.coeff_zero_eq_neg_one_pow_mul_sqrt_pow`), and in even degree the
multiplicities of `√q` and `-√q` have the same parity, where either can be zero
(`IsWeilPolynomial.even_count_aroots_neg_sqrt_iff`).
For `q = 0` the Weil polynomials are exactly the powers of `X`
(`isWeilPolynomial_zero_iff_exists_eq_X_pow`); the case `q = 1` is Kronecker's theorem, in
`TauCeti.NumberTheory.WeilPolynomial.Cyclotomic`.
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

/-- The multiset of real roots of a Weil `q`-polynomial `P` consists of `m` copies of `√q` and
copies of `-√q` for the other real roots, where `m` is the multiplicity of `√q` as a root of `P`.
Either number of copies can be zero. -/
theorem IsWeilPolynomial.aroots_real_eq_replicate_add {q : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) :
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

/-- The product of the complex roots of a Weil `q`-polynomial is the product of its real roots
times `q ^ k`, where `k` counts the pairs of roots off the real axis. -/
theorem IsWeilPolynomial.exists_prod_aroots_eq {q : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) :
    ∃ k, P.natDegree = 2 * k + Multiset.card (P.aroots ℝ) ∧
      (P.aroots ℂ).prod = (q : ℂ) ^ k * ((P.aroots ℝ).prod : ℂ) := by
  have hQc : (P.map (algebraMap ℤ ℝ)).aroots ℂ = P.aroots ℂ := aroots_map ..
  obtain ⟨U, hU⟩ : ∃ U, U = (P.aroots ℂ).filter fun z ↦ 0 < z.im := ⟨_, rfl⟩
  have hsplit : P.aroots ℂ = U + (P.aroots ℝ).map ((↑) : ℝ → ℂ) + U.map (starRingEnd ℂ) := by
    have h := aroots_eq_filter_add (P.map (algebraMap ℤ ℝ))
    rwa [hQc, ← hU, filter_im_eq_zero_aroots] at h
  -- the roots off the real axis pair off with their conjugates, and each pair has product `q`
  have hpair : U.prod * (U.map (starRingEnd ℂ)).prod = (q : ℂ) ^ Multiset.card U := by
    have h : ∀ z ∈ U, z * starRingEnd ℂ z = (q : ℂ) := fun z hz ↦ by
      rw [hU] at hz
      rw [Complex.mul_conj', hP.norm_eq_of_mem_aroots (Multiset.mem_of_mem_filter hz),
        ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
    calc U.prod * (U.map (starRingEnd ℂ)).prod = (U.map fun z ↦ z * starRingEnd ℂ z).prod := by
          rw [Multiset.prod_map_mul, Multiset.map_id']
      _ = (q : ℂ) ^ Multiset.card U := by
          rw [Multiset.map_congr rfl h, Multiset.map_const', Multiset.prod_replicate]
  refine ⟨Multiset.card U, ?_, ?_⟩
  · have h := natDegree_eq_two_mul_card_filter_im_pos_add_card_filter_im_eq_zero
      (P.map (algebraMap ℤ ℝ))
    rwa [natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℝ)), hQc, ← hU,
      filter_im_eq_zero_aroots, Multiset.card_map] at h
  · have hcast : ((P.aroots ℝ).map ((↑) : ℝ → ℂ)).prod = ((P.aroots ℝ).prod : ℂ) :=
      (map_multiset_prod Complex.ofRealHom _).symm
    rw [hsplit, Multiset.prod_add, Multiset.prod_add, hcast, ← hpair]
    ring

/-- **The sign of the constant term of a Weil polynomial.** The constant term of a Weil
`q`-polynomial `P` is `(-1) ^ m * √q ^ P.natDegree`, where `m` is the multiplicity of `√q` as a
root of `P` (it can be zero). -/
theorem IsWeilPolynomial.coeff_zero_eq_neg_one_pow_mul_sqrt_pow {q : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) :
    (P.coeff 0 : ℝ) = (-1) ^ (P.aroots ℝ).count √q * √q ^ P.natDegree := by
  obtain ⟨k, hdeg, hprod⟩ := hP.exists_prod_aroots_eq
  have hcoeff : (P.coeff 0 : ℝ) = (-1) ^ P.natDegree * ((q : ℝ) ^ k * (P.aroots ℝ).prod) := by
    apply Complex.ofReal_injective
    have h := (IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic
      (hP.monic.map (algebraMap ℤ ℂ))
    rw [coeff_map, hP.monic.natDegree_map, ← aroots_def, hprod] at h
    simpa using h
  have hle := Multiset.count_le_card √q (P.aroots ℝ)
  have hreal : (P.aroots ℝ).prod = (-1) ^ (Multiset.card (P.aroots ℝ) - (P.aroots ℝ).count √q) *
      √q ^ Multiset.card (P.aroots ℝ) := by
    refine (congrArg Multiset.prod hP.aroots_real_eq_replicate_add).trans ?_
    rw [Multiset.prod_add, Multiset.prod_replicate, Multiset.prod_replicate, neg_pow √q,
      mul_left_comm, ← pow_add, Nat.add_sub_cancel' hle]
  have hsign : (-1 : ℝ) ^ P.natDegree *
      (-1) ^ (Multiset.card (P.aroots ℝ) - (P.aroots ℝ).count √q) =
      (-1) ^ (P.aroots ℝ).count √q := by
    have hexp : P.natDegree + (Multiset.card (P.aroots ℝ) - (P.aroots ℝ).count √q) =
        (P.aroots ℝ).count √q +
          2 * (k + (Multiset.card (P.aroots ℝ) - (P.aroots ℝ).count √q)) := by omega
    rw [← pow_add, hexp, pow_add, (even_two_mul _).neg_one_pow, mul_one]
  have hpow : √q ^ P.natDegree = (q : ℝ) ^ k * √q ^ Multiset.card (P.aroots ℝ) := by
    rw [hdeg, pow_add, pow_mul, Real.sq_sqrt (Nat.cast_nonneg q)]
  rw [hcoeff, hreal, ← hsign, hpow]
  ring

/-- In a Weil `q`-polynomial `P` of even degree, the multiplicity of `-√q` as a root of `P` is even
exactly when the multiplicity of `√q` is even. Either multiplicity can be zero. -/
theorem IsWeilPolynomial.even_count_aroots_neg_sqrt_iff {q : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) (hd : Even P.natDegree) :
    Even ((P.aroots ℝ).count (-√q)) ↔ Even ((P.aroots ℝ).count √q) := by
  rcases eq_or_ne (-√q) √q with h | h
  · rw [h]
  have hsub := even_natDegree_sub_card_roots (P.map (algebraMap ℤ ℝ))
  rw [natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℝ)),
    ← aroots_def] at hsub
  have hc : Even (Multiset.card (P.aroots ℝ)) :=
    ((Nat.even_sub (card_roots_map_le_natDegree P)).1 hsub).1 hd
  have hcount := congrArg (Multiset.count (-√q)) hP.aroots_real_eq_replicate_add
  rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right h.symm, zero_add,
    Multiset.count_replicate_self] at hcount
  rw [hcount, Nat.even_sub (Multiset.count_le_card _ _), iff_true_left hc]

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

/-- A Weil polynomial of positive degree determines its modulus `q`. -/
theorem IsWeilPolynomial.unique {q q' : ℕ} {P : ℤ[X]} (hP : IsWeilPolynomial q P)
    (hP' : IsWeilPolynomial q' P) (hdeg : 0 < P.natDegree) : q = q' := by
  have h : (q : ℤ) ^ P.natDegree = (q' : ℤ) ^ P.natDegree := hP.coeff_zero_sq ▸ hP'.coeff_zero_sq
  exact Nat.pow_left_injective hdeg.ne' (by exact_mod_cast h)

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

end TauCeti
