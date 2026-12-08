/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.Basic
public import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Complex.Polynomial.Basic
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
(`IsWeilPolynomial.of_dvd`). The modulus is recovered from the constant term,
`(P.coeff 0) ^ 2 = q ^ P.natDegree` (`IsWeilPolynomial.coeff_zero_sq`), so a Weil polynomial of
positive degree determines `q` (`IsWeilPolynomial.unique`), and the Mahler measure of
a Weil `q`-polynomial of degree `n` is `max 1 (√q) ^ n` (`IsWeilPolynomial.mahlerMeasure_map`).
For `q = 0` the Weil polynomials are exactly the powers of `X`
(`isWeilPolynomial_zero_iff_exists_eq_X_pow`); the case `q = 1` is Kronecker's theorem, in
`TauCeti.NumberTheory.WeilPolynomial.Cyclotomic`.
-/

public section

namespace TauCeti

open Polynomial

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
    (hs : ∀ P ∈ s, IsWeilPolynomial q P) : IsWeilPolynomial q s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons P s ih =>
    rw [Multiset.prod_cons]
    exact (hs P (Multiset.mem_cons_self P s)).mul
      (ih fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ))

/-- A monic divisor in `ℤ[X]` of a Weil `q`-polynomial is a Weil `q`-polynomial. -/
theorem IsWeilPolynomial.of_dvd {q : ℕ} {P Q : ℤ[X]} (hP : IsWeilPolynomial q P)
    (hQ : Q.Monic) (hQP : Q ∣ P) : IsWeilPolynomial q Q := by
  refine ⟨hQ, fun z hz ↦ hP.norm_eq_of_mem_aroots ?_⟩
  rw [aroots_def] at hz ⊢
  exact Multiset.mem_of_le (roots.le_of_dvd ((hP.monic.map _).ne_zero) (map_dvd _ hQP)) hz

/-- `IsWeilPolynomial.norm_eq_of_mem_aroots`, for the roots of the image of `P` in `ℂ[X]` under
`Int.castRingHom`, the form in which Mathlib's Mahler measure API states its results. -/
private theorem IsWeilPolynomial.norm_eq_of_mem_roots_map {q : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) {z : ℂ} (hz : z ∈ (P.map (Int.castRingHom ℂ)).roots) :
    ‖z‖ = Real.sqrt q :=
  hP.norm_eq_of_mem_aroots (by rwa [aroots_def, algebraMap_int_eq])

/-- The Mahler measure of a Weil `q`-polynomial of degree `n` is `max 1 (√q) ^ n`. -/
theorem IsWeilPolynomial.mahlerMeasure_map {q : ℕ} {P : ℤ[X]} (hP : IsWeilPolynomial q P) :
    (P.map (Int.castRingHom ℂ)).mahlerMeasure = max 1 (Real.sqrt q) ^ P.natDegree := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    Multiset.map_congr rfl fun z hz ↦ by rw [hP.norm_eq_of_mem_roots_map hz]]
  simp [(hP.monic.map _).leadingCoeff,
    IsAlgClosed.card_roots_map_eq_natDegree_of_injective P
      (RingHom.injective_int (Int.castRingHom ℂ))]

/-- The square of the constant term of a Weil `q`-polynomial is `q ^ P.natDegree`. -/
theorem IsWeilPolynomial.coeff_zero_sq {q : ℕ} {P : ℤ[X]} (hP : IsWeilPolynomial q P) :
    P.coeff 0 ^ 2 = (q : ℤ) ^ P.natDegree := by
  have hnorm : ‖(P.coeff 0 : ℂ)‖ = Real.sqrt q ^ P.natDegree := by
    have hmap : (P.coeff 0 : ℂ) = (P.map (Int.castRingHom ℂ)).coeff 0 := by simp [coeff_map]
    rw [hmap, (IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic (hP.monic.map _),
      norm_mul, Multiset.norm_prod, Multiset.map_congr rfl fun z hz ↦
        hP.norm_eq_of_mem_roots_map hz]
    simp [IsAlgClosed.card_roots_map_eq_natDegree_of_injective P
      (RingHom.injective_int (Int.castRingHom ℂ))]
  have hsq : ((P.coeff 0 : ℤ) : ℝ) ^ 2 = (q : ℝ) ^ P.natDegree := by
    rw [← sq_abs, ← Complex.norm_intCast, hnorm, ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt q.cast_nonneg]
  exact_mod_cast hsq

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
      rw [Multiset.eq_replicate, IsAlgClosed.card_roots_map_eq_natDegree_of_injective _
        (RingHom.injective_int _)]
      exact ⟨rfl, fun z hz ↦ by simpa using hP.norm_eq_of_mem_roots_map hz⟩
    apply map_injective _ (RingHom.injective_int (Int.castRingHom ℂ))
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (hP.monic.map _), hroots]
    simp
  · rintro ⟨n, rfl⟩
    exact ⟨monic_X_pow n, by simp⟩

end TauCeti
