/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.FrobeniusAngle
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.RingTheory.Polynomial.SqrtScaleRoots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Tactic.WLOG

/-!
# Supersingular Weil polynomials and angle rank zero

A polynomial `P = ∑ cⱼ Xʲ` of degree `n` is *supersingular* with respect to `q = p ^ r`
(`TauCeti.IsSupersingular`) if every nonzero coefficient satisfies `r (n - j) ≤ 2 v_p(cⱼ)`, that
is, if its `p`-adic Newton polygon lies on or above the line of slope `1 / 2`. Products of
supersingular polynomials, and divisors of monic ones, are supersingular.

For a Weil `q`-polynomial, supersingularity is equivalent to angle rank zero
(`TauCeti.IsWeilPolynomial.angleRank_eq_zero_iff`): all Frobenius angles are rational. The proof
does not use Newton polygons. The coefficient conditions say that the numbers `z ^ 2 / q`, for the
roots `z`, are algebraic integers, and Kronecker's theorem turns these into roots of unity.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. École Norm. Sup. (4) 2
  (1969), Chapter 2.
* L. Kronecker, *Zwei Sätze über Gleichungen mit ganzzahligen Coefficienten*, J. Reine Angew.
  Math. 53 (1857), 173–175.
-/

public section

namespace TauCeti

open Polynomial Complex IntermediateField

/-- `P` is supersingular with respect to `q = p ^ r`, where `p = q.minFac`: every nonzero
coefficient `cⱼ` of `P` satisfies `r * (natDegree P - j) ≤ 2 * v_p(cⱼ)`. The definition is meant
for prime powers `q`. -/
def IsSupersingular (q : ℕ) (P : ℤ[X]) : Prop :=
  ∀ j, P.coeff j = 0 ∨
    q.factorization q.minFac * (P.natDegree - j) ≤ 2 * padicValInt q.minFac (P.coeff j)

/-- The defining condition of `IsSupersingular`. -/
theorem isSupersingular_iff {q : ℕ} {P : ℤ[X]} :
    IsSupersingular q P ↔ ∀ j, P.coeff j = 0 ∨
      q.factorization q.minFac * (P.natDegree - j) ≤ 2 * padicValInt q.minFac (P.coeff j) :=
  Iff.rfl

/-- The polynomial `1` is supersingular. -/
@[simp]
theorem isSupersingular_one (q : ℕ) : IsSupersingular q 1 := fun j => by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · exact Or.inl (by simp [coeff_one, hj])

/-- Supersingularity depends only on the coefficients up to sign. -/
@[simp]
theorem isSupersingular_neg {q : ℕ} {P : ℤ[X]} : IsSupersingular q (-P) ↔ IsSupersingular q P := by
  simp [isSupersingular_iff, padicValInt]

/-- Supersingularity as divisibility: `p ^ ⌈r * (natDegree P - j) / 2⌉` divides `cⱼ` for all
coefficients `cⱼ` of `P`, where `p = q.minFac` and `r` is the exponent of `p` in `q`. -/
theorem isSupersingular_iff_forall_minFac_pow_dvd_coeff {q : ℕ} {P : ℤ[X]} :
    IsSupersingular q P ↔ ∀ j,
      (q.minFac : ℤ) ^ ((q.factorization q.minFac * (P.natDegree - j) + 1) / 2) ∣ P.coeff j := by
  rcases eq_or_ne q 1 with rfl | hq
  · simp [isSupersingular_iff]
  refine forall_congr' fun j => ?_
  rw [padicValInt_dvd_iff_of_ne_one (Nat.minFac_eq_one_iff.not.mpr hq)]
  refine or_congr_right ?_
  omega

/-- A product of supersingular polynomials is supersingular. -/
theorem IsSupersingular.mul {q : ℕ} {P Q : ℤ[X]} (hP : IsSupersingular q P)
    (hQ : IsSupersingular q Q) : IsSupersingular q (P * Q) := by
  rcases eq_or_ne P 0 with rfl | hP0
  · rwa [zero_mul]
  rcases eq_or_ne Q 0 with rfl | hQ0
  · rwa [mul_zero]
  rw [isSupersingular_iff_forall_minFac_pow_dvd_coeff] at hP hQ ⊢
  intro k
  rw [coeff_mul, natDegree_mul hP0 hQ0]
  refine Finset.dvd_sum fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  refine (pow_dvd_pow _ ?_).trans ((pow_add _ _ _).dvd.trans (mul_dvd_mul (hP x.1) (hQ x.2)))
  have : q.factorization q.minFac * (P.natDegree + Q.natDegree - k) ≤
      q.factorization q.minFac * (P.natDegree - x.1) +
        q.factorization q.minFac * (Q.natDegree - x.2) := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- For every `q`, supersingularity is the divisibility `(p ^ r) ^ (natDegree P - j) ∣ cⱼ ^ 2` for
all coefficients `cⱼ` of `P`, where `p = q.minFac` and `r` is the exponent of `p` in `q`. -/
theorem isSupersingular_iff_forall_ordProj_pow_dvd_coeff_sq {q : ℕ} {P : ℤ[X]} :
    IsSupersingular q P ↔
      ∀ j, ((ordProj[q.minFac] q : ℕ) : ℤ) ^ (P.natDegree - j) ∣ P.coeff j ^ 2 := by
  rcases eq_or_ne q 1 with rfl | hq
  · simp [isSupersingular_iff]
  have : Fact q.minFac.Prime := ⟨Nat.minFac_prime hq⟩
  refine forall_congr' fun j => ?_
  rw [Nat.cast_pow, ← pow_mul, padicValInt_dvd_iff, sq_eq_zero_iff]
  refine or_congr_right' fun hc => ?_
  rw [sq, padicValInt.mul hc hc, two_mul]

/-- For a prime power `q`, supersingularity is the divisibility `q ^ (natDegree P - j) ∣ cⱼ ^ 2`
for all coefficients `cⱼ` of `P`. -/
theorem isSupersingular_iff_forall_pow_dvd_coeff_sq {q : ℕ} (hq : IsPrimePow q) {P : ℤ[X]} :
    IsSupersingular q P ↔ ∀ j, (q : ℤ) ^ (P.natDegree - j) ∣ P.coeff j ^ 2 := by
  rw [isSupersingular_iff_forall_ordProj_pow_dvd_coeff_sq, hq.minFac_pow_factorization_eq]

/-- For a prime power `q`, a monic polynomial is supersingular exactly when `z ^ 2 / q` is an
algebraic integer for every complex root `z`. -/
theorem isSupersingular_iff_forall_isIntegral {q : ℕ} (hq : IsPrimePow q) {P : ℤ[X]}
    (hP : P.Monic) :
    IsSupersingular q P ↔ ∀ z ∈ P.aroots ℂ, IsIntegral ℤ (z ^ 2 / q) := by
  rw [isSupersingular_iff_forall_pow_dvd_coeff_sq hq,
    hP.forall_pow_dvd_coeff_sq_iff_forall_isIntegral (K := ℂ) (Nat.cast_ne_zero.mpr hq.ne_zero)]
  simp

/-- A divisor in `ℤ[X]` of a monic supersingular polynomial is supersingular. -/
theorem IsSupersingular.of_dvd {q : ℕ} {P Q : ℤ[X]} (h : IsSupersingular q P) (hP : P.Monic)
    (hQP : Q ∣ P) : IsSupersingular q Q := by
  -- `Q` or `-Q` is monic, so it is enough to treat monic divisors.
  wlog hQ : Q.Monic generalizing Q
  · rcases Int.isUnit_iff.mp (hP.isUnit_leadingCoeff_of_dvd hQP) with h1 | h1
    · exact absurd h1 hQ
    · exact isSupersingular_neg.mp
        (this (neg_dvd.mpr hQP) (by rw [Monic, leadingCoeff_neg, h1, neg_neg]))
  have hq : ((ordProj[q.minFac] q : ℕ) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_pos (Nat.minFac_pos q) _).ne'
  rw [isSupersingular_iff_forall_ordProj_pow_dvd_coeff_sq] at h ⊢
  rw [hP.forall_pow_dvd_coeff_sq_iff_forall_isIntegral (K := ℂ) hq] at h
  refine (hQ.forall_pow_dvd_coeff_sq_iff_forall_isIntegral (K := ℂ) hq).mpr fun z hz => h z ?_
  rw [aroots_def] at hz ⊢
  exact Multiset.mem_of_le (roots.le_of_dvd (hP.map _).ne_zero (Polynomial.map_dvd _ hQP)) hz

/-- For a Weil `q`-polynomial and a root `z`, the angle `arg z / π` is rational exactly when
`z ^ (2 * m) = q ^ m` for some positive `m`. -/
theorem IsWeilPolynomial.exists_arg_div_pi_eq_ratCast_iff {q : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) {z : ℂ} (hz : z ∈ P.aroots ℂ) :
    (∃ r : ℚ, arg z / Real.pi = r) ↔ ∃ m : ℕ, 0 < m ∧ z ^ (2 * m) = (q : ℂ) ^ m := by
  have h (m : ℕ) : (‖z‖ : ℂ) ^ (2 * m) = (q : ℂ) ^ m := by
    rw [pow_mul, hP.norm_eq_of_mem_aroots hz, ← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q),
      ofReal_natCast]
  simp only [Complex.exists_arg_div_pi_eq_ratCast_iff, h]

/-- The angle rank of `P` is zero exactly when `arg z / π` is rational for every
complex root `z`, including those below the real axis. -/
theorem angleRank_eq_zero_iff_forall_aroots {P : ℤ[X]} :
    angleRank P = 0 ↔ ∀ z ∈ P.aroots ℂ, ∃ r : ℚ, arg z / Real.pi = r := by
  rw [angleRank_eq_zero_iff_forall_eq_ratCast]
  constructor
  · intro h z hz
    have hle : Submodule.span ℚ (insert (1 : ℝ) {θ | θ ∈ frobeniusAngles P}) ≤ ℚ ∙ (1 : ℝ) := by
      refine Submodule.span_le.mpr (Set.insert_subset_iff.mpr
        ⟨Submodule.mem_span_singleton_self _, fun θ hθ => ?_⟩)
      obtain ⟨r, rfl⟩ := h θ hθ
      exact Submodule.mem_span_singleton.mpr ⟨r, Rat.smul_one_eq_cast ℝ r⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      (hle (arg_div_pi_mem_span_frobeniusAngles hz))
    exact ⟨r, by rw [← hr, Rat.smul_one_eq_cast]⟩
  · intro h θ hθ
    obtain ⟨z, hz, -, rfl⟩ := mem_frobeniusAngles.mp hθ
    exact h z hz

/-- A Weil `q`-polynomial has angle rank zero exactly when there is one positive `m` with
`z ^ (2 * m) = q ^ m` for all its complex roots `z`. -/
theorem IsWeilPolynomial.angleRank_eq_zero_iff_exists_pow_eq {q : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) :
    angleRank P = 0 ↔ ∃ m : ℕ, 0 < m ∧ ∀ z ∈ P.aroots ℂ, z ^ (2 * m) = (q : ℂ) ^ m := by
  rw [angleRank_eq_zero_iff_forall_aroots]
  constructor
  · intro h
    have h' : ∀ z, ∃ m : ℕ, 0 < m ∧ (z ∈ P.aroots ℂ → z ^ (2 * m) = (q : ℂ) ^ m) := fun z => by
      by_cases hz : z ∈ P.aroots ℂ
      · obtain ⟨m, hm, hzm⟩ := (hP.exists_arg_div_pi_eq_ratCast_iff hz).mp (h z hz)
        exact ⟨m, hm, fun _ => hzm⟩
      · exact ⟨1, one_pos, fun h => absurd h hz⟩
    choose m hm hpow using h'
    refine ⟨∏ z ∈ (P.aroots ℂ).toFinset, m z, Finset.prod_pos fun z _ => hm z, fun z hz => ?_⟩
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m (Multiset.mem_toFinset.mpr hz)
    rw [hk, ← mul_assoc, pow_mul, hpow z hz, ← pow_mul]
  · rintro ⟨m, hm, h⟩ z hz
    exact (hP.exists_arg_div_pi_eq_ratCast_iff hz).mpr ⟨m, hm, h z hz⟩

/-- **Kronecker's theorem** for a root `z` of a Weil `q`-polynomial: if `z ^ 2 / q` is an
algebraic integer, then `z ^ (2 * m) = q ^ m` for some positive `m`. -/
theorem IsWeilPolynomial.exists_pow_eq_of_isIntegral {q : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) {z : ℂ} (hz : z ∈ P.aroots ℂ)
    (hint : IsIntegral ℤ (z ^ 2 / q)) : ∃ m : ℕ, 0 < m ∧ z ^ (2 * m) = (q : ℂ) ^ m := by
  rcases eq_or_ne q 0 with rfl | hq
  · have hz0 : z = 0 := by simpa using hP.norm_eq_of_mem_aroots hz
    exact ⟨1, one_pos, by simp [hz0]⟩
  have hzQ : IsIntegral ℚ z := (hP.isIntegral_of_mem_aroots hz).tower_top
  have := adjoin.finiteDimensional hzQ
  have : NumberField ℚ⟮z⟯ := ⟨⟩
  set g := AdjoinSimple.gen ℚ z
  have hg : algebraMap ℚ⟮z⟯ ℂ g = z := AdjoinSimple.algebraMap_gen ℚ z
  have hx : IsIntegral ℤ (g ^ 2 / (q : ℚ⟮z⟯)) := by
    rw [← isIntegral_algebraMap_iff (B := ℂ), map_div₀, map_pow, hg,
      map_natCast]
    exact hint
  have hnorm (φ : ℚ⟮z⟯ →+* ℂ) : ‖φ (g ^ 2 / (q : ℚ⟮z⟯))‖ = 1 := by
    have hroot : φ g ∈ P.aroots ℂ := by
      have hg0 : aeval g P = 0 := (algebraMap ℚ⟮z⟯ ℂ).injective (by
        rw [map_zero, ← aeval_algebraMap_apply, hg]
        exact (mem_aroots.mp hz).2)
      refine mem_aroots.mpr ⟨hP.monic.ne_zero, ?_⟩
      rw [← φ.toIntAlgHom_apply, aeval_algHom_apply, hg0, map_zero]
    rw [map_div₀, map_pow, map_natCast, norm_div, norm_pow, hP.norm_eq_of_mem_aroots hroot,
      Real.sq_sqrt (Nat.cast_nonneg q), RCLike.norm_natCast,
      div_self (Nat.cast_ne_zero.mpr hq)]
  obtain ⟨m, hm, h1⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one ℚ⟮z⟯ ℂ hx hnorm
  refine ⟨m, hm, ?_⟩
  have h2 := congrArg (algebraMap ℚ⟮z⟯ ℂ) h1
  rw [map_pow, map_one, map_div₀, map_pow, hg, map_natCast, div_pow, ← pow_mul] at h2
  exact (div_eq_one_iff_eq (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq))).mp h2

/-- A Weil `q`-polynomial has angle rank zero exactly when `z ^ 2 / q` is an algebraic
integer for every complex root `z`. -/
theorem IsWeilPolynomial.angleRank_eq_zero_iff_forall_isIntegral {q : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) :
    angleRank P = 0 ↔ ∀ z ∈ P.aroots ℂ, IsIntegral ℤ (z ^ 2 / q) := by
  constructor
  · intro h z hz
    obtain ⟨m, hm, hpow⟩ := hP.angleRank_eq_zero_iff_exists_pow_eq.mp h
    rcases eq_or_ne q 0 with rfl | hq
    · simpa using isIntegral_zero
    have h1 : (z ^ 2 / q) ^ m = 1 := by
      rw [div_pow, ← pow_mul, hpow z hz, div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq))]
    exact IsIntegral.of_pow hm (h1 ▸ isIntegral_one)
  · intro h
    refine angleRank_eq_zero_iff_forall_aroots.mpr fun z hz => ?_
    exact (hP.exists_arg_div_pi_eq_ratCast_iff hz).mpr
      (hP.exists_pow_eq_of_isIntegral hz (h z hz))

/-- A Weil `q`-polynomial `∑ cⱼ Xʲ` of degree `n` has angle rank zero exactly when
`q ^ (n - j) ∣ cⱼ ^ 2` for all `j`. No assumption on `q` is needed. -/
theorem IsWeilPolynomial.angleRank_eq_zero_iff_forall_pow_dvd_coeff_sq {q : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) :
    angleRank P = 0 ↔ ∀ j, (q : ℤ) ^ (P.natDegree - j) ∣ P.coeff j ^ 2 := by
  rcases eq_or_ne q 0 with rfl | hq
  · refine iff_of_true (hP.angleRank_eq_zero_iff_exists_pow_eq.mpr ⟨1, one_pos, fun z hz => ?_⟩)
      fun j => ?_
    · have hz0 : z = 0 := by simpa using hP.norm_eq_of_mem_aroots hz
      simp [hz0]
    · obtain ⟨n, rfl⟩ := isWeilPolynomial_zero_iff_exists_eq_X_pow.mp hP
      rcases lt_trichotomy j n with h | rfl | h
      · simp [coeff_X_pow, h.ne]
      · simp
      · simp [Nat.sub_eq_zero_of_le h.le]
  rw [hP.angleRank_eq_zero_iff_forall_isIntegral,
    hP.monic.forall_pow_dvd_coeff_sq_iff_forall_isIntegral (K := ℂ) (Nat.cast_ne_zero.mpr hq)]
  simp

/-- For a prime power `q`, a Weil `q`-polynomial has angle rank zero exactly when it is
supersingular. -/
theorem IsWeilPolynomial.angleRank_eq_zero_iff {q : ℕ} {P : ℤ[X]} (hP : IsWeilPolynomial q P)
    (hq : IsPrimePow q) : angleRank P = 0 ↔ IsSupersingular q P := by
  rw [hP.angleRank_eq_zero_iff_forall_pow_dvd_coeff_sq,
    isSupersingular_iff_forall_pow_dvd_coeff_sq hq]

end TauCeti
