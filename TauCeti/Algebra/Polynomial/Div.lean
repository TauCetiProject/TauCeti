/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Divisibility of polynomials with invertible leading coefficient

Over an arbitrary semiring `R`, if a polynomial `p` with invertible leading coefficient divides a
polynomial `q` of degree at most `p.natDegree`, then `q` is a constant right multiple of `p`. In
particular, if `p` and `q` also agree at an index where `p` has a left-regular coefficient, then
`q = p` (`Polynomial.eq_of_dvd_of_natDegree_le_of_coeff_eq`).

Over a ring, division by a monic `Φ` of degree `k` sends polynomials of degree less than `k + N`
to quotients of degree less than `N`, and a polynomial that is a multiple of `Φ` modulo an element
`t` has remainder divisible by `t`. If moreover that polynomial is monic, then `t` is a unit or `Φ`
has degree at most its degree. The quotient of `p` by `X - a` has the coefficients
`∑ₖ aᵏ p_{n + k + 1}` of synthetic division.

Over a commutative ring, a divisor `f` of a monic polynomial, for instance a monic `f`, can be
cancelled against constants that are not zero divisors: if `f` divides `c p`, it divides `p`. So if
the ideal `(f, g)` contains such a constant, `f` and `g` behave like coprime polynomials: `f * g`
divides every common multiple of `f` and `g`.

Over a ring, the remainder of `p` modulo `X ^ n` is its truncation below degree `n`: it keeps the
coefficients of `p` in degrees `< n` and has no others. Over a commutative ring this reads the
coefficients of an element of the truncated polynomial ring `R[X] ⧸ (X ^ n)` off any
representative, in degrees `< n`.

Over a commutative ring, `a` divides `p(a)` exactly when it divides the constant coefficient of
`p`, because `a` divides `p(a) - p(0)`.

## Main results

* `Polynomial.Monic.exists_leftInverse_mul`: multiplication by a monic polynomial commuting
  with constants has a coefficient-linear left inverse, also over noncommutative rings.
* `Polynomial.eq_of_dvd_of_natDegree_le_of_coeff_eq`: a polynomial `q` divisible by `p` with
  invertible leading coefficient, `q.natDegree ≤ p.natDegree`, and agreeing with `p` at a
  left-regular coefficient equals `p`.
* `Polynomial.degree_divByMonic_lt_of_degree_lt`: if `deg q < deg Φ + N` then `deg (q /ₘ Φ) < N`.
* `Polynomial.coeff_divByMonic_X_sub_C_eq_sum_range`: synthetic division by `X - a`, the
  coefficients of the quotient as sums over `k < deg p`.
* `Polynomial.C_dvd_modByMonic_of_dvd_sub_mul`: if `q ≡ Φ a` modulo `t`, then `t` divides the
  remainder of `q` modulo `Φ`.
* `Polynomial.C_dvd_divByMonic_sub_of_dvd_sub_mul`: if `q ≡ Φ a` modulo `t`, then the quotient of
  `q` by `Φ` is congruent to `a` modulo `t`.
* `Polynomial.Monic.isUnit_or_natDegree_le_of_C_dvd_sub_mul`: if a monic `f` satisfies `f ≡ Φ a`
  modulo `t` with `Φ` monic, then `t` is a unit or `deg Φ ≤ deg f`.
* `Polynomial.coeff_modByMonic_X_pow`, `Polynomial.coeff_modByMonic_X_pow_of_le`: the
  coefficients of the remainder of `p` modulo `X ^ n`.
* `Polynomial.dvd_eval_self_iff`: `a ∣ p(a)` if and only if `a ∣ p(0)`.
* `Polynomial.Monic.dvd_of_dvd_C_mul`: a divisor `f` of a monic polynomial dividing `c p`, for
  `c` not a zero divisor, divides `p`.
* `Polynomial.Monic.mul_dvd_of_C_mem_span_pair`: if `(f, g)` contains a constant that is not a
  zero divisor and `f` divides a monic polynomial, then `f * g` divides every common multiple of
  `f` and `g`.
* `Polynomial.natDegree_modByMonic_X_pow_sub_X_lt`: the remainder of `f` modulo `X ^ n - X` has
  degree below `n` for `1 < n`.
-/

public section

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- If a polynomial `p` with invertible leading coefficient divides `q`,
`q.natDegree ≤ p.natDegree`, and `p` and `q` share a left-regular coefficient
`q.coeff k = p.coeff k`, then `q = p`. -/
theorem eq_of_dvd_of_natDegree_le_of_coeff_eq {p q : R[X]}
    (hp : IsUnit p.leadingCoeff) (hdvd : p ∣ q) (hdeg : q.natDegree ≤ p.natDegree)
    {k : ℕ} (hpk : IsLeftRegular (p.coeff k)) (hk : q.coeff k = p.coeff k) :
    q = p := by
  obtain ⟨u, hu⟩ := hp
  have hp₁ : (p * C (↑u⁻¹ : R)).Monic :=
    monic_mul_C_of_leadingCoeff_mul_eq_one (hu ▸ u.mul_inv)
  have hdeg₁ : (p * C (↑u⁻¹ : R)).natDegree = p.natDegree :=
    natDegree_mul_C_eq_of_mul_eq_one u.inv_mul
  have hp_eq : p * C (↑u⁻¹ : R) * C (u : R) = p := by
    rw [mul_assoc, ← C_mul, u.inv_mul, C_1, mul_one]
  have hdvd₁ : p * C (↑u⁻¹ : R) ∣ q :=
    (dvd_mul_right _ (C (u : R))).trans (hp_eq.symm ▸ hdvd)
  have hq :=
    eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le hp₁ hdvd₁ (hdeg.trans_eq hdeg₁.symm)
  rw [mul_assoc, ← C_mul] at hq
  have hc : (↑u⁻¹ : R) * q.leadingCoeff = 1 :=
    hpk (by
      simpa only [coeff_mul_C, hk, mul_one] using congrArg (fun f : R[X] ↦ f.coeff k) hq.symm)
  simpa [hc] using hq

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- Multiplication by a monic polynomial commuting with constants has an `R`-linear left
inverse, even when `R` is noncommutative. -/
theorem Monic.exists_leftInverse_mul {p : R[X]} (hp : p.Monic)
    (hc : ∀ a : R, Commute p (C a)) :
    ∃ l : R[X] →ₗ[R] R[X], ∀ f : R[X], l (p * f) = f := by
  nontriviality R
  let l : R[X] →ₗ[R] R[X] :=
    { toFun := fun f => f /ₘ p
      map_add' := fun f g => (div_modByMonic_unique (f /ₘ p + g /ₘ p)
        (f %ₘ p + g %ₘ p) hp ⟨by
          rw [mul_add, add_add_add_comm, modByMonic_add_div, modByMonic_add_div],
          (degree_add_le _ _).trans_lt (max_lt
            (degree_modByMonic_lt f hp) (degree_modByMonic_lt g hp))⟩).1
      map_smul' := fun a f => (div_modByMonic_unique (a • (f /ₘ p))
        (a • (f %ₘ p)) hp ⟨by
          simp only [smul_eq_C_mul, (hc a).left_comm, ← mul_add, modByMonic_add_div],
          (degree_smul_le _ _).trans_lt (degree_modByMonic_lt f hp)⟩).1 }
  exact ⟨l, fun f => mul_divByMonic_cancel_left f hp⟩

/-- Dividing a polynomial of degree less than `deg Φ + N` by the monic `Φ` leaves a quotient of
degree less than `N`. -/
theorem degree_divByMonic_lt_of_degree_lt [Nontrivial R] {q Φ : R[X]} {N : ℕ} (hΦ : Φ.Monic)
    (hq : q.degree < (Φ.natDegree + N : ℕ)) : (q /ₘ Φ).degree < N := by
  by_cases h0 : q /ₘ Φ = 0
  · simp [h0]
  have hq0 : q ≠ 0 := fun h ↦ h0 (by simp [h])
  have h1 := (natDegree_lt_iff_degree_lt hq0).mpr hq
  have hle : Φ.natDegree ≤ q.natDegree := by
    by_contra hlt
    exact h0 ((divByMonic_eq_zero_iff hΦ).mpr (degree_lt_degree (by omega)))
  refine (natDegree_lt_iff_degree_lt h0).mp ?_
  rw [natDegree_divByMonic _ hΦ]
  omega

/-- **In degrees below `n`, the remainder of `p` modulo `X ^ n` has the coefficients of `p`.** -/
theorem coeff_modByMonic_X_pow (p : R[X]) {n k : ℕ} (hk : k < n) :
    (p %ₘ X ^ n).coeff k = p.coeff k := by
  conv_rhs => rw [← modByMonic_add_div p (X ^ n)]
  simp [coeff_X_pow_mul', show ¬n ≤ k by omega]

/-- **In degrees at least `n`, the remainder of `p` modulo `X ^ n` vanishes.** -/
theorem coeff_modByMonic_X_pow_of_le (p : R[X]) {n k : ℕ} (hk : n ≤ k) :
    (p %ₘ X ^ n).coeff k = 0 := by
  nontriviality R
  refine coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt p (monic_X_pow n)).trans_le ?_)
  rw [degree_X_pow]
  exact_mod_cast hk

/-- **Synthetic division by `X - a`.** The coefficient of `Xⁿ` in the quotient of `p` by `X - a`
is `∑ₖ aᵏ p_{n + k + 1}`, the sum over `k < deg p`. This is `Polynomial.coeff_divByMonic_X_sub_C`
with the summation index shifted to start at `0` and a range of summation that does not depend
on `n`. -/
theorem coeff_divByMonic_X_sub_C_eq_sum_range (p : R[X]) (a : R) (n : ℕ) :
    (p /ₘ (X - C a)).coeff n = ∑ k ∈ Finset.range p.natDegree, a ^ k * p.coeff (n + k + 1) := by
  rw [coeff_divByMonic_X_sub_C, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_add_right]
  -- The terms with `n + k + 1 > deg p` vanish.
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (Finset.sum_subset (Finset.range_subset_range.2 (Nat.sub_le _ _)) fun k _ hk ↦ ?_)
  · rw [Nat.add_sub_cancel_left, add_right_comm]
  · rw [Finset.mem_range, not_lt] at hk
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

/-- For `1 < n`, the remainder of `f` modulo `X ^ n - X` has degree below `n`. -/
theorem natDegree_modByMonic_X_pow_sub_X_lt (f : R[X]) {n : ℕ} (hn : 1 < n) :
    (f %ₘ (X ^ n - X)).natDegree < n := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [natDegree_of_subsingleton]
    omega
  have hm : (X ^ n - X : R[X]).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hn)
  have h1 : (X ^ n - X : R[X]) ≠ 1 := by
    intro h1
    have := natDegree_X_pow_sub_X (R := R) hn
    rw [h1, natDegree_one] at this
    omega
  simpa only [natDegree_X_pow_sub_X hn] using natDegree_modByMonic_lt f hm h1

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- **An element divides the value of `p` at itself exactly when it divides the constant
coefficient of `p`**, since `a ∣ p(a) - p(0)`. -/
theorem dvd_eval_self_iff {a : R} {p : R[X]} : a ∣ p.eval a ↔ a ∣ p.coeff 0 := by
  have h := sub_dvd_eval_sub a 0 p
  rw [sub_zero, ← coeff_zero_eq_eval_zero] at h
  exact dvd_iff_dvd_of_dvd_sub h

/-- If `q ≡ Φ a` modulo `t`, the remainder of `q` modulo the monic `Φ` is divisible by `t`. -/
theorem C_dvd_modByMonic_of_dvd_sub_mul {q Φ a : R[X]} {t : R} (hΦ : Φ.Monic)
    (h : C t ∣ q - Φ * a) : C t ∣ q %ₘ Φ := by
  obtain ⟨s, hs⟩ := h
  have hq : q = t • s + Φ * a := by rw [smul_eq_C_mul, ← hs]; ring
  rw [hq, add_modByMonic, smul_modByMonic, (modByMonic_eq_zero_iff_dvd hΦ).mpr (dvd_mul_right _ _),
    add_zero, smul_eq_C_mul]
  exact dvd_mul_right _ _

/-- If `q ≡ Φ a` modulo `t`, the quotient of `q` by the monic `Φ` is congruent to `a` modulo
`t`. -/
theorem C_dvd_divByMonic_sub_of_dvd_sub_mul {q Φ a : R[X]} {t : R} (hΦ : Φ.Monic)
    (h : C t ∣ q - Φ * a) : C t ∣ q /ₘ Φ - a := by
  obtain ⟨s, hs⟩ := h
  have hq : q = t • s + Φ * a := by rw [smul_eq_C_mul, ← hs]; ring
  rw [hq, add_divByMonic, smul_divByMonic, mul_divByMonic_cancel_left _ hΦ, add_sub_cancel_right,
    smul_eq_C_mul]
  exact dvd_mul_right _ _

/-- If a monic `f` is a multiple of a monic `Φ` modulo `t`, then either `t` is a unit or `Φ` has
degree at most that of `f`. -/
theorem Monic.isUnit_or_natDegree_le_of_C_dvd_sub_mul {f Φ a : R[X]} {t : R} (hf : f.Monic)
    (hΦ : Φ.Monic) (hfa : C t ∣ f - Φ * a) : IsUnit t ∨ Φ.natDegree ≤ f.natDegree := by
  by_cases ht : Ideal.span {t} = ⊤
  · exact .inl (Ideal.span_singleton_eq_top.mp ht)
  refine .inr ?_
  have : Nontrivial (R ⧸ Ideal.span {t}) := Ideal.Quotient.nontrivial_iff.mpr ht
  set φ := Ideal.Quotient.mk (Ideal.span {t})
  have hφt : φ t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t)
  have hmap : f.map φ = Φ.map φ * a.map φ := by
    obtain ⟨s, hs⟩ := hfa
    have h0 : (f - Φ * a).map φ = 0 := by rw [hs, Polynomial.map_mul, map_C, hφt, C_0, zero_mul]
    rwa [Polynomial.map_sub, Polynomial.map_mul, sub_eq_zero] at h0
  have ha : a.map φ ≠ 0 := fun h ↦ (hf.map φ).ne_zero (by rw [hmap, h, mul_zero])
  have := congrArg natDegree hmap
  rw [hf.natDegree_map, (hΦ.map φ).natDegree_mul' ha, hΦ.natDegree_map] at this
  omega

/-- A divisor `f` of a monic polynomial `F`, for instance `F` itself, cancels constants that are
not zero divisors: if `f` divides `C c * p`, then `f` divides `p`. -/
theorem Monic.dvd_of_dvd_C_mul {F f p : R[X]} (hF : F.Monic) (hf : f ∣ F) {c : R}
    (hc : IsLeftRegular c) (h : f ∣ C c * p) : f ∣ p := by
  -- Writing `F = f k`, the monic `F` divides `C c * (p * k)`, hence `p * k`, and the cofactor `k`
  -- cancels as it is not a zero divisor, since `F` is not.
  obtain ⟨k, rfl⟩ := hf
  have hpk : f * k ∣ C c * (p * k) := by
    rw [← mul_assoc]
    exact mul_dvd_mul_right h k
  rw [← modByMonic_eq_zero_iff_dvd hF, ← smul_eq_C_mul, smul_modByMonic] at hpk
  have := (modByMonic_eq_zero_iff_dvd hF).1
    (hc.isSMulRegular.polynomial (hpk.trans (smul_zero c).symm))
  rw [mul_comm f, mul_comm p] at this
  exact hF.isRegular.left.of_mul.dvd_cancel_left.1 this

/-- If `f` divides a monic polynomial `F` and the ideal `(f, g)` contains a constant `c` that is
not a zero divisor, then `f * g` divides every common multiple of `f` and `g`. -/
theorem Monic.mul_dvd_of_C_mem_span_pair {F f g x : R[X]} (hF : F.Monic) (hf : f ∣ F) {c : R}
    (hc : IsLeftRegular c) (hfg : C c ∈ Ideal.span {f, g}) (hfx : f ∣ x) (hgx : g ∣ x) :
    f * g ∣ x := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hfg
  obtain ⟨h, rfl⟩ := hgx
  rw [mul_comm g]
  refine mul_dvd_mul_right (hF.dvd_of_dvd_C_mul hf hc ?_) g
  rw [← hab, add_mul, mul_assoc b]
  exact dvd_add ((dvd_mul_left f a).mul_right h) (hfx.mul_left b)

end CommRing

end Polynomial
