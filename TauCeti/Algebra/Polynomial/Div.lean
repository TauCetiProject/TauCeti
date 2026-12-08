/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Divisibility of polynomials with invertible leading coefficient

Over an arbitrary semiring `R`, if a polynomial `p` with invertible leading coefficient divides a
polynomial `q` of degree at most `p.natDegree`, then `q` is a constant right multiple of `p`. In
particular, if `p` and `q` also agree at an index where `p` has a left-regular coefficient, then
`q = p` (`Polynomial.eq_of_dvd_of_natDegree_le_of_coeff_eq`).

Over a ring, division by a monic `Φ` of degree `k` sends polynomials of degree less than `k + N`
to quotients of degree less than `N`, and a polynomial that is a multiple of `Φ` modulo an element
`t` has remainder divisible by `t`.

## Main results

* `Polynomial.eq_of_dvd_of_natDegree_le_of_coeff_eq`: a polynomial `q` divisible by `p` with
  invertible leading coefficient, `q.natDegree ≤ p.natDegree`, and agreeing with `p` at a
  left-regular coefficient equals `p`.
* `Polynomial.degree_divByMonic_lt_of_degree_lt`: if `deg q < deg Φ + N` then `deg (q /ₘ Φ) < N`.
* `Polynomial.C_dvd_modByMonic_of_dvd_sub_mul`: if `q ≡ Φ a` modulo `t`, then `t` divides the
  remainder of `q` modulo `Φ`.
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

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- If `q ≡ Φ a` modulo `t`, the remainder of `q` modulo the monic `Φ` is divisible by `t`. -/
theorem C_dvd_modByMonic_of_dvd_sub_mul {q Φ a : R[X]} {t : R} (hΦ : Φ.Monic)
    (h : C t ∣ q - Φ * a) : C t ∣ q %ₘ Φ := by
  obtain ⟨s, hs⟩ := h
  have hq : q = t • s + Φ * a := by rw [smul_eq_C_mul, ← hs]; ring
  rw [hq, add_modByMonic, smul_modByMonic, (modByMonic_eq_zero_iff_dvd hΦ).mpr (dvd_mul_right _ _),
    add_zero, smul_eq_C_mul]
  exact dvd_mul_right _ _

end CommRing

end Polynomial
