/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.DuffinSchaeffer.Determinant.AffineUnits
import Mathlib.Tactic.Linarith

/-!
# Reduced numerator pairs of fixed determinant

Solutions to a fixed determinant equation are parametrized by one integer. In a complete
window for the first numerator, reduction of this parameter modulo the common divisor
is injective. The simultaneous-unit count therefore bounds the number of reduced pairs.

This is the fixed-determinant step of A. D. Pollington and R. C. Vaughan,
*The k-dimensional Duffin and Schaeffer conjecture*, Mathematika 37 (1990), pp. 195–196.
See the explicit CRT product in D. Koukoulopoulos, *Rational approximations of irrational
numbers*, proof of Lemma 3.3, p. 10 (https://arxiv.org/pdf/2109.11003#page=10).
-/

public section

namespace DuffinSchaeffer

private theorem affine_param {a b x y u v : ℤ} (hu : u ≠ 0) (huv : IsCoprime u v)
    (h : x * v - y * u = a * v - b * u) : ∃ t : ℤ, x = a + u * t ∧ y = b + v * t := by
  have he : (x - a) * v = u * (y - b) := by linarith
  obtain ⟨t, ht⟩ := huv.dvd_of_dvd_mul_right (show u ∣ (x - a) * v from ⟨y - b, he⟩)
  refine ⟨t, by linarith, ?_⟩
  rw [ht, mul_assoc] at he
  have := mul_left_cancel₀ hu he
  linarith

private theorem numerator_eq_of_label_eq {g u x y : ℕ} {a s t : ℤ}
    (hx : 1 ≤ x ∧ x ≤ g * u) (hy : 1 ≤ y ∧ y ≤ g * u)
    (hs : x = a + u * s) (ht : y = a + u * t) (he : (s : ZMod g) = t) : x = y := by
  have h := ((ZMod.intCast_eq_intCast_iff _ _ _).mp he).mul_left' (c := (u : ℤ))
  have hxy := h.add_left a
  rw [← hs, ← ht, mul_comm (u : ℤ), ← Nat.cast_mul] at hxy
  apply (Int.natCast_modEq_iff.mp hxy).eq_of_abs_lt
  rw [abs_lt]
  omega

/-- In a complete first-numerator window the CRT product bounds a fixed signed determinant
fibre of reduced numerator pairs, including when a prime divides both g and a slope. -/
theorem card_signed_det_fibre_le {g u v : ℕ} (huv : u.Coprime v)
    (s : Finset (ℕ × ℕ)) (d : ℤ) (hdet : ∀ x ∈ s, (x.1 : ℤ) * v - x.2 * u = d)
    (hwin : ∀ x ∈ s, 1 ≤ x.1 ∧ x.1 ≤ g * u)
    (hred : ∀ x ∈ s, x.1.Coprime (g * u) ∧ x.2.Coprime (g * v)) :
    s.card ≤ ∏ p : g.primeFactors,
      (p.val - (if (p.val : ℤ) ∣ (u : ℤ) * v * d then 1 else 2)) *
        p.val ^ (g.factorization p.val - 1) := by
  classical
  obtain hs | ⟨z, hz⟩ := s.eq_empty_or_nonempty
  · simp [hs]
  have hgu : 0 < g * u := (hwin z hz).1.trans (hwin z hz).2
  have hg : 0 < g := Nat.pos_of_ne_zero fun he ↦ by simp [he] at hgu
  have hu : 0 < u := Nat.pos_of_ne_zero fun he ↦ by simp [he] at hgu
  let : NeZero g := ⟨hg.ne'⟩
  have hUV := Nat.isCoprime_iff_coprime.mpr huv
  have hex (x : ℕ × ℕ) (hx : x ∈ s) := affine_param (by exact_mod_cast hu.ne') hUV
    ((hdet x hx).trans (hdet z hz).symm)
  let t (x : ℕ × ℕ) : ℤ := if hx : x ∈ s then (hex x hx).choose else 0
  have ht (x : ℕ × ℕ) (hx : x ∈ s) :
      (x.1 : ℤ) = z.1 + u * t x ∧ (x.2 : ℤ) = z.2 + v * t x := by
    simpa [t, hx] using (hex x hx).choose_spec
  have hau := ((hred z hz).1).coprime_dvd_right (dvd_mul_left u g)
  have hbv := ((hred z hz).2).coprime_dvd_right (dvd_mul_left v g)
  have HC := card_integer_affine_units g hUV
    (Nat.isCoprime_iff_coprime.mpr hau) (Nat.isCoprime_iff_coprime.mpr hbv)
  rw [hdet z hz] at HC
  rw [← HC]
  apply Finset.card_le_card_of_injOn (fun x ↦ (t x : ZMod g))
  · intro x hx
    obtain ⟨h₁, h₂⟩ := ht x hx
    have A := ZMod.isUnit_iff_coprime x.1 g |>.mpr
      ((hred x hx).1.coprime_dvd_right (dvd_mul_right g u))
    have B := ZMod.isUnit_iff_coprime x.2 g |>.mpr
      ((hred x hx).2.coprime_dvd_right (dvd_mul_right g v))
    have h₁' := congrArg (Int.cast : ℤ → ZMod g) h₁
    have h₂' := congrArg (Int.cast : ℤ → ZMod g) h₂
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul] at h₁' h₂' ⊢
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁' ▸ A, h₂' ▸ B⟩
  · intro x hx y hy he
    have H := numerator_eq_of_label_eq (hwin x hx) (hwin y hy) (ht x hx).1 (ht y hy).1 he
    apply Prod.ext H
    have Hd := (hdet x hx).trans (hdet y hy).symm
    rw [H] at Hd
    exact_mod_cast mul_right_cancel₀ (by exact_mod_cast hu.ne' : (u : ℤ) ≠ 0) (sub_right_inj.mp Hd)

end DuffinSchaeffer
