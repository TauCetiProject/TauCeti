/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.Polynomial.Reverse
public import TauCeti.Algebra.Polynomial.AdicDigit
public import TauCeti.Algebra.Polynomial.Indecomposable
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.XPow.PowRoot

/-!
# Normal decompositions of polynomials

A decomposition `f = g ∘ h` is *normal* if `g` and `h` are monic and `h(0) = 0`. Over a field every
decomposition of a nonzero polynomial with nonconstant `h` becomes normal after a linear change of
variable between `g` and `h` and division of `f` by its leading coefficient.

Over an arbitrary commutative ring, a normal decomposition of `f` is determined by `r = deg g` as
soon as `r` is not a zero divisor. Indeed, if `s = deg h`, then the reversals satisfy
`rev(h) ^ r ≡ rev(f) mod X ^ s`, so `rev(h)` is the unique `r`-th root of `rev(f)` modulo `X ^ s`
with constant coefficient `1`, and `g` is read off from the digits of `f` with respect to `h`.
Some hypothesis on `r` is needed: over `𝔽₂`,
`X ^ 2 ∘ (X ^ 2 + X) = (X ^ 2 + X) ∘ X ^ 2`.

Over a domain in which `r` is nonzero, `Polynomial.eq_of_comp_eq_comp_of_monic` gives the
uniqueness of `h`.

## Main definitions

* `Polynomial.IsNormalDecomposition f r g h`: `f = g ∘ h` with `g` and `h` monic, `deg g = r` and
  `h(0) = 0`.

## Main results

* `Polynomial.exists_isNormalDecomposition`: decompositions over a field can be normalized.
* `Polynomial.IsNormalDecomposition.dvd_pow_sub_reverse_iff`: the reversal of `h` is the only
  `r`-th root of the reversal of `f` modulo `X ^ s`, for `r` not a zero divisor.
* `Polynomial.IsNormalDecomposition.unique`: uniqueness of normal decompositions, for `r`
  not a zero divisor.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013, Exercise 20.3 (i)–(iii), p. 581.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>, commit `41d413c`), file
  `POLY/Composition/Decomposition.lean`, is a prior formalization of normal decompositions and
  their uniqueness. The proofs here are independent of it.
-/

public section

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- `f = g ∘ h` is a **normal decomposition** with outer degree `r`: `g` and `h` are monic,
`g` has degree `r`, and `h(0) = 0`. -/
structure IsNormalDecomposition (f : R[X]) (r : ℕ) (g h : R[X]) : Prop where
  /-- The outer polynomial is monic. -/
  monic_left : g.Monic
  /-- The inner polynomial is monic. -/
  monic_right : h.Monic
  /-- The outer polynomial has degree `r`. -/
  natDegree_left : g.natDegree = r
  /-- The inner polynomial vanishes at `0`. -/
  coeff_zero_right : h.coeff 0 = 0
  /-- The polynomial is the composite. -/
  eq_comp : f = g.comp h

namespace IsNormalDecomposition

variable {f g h : R[X]} {r : ℕ}

/-- The inner polynomial of a normal decomposition is a normalized right component. -/
theorem mem_rightComponents (H : IsNormalDecomposition f r g h) : h ∈ rightComponents f :=
  mem_rightComponents_iff.2 ⟨H.monic_right, H.coeff_zero_right, g, H.eq_comp⟩

/-- The degree of `f` is the product of `r` and the degree of the inner polynomial. -/
theorem natDegree_eq (H : IsNormalDecomposition f r g h) : f.natDegree = r * h.natDegree := by
  rw [H.eq_comp, H.monic_right.natDegree_comp, H.natDegree_left]

/-- The degree of the inner polynomial is `deg f / r`. -/
theorem natDegree_div_eq (H : IsNormalDecomposition f r g h) (hr : 0 < r) :
    f.natDegree / r = h.natDegree := by
  rw [H.natDegree_eq, Nat.mul_div_cancel_left _ hr]

/-- Over a nontrivial ring the inner polynomial of a normal decomposition is not constant. -/
theorem natDegree_right_pos [Nontrivial R] (H : IsNormalDecomposition f r g h) :
    0 < h.natDegree := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  simpa [H.monic_right.natDegree_eq_zero.1 h0] using H.coeff_zero_right

/-- The reversal of the inner polynomial of a normal decomposition has smaller degree, because the
inner polynomial vanishes at `0`. -/
theorem natDegree_reverse_right_lt [Nontrivial R] (H : IsNormalDecomposition f r g h) :
    h.reverse.natDegree < h.natDegree := by
  rw [reverse_natDegree]
  exact Nat.sub_lt H.natDegree_right_pos <| Nat.pos_of_ne_zero <|
    natTrailingDegree_ne_zero.2 ⟨H.monic_right.ne_zero, H.coeff_zero_right⟩

/-- A polynomial with a normal decomposition is monic. -/
theorem monic (H : IsNormalDecomposition f r g h) : f.Monic := by
  nontriviality R
  rw [H.eq_comp]
  exact H.monic_left.comp H.monic_right H.natDegree_right_pos.ne'

end IsNormalDecomposition

end Semiring

/-- **Normalization**: over a field, if `f = g ∘ h` is nonzero and `h` is not constant, then `f`
divided by its leading coefficient has a normal decomposition whose outer polynomial has the degree
of `g`. -/
theorem exists_isNormalDecomposition {F : Type*} [Field F] {f g h : F[X]} (hf : f ≠ 0)
    (hfgh : f = g.comp h) (hh : 0 < h.natDegree) :
    ∃ g' h' : F[X], IsNormalDecomposition (C f.leadingCoeff⁻¹ * f) g.natDegree g' h' := by
  have hlc : f.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.2 hf)
  obtain ⟨l, hl, hmonic, hzero⟩ := exists_natDegree_eq_one_monic_comp hh.ne'
  obtain ⟨m, hm, -, hml⟩ := exists_comp_eq_X_of_natDegree_eq_one hl
  have hcomp : C f.leadingCoeff⁻¹ * f = (C f.leadingCoeff⁻¹ * g.comp m).comp (l.comp h) := by
    rw [mul_comp, C_comp, comp_assoc, ← comp_assoc m, hml, X_comp, ← hfgh]
  have hdeg : (l.comp h).natDegree ≠ 0 := by rw [natDegree_comp, hl, one_mul]; exact hh.ne'
  refine ⟨_, _, ?_, hmonic, ?_, hzero, hcomp⟩
  · rw [Monic, ← hmonic.leadingCoeff_comp hdeg, ← hcomp, leadingCoeff_mul, leadingCoeff_C,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hf)]
  · rw [natDegree_C_mul hlc, natDegree_comp, hm, mul_one]

namespace IsNormalDecomposition

section Ring

variable {R : Type*} [Ring R] {f g h : R[X]} {r : ℕ}

/-- The reversals of `f` and `h` in a normal decomposition `f = g ∘ h` with `deg g = r` satisfy
`rev(h) ^ r ≡ rev(f)` modulo `X ^ deg h`: the terms of `g` below the leading one contribute to
the coefficients of `f` only up to degree `deg f - deg h`. -/
theorem X_pow_dvd_reverse_pow_sub_reverse (H : IsNormalDecomposition f r g h) :
    X ^ h.natDegree ∣ h.reverse ^ r - f.reverse := by
  rw [X_pow_dvd_iff]
  intro d hd
  have hf : f = h ^ r + g.eraseLead.comp h := by
    conv_lhs => rw [H.eq_comp, ← g.eraseLead_add_C_mul_X_pow, H.monic_left.leadingCoeff,
      H.natDegree_left]
    simp [add_comm]
  rcases r.eq_zero_or_pos with rfl | hr
  · have hg : g = 1 := H.monic_left.natDegree_eq_zero.1 H.natDegree_left
    simp [H.eq_comp, hg, reverse_one]
  have hlow : (g.eraseLead.comp h).natDegree < r * h.natDegree - d := by
    have h₁ : (g.eraseLead.comp h).natDegree ≤ (r - 1) * h.natDegree :=
      natDegree_comp_le.trans (Nat.mul_le_mul_right _ (H.natDegree_left ▸ g.eraseLead_natDegree_le))
    have h₂ : r * h.natDegree = (r - 1) * h.natDegree + h.natDegree := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
    omega
  have hle : d ≤ r * h.natDegree := hd.le.trans (Nat.le_mul_of_pos_left _ hr)
  have hrev : h.reverse ^ r - f.reverse = reflect (r * h.natDegree) (h ^ r - f) := by
    rw [reflect_sub, reflect_pow h le_rfl, ← H.natDegree_eq, reverse, reverse]
  rw [hrev, coeff_reflect, revAt_le hle]
  simp [hf, coeff_eq_zero_of_natDegree_lt hlow]

end Ring

variable {R : Type*} [CommRing R] {f g h : R[X]} {r : ℕ}

/-- **The reversal congruence**: let `f = g ∘ h` be a normal decomposition whose outer degree `r` is
not a zero divisor, and let `s = deg f / r`. A polynomial `k` of degree less than `s` with
`k(0) = 1` satisfies `k ^ r ≡ rev(f) mod X ^ s` exactly when it is the reversal of `h`. -/
theorem dvd_pow_sub_reverse_iff (H : IsNormalDecomposition f r g h)
    (hr : (r : R) ∈ nonZeroDivisors R) {k : R[X]} (hk : k.natDegree < f.natDegree / r)
    (hk₀ : k.coeff 0 = 1) :
    X ^ (f.natDegree / r) ∣ k ^ r - f.reverse ↔ k = h.reverse := by
  nontriviality R
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero hr (by simp [h0])
  rw [H.natDegree_div_eq hr0] at hk ⊢
  refine ⟨fun hdvd ↦ ?_, fun hkh ↦ hkh ▸ H.X_pow_dvd_reverse_pow_sub_reverse⟩
  have hroot : X ^ h.natDegree ∣ k - h.reverse := by
    rw [← X_pow_dvd_pow_sub_pow_iff hr (by rw [hk₀]; exact one_mem _)
      (by rw [hk₀, coeff_zero_reverse, H.monic_right.leadingCoeff])]
    simpa using dvd_sub hdvd H.X_pow_dvd_reverse_pow_sub_reverse
  by_contra hne
  refine (monic_X_pow _).not_dvd_of_natDegree_lt (sub_ne_zero.2 hne) ?_ hroot
  rw [natDegree_X_pow]
  exact (natDegree_sub_le _ _).trans_lt (max_lt hk H.natDegree_reverse_right_lt)

/-- The coefficients of the outer polynomial of a normal decomposition are the digits of `f` with
respect to the inner polynomial. -/
theorem adicDigit_eq (H : IsNormalDecomposition f r g h) (i : ℕ) :
    adicDigit h f i = C (g.coeff i) := by
  nontriviality R
  exact (H.monic_right.eq_comp_iff_adicDigit_eq H.natDegree_right_pos f g).1 H.eq_comp i

/-- **Uniqueness of normal decompositions**: if `r` is not a zero divisor, a polynomial has at most
one normal decomposition with outer degree `r`. -/
theorem unique (hr : (r : R) ∈ nonZeroDivisors R) {g' h' : R[X]}
    (H : IsNormalDecomposition f r g h) (H' : IsNormalDecomposition f r g' h') :
    g = g' ∧ h = h' := by
  nontriviality R
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero hr (by simp [h0])
  have hs := H.natDegree_div_eq hr0
  have hdeg : h.natDegree = h'.natDegree := hs.symm.trans (H'.natDegree_div_eq hr0)
  have hrev : h.reverse = h'.reverse :=
    (H'.dvd_pow_sub_reverse_iff hr (hs ▸ H.natDegree_reverse_right_lt)
      (by rw [coeff_zero_reverse, H.monic_right.leadingCoeff])).1
      (hs ▸ H.X_pow_dvd_reverse_pow_sub_reverse)
  have hh : h = h' := by
    have := congrArg (reflect h.natDegree) hrev
    rwa [reverse, reflect_reflect, reverse, ← hdeg, reflect_reflect] at this
  subst hh
  refine ⟨?_, rfl⟩
  ext i
  exact C_injective (by rw [← H.adicDigit_eq, H'.adicDigit_eq])

end IsNormalDecomposition

end Polynomial
