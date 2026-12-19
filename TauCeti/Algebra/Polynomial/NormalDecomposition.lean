/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
import TauCeti.NumberTheory.Computational.Phi.Expansion
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.RingDivision

/-!
# Normal decompositions of polynomials

A *normal decomposition* of a polynomial `f` with left degree `r` is `f = g ∘ h` with `g` and `h`
monic, `deg g = r` and `h(0) = 0`. Over a field, every decomposition `f = g ∘ h` of a nonzero
polynomial with `h` nonconstant can be normalized after division by the leading coefficient of `f`.

Over a commutative ring in which the natural number `r` is a unit, `f` has at most one normal
decomposition with left degree `r`. The reason is a congruence for the reversal `rev h`: if
`f = g ∘ h` is a normal decomposition and `s = deg h = deg f / r`, then `rev h` is the only
polynomial `k` of degree less than `s` with `k(0) = 1` and `k ^ r ≡ rev f` modulo `X ^ s`. Then `g`
is read off from the expansion of `f` in powers of `h`.

The hypothesis on `r` is needed: over the field with two elements, the polynomial `X ^ 4 + X ^ 2`
has the two normal decompositions `X ^ 2 ∘ (X ^ 2 + X)` and `(X ^ 2 + X) ∘ X ^ 2` with `r = 2`.

## Main definitions

* `Polynomial.IsNormalDecomposition f r g h`: `f = g ∘ h` with `g`, `h` monic, `deg g = r` and
  `h(0) = 0`.

## Main results

* `Polynomial.exists_isNormalDecomposition`: normalization over a field.
* `Polynomial.IsNormalDecomposition.natDegree_eq`: `deg f = r * deg h`.
* `Polynomial.IsNormalDecomposition.dvd_pow_sub_reverse_iff`: the characterization of `rev h`.
* `Polynomial.IsNormalDecomposition.unique`: uniqueness when `r` is a unit.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University Press,
  2013, Exercise 20.3 (i)–(iii), p. 581.

Adapted from B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>), file
`POLY/Composition/Decomposition.lean`.
-/

public section

open TauCeti.Computational (eq_comp_iff_phiExpansion_eq)

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R] {f g h : R[X]} {r : ℕ}

/-- `f = g ∘ h` is a **normal decomposition** of `f` with left degree `r`: the polynomials `g` and
`h` are monic, `deg g = r` and `h(0) = 0`. -/
def IsNormalDecomposition (f : R[X]) (r : ℕ) (g h : R[X]) : Prop :=
  g.Monic ∧ h.Monic ∧ g.natDegree = r ∧ h.coeff 0 = 0 ∧ f = g.comp h

theorem isNormalDecomposition_iff :
    IsNormalDecomposition f r g h ↔
      g.Monic ∧ h.Monic ∧ g.natDegree = r ∧ h.coeff 0 = 0 ∧ f = g.comp h :=
  Iff.rfl

namespace IsNormalDecomposition

/-- The left component of a normal decomposition is monic. -/
theorem monic_left (H : IsNormalDecomposition f r g h) : g.Monic :=
  H.1

/-- The right component of a normal decomposition is monic. -/
theorem monic_right (H : IsNormalDecomposition f r g h) : h.Monic :=
  H.2.1

/-- The left component of a normal decomposition has degree `r`. -/
theorem natDegree_left (H : IsNormalDecomposition f r g h) : g.natDegree = r :=
  H.2.2.1

/-- The right component of a normal decomposition vanishes at `0`. -/
theorem coeff_zero_right (H : IsNormalDecomposition f r g h) : h.coeff 0 = 0 :=
  H.2.2.2.1

/-- A normal decomposition of `f` is a decomposition of `f`. -/
theorem eq_comp (H : IsNormalDecomposition f r g h) : f = g.comp h :=
  H.2.2.2.2

/-- The right component of a normal decomposition over a nontrivial ring is not constant. -/
theorem natDegree_right_pos [Nontrivial R] (H : IsNormalDecomposition f r g h) :
    0 < h.natDegree := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  simpa [H.monic_right.natDegree_eq_zero.mp h0] using H.coeff_zero_right

/-- A polynomial with a normal decomposition is monic. -/
theorem monic (H : IsNormalDecomposition f r g h) : f.Monic := by
  nontriviality R
  rw [H.eq_comp]
  exact H.monic_left.comp H.monic_right H.natDegree_right_pos.ne'

/-- In a normal decomposition `f = g ∘ h` with left degree `r`, the degree of `f` is
`r * deg h`. -/
theorem natDegree_eq (H : IsNormalDecomposition f r g h) : f.natDegree = r * h.natDegree := by
  nontriviality R
  rw [H.eq_comp, natDegree_comp_eq_of_mul_ne_zero
    (by simp [H.monic_left.leadingCoeff, H.monic_right.leadingCoeff]), H.natDegree_left]

/-- The degree of the right component is determined by `f` and `r ≠ 0`. -/
theorem natDegree_div_eq (H : IsNormalDecomposition f r g h) (hr : r ≠ 0) :
    f.natDegree / r = h.natDegree := by
  rw [H.natDegree_eq, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hr)]

/-- The reversal of the right component has degree less than `deg h`, as `h(0) = 0`. -/
theorem natDegree_reverse_right_lt [Nontrivial R] (H : IsNormalDecomposition f r g h) :
    h.reverse.natDegree < h.natDegree := by
  have ht : h.natTrailingDegree ≠ 0 := by
    rw [Ne, natTrailingDegree_eq_zero, not_or, not_not]
    exact ⟨H.monic_right.ne_zero, H.coeff_zero_right⟩
  have := H.natDegree_right_pos
  rw [reverse_natDegree]
  omega

end IsNormalDecomposition

end Semiring

section CommRing

variable {R : Type*} [CommRing R] {f g h : R[X]} {r : ℕ}

namespace IsNormalDecomposition

/-- **The reversal congruence**: for a normal decomposition `f = g ∘ h` with left degree `r`, the
polynomials `(rev h) ^ r` and `rev f` are congruent modulo `X ^ (deg h)`. -/
theorem X_pow_dvd_reverse_pow_sub_reverse (H : IsNormalDecomposition f r g h) :
    X ^ h.natDegree ∣ h.reverse ^ r - f.reverse := by
  nontriviality R
  set s := h.natDegree
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- here `g = 1 = f`
    have hf : f = 1 := H.monic.natDegree_eq_zero.mp (by rw [H.natDegree_eq, zero_mul])
    rw [hf, pow_zero, ← C_1, reverse_C, sub_self]
    exact dvd_zero _
  -- `f - h ^ r` is the composite of `g - X ^ r`, of degree less than `r`, with `h`
  have hdeg : (h ^ r - f).natDegree ≤ (r - 1) * s := by
    have h1 : h ^ r - f = (X ^ r - g).comp h := by rw [sub_comp, X_pow_comp, ← H.eq_comp]
    have h2 : (X ^ r - g).natDegree ≤ r - 1 := by
      rcases eq_or_ne (X ^ r - g) 0 with h0 | h0
      · simp [h0]
      have hgr : (X ^ r : R[X]).degree = g.degree := by
        rw [degree_X_pow, degree_eq_natDegree H.monic_left.ne_zero, H.natDegree_left]
      have hlt := natDegree_lt_natDegree h0 (degree_sub_lt_left hgr (monic_X_pow r).ne_zero
        ((monic_X_pow r).leadingCoeff.trans H.monic_left.leadingCoeff.symm))
      rw [natDegree_X_pow] at hlt
      omega
    rw [h1]
    exact natDegree_comp_le.trans (Nat.mul_le_mul_right _ h2)
  have hrs : f.natDegree = (r - 1) * s + s := by
    rw [H.natDegree_eq, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
  rw [reverse, ← reflect_pow h le_rfl, reverse, H.natDegree_eq, ← reflect_sub, ← H.natDegree_eq,
    hrs, reflect_add_eq_mul_X_pow hdeg]
  exact dvd_mul_left _ _

/-- **Characterization of the reversed right component**: let `f = g ∘ h` be a normal decomposition
with left degree `r`, where `r` is a unit of `R`, and put `s = deg f / r`. A polynomial `k` of
degree less than `s` with `k(0) = 1` satisfies `k ^ r ≡ rev f` modulo `X ^ s` exactly when
`k = rev h`. -/
theorem dvd_pow_sub_reverse_iff (hr : IsUnit (r : R)) (H : IsNormalDecomposition f r g h)
    {k : R[X]} (hk : k.natDegree < f.natDegree / r) (hk₀ : k.coeff 0 = 1) :
    X ^ (f.natDegree / r) ∣ k ^ r - f.reverse ↔ k = h.reverse := by
  nontriviality R
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  rw [H.natDegree_div_eq hr0] at hk ⊢
  have hroot : X ^ h.natDegree ∣ k ^ r - h.reverse ^ r ↔ X ^ h.natDegree ∣ k - h.reverse := by
    have hk₁ : k.eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero, hk₀]
    have hh₁ : h.reverse.eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, H.monic_right.leadingCoeff]
    simpa using X_sub_C_pow_dvd_pow_sub_pow_iff (a := 0) h.natDegree hr (by simp [hk₁])
      (hk₁.trans hh₁.symm)
  rw [← sub_add_sub_cancel (k ^ r) (h.reverse ^ r),
    dvd_add_left H.X_pow_dvd_reverse_pow_sub_reverse, hroot, ← sub_eq_zero]
  refine ⟨fun hd ↦ ?_, fun h0 ↦ h0 ▸ dvd_zero _⟩
  -- `k - rev h` has degree less than `deg h`
  by_contra h0
  refine (monic_X_pow h.natDegree).not_dvd_of_natDegree_lt h0 ?_ hd
  rw [natDegree_X_pow]
  exact (natDegree_sub_le _ _).trans_lt (max_lt hk H.natDegree_reverse_right_lt)

/-- **Uniqueness of normal decompositions**: if `r` is a unit of `R`, then a polynomial has at most
one normal decomposition with left degree `r`. -/
theorem unique (hr : IsUnit (r : R)) {g' h' : R[X]} (H : IsNormalDecomposition f r g h)
    (H' : IsNormalDecomposition f r g' h') : g = g' ∧ h = h' := by
  nontriviality R
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  have hdeg : h.natDegree = h'.natDegree := by
    rw [← H.natDegree_div_eq hr0, H'.natDegree_div_eq hr0]
  have hrev : h'.reverse = h.reverse := by
    refine (H.dvd_pow_sub_reverse_iff hr ?_ ?_).mp ?_
    · rw [H'.natDegree_div_eq hr0]
      exact H'.natDegree_reverse_right_lt
    · rw [coeff_zero_reverse, H'.monic_right.leadingCoeff]
    · rw [H'.natDegree_div_eq hr0]
      exact H'.X_pow_dvd_reverse_pow_sub_reverse
  obtain rfl : h = h' := by
    rw [← reflect_reflect (p := h) (N := h.natDegree), ← reverse, ← hrev, reverse, hdeg,
      reflect_reflect]
  refine ⟨?_, rfl⟩
  have hd := (eq_comp_iff_phiExpansion_eq H.monic_right H.natDegree_right_pos f g).mp H.eq_comp
  have hd' := (eq_comp_iff_phiExpansion_eq H.monic_right H.natDegree_right_pos f g').mp H'.eq_comp
  ext i : 2
  exact C_injective ((hd i).symm.trans (hd' i))

end IsNormalDecomposition

end CommRing

section Field

/-- **Normalization of decompositions**: over a field, if `f = g ∘ h` is not zero and `h` is not
constant, then `f` divided by its leading coefficient has a normal decomposition with left degree
`deg g`. -/
theorem exists_isNormalDecomposition {F : Type*} [Field F] {f g h : F[X]} (hf0 : f ≠ 0)
    (hfgh : f = g.comp h) (hh : 1 ≤ h.natDegree) :
    ∃ g' h' : F[X], IsNormalDecomposition (C f.leadingCoeff⁻¹ * f) g.natDegree g' h' := by
  have ha : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hh)
  -- `h = l ∘ h'` with `h'` normalized, and `g ∘ l` is the left component up to a factor
  set h' := C h.leadingCoeff⁻¹ * (h - C (h.coeff 0)) with hh'
  set l := C h.leadingCoeff * X + C (h.coeff 0)
  have hlh : l.comp h' = h := by simp [l, hh', ← mul_assoc, ← C_mul, ha]
  have hl : l.natDegree = 1 := natDegree_linear ha
  have hm : h'.Monic := by
    refine monic_C_mul_of_mul_leadingCoeff_eq_one ?_
    rw [leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hh)),
      inv_mul_cancel₀ ha]
  have hfc : C f.leadingCoeff⁻¹ * f = (C f.leadingCoeff⁻¹ * g.comp l).comp h' := by
    rw [mul_comp, C_comp, comp_assoc, hlh, hfgh]
  have hd : h'.natDegree ≠ 0 := by
    rw [hh', natDegree_C_mul (inv_ne_zero ha), natDegree_sub_C]
    omega
  have hfm : (C f.leadingCoeff⁻¹ * f).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf0)]
  refine ⟨_, h', ?_, hm, ?_, by simp [hh'], hfc⟩
  · rwa [hfc, Monic, leadingCoeff_comp hd, hm.leadingCoeff, one_pow, mul_one] at hfm
  · rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hf0)), natDegree_comp, hl, mul_one]

end Field

end Polynomial
