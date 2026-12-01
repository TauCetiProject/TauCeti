/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import TauCeti.NumberTheory.Pisot.Basic

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.FieldTheory.Minpoly.Inv
import TauCeti.FieldTheory.Minpoly.IsConjRoot

/-!
# Salem numbers

A *Salem number* is a real algebraic integer `τ > 1` all of whose other complex conjugates lie in
the closed unit disc, at least one of them on the unit circle: every complex root `z ≠ τ` of
`minpoly ℤ τ` satisfies `‖z‖ ≤ 1`, and some complex root has `‖z‖ = 1`. A conjugate on the circle
is what separates Salem numbers from Pisot numbers.

Salem's lemma describes the conjugates exactly. A conjugate `z` on the circle has `z⁻¹ = conj z`
as another conjugate, so the minimal polynomial is reciprocal and `τ⁻¹` is a conjugate of `τ`.
Since `τ` is the only conjugate outside the closed disc, `τ⁻¹` is the only one inside the open
disc, and all the others lie on the circle. They are not real, so they come in pairs `z, conj z`
and the degree of `τ` is even and at least `4`. In particular the reciprocal quadratic units such
as `(3 + √5) / 2` are not Salem numbers.

These conjugates are what make the Mahler measure of a Salem number equal to the number itself,
and what relate Salem numbers to the totally real algebraic integers `τ + τ⁻¹`: a root `z` of
`X² - y X + 1` with `y` real and `|y| ≤ 2` lies on the unit circle.

## Main definitions

* `TauCeti.IsSalem τ`: `τ` is a Salem number.

## Main results

* `TauCeti.norm_eq_one_of_sq_sub_mul_add_one_eq_zero`: the roots of `X² - y X + 1` lie on the unit
  circle when `y` is real with `|y| ≤ 2`.
* `TauCeti.IsSalem.of_monic`: a real root `τ > 1` of a monic integer polynomial, all of whose other
  complex roots lie in the closed unit disc, with a conjugate on the unit circle, is a Salem number.
* `TauCeti.IsSalem.not_isPisot`: a Salem number is not a Pisot number.
* `TauCeti.IsSalem.isConjRoot_inv`: a Salem number `τ` is conjugate to `τ⁻¹`.
* `TauCeti.IsSalem.reverse_minpoly`: the minimal polynomial of a Salem number is reciprocal,
  with the plus sign.
* `TauCeti.IsSalem.norm_eq_one`, `TauCeti.IsSalem.eq_inv_of_norm_lt_one`: the conjugates other
  than `τ` and `τ⁻¹` lie on the unit circle, and `τ⁻¹` is the only conjugate in the open disc.
* `TauCeti.IsSalem.im_ne_zero`: the conjugates on the unit circle are not real.
* `TauCeti.IsSalem.even_natDegree_minpoly`, `TauCeti.IsSalem.four_le_natDegree_minpoly`: a Salem
  number has even degree at least `4`.
* `TauCeti.isSalem_iff`: Salem's lemma, the characterisation of Salem numbers as the real
  algebraic integers `τ > 1` of degree at least `4`, conjugate to `τ⁻¹`, all of whose other
  conjugates lie on the unit circle.

## References

* C. Smyth, *Seventy years of Salem numbers*, Bull. Lond. Math. Soc. 47 (2015), §1 and Lemma 1.
* C. Smyth, *The Mahler measure of algebraic numbers: a survey* (2008), §§5.1, 8.1.
-/

public section

open Polynomial

namespace TauCeti

/-- The complex roots of `X² - y X + 1`, for real `y` with `|y| ≤ 2`, lie on the unit circle. -/
theorem norm_eq_one_of_sq_sub_mul_add_one_eq_zero {y : ℝ} (hy : |y| ≤ 2) {z : ℂ}
    (hz : z ^ 2 - y * z + 1 = 0) : ‖z‖ = 1 := by
  -- `2 z.re = y`, as `(2 z.re - y) ^ 2 = y ^ 2 - 4 ≤ 0` for a real root, and then
  -- `z.im ^ 2 = 1 - z.re ^ 2`.
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.zero_re, Complex.sub_im, Complex.add_im,
    Complex.mul_im, Complex.one_im, Complex.zero_im] at hre him
  have ha : 2 * z.re = y := by
    have h : z.im * (2 * z.re - y) = 0 := by linarith
    rcases mul_eq_zero.mp h with hb | h
    · rw [hb] at hre
      have h0 : (2 * z.re - y) ^ 2 = 0 := le_antisymm
        (by nlinarith [mul_nonneg (sub_nonneg.mpr hy₂) (neg_le_iff_add_nonneg.mp hy₁)])
        (sq_nonneg _)
      linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.mp h0]
    · linarith
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero, Complex.sq_norm, Complex.normSq_apply]
  nlinarith

/-- A real number `τ` is a *Salem number* if it is an algebraic integer, `1 < τ`, every other
complex conjugate of `τ`, that is, every complex root `z ≠ τ` of `minpoly ℤ τ`, satisfies
`‖z‖ ≤ 1`, and some complex conjugate of `τ` lies on the unit circle. -/
structure IsSalem (τ : ℝ) : Prop where
  /-- A Salem number is an algebraic integer. -/
  isIntegral : IsIntegral ℤ τ
  /-- A Salem number is greater than `1`. -/
  one_lt : 1 < τ
  /-- Every conjugate of a Salem number other than itself lies in the closed unit disc. -/
  norm_le_one ⦃z : ℂ⦄ : z ∈ (minpoly ℤ τ).aroots ℂ → z ≠ τ → ‖z‖ ≤ 1
  /-- Some conjugate of a Salem number lies on the unit circle. -/
  exists_norm_eq_one : ∃ z ∈ (minpoly ℤ τ).aroots ℂ, ‖z‖ = 1

/-- For real `τ > 1`, `τ⁻¹` lies in the open unit disc. -/
private theorem norm_inv_ofReal_lt_one {τ : ℝ} (h1 : 1 < τ) : ‖(τ : ℂ)⁻¹‖ < 1 := by
  rw [norm_inv, Complex.norm_of_nonneg (zero_le_one.trans h1.le)]
  exact inv_lt_one_of_one_lt₀ h1

/-- For real `τ > 1`, `τ` and `τ⁻¹` are distinct complex numbers. -/
private theorem ofReal_ne_inv {τ : ℝ} (h1 : 1 < τ) : (τ : ℂ) ≠ (τ : ℂ)⁻¹ := fun he ↦ by
  have := norm_inv_ofReal_lt_one h1
  rw [← he, Complex.norm_of_nonneg (zero_le_one.trans h1.le)] at this
  exact this.not_gt h1

/-- For real `τ > 1`, no point of the closed unit disc is `τ`. -/
private theorem ne_ofReal_of_norm_le_one {τ : ℝ} (h1 : 1 < τ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    z ≠ τ := by
  rintro rfl
  rw [Complex.norm_of_nonneg (zero_le_one.trans h1.le)] at hz
  exact hz.not_gt h1

/-- An algebraic integer `τ` is a complex root of its minimal polynomial. -/
private theorem ofReal_mem_aroots_minpoly {τ : ℝ} (hint : IsIntegral ℤ τ) :
    (τ : ℂ) ∈ (minpoly ℤ τ).aroots ℂ :=
  (isConjRoot_algebraMap_iff_mem_minpoly_aroots_of_isIntegrallyClosed (K := ℚ) hint).mp .refl

/-- An algebraic integer `τ` is the only rational complex root of its minimal polynomial. -/
private theorem eq_of_ratCast_mem_aroots_minpoly {τ : ℝ} (hint : IsIntegral ℤ τ) {r : ℚ}
    (hr : (r : ℂ) ∈ (minpoly ℤ τ).aroots ℂ) : τ = r := by
  simpa using eq_algebraMap_of_algebraMap_mem_minpoly_aroots (T := ℂ) (r := r) hint
    (by simpa using hr)

/-- A real root `τ` of a monic integer polynomial is an algebraic integer. -/
private theorem isIntegral_of_aeval_eq_zero {τ : ℝ} {P : ℤ[X]} (hP : P.Monic)
    (hτ : aeval τ P = 0) : IsIntegral ℤ τ :=
  ⟨P, hP, by rwa [← aeval_def]⟩

/-- The complex conjugates of a real root `τ` of a monic integer polynomial `P` are roots of `P`. -/
private theorem aroots_minpoly_le_of_aeval_eq_zero {τ : ℝ} {P : ℤ[X]} (hP : P.Monic)
    (hτ : aeval τ P = 0) : (minpoly ℤ τ).aroots ℂ ≤ P.aroots ℂ :=
  roots.le_of_dvd (hP.map _).ne_zero <|
    map_dvd _ (minpoly.isIntegrallyClosed_dvd (isIntegral_of_aeval_eq_zero hP hτ) hτ)

namespace IsSalem

variable {τ : ℝ}

/-- A real root `τ > 1` of a monic integer polynomial `P`, all of whose complex roots other than
`τ` lie in the closed unit disc, is a Salem number if some conjugate of `τ` lies on the unit
circle. The polynomial `P` need not be irreducible, and the bound only concerns the roots
different from `τ`. -/
theorem of_monic {P : ℤ[X]} (hP : P.Monic) (hτ : aeval τ P = 0) (h1 : 1 < τ)
    (hroots : ∀ z ∈ P.aroots ℂ, z ≠ τ → ‖z‖ ≤ 1)
    (hcirc : ∃ z ∈ (minpoly ℤ τ).aroots ℂ, ‖z‖ = 1) : IsSalem τ := by
  exact ⟨isIntegral_of_aeval_eq_zero hP hτ, h1, fun z hz hne ↦
    hroots z (Multiset.mem_of_le (aroots_minpoly_le_of_aeval_eq_zero hP hτ) hz) hne, hcirc⟩

private theorem ne_zero (h : IsSalem τ) : τ ≠ 0 :=
  (zero_lt_one.trans h.one_lt).ne'

/-- A Salem number is not a Pisot number: a conjugate on the unit circle is not in the open unit
disc. -/
theorem not_isPisot (h : IsSalem τ) : ¬IsPisot τ := by
  intro hp
  obtain ⟨z, hz, h1⟩ := h.exists_norm_eq_one
  exact (hp.norm_lt_one hz (ne_ofReal_of_norm_le_one h.one_lt h1.le)).ne h1

/-- A Salem number `τ` is conjugate to `τ⁻¹` over `ℚ`. -/
theorem isConjRoot_inv (h : IsSalem τ) : IsConjRoot ℚ τ τ⁻¹ := by
  -- Complex conjugation maps a conjugate `z` of `τ` on the unit circle to the conjugate
  -- `conj z = z⁻¹`, so `τ` and `τ⁻¹` are both conjugate to `z⁻¹`.
  obtain ⟨z, hz, h1⟩ := h.exists_norm_eq_one
  rw [← isConjRoot_algebraMap_iff_mem_minpoly_aroots_of_isIntegrallyClosed (K := ℚ)
    h.isIntegral, Complex.coe_algebraMap] at hz
  have hconj : IsConjRoot ℚ (τ : ℂ) z⁻¹ := by
    have := (isConjRoot_algHom_iff_of_injective
      (f := (Complex.conjAe.toAlgHom.restrictScalars ℚ : ℂ →ₐ[ℚ] ℂ))
      Complex.conjAe.injective).mpr hz
    simpa [Complex.inv_eq_conj h1] using this
  rw [← isConjRoot_algHom_iff_of_injective
    (f := (Complex.ofRealAm.restrictScalars ℚ : ℝ →ₐ[ℚ] ℂ)) Complex.ofReal_injective]
  simpa using hconj.trans hz.inv.symm

/-- The minimal polynomial `P` of a Salem number is reciprocal: `X ^ d P(1 / X) = P`, with the
plus sign. -/
theorem reverse_minpoly (h : IsSalem τ) : (minpoly ℤ τ).reverse = minpoly ℤ τ := by
  refine ((isConjRoot_inv_iff_reverse_minpoly_eq_or_eq_neg (K := ℚ) h.isIntegral
    h.ne_zero).mp h.isConjRoot_inv).resolve_right fun hneg ↦ h.one_lt.ne' ?_
  have hτ := minpoly.aeval ℤ τ
  rw [(TauCeti.minpoly.reverse_eq_neg_iff h.isIntegral two_ne_zero).mp hneg] at hτ
  simpa [sub_eq_zero] using hτ

/-- Every conjugate of a Salem number `τ` other than `τ` and `τ⁻¹` lies on the unit circle. -/
theorem norm_eq_one (h : IsSalem τ) {z : ℂ} (hz : z ∈ (minpoly ℤ τ).aroots ℂ) (hzτ : z ≠ τ)
    (hzτ' : z ≠ (τ : ℂ)⁻¹) : ‖z‖ = 1 := by
  refine (h.norm_le_one hz hzτ).antisymm (not_lt.mp fun hlt ↦ hzτ' ?_)
  have hz0 : z ≠ 0 := by
    rintro rfl
    have := eq_of_ratCast_mem_aroots_minpoly h.isIntegral (r := 0) (by simpa using hz)
    exact h.ne_zero (by simpa using this)
  -- `z⁻¹` is a conjugate outside the closed unit disc, so it is `τ`.
  have hinv := h.isConjRoot_inv.inv_mem_aroots_minpoly h.isIntegral hz
  by_contra hne
  have hle := h.norm_le_one hinv fun hτ ↦ hne (by rw [← hτ, inv_inv])
  rw [norm_inv] at hle
  exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr hlt |>.not_ge hle

/-- `τ⁻¹` is the only conjugate of a Salem number `τ` in the open unit disc. -/
theorem eq_inv_of_norm_lt_one (h : IsSalem τ) {z : ℂ} (hz : z ∈ (minpoly ℤ τ).aroots ℂ)
    (hz1 : ‖z‖ < 1) : z = (τ : ℂ)⁻¹ := by
  by_contra hne
  exact hz1.ne (h.norm_eq_one hz (ne_ofReal_of_norm_le_one h.one_lt hz1.le) hne)

/-- The conjugates of a Salem number on the unit circle are not real. -/
theorem im_ne_zero (h : IsSalem τ) {z : ℂ} (hz : z ∈ (minpoly ℤ τ).aroots ℂ) (hz1 : ‖z‖ = 1) :
    z.im ≠ 0 := by
  intro him
  have hre : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
  rw [hre, Complex.norm_real, Real.norm_eq_abs] at hz1
  rcases abs_eq (zero_le_one' ℝ) |>.mp hz1 with h1 | h1
  · have := eq_of_ratCast_mem_aroots_minpoly h.isIntegral (r := 1)
      (by rw [hre, h1] at hz; simpa using hz)
    exact h.one_lt.ne' (by simpa using this)
  · have := eq_of_ratCast_mem_aroots_minpoly h.isIntegral (r := -1)
      (by rw [hre, h1] at hz; simpa using hz)
    linarith [h.one_lt, show τ = -1 by simpa using this]

/-- A Salem number has even degree. -/
theorem even_natDegree_minpoly (h : IsSalem τ) : Even (minpoly ℤ τ).natDegree := by
  -- The minimal polynomial `P` satisfies `X ^ d P(1 / X) = P`, so `(-1) ^ d P(-1) = P(-1)`, and
  -- `P(-1) ≠ 0`.
  have hne : aeval (-1 : ℂ) (minpoly ℤ τ) ≠ 0 := fun h0 ↦ by
    have := eq_of_ratCast_mem_aroots_minpoly h.isIntegral (r := -1)
      (mem_aroots.mpr ⟨minpoly.ne_zero h.isIntegral, by simpa using h0⟩)
    linarith [h.one_lt, show τ = -1 by simpa using this]
  have key := (minpoly ℤ τ).eval₂_inv_reverse_mul_pow (algebraMap ℤ ℂ) (x := (-1 : ℂ))
    (by norm_num)
  rw [h.reverse_minpoly, inv_neg, inv_one, ← aeval_def] at key
  refine (neg_one_pow_eq_one_iff_even (by norm_num)).mp (mul_left_cancel₀ hne ?_)
  rw [key, mul_one]

/-- A Salem number has degree at least `4`. -/
theorem four_le_natDegree_minpoly (h : IsSalem τ) : 4 ≤ (minpoly ℤ τ).natDegree := by
  -- `τ`, `τ⁻¹` and a conjugate on the unit circle are three distinct conjugates, and the degree
  -- is even.
  obtain ⟨z, hz, h1⟩ := h.exists_norm_eq_one
  have hτ := ofReal_mem_aroots_minpoly h.isIntegral
  have hτ' := h.isConjRoot_inv.inv_mem_aroots_minpoly h.isIntegral hτ
  have h3 : 3 ≤ ((minpoly ℤ τ).aroots ℂ).card := by
    calc 3 = ({(τ : ℂ), (τ : ℂ)⁻¹, z} : Finset ℂ).card := by
          refine (Finset.card_eq_three.mpr ⟨_, _, _, ofReal_ne_inv h.one_lt,
            (ne_ofReal_of_norm_le_one h.one_lt h1.le).symm, ?_, rfl⟩).symm
          rintro rfl
          exact (norm_inv_ofReal_lt_one h.one_lt).ne h1
      _ ≤ ((minpoly ℤ τ).aroots ℂ).toFinset.card := Finset.card_le_card fun w hw ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> rw [Multiset.mem_toFinset] <;> assumption
      _ ≤ _ := Multiset.toFinset_card_le _
  have hdeg := card_roots_map_le_natDegree (f := algebraMap ℤ ℂ) (minpoly ℤ τ)
  obtain ⟨k, hk⟩ := h.even_natDegree_minpoly
  rw [aroots_def] at h3
  omega

end IsSalem

/-- **Salem's lemma.** A real number `τ` is a Salem number if and only if it is an algebraic
integer, `1 < τ`, its degree is at least `4`, it is conjugate to `τ⁻¹`, and every complex
conjugate of `τ` other than `τ` and `τ⁻¹` lies on the unit circle. -/
theorem isSalem_iff {τ : ℝ} :
    IsSalem τ ↔ IsIntegral ℤ τ ∧ 1 < τ ∧ 4 ≤ (minpoly ℤ τ).natDegree ∧ IsConjRoot ℚ τ τ⁻¹ ∧
      ∀ z ∈ (minpoly ℤ τ).aroots ℂ, z ≠ τ → z ≠ (τ : ℂ)⁻¹ → ‖z‖ = 1 := by
  refine ⟨fun h ↦ ⟨h.isIntegral, h.one_lt, h.four_le_natDegree_minpoly, h.isConjRoot_inv,
    fun z hz hzτ hzτ' ↦ h.norm_eq_one hz hzτ hzτ'⟩, fun ⟨hint, h1, h4, _, hcirc⟩ ↦ ?_⟩
  have hnodup := nodup_aroots_minpoly_of_isIntegrallyClosed (K := ℚ) (T := ℂ) hint
  refine ⟨hint, h1, fun z hz hzτ ↦ ?_, ?_⟩
  · by_cases hzτ' : z = (τ : ℂ)⁻¹
    · exact hzτ' ▸ (norm_inv_ofReal_lt_one h1).le
    · exact (hcirc z hz hzτ hzτ').le
  -- The degree is at least `4`, so some conjugate differs from `τ` and `τ⁻¹`.
  by_contra hne
  push Not at hne
  have hsub : ((minpoly ℤ τ).aroots ℂ).toFinset ⊆ {(τ : ℂ), (τ : ℂ)⁻¹} := fun z hz ↦ by
    rw [Multiset.mem_toFinset] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hc
    push Not at hc
    exact hne z hz (hcirc z hz hc.1 hc.2)
  have hcard := (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_aroots_eq_natDegree] at hcard
  exact absurd h4 (by omega)

/-! ### Examples -/

section Examples

open Real
open scoped goldenRatio

/-- `2` is not a Salem number: it is a Pisot number, with no conjugate on the unit circle. -/
example : ¬IsSalem 2 := fun h ↦ h.not_isPisot (isPisot_ofNat 2)

/-- The golden ratio is not a Salem number: it is a Pisot number. -/
example : ¬IsSalem φ := fun h ↦ h.not_isPisot isPisot_goldenRatio

/-- The reciprocal quadratic unit `(3 + √5) / 2` is not a Salem number: its degree is at most
`2`. -/
example : ¬IsSalem ((3 + √5) / 2) := by
  intro h
  have hP : (X ^ 2 - 3 * X + 1 : ℤ[X]).Monic := by monicity!
  have hroot : aeval ((3 + √5) / 2) (X ^ 2 - 3 * X + 1 : ℤ[X]) = 0 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
    linear_combination this / 4
  have hle := natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd h.isIntegral hroot) hP.ne_zero
  have h2 : (X ^ 2 - 3 * X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  linarith [h.four_le_natDegree_minpoly]

/-- `X ^ 4 - 3 X ^ 3 + 3 X ^ 2 - 3 X + 1` factors as `(X ^ 2 - y X + 1) (X ^ 2 - y' X + 1)` when
`y + y' = 3` and `y y' = 1`. -/
private theorem quartic_eq_mul {y y' : ℝ} (hs : y + y' = 3) (hp : y * y' = 1) (z : ℂ) :
    z ^ 4 - 3 * z ^ 3 + 3 * z ^ 2 - 3 * z + 1 = (z ^ 2 - y * z + 1) * (z ^ 2 - y' * z + 1) := by
  have hs' : (y : ℂ) + y' = 3 := by exact_mod_cast hs
  have hp' : (y : ℂ) * y' = 1 := by exact_mod_cast hp
  linear_combination (z ^ 3 + z) * hs' - z ^ 2 * hp'

/-- A root of `(X ^ 2 - φ ^ 2 X + 1) (X ^ 2 - ψ ^ 2 X + 1)` is a root `τ` of the first factor,
its inverse `τ⁻¹`, or a point of the unit circle. -/
private theorem eq_or_eq_inv_or_norm_eq_one {τ : ℝ} (hτ0 : τ ≠ 0) (hτinv : τ + τ⁻¹ = φ + 1)
    {z : ℂ} (hz : (z ^ 2 - (φ + 1 : ℝ) * z + 1) * (z ^ 2 - (ψ + 1 : ℝ) * z + 1) = 0) :
    z = τ ∨ z = (τ : ℂ)⁻¹ ∨ ‖z‖ = 1 := by
  rcases mul_eq_zero.mp hz with hz | hz
  · have hτinv' : (τ : ℂ) + (τ : ℂ)⁻¹ = (φ + 1 : ℝ) := by exact_mod_cast hτinv
    have hmul : (τ : ℂ) * (τ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hτ0)
    have : (z - τ) * (z - (τ : ℂ)⁻¹) = 0 := by linear_combination hz - z * hτinv' + hmul
    rcases mul_eq_zero.mp this with h | h
    · exact .inl (sub_eq_zero.mp h)
    · exact .inr (.inl (sub_eq_zero.mp h))
  · refine .inr (.inr (norm_eq_one_of_sq_sub_mul_add_one_eq_zero ?_ hz))
    rw [abs_le]
    constructor <;> linarith [neg_one_lt_goldenConj, goldenConj_neg]

/-- If the only complex conjugates of a real algebraic integer `τ > 1` are `τ` and `τ⁻¹`, then
`τ + τ⁻¹` is rational, as the sum of the conjugates is an integer. -/
private theorem exists_add_inv_eq_ratCast {τ : ℝ} (hint : IsIntegral ℤ τ) (h1 : 1 < τ)
    (h : ∀ z ∈ (minpoly ℤ τ).aroots ℂ, z = τ ∨ z = (τ : ℂ)⁻¹) : ∃ q : ℚ, τ + τ⁻¹ = q := by
  have hnodup := nodup_aroots_minpoly_of_isIntegrallyClosed (K := ℚ) (T := ℂ) hint
  have hτs := ofReal_mem_aroots_minpoly hint
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ((minpoly ℤ τ).aroots ℂ).sum = c := by
    refine ⟨-(minpoly ℤ τ).nextCoeff, ?_⟩
    have := (IsAlgClosed.splits ((minpoly ℤ τ).map (algebraMap ℤ ℂ)))
      |>.nextCoeff_eq_neg_sum_roots_of_monic ((minpoly.monic hint).map _)
    rw [nextCoeff_map (algebraMap ℤ ℂ).injective_int, eq_intCast] at this
    rw [aroots_def]
    push_cast
    linear_combination this
  have hne := ofReal_ne_inv h1
  by_cases hinv : (τ : ℂ)⁻¹ ∈ (minpoly ℤ τ).aroots ℂ
  · have hs : (minpoly ℤ τ).aroots ℂ = {(τ : ℂ), (τ : ℂ)⁻¹} := by
      refine (Multiset.Nodup.ext hnodup (by simp [hne])).mpr fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
      · rcases h a ha with rfl | rfl <;> simp
      · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
    rw [hs] at hc
    refine ⟨c, ?_⟩
    have : ((τ + τ⁻¹ : ℝ) : ℂ) = c := by simpa using hc
    exact_mod_cast this
  · have hs : (minpoly ℤ τ).aroots ℂ = {(τ : ℂ)} := by
      refine (Multiset.Nodup.ext hnodup (by simp)).mpr fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
      · rcases h a ha with rfl | rfl
        · simp
        · exact absurd ha hinv
      · rwa [Multiset.mem_singleton.mp ha]
    rw [hs, Multiset.sum_singleton] at hc
    have hτc : τ = c := by exact_mod_cast hc
    exact ⟨c + (c : ℚ)⁻¹, by rw [hτc]; push_cast; ring⟩

/-- A real root `τ > 1` of `X ^ 2 - φ ^ 2 X + 1`, where `φ ^ 2 = φ + 1 = (3 + √5) / 2`, is a Salem
number. It is a root of `X ^ 4 - 3 X ^ 3 + 3 X ^ 2 - 3 X + 1`, whose other roots are `τ⁻¹` and the
two roots of `X ^ 2 - ψ ^ 2 X + 1`, which lie on the unit circle as `0 < ψ ^ 2 = ψ + 1 < 2`. -/
private theorem isSalem_of_sq_sub_mul_add_one_eq_zero {τ : ℝ} (h1 : 1 < τ)
    (hτ : τ ^ 2 - (φ + 1) * τ + 1 = 0) : IsSalem τ := by
  have hs : (φ + 1) + (ψ + 1) = 3 := by linarith [goldenRatio_add_goldenConj]
  have hp : (φ + 1) * (ψ + 1) = 1 := by
    linear_combination goldenRatio_mul_goldenConj + goldenRatio_add_goldenConj
  have hτ0 : τ ≠ 0 := (zero_lt_one.trans h1).ne'
  have hτinv : τ + τ⁻¹ = φ + 1 := by
    have : τ * (τ + τ⁻¹ - (φ + 1)) = 0 := by
      linear_combination hτ + mul_inv_cancel₀ hτ0
    linarith [(mul_eq_zero.mp this).resolve_left hτ0]
  set P : ℤ[X] := X ^ 4 - 3 * X ^ 3 + 3 * X ^ 2 - 3 * X + 1 with hPdef
  have hP : P.Monic := by
    rw [hPdef]
    monicity!
  have hτP : aeval τ P = 0 := by
    simp only [P, map_add, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
    linear_combination (τ ^ 2 - (ψ + 1) * τ + 1) * hτ + (τ ^ 3 + τ) * hs - τ ^ 2 * hp
  -- Every complex root of `P` is `τ`, `τ⁻¹` or on the unit circle.
  have hrootsP : ∀ z ∈ P.aroots ℂ, z = τ ∨ z = (τ : ℂ)⁻¹ ∨ ‖z‖ = 1 := by
    intro z hz
    rw [mem_aroots] at hz
    refine eq_or_eq_inv_or_norm_eq_one hτ0 hτinv ?_
    rw [← quartic_eq_mul hs hp, ← hz.2]
    simp only [P, map_add, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
  refine IsSalem.of_monic hP hτP h1 (fun z hz hzτ ↦ ?_) ?_
  · rcases hrootsP z hz with h | h | h
    · exact absurd h hzτ
    · exact h ▸ (norm_inv_ofReal_lt_one h1).le
    · exact h.le
  -- Some conjugate lies on the circle, as otherwise `τ + τ⁻¹ = φ + 1` would be rational.
  by_contra hne
  push Not at hne
  obtain ⟨q, hq⟩ := exists_add_inv_eq_ratCast (isIntegral_of_aeval_eq_zero hP hτP) h1 fun z hz ↦
    (hrootsP z (Multiset.mem_of_le (aroots_minpoly_le_of_aeval_eq_zero hP hτP) hz)).imp_right
      (·.resolve_right (hne z hz))
  exact goldenRatio_irrational.ne_rat (q - 1) (by push_cast; linarith)

/-- The largest real root `τ = 2.1537…` of `X ^ 4 - 3 X ^ 3 + 3 X ^ 2 - 3 X + 1`, the root of
`X ^ 2 - φ ^ 2 X + 1` above `1`, is a Salem number. -/
example : IsSalem ((φ + 1 + √((φ + 1) ^ 2 - 4)) / 2) := by
  have hφ := one_lt_goldenRatio
  have hsq := Real.sq_sqrt (show 0 ≤ (φ + 1) ^ 2 - 4 by nlinarith)
  refine isSalem_of_sq_sub_mul_add_one_eq_zero ?_ (by linear_combination hsq / 4)
  linarith [Real.sqrt_nonneg ((φ + 1) ^ 2 - 4)]

end Examples

end TauCeti
