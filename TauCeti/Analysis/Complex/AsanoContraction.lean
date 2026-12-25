/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Asano contraction

A polynomial in the variables `z i`, `i ∈ s`, of degree at most one in each variable is a sum
`∑ A ⊆ s, c A * ∏ i ∈ A, z i`. The *Asano contraction* replaces a polynomial `a + b u + c v + d u v`
in two variables by `a + d z`. If the former has no zero with `‖u‖ < r₁` and `‖v‖ < r₂`, then the
latter has none with `‖z‖ < r₁ r₂`. Contracting one variable after another, the coefficientwise
product of two polynomials without zeros in open polydiscs has no zero in the polydisc whose radii
are the products of the radii. In particular, the polynomials without zeros in the open unit
polydisc are closed under coefficientwise multiplication. This reduces zero-free regions of
partition functions, whose coefficients are products over the interactions, to the polynomial of
one interaction, for instance the pair polynomial `1 + a u + a v + u v` of the Ising model.

## Main declarations

* `TauCeti.asano_contraction`: the contraction of two variables.
* `TauCeti.sum_powerset_mul_mul_prod_ne_zero`: the coefficientwise product of two polynomials
  without zeros in polydiscs.
* `TauCeti.sum_powerset_prod_mul_prod_ne_zero`: the coefficientwise product of a finite family of
  polynomials without zeros in the open unit polydisc.
* `TauCeti.one_add_mul_add_mul_add_mul_ne_zero`: for `-1 ≤ a ≤ 1`, the pair polynomial has no zero
  in the open unit bidisc.

## References

* J. L. Lebowitz, D. Ruelle, E. R. Speer, *Location of the Lee–Yang zeros and absence of phase
  transitions in some Ising spin systems*, J. Math. Phys. 53 (2012), Lemma 2.4, which allows
  arbitrary closed sets of excluded values in place of the complements of discs.
-/

public section

open Finset

namespace TauCeti

/-- **Asano contraction.** If `a + b u + c v + d u v` has no zero with `‖u‖ < r₁` and `‖v‖ < r₂`,
then `a + d z` has no zero with `‖z‖ < r₁ r₂`. -/
theorem asano_contraction {a b c d z : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (h : ∀ u v : ℂ, ‖u‖ < r₁ → ‖v‖ < r₂ → a + b * u + c * v + d * (u * v) ≠ 0)
    (hz : ‖z‖ < r₁ * r₂) : a + d * z ≠ 0 := by
  intro h0
  have hr : 0 < r₁ * r₂ := (norm_nonneg z).trans_lt hz
  have hr₁' : 0 < r₁ := hr₁.lt_of_ne (by rintro rfl; simp at hr)
  have hr₂' : 0 < r₂ := pos_of_mul_pos_right hr hr₁
  have ha : a ≠ 0 := by simpa using h 0 0 (by simpa using hr₁') (by simpa using hr₂')
  have hd : d ≠ 0 := by rintro rfl; simp [ha] at h0
  -- On the diagonal `u = r₁ t`, `v = r₂ t` the polynomial is `D t² + B t + a`. Its two roots lie
  -- outside the open unit disc and their product is `a / D`, so `‖D‖ ≤ ‖a‖`.
  set D : ℂ := d * (r₁ * r₂) with hD
  set B : ℂ := b * r₁ + c * r₂ with hB
  have hD0 : D ≠ 0 := by simp [hD, hd, hr₁'.ne', hr₂'.ne']
  have hroot (t : ℂ) (ht : D * (t * t) + B * t + a = 0) : 1 ≤ ‖t‖ := by
    by_contra! hlt
    refine h (r₁ * t) (r₂ * t) ?_ ?_ (by rw [← ht, hD, hB]; ring)
    · simpa [abs_of_pos hr₁'] using mul_lt_mul_of_pos_left hlt hr₁'
    · simpa [abs_of_pos hr₂'] using mul_lt_mul_of_pos_left hlt hr₂'
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (discrim D B a) two_pos
  obtain ⟨t, ht⟩ := exists_quadratic_eq_zero hD0 ⟨w, by rw [← hw, sq]⟩
  -- The second root is `-B / D - t`.
  have hprod : a = D * (t * (-B / D - t)) := by
    field_simp
    linear_combination ht
  have ht' : D * ((-B / D - t) * (-B / D - t)) + B * (-B / D - t) + a = 0 := by
    rw [← ht]
    field_simp
    ring
  have hDa : ‖D‖ ≤ ‖a‖ := by
    calc ‖D‖ ≤ ‖D‖ * (‖t‖ * ‖-B / D - t‖) := le_mul_of_one_le_right (norm_nonneg _)
          (one_le_mul_of_one_le_of_one_le (hroot t ht) (hroot _ ht'))
      _ = ‖a‖ := by rw [← norm_mul, ← norm_mul, ← hprod]
  have haz : ‖a‖ = ‖d‖ * ‖z‖ := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_mul]
  have hDn : ‖D‖ = ‖d‖ * (r₁ * r₂) := by simp [hD, abs_of_pos hr₁', abs_of_pos hr₂']
  rw [haz, hDn] at hDa
  exact hDa.not_gt (mul_lt_mul_of_pos_left hz (norm_pos_iff.mpr hd))

variable {ι κ : Type*} [DecidableEq ι]

/-- **Coefficientwise products of zero-free polynomials.** Suppose that the polynomials
`∑ A ⊆ s, c A * ∏ i ∈ A, z i` and `∑ A ⊆ s, d A * ∏ i ∈ A, z i` have no zeros in the open polydiscs
of radii `r₁ i` and `r₂ i`. Then `∑ A ⊆ s, c A * d A * ∏ i ∈ A, z i` has no zero in the open
polydisc of radii `r₁ i * r₂ i`. -/
theorem sum_powerset_mul_mul_prod_ne_zero {s : Finset ι} {r₁ r₂ : ι → ℝ}
    (hr₁ : ∀ i ∈ s, 0 ≤ r₁ i) {c d : Finset ι → ℂ}
    (hc : ∀ z : ι → ℂ, (∀ i ∈ s, ‖z i‖ < r₁ i) → ∑ A ∈ s.powerset, c A * ∏ i ∈ A, z i ≠ 0)
    (hd : ∀ z : ι → ℂ, (∀ i ∈ s, ‖z i‖ < r₂ i) → ∑ A ∈ s.powerset, d A * ∏ i ∈ A, z i ≠ 0)
    {z : ι → ℂ} (hz : ∀ i ∈ s, ‖z i‖ < r₁ i * r₂ i) :
    ∑ A ∈ s.powerset, c A * d A * ∏ i ∈ A, z i ≠ 0 := by
  induction s using Finset.induction_on generalizing c d with
  | empty => simpa using ⟨by simpa using hc 0, by simpa using hd 0⟩
  | insert a s ha ih =>
    -- Freezing the last variable at `u` gives a polynomial on `s` with coefficients
    -- `c A + u * c (insert a A)`.
    have key (e : Finset ι → ℂ) (u : ℂ) (w : ι → ℂ) (hw : w a = u) :
        ∑ A ∈ (insert a s).powerset, e A * ∏ i ∈ A, w i =
          ∑ A ∈ s.powerset, (e A + u * e (insert a A)) * ∏ i ∈ A, w i := by
      rw [sum_powerset_insert ha, ← sum_add_distrib]
      refine sum_congr rfl fun A hA ↦ ?_
      rw [prod_insert fun h ↦ ha (mem_powerset.mp hA h), hw]
      ring
    have hfreeze {e : Finset ι → ℂ} {r : ι → ℝ}
        (he : ∀ z : ι → ℂ, (∀ i ∈ insert a s, ‖z i‖ < r i) →
          ∑ A ∈ (insert a s).powerset, e A * ∏ i ∈ A, z i ≠ 0) {u : ℂ} (hu : ‖u‖ < r a)
        (w : ι → ℂ) (hw : ∀ i ∈ s, ‖w i‖ < r i) :
        ∑ A ∈ s.powerset, (e A + u * e (insert a A)) * ∏ i ∈ A, w i ≠ 0 := by
      have hne {i : ι} (hi : i ∈ s) : i ≠ a := fun h ↦ ha (h ▸ hi)
      have h := he (Function.update w a u) fun i hi ↦ by
        rcases mem_insert.mp hi with rfl | hi
        · simpa
        · simpa [Function.update_of_ne (hne hi)] using hw i hi
      rw [key e u _ (Function.update_self ..)] at h
      convert h using 4 with A hA i hi
      rw [Function.update_of_ne (hne (mem_powerset.mp hA hi))]
    rw [key (fun A ↦ c A * d A) _ z rfl]
    -- The four coefficients in `u` and `v` of the product polynomial on `s`.
    have h := asano_contraction (hr₁ a (mem_insert_self a s))
      (a := ∑ A ∈ s.powerset, c A * d A * ∏ i ∈ A, z i)
      (b := ∑ A ∈ s.powerset, c (insert a A) * d A * ∏ i ∈ A, z i)
      (c := ∑ A ∈ s.powerset, c A * d (insert a A) * ∏ i ∈ A, z i)
      (d := ∑ A ∈ s.powerset, c (insert a A) * d (insert a A) * ∏ i ∈ A, z i)
      (fun u v hu hv ↦ ?_) (hz a (mem_insert_self a s))
    · convert h using 1
      rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun A _ ↦ by ring
    · convert ih (fun i hi ↦ hr₁ i (mem_insert_of_mem hi)) (hfreeze hc hu) (hfreeze hd hv)
        (fun i hi ↦ hz i (mem_insert_of_mem hi)) using 1
      simp_rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun A _ ↦ by ring

/-- The coefficientwise product of a finite family of polynomials `∑ A ⊆ s, c k A * ∏ i ∈ A, z i`
without zeros in the open unit polydisc has no zero there. The empty product of coefficients gives
the polynomial `∏ i ∈ s, (1 + z i)`. -/
theorem sum_powerset_prod_mul_prod_ne_zero {s : Finset ι} (t : Finset κ) {c : κ → Finset ι → ℂ}
    (hc : ∀ k ∈ t, ∀ z : ι → ℂ, (∀ i ∈ s, ‖z i‖ < 1) →
      ∑ A ∈ s.powerset, c k A * ∏ i ∈ A, z i ≠ 0)
    {z : ι → ℂ} (hz : ∀ i ∈ s, ‖z i‖ < 1) :
    ∑ A ∈ s.powerset, (∏ k ∈ t, c k A) * ∏ i ∈ A, z i ≠ 0 := by
  classical
  induction t using Finset.induction_on generalizing z with
  | empty =>
    simp only [prod_empty, one_mul]
    rw [← prod_one_add]
    refine prod_ne_zero_iff.mpr fun i hi h ↦ (hz i hi).ne ?_
    rw [← neg_eq_of_add_eq_zero_right h, norm_neg, norm_one]
  | insert k t hk ih =>
    simp_rw [prod_insert hk]
    exact sum_powerset_mul_mul_prod_ne_zero (r₁ := 1) (r₂ := 1) (fun _ _ ↦ zero_le_one)
      (hc k (mem_insert_self k t)) (fun _ ↦ ih fun j hj ↦ hc j (mem_insert_of_mem hj))
      (by simpa using hz)

/-- **The pair polynomial of the Ising model.** For `-1 ≤ a ≤ 1`, the polynomial
`1 + a z₁ + a z₂ + z₁ z₂` has no zero in the open unit bidisc, because
`‖1 + a z₁‖² - ‖a + z₁‖² = (1 - a²) (1 - ‖z₁‖²) ≥ 0`. -/
theorem one_add_mul_add_mul_add_mul_ne_zero {a : ℝ} (ha : |a| ≤ 1) {z₁ z₂ : ℂ} (h₁ : ‖z₁‖ < 1)
    (h₂ : ‖z₂‖ < 1) : 1 + a * z₁ + a * z₂ + z₁ * z₂ ≠ 0 := by
  intro h
  have hle : ‖(a : ℂ) + z₁‖ ≤ ‖1 + a * z₁‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have ha2 : a ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one a).mpr ha
    have hz2 : z₁.re * z₁.re + z₁.im * z₁.im ≤ 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg _) h₁.le
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha2) (sub_nonneg.mpr hz2)]
  have heq : ‖1 + a * z₁‖ = ‖z₂‖ * ‖(a : ℂ) + z₁‖ := by
    rw [← norm_mul, ← norm_neg (z₂ * _)]
    congr 1
    linear_combination h
  have hpos : 0 < ‖1 + a * z₁‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have : ‖(a : ℂ) * z₁‖ = 1 := by
      rw [← neg_eq_of_add_eq_zero_right h0, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at this
    exact ((mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt h₁).ne this
  nlinarith [norm_nonneg z₂]

end TauCeti
