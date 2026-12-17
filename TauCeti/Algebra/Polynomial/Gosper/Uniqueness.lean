/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Gosper.Form
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Divisibility and uniqueness of Gosper–Petkovšek forms

In characteristic zero, the Gosper–Petkovšek form `(a, b, c)` of a rational function `q / p`
(`TauCeti.IsGosperPetkovsekForm`) has the least denominator `c` among all Gosper forms of `q / p`,
and it is unique.

## Main declarations

* `TauCeti.IsGosperForm.isCoprime`: in a Gosper form, `a` and `b` are coprime.
* `Polynomial.dvd_of_mul_comp_eq`: in characteristic zero, the `c` of a triple with
  `gcd(a, c) = gcd(b, c(X + 1)) = 1` divides the `c₁` of every triple `(a₁, b₁, c₁)` with
  shift-coprime `a₁`, `b₁` giving the same rational function.
* `TauCeti.IsGosperPetkovsekForm.unique`, `TauCeti.IsGosperPetkovsekForm.dvd_of_isGosperForm`:
  in characteristic zero the Gosper–Petkovšek form is unique, and its `c` divides the `c` of
  every Gosper form, so it has the least degree.

## Implementation notes

Shifts of polynomials appear in the statements as `f.comp (X + C r)` and `f.comp (X + 1)`. In the
proofs they are `Polynomial.taylor r f`, which is multiplicative and satisfies
`taylor r (taylor s f) = taylor (r + s) f`.

The divisibility `c ∣ c₁` follows Petkovšek–Wilf–Zeilberger. Writing `c = g d` and
`c₁ = g e` with `g = gcd(c, c₁)`, the coprimality hypotheses give `d ∣ d(X + 1) b₁` and
`d(X + 1) ∣ a₁ d`. Iterating, `d` divides `b₁(X) ⋯ b₁(X + m - 1) d(X + m)` and
`a₁(X - 1) ⋯ a₁(X - m) d(X - m)`; for large `m` the shifts `d(X ± m)` are coprime to `d`, which
needs characteristic zero, and the two products are coprime, so `d` is a unit.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996: Lemma 5.3.1, p. 84;
  Corollaries 5.3.1 and 5.3.2, p. 85.
-/

public section

open Finset

namespace Polynomial

variable {K : Type*} [Field K]

/-- If `d ∣ d(X + 1) · B`, then `d ∣ B(X) B(X + 1) ⋯ B(X + m - 1) · d(X + m)`. -/
private theorem dvd_prod_taylor_mul_of_dvd {d B : K[X]} (h : d ∣ taylor 1 d * B) (m : ℕ) :
    d ∣ (∏ i ∈ range m, taylor (i : K) B) * taylor (m : K) d := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := taylor_dvd_taylor h (m : K)
    rw [taylor_mul, taylor_taylor] at hm
    refine (ih.trans (mul_dvd_mul_left _ hm)).trans (dvd_of_eq ?_)
    rw [prod_range_succ]
    push_cast
    ring

/-- If `d(X + 1) ∣ A · d`, then `d ∣ A(X - 1) A(X - 2) ⋯ A(X - m) · d(X - m)`. -/
private theorem dvd_prod_taylor_neg_mul_of_dvd {d A : K[X]} (h : taylor 1 d ∣ A * d) (m : ℕ) :
    d ∣ (∏ i ∈ range m, taylor (-((i : K) + 1)) A) * taylor (-(m : K)) d := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := taylor_dvd_taylor h (-((m : K) + 1))
    rw [taylor_mul, taylor_taylor, show -((m : K) + 1) + 1 = -(m : K) by ring] at hm
    refine (ih.trans (mul_dvd_mul_left _ hm)).trans (dvd_of_eq ?_)
    rw [prod_range_succ]
    push_cast
    ring

/-- Petkovšek–Wilf–Zeilberger, Lemma 5.3.1: in characteristic zero, if
`(a / b) · (c(X + 1) / c) = (a₁ / b₁) · (c₁(X + 1) / c₁)` with denominators cleared, where `c ≠ 0`,
`gcd(a, c) = gcd(b, c(X + 1)) = 1` and `a₁` is coprime to every shift `b₁(X + h)`, `h ∈ ℕ`, then
`c ∣ c₁`. -/
theorem dvd_of_mul_comp_eq [CharZero K] {a b c a₁ b₁ c₁ : K[X]} (hc : c ≠ 0)
    (hac : IsCoprime a c) (hbc : IsCoprime b (c.comp (X + 1)))
    (hab₁ : ∀ h : ℕ, IsCoprime a₁ (b₁.comp (X + C (h : K))))
    (h : a * c.comp (X + 1) * b₁ * c₁ = a₁ * c₁.comp (X + 1) * b * c) : c ∣ c₁ := by
  rw [comp_X_add_one_eq_taylor] at hbc
  rw [comp_X_add_one_eq_taylor, comp_X_add_one_eq_taylor] at h
  simp only [← taylor_apply] at hab₁
  -- Write `c = g d` and `c₁ = g e` with `g = gcd(c, c₁)` and `gcd(d, e) = 1`; then `d` is a unit.
  classical
  obtain ⟨d, e, hcd, hce, hde⟩ := _root_.extract_gcd c c₁
  set g := gcd c c₁
  have hg : g ≠ 0 := fun hg ↦ hc (by rw [hcd, hg, zero_mul])
  have hd : d ≠ 0 := fun hd ↦ hc (by rw [hcd, hd, mul_zero])
  have hde' : IsCoprime d e :=
    isRelPrime_iff_isCoprime.1 (gcd_isUnit_iff_isRelPrime.1 hde)
  rw [hcd] at hac hbc
  rw [taylor_mul] at hbc
  have h' : a * taylor 1 d * b₁ * e = a₁ * taylor 1 e * b * d := by
    refine mul_left_cancel₀ (mul_ne_zero hg (fun h0 ↦ hg ((taylor_eq_zero 1 g).1 h0))) ?_
    rw [hcd, hce, taylor_mul, taylor_mul] at h
    linear_combination h
  -- `d ∣ d(X + 1) b₁` and `d(X + 1) ∣ a₁ d`.
  have h₁ : d ∣ taylor 1 d * b₁ := by
    refine hac.of_mul_right_right.symm.dvd_of_dvd_mul_left
      (hde'.dvd_of_dvd_mul_right ((dvd_mul_left d (a₁ * taylor 1 e * b)).trans (dvd_of_eq ?_)))
    linear_combination -h'
  have h₂ : taylor 1 d ∣ a₁ * d := by
    refine ((hde'.taylor 1).mul_right hbc.of_mul_right_right.symm).dvd_of_dvd_mul_right
      ((dvd_mul_left (taylor 1 d) (a * b₁ * e)).trans (dvd_of_eq ?_))
    linear_combination h'
  -- For large `m`, `d(X + m)` and `d(X - m)` are coprime to `d`.
  obtain ⟨m, hm⟩ : ∃ m : ℕ, IsCoprime d (taylor (m : K) d) := by
    obtain ⟨m, hm⟩ := (finite_setOf_not_isCoprime_comp_X_add_C hd hd).exists_notMem
    exact ⟨m, by simpa [taylor_apply] using hm⟩
  have hm' : IsCoprime d (taylor (-(m : K)) d) := by
    have hm' := (hm.taylor (-(m : K))).symm
    rwa [taylor_neg_taylor] at hm'
  have hP := hm.dvd_of_dvd_mul_right (dvd_prod_taylor_mul_of_dvd h₁ m)
  have hQ := hm'.dvd_of_dvd_mul_right (dvd_prod_taylor_neg_mul_of_dvd h₂ m)
  -- The two products are coprime since `a₁` and `b₁` are shift-coprime.
  have hPQ : IsCoprime (∏ i ∈ range m, taylor (i : K) b₁)
      (∏ j ∈ range m, taylor (-((j : K) + 1)) a₁) := by
    refine IsCoprime.prod_left fun i _ ↦ IsCoprime.prod_right fun j _ ↦ ?_
    have hij := (hab₁ (i + j + 1)).taylor (-((j : K) + 1))
    rw [taylor_taylor, show -((j : K) + 1) + ((i + j + 1 : ℕ) : K) = i by push_cast; ring] at hij
    exact hij.symm
  rw [hcd, hce]
  exact mul_dvd_mul_left g (hPQ.isUnit_of_dvd' hP hQ).dvd

end Polynomial

namespace TauCeti

open Polynomial

/-- In a Gosper form, `a` and `b` are coprime: this is the shift `h = 0`. -/
theorem IsGosperForm.isCoprime {R : Type*} [CommSemiring R] {p q a b c : R[X]}
    (h : IsGosperForm p q a b c) : IsCoprime a b := by
  simpa using (isGosperForm_iff.1 h).2.2 0

variable {K : Type*} [Field K]

/-- The identity of `Polynomial.dvd_of_mul_comp_eq` for two Gosper forms of the same rational
function. -/
private theorem mul_comp_eq_of_isGosperForm {p q a b c a₁ b₁ c₁ : K[X]} (hp : p ≠ 0)
    (h : IsGosperForm p q a b c) (h₁ : IsGosperForm p q a₁ b₁ c₁) :
    a * c.comp (X + 1) * b₁ * c₁ = a₁ * c₁.comp (X + 1) * b * c := by
  obtain ⟨hc, he, -⟩ := isGosperForm_iff.1 h
  obtain ⟨hc₁, he₁, -⟩ := isGosperForm_iff.1 h₁
  rcases eq_or_ne q 0 with rfl | hq
  · have ha : a = 0 := by
      simpa [hp, comp_X_add_one_eq_taylor, hc] using he.symm
    have ha₁ : a₁ = 0 := by
      simpa [hp, comp_X_add_one_eq_taylor, hc₁] using he₁.symm
    simp [ha, ha₁]
  refine mul_left_cancel₀ (mul_ne_zero hp hq) ?_
  linear_combination (p * a * c.comp (X + 1)) * he₁ - (p * a₁ * c₁.comp (X + 1)) * he

/-- The Gosper–Petkovšek form has the least denominator: its `c` divides the `c₁` of every Gosper
form of the same rational function `q / p`, `p ≠ 0` (Petkovšek–Wilf–Zeilberger,
Corollary 5.3.2). -/
theorem IsGosperPetkovsekForm.dvd_of_isGosperForm [CharZero K] {p q a b c a₁ b₁ c₁ : K[X]}
    (hp : p ≠ 0) (h : IsGosperPetkovsekForm p q a b c) (h' : IsGosperForm p q a₁ b₁ c₁) :
    c ∣ c₁ := by
  obtain ⟨hG, -, -, hac, hbc⟩ := isGosperPetkovsekForm_iff.1 h
  exact dvd_of_mul_comp_eq (isGosperForm_iff.1 hG).1 hac hbc (isGosperForm_iff.1 h').2.2
    (mul_comp_eq_of_isGosperForm hp hG h')

/-- In characteristic zero the Gosper–Petkovšek form of `q / p`, `p ≠ 0`, is unique
(Petkovšek–Wilf–Zeilberger, Corollary 5.3.1). -/
theorem IsGosperPetkovsekForm.unique [CharZero K] {p q a b c a' b' c' : K[X]} (hp : p ≠ 0)
    (h : IsGosperPetkovsekForm p q a b c) (h' : IsGosperPetkovsekForm p q a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨hG, hb, hcm, -, -⟩ := isGosperPetkovsekForm_iff.1 h
  obtain ⟨hG', hb', hcm', -, -⟩ := isGosperPetkovsekForm_iff.1 h'
  have hc : c = c' := eq_of_monic_of_associated hcm hcm'
    (associated_of_dvd_dvd (h.dvd_of_isGosperForm hp hG') (h'.dvd_of_isGosperForm hp hG))
  subst hc
  have hcc : c * c.comp (X + 1) ≠ 0 := by
    rw [comp_X_add_one_eq_taylor]
    exact mul_ne_zero hcm.ne_zero fun h0 ↦ hcm.ne_zero ((taylor_eq_zero 1 c).1 h0)
  have hab : a * b' = a' * b := by
    refine mul_right_cancel₀ hcc ?_
    linear_combination mul_comp_eq_of_isGosperForm hp hG hG'
  have hbb : b = b' := eq_of_monic_of_associated hb hb'
    (associated_of_dvd_dvd (hG.isCoprime.symm.dvd_of_dvd_mul_left ⟨a', by rw [hab, mul_comm]⟩)
      (hG'.isCoprime.symm.dvd_of_dvd_mul_left ⟨a, by rw [← hab, mul_comm]⟩))
  subst hbb
  exact ⟨mul_right_cancel₀ hb.ne_zero hab, rfl, rfl⟩

end TauCeti
