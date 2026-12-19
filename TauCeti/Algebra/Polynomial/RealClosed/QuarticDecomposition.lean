/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Polynomial.Eval.OneSided
import TauCeti.Algebra.Polynomial.RealClosed.SumTwoSquares

/-!
# The norm form `η² + q ξ²` and the quartic decomposition over a real closed field

Let `R` be an ordered real closed field. A polynomial `p ∈ R[X]` of degree at most two that is
nonnegative on `R` is either the square of a polynomial of degree at most one, or a positive
multiple of `1 + (σ (X - r))²` with `σ ≠ 0`.

For a polynomial `q` of degree at most two that is positive on `R`, every polynomial that is
nonnegative on `R` is a value `η² + q ξ²` of the norm form of `q` (Pfister–Scheiderer,
Proposition 1.1 (a), over `ℝ`). Such values are closed under multiplication, by
`(η² + q ξ²)(η′² + q ξ′²) = (η η′ + q ξ ξ′)² + q (η ξ′ - ξ η′)²`, so by the induction principle
`Polynomial.induction_of_forall_eval_nonneg` it suffices to treat the quadratics
`(X - u)² + v²`; after an affine change of variable these are psd quadratics in `Y`, and such a
quadratic minus a suitable nonnegative multiple of `1 + Y²` is the square of a linear polynomial.

The quartic decomposition is the univariate core of Pfister's proof that a nonnegative ternary
quartic with a nontrivial zero is a sum of three squares: if `p₂, p₄ ≥ 0` and `p₃² ≤ 4 p₂ p₄`
pointwise, with `deg p₂ ≤ 2`, then `l₁² + l₂² = p₂`, `2 (h₁ l₁ + h₂ l₂) = p₃` and
`ξ² + h₁² + h₂² = p₄` for polynomials `l₁, l₂, h₁, h₂, ξ`, so that
`p₂ z² + p₃ z + p₄ = ξ² + (h₁ + l₁ z)² + (h₂ + l₂ z)²`. If `p₂ = l²`, then `l` divides `p₃` and
`p₄ - (p₃ / 2l)²` is nonnegative, hence a sum of two squares. Otherwise `p₂ = l₁² + l₂²` is
irreducible with `l₂` a nonzero constant; writing `4 p₂ p₄ - p₃² = η² + p₂ ξ²` in the norm form,
`p₂` divides `η l₂ - p₃ l₁` after a choice of the sign of `η`, and the quotient gives `h₁, h₂`.

## Main results

* `Polynomial.eq_sq_or_eq_C_mul_one_add_sq_of_nonneg`: the nonnegative polynomials of degree at
  most two.
* `Polynomial.exists_eq_sq_add_mul_sq`: every nonnegative polynomial is `η² + q ξ²`, for `q`
  positive of degree at most two.
* `Polynomial.exists_quartic_decomposition`: the univariate core of the three-squares
  decomposition.

## References

* A. Pfister and C. Scheiderer, *An elementary proof of Hilbert's theorem on ternary quartics*,
  J. Algebra 371 (2012), 1–25 (arXiv:1009.3144v1), Proposition 1.1 (a), p. 5, and §§2.1–2.3,
  pp. 6–7.

The proofs are adapted from B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>,
`POLY/Positivity/NormForm.lean`.
-/

public section

namespace Polynomial

variable {R : Type*} [Field R] [IsRealClosed R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The scalar identity behind the quadratic case of the norm form: for `s, w, v` in an ordered
real closed field, `(s Y + w)² + v² = (m Y + n)² + t² (1 + Y²)` identically in `Y`. -/
private theorem exists_sq_eq_sq_add_sq_and_mul_eq (s w v : R) :
    ∃ m n t : R, s ^ 2 = m ^ 2 + t ^ 2 ∧ s * w = m * n ∧ w ^ 2 + v ^ 2 = n ^ 2 + t ^ 2 := by
  obtain ⟨d₀, hd₀⟩ := IsSquare.of_nonneg
    (by positivity : (0 : R) ≤ (s ^ 2 - w ^ 2 - v ^ 2) ^ 2 + (2 * s * w) ^ 2)
  -- With `d = √((s² - w² - v²)² + 4 s² w²)`: `m² = (s² - w² - v² + d) / 2`,
  -- `n² = (w² + v² - s² + d) / 2` and `t² = (s² + w² + v² - d) / 2`, so `m² n² = s² w²`.
  set d := |d₀|
  have hd : d ^ 2 = (s ^ 2 - w ^ 2 - v ^ 2) ^ 2 + (2 * s * w) ^ 2 := by rw [sq_abs, hd₀, sq]
  have hd0 : 0 ≤ d := abs_nonneg d₀
  obtain ⟨m, hm⟩ := IsSquare.of_nonneg (by nlinarith [sq_nonneg (2 * s * w)] :
    (0 : R) ≤ (s ^ 2 - w ^ 2 - v ^ 2 + d) / 2)
  obtain ⟨n, hn⟩ := IsSquare.of_nonneg (by nlinarith [sq_nonneg (2 * s * w)] :
    (0 : R) ≤ (w ^ 2 + v ^ 2 - s ^ 2 + d) / 2)
  obtain ⟨t, ht⟩ := IsSquare.of_nonneg (by nlinarith [sq_nonneg (s * v)] :
    (0 : R) ≤ (s ^ 2 + w ^ 2 + v ^ 2 - d) / 2)
  have hmn : (m * n) ^ 2 = (s * w) ^ 2 := by
    rw [mul_pow, sq, sq n, ← hm, ← hn]
    linear_combination hd / 4
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hmn with h | h
  · exact ⟨m, n, t, by linear_combination hm + ht, h.symm, by linear_combination hn + ht⟩
  · exact ⟨m, -n, t, by linear_combination hm + ht, by linear_combination h,
      by linear_combination hn + ht⟩

/-- **Nonnegative polynomials of degree at most two.** Over an ordered real closed field, a
polynomial of degree at most two that is nonnegative on `R` is the square of a polynomial
`C m * X + C n`, or a positive multiple of `1 + (C σ * (X - C r)) ^ 2` with `σ ≠ 0`. -/
theorem eq_sq_or_eq_C_mul_one_add_sq_of_nonneg {p : R[X]} (hdeg : p.natDegree ≤ 2)
    (hp : ∀ x, 0 ≤ p.eval x) :
    (∃ m n : R, p = (C m * X + C n) ^ 2) ∨
      ∃ α σ r : R, 0 < α ∧ σ ≠ 0 ∧ p = C α * (1 + (C σ * (X - C r)) ^ 2) := by
  have hq := eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le hdeg)
  set a := p.coeff 2
  set b := p.coeff 1
  set c := p.coeff 0
  have hev (x : R) : p.eval x = a * (x * x) + b * x + c := by
    rw [hq]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hdisc : b ^ 2 ≤ 4 * a * c := by
    have := discrim_le_zero fun x ↦ hev x ▸ hp x
    rw [discrim] at this
    linarith
  have hc : 0 ≤ c := by simpa [hev] using hp 0
  -- `C a * X ^ 2 + C b * X + C c` with `a = m², b = 2 m n, c = n²` is a square.
  have hsq (m n : R) (h₂ : m ^ 2 = a) (h₁ : 2 * m * n = b) (h₀ : n ^ 2 = c) :
      p = (C m * X + C n) ^ 2 := by
    rw [hq, ← h₂, ← h₁, ← h₀]
    simp only [map_pow, map_mul, map_ofNat]
    ring
  rcases eq_or_ne a 0 with ha | ha
  · obtain ⟨n, hn⟩ := IsSquare.of_nonneg hc
    have hb : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg b])
    exact .inl ⟨0, n, hsq 0 n (by rw [ha]; ring) (by rw [hb]; ring) (by rw [hn]; ring)⟩
  have hapos : 0 < a := by
    refine ha.lt_of_le' (not_lt.1 fun hneg ↦ ?_)
    nlinarith [hp 1, hp (-1), hev 1, hev (-1), sq_nonneg b]
  obtain ⟨m, hm⟩ := IsSquare.of_nonneg hapos.le
  have hm0 : m ≠ 0 := by rintro rfl; simp [hm] at ha
  rcases hdisc.eq_or_lt with hbac | hlt
  · refine .inl ⟨m, b / (2 * m), hsq _ _ (by rw [hm]; ring) (by field_simp) ?_⟩
    field_simp
    rw [hbac, hm]
    ring
  -- `p = α (1 + (a / α) (X - r)²)` with `α = (4 a c - b²) / (4 a) > 0` and `r = -b / (2 a)`.
  set α := (4 * a * c - b ^ 2) / (4 * a)
  have hα : 0 < α := div_pos (by linarith) (by positivity)
  obtain ⟨σ, hσ⟩ := IsSquare.of_nonneg (div_pos hapos hα).le
  have hσ0 : σ ≠ 0 := by rintro rfl; simp [div_eq_zero_iff, ha, hα.ne'] at hσ
  obtain ⟨r, hr⟩ : ∃ r : R, r = -b / (2 * a) := ⟨_, rfl⟩
  refine .inr ⟨α, σ, r, hα, hσ0, ?_⟩
  have e₂ : α * σ ^ 2 = a := by rw [sq, ← hσ]; field_simp
  have e₁ : -2 * (α * σ ^ 2) * r = b := by rw [e₂, hr]; field_simp
  have e₀ : α + α * σ ^ 2 * r ^ 2 = c := by rw [e₂, hr]; simp only [α]; field_simp; ring
  rw [hq, ← e₂, ← e₁, ← e₀]
  simp only [map_add, map_mul, map_pow, map_neg, map_ofNat]
  ring

/-- **Norm form.** Over an ordered real closed field, let `q` be a polynomial of degree at most
two that is positive on `R`. Every polynomial that is nonnegative on `R` is `η ^ 2 + q * ξ ^ 2`
(Pfister–Scheiderer, Proposition 1.1 (a), over `ℝ`). -/
theorem exists_eq_sq_add_mul_sq {q F : R[X]} (hq : q.natDegree ≤ 2) (hpos : ∀ x, 0 < q.eval x)
    (hF : ∀ x, 0 ≤ F.eval x) : ∃ η ξ : R[X], F = η ^ 2 + q * ξ ^ 2 := by
  rcases eq_sq_or_eq_C_mul_one_add_sq_of_nonneg hq fun x ↦ (hpos x).le with
    ⟨m, n, rfl⟩ | ⟨α, σ, r, hα, hσ, rfl⟩
  · -- A positive constant `q = n²`: use the two squares of `F`.
    have hm : m = 0 := by
      by_contra hm
      have := hpos (-n / m)
      simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X] at this
      field_simp at this
      simp at this
    have hn : n ≠ 0 := by rintro rfl; simpa [hm] using hpos 0
    obtain ⟨g, h, rfl⟩ := (forall_nonneg_iff_exists_eq_sq_add_sq F).1 hF
    have hnn : C n * C n⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hn, C_1]
    refine ⟨g, C n⁻¹ * h, ?_⟩
    rw [hm, C_0, zero_mul, zero_add]
    linear_combination (-h ^ 2 * (C n * C n⁻¹ + 1)) * hnn
  obtain ⟨κ, hκ⟩ := IsSquare.of_nonneg hα.le
  have hκ0 : κ ≠ 0 := by rintro rfl; simp [hα.ne'] at hκ
  refine induction_of_forall_eval_nonneg (P := fun F ↦ ∃ η ξ : R[X],
      F = η ^ 2 + C α * (1 + (C σ * (X - C r)) ^ 2) * ξ ^ 2)
    (fun c hc ↦ ?_) (fun p p' ↦ ?_) (fun u v ↦ ?_) hF
  · obtain ⟨s, hs⟩ := IsSquare.of_nonneg hc
    exact ⟨C s, 0, by rw [hs, C_mul]; ring⟩
  · rintro ⟨η, ξ, rfl⟩ ⟨η', ξ', rfl⟩
    exact ⟨η * η' + C α * (1 + (C σ * (X - C r)) ^ 2) * ξ * ξ', η * ξ' - ξ * η', by ring⟩
  -- In the variable `Y = σ (X - r)`, the quadratic `(X - u)² + v²` is `(σ⁻¹ Y + (r - u))² + v²`.
  set Y := C σ * (X - C r)
  have hX : X - C u = C σ⁻¹ * Y + C (r - u) := by
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hσ, C_1, one_mul, C_sub]
    ring
  obtain ⟨m, n, t, h₂, h₁, h₀⟩ := exists_sq_eq_sq_add_sq_and_mul_eq σ⁻¹ (r - u) v
  have hακ : α * (κ⁻¹ * t) ^ 2 = t ^ 2 := by rw [hκ]; field_simp
  replace h₂ := congrArg C h₂
  replace h₁ := congrArg C h₁
  replace h₀ := congrArg C h₀
  replace hακ := congrArg C hακ
  simp only [map_add, map_mul, map_pow] at h₂ h₁ h₀ hακ
  refine ⟨C m * Y + C n, C (κ⁻¹ * t), ?_⟩
  rw [hX, map_mul]
  linear_combination Y ^ 2 * h₂ + 2 * Y * h₁ + h₀ - (1 + Y ^ 2) * hακ

/-- The case of `exists_quartic_decomposition` in which `p₂ = l ^ 2` is a square, with `h₁, h₂, ξ`
doubled: `l` divides `p₃`, say `p₃ = l g`, and `4 p₄ - g ^ 2` is nonnegative, hence a sum of two
squares. -/
private theorem exists_quartic_decomposition_of_eq_sq {p₂ p₃ p₄ : R[X]} {m n : R}
    (hl : p₂ = (C m * X + C n) ^ 2) (h₄ : ∀ t, 0 ≤ p₄.eval t)
    (hD : ∀ t, p₃.eval t ^ 2 ≤ 4 * p₂.eval t * p₄.eval t) :
    ∃ l₁ l₂ h₁ h₂ ξ : R[X], l₁ ^ 2 + l₂ ^ 2 = p₂ ∧ h₁ * l₁ + h₂ * l₂ = p₃ ∧
      ξ ^ 2 + h₁ ^ 2 + h₂ ^ 2 = 4 * p₄ := by
  set l := C m * X + C n
  have h0 (t : R) (ht : l.eval t = 0) : p₃.eval t = 0 := by
    have := hD t
    rw [hl, eval_pow, ht] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  obtain ⟨g, hg, hpsd⟩ : ∃ g : R[X], p₃ = l * g ∧ ∀ t, 0 ≤ (4 * p₄ - g ^ 2).eval t := by
    by_cases hl0 : l = 0
    · refine ⟨0, Polynomial.funext fun t ↦ ?_, fun t ↦ ?_⟩
      · simpa using h0 t (by simp [hl0])
      · simpa using mul_nonneg zero_le_four (h₄ t)
    obtain ⟨g, rfl⟩ : l ∣ p₃ := by
      rcases eq_or_ne m 0 with hm | hm
      · have hln : l = C n := by simp [l, hm]
        rw [hln]
        exact (isUnit_C.2 (Ne.isUnit fun hn ↦ hl0 (by rw [hln, hn, C_0]))).dvd
      have hlr : l = C m * (X - C (-n / m)) := by
        rw [mul_sub, ← C_mul]
        field_simp
        simp [l, sub_eq_add_neg]
      rw [hlr, (isUnit_C.2 hm.isUnit).mul_left_dvd, dvd_iff_isRoot]
      exact h0 _ (by rw [hlr]; simp)
    refine ⟨g, rfl, (forall_eval_sq_mul_nonneg_iff hl0).1 fun t ↦ ?_⟩
    have := hD t
    simp only [hl, eval_mul, eval_pow, eval_sub, eval_ofNat] at this ⊢
    linarith
  obtain ⟨u, v, huv⟩ := (forall_nonneg_iff_exists_eq_sq_add_sq _).1 hpsd
  exact ⟨l, 0, g, u, v, by rw [hl]; ring, by rw [hg]; ring, by linear_combination -huv⟩

/-- The case of `exists_quartic_decomposition` in which `p₂ = α (1 + Y²)` with `Y = σ (X - r)`
is irreducible, with `h₁, h₂, ξ` doubled. With `α = κ²`, `l₁ = κ Y` and `l₂ = κ`, write
`4 p₂ p₄ - p₃² = η² + p₂ ξ²`. The prime `p₂` divides `(η κ - p₃ l₁)(η κ + p₃ l₁)`; after a choice
of the sign of `η` it divides `η κ - p₃ l₁ = p₂ A`, and then `η l₁ + p₃ κ = p₂ B`; take
`h₁ = -A`, `h₂ = B`. -/
private theorem exists_quartic_decomposition_of_eq_C_mul {p₂ p₃ p₄ : R[X]} {α σ r : R}
    (hα : 0 < α) (hσ : σ ≠ 0) (hq : p₂ = C α * (1 + (C σ * (X - C r)) ^ 2))
    (hD : ∀ t, p₃.eval t ^ 2 ≤ 4 * p₂.eval t * p₄.eval t) :
    ∃ l₁ l₂ h₁ h₂ ξ : R[X], l₁ ^ 2 + l₂ ^ 2 = p₂ ∧ h₁ * l₁ + h₂ * l₂ = p₃ ∧
      ξ ^ 2 + h₁ ^ 2 + h₂ ^ 2 = 4 * p₄ := by
  have hpos (x : R) : 0 < p₂.eval x := by
    rw [hq]
    simp only [eval_mul, eval_add, eval_one, eval_pow, eval_C, eval_sub, eval_X]
    positivity
  have hdeg : p₂.natDegree = 2 := by
    have hY : ((C σ * (X - C r)) ^ 2).natDegree = 2 := by
      rw [natDegree_pow, natDegree_C_mul hσ, natDegree_X_sub_C]
    rw [hq, natDegree_C_mul hα.ne', natDegree_add_eq_right_of_natDegree_lt] <;> simp [hY]
  obtain ⟨η, ξ, hη⟩ := exists_eq_sq_add_mul_sq hdeg.le hpos (F := 4 * p₂ * p₄ - p₃ ^ 2)
    fun t ↦ by
      simp only [eval_sub, eval_mul, eval_ofNat, eval_pow]
      linarith [hD t]
  obtain ⟨κ, hκ⟩ := IsSquare.of_nonneg hα.le
  have hκ0 : κ ≠ 0 := by rintro rfl; simp [hα.ne'] at hκ
  have hk : C κ * C κ⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hκ0, C_1]
  set l₁ := C κ * (C σ * (X - C r))
  have hl : l₁ ^ 2 + C κ ^ 2 = p₂ := by rw [hq, hκ, C_mul]; ring
  have hprime : Prime p₂ :=
    (irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide)
      fun x hx ↦ (hpos x).ne' hx).prime
  have hdvd : p₂ ∣ (η * C κ - p₃ * l₁) * (η * C κ + p₃ * l₁) :=
    ⟨C κ ^ 2 * (4 * p₄ - ξ ^ 2) - p₃ ^ 2, by linear_combination (-C κ ^ 2) * hη - p₃ ^ 2 * hl⟩
  obtain ⟨η₀, hη₀, A, hA⟩ : ∃ η₀ : R[X], η₀ ^ 2 = η ^ 2 ∧ p₂ ∣ η₀ * C κ - p₃ * l₁ := by
    rcases hprime.dvd_or_dvd hdvd with h | h
    · exact ⟨η, rfl, h⟩
    · exact ⟨-η, by ring, by convert dvd_neg.2 h using 1; ring⟩
  set B := C κ⁻¹ * (l₁ * A + p₃)
  have hB : p₂ * B = η₀ * l₁ + p₃ * C κ := by
    linear_combination (-(C κ⁻¹ * l₁)) * hA - C κ⁻¹ * p₃ * hl + (η₀ * l₁ + p₃ * C κ) * hk
  refine ⟨l₁, C κ, -A, B, ξ, hl, by linear_combination (l₁ * A + p₃) * hk,
    mul_left_cancel₀ (pow_ne_zero 2 hprime.ne_zero) ?_⟩
  linear_combination (-(p₂ * A + η₀ * C κ - p₃ * l₁)) * hA + (p₂ * B + η₀ * l₁ + p₃ * C κ) * hB +
    (η₀ ^ 2 + p₃ ^ 2) * hl + p₂ * hη₀ - p₂ * hη

/-- **The univariate core of the three-squares decomposition.** Over an ordered real closed field,
let `p₂, p₃, p₄` be polynomials with `deg p₂ ≤ 2`, `p₂ ≥ 0`, `p₄ ≥ 0` and `p₃² ≤ 4 p₂ p₄`
pointwise. Then there are polynomials with `l₁² + l₂² = p₂`, `2 (h₁ l₁ + h₂ l₂) = p₃` and
`ξ² + h₁² + h₂² = p₄`, so that `p₂ z² + p₃ z + p₄ = ξ² + (h₁ + l₁ z)² + (h₂ + l₂ z)²`
(Pfister–Scheiderer, §§2.1–2.3, pp. 6–7, for binary forms over `ℝ`). -/
theorem exists_quartic_decomposition {p₂ p₃ p₄ : R[X]} (hdeg : p₂.natDegree ≤ 2)
    (hp₂ : ∀ t, 0 ≤ p₂.eval t) (hp₄ : ∀ t, 0 ≤ p₄.eval t)
    (hD : ∀ t, p₃.eval t ^ 2 ≤ 4 * p₂.eval t * p₄.eval t) :
    ∃ l₁ l₂ h₁ h₂ ξ : R[X], l₁ ^ 2 + l₂ ^ 2 = p₂ ∧ 2 * (h₁ * l₁ + h₂ * l₂) = p₃ ∧
      ξ ^ 2 + h₁ ^ 2 + h₂ ^ 2 = p₄ := by
  obtain ⟨l₁, l₂, h₁, h₂, ξ, hl, h₃, h₄⟩ : ∃ l₁ l₂ h₁ h₂ ξ : R[X], l₁ ^ 2 + l₂ ^ 2 = p₂ ∧
      h₁ * l₁ + h₂ * l₂ = p₃ ∧ ξ ^ 2 + h₁ ^ 2 + h₂ ^ 2 = 4 * p₄ := by
    rcases eq_sq_or_eq_C_mul_one_add_sq_of_nonneg hdeg hp₂ with ⟨m, n, hl⟩ | ⟨α, σ, r, hα, hσ, hq⟩
    · exact exists_quartic_decomposition_of_eq_sq hl hp₄ hD
    · exact exists_quartic_decomposition_of_eq_C_mul hα hσ hq hD
  -- Halve `h₁`, `h₂` and `ξ`.
  have h2 : (2 : R[X]) * C 2⁻¹ = 1 := by rw [← C_ofNat, ← C_mul, mul_inv_cancel₀ two_ne_zero, C_1]
  refine ⟨l₁, l₂, C 2⁻¹ * h₁, C 2⁻¹ * h₂, C 2⁻¹ * ξ, hl,
    by linear_combination h₃ + (h₁ * l₁ + h₂ * l₂) * h2, ?_⟩
  linear_combination C 2⁻¹ ^ 2 * h₄ + (2 * C 2⁻¹ + 1) * p₄ * h2

end Polynomial
