/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Int

/-!
# Weil quartics and ordinary Weil quartics

The Frobenius polynomial of an abelian surface over a finite field with `q` elements is a Weil
`q`-polynomial of the form `X⁴ + a X³ + b X² + q a X + q²`, which we write
`TauCeti.symmetricQuartic q a b`. This file characterizes when such a quartic is a Weil
polynomial by integer inequalities in `a`, `b` and `q`
(`TauCeti.isWeilPolynomial_symmetricQuartic_iff`): its complex roots all have absolute value
`√q` if and only if

* `a² ≤ 16 q`,
* `4 (b - 2 q) ≤ a²`,
* `0 ≤ b + 2 q` and `4 q a² ≤ (b + 2 q)²`,

that is, `|a| ≤ 4 √q` and `2 |a| √q - 2 q ≤ b ≤ a² / 4 + 2 q`. The proof writes the quartic as
`X² g(X + q / X)` with `g = T² + a T + (b - 2 q)`, and a root `z` has absolute value `√q` exactly
when `z + q / z` is a real number in `[-2 √q, 2 √q]`.

For a prime `p`, `TauCeti.IsOrdinaryWeilQuartic p a b` adds the ordinarity condition `p ∤ b` (the
`p`-rank is two). Replacing `a` by `-a` substitutes `-X` for `X` (`TauCeti.symmetricQuartic_neg`),
which is the effect of an unramified quadratic twist on Frobenius polynomials, and preserves
the Weil property (`TauCeti.isWeilPolynomial_symmetricQuartic_neg_iff`) and ordinarity
(`TauCeti.isOrdinaryWeilQuartic_neg_iff`). We show that there are only finitely many
Weil quartics for fixed `q`, that the product of the Weil polynomials `X² - t X + p` of two
ordinary elliptic curves is an ordinary Weil quartic, and we list the sixteen ordinary Weil
quartics for `p = 2` (`TauCeti.setOf_isOrdinaryWeilQuartic_two`) and count the forty for `p = 3`.

## References

* H.-G. Rück, *Abelian surfaces and Jacobian varieties over finite fields*, Compositio Math. 76
  (1990), Lemma 3.1.
* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Modularity theorems for abelian surfaces*,
  Definition 9.2.4 and Table 9.2.5.
-/

public section

namespace TauCeti

open Polynomial ComplexConjugate

/-- The monic `q`-symmetric quartic `X⁴ + a X³ + b X² + q a X + q²` over `ℤ`. Every Weil
`q`-polynomial of an abelian surface over a field with `q` elements has this form. -/
noncomputable def symmetricQuartic (q : ℕ) (a b : ℤ) : ℤ[X] :=
  X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C (q * a) * X + C ((q : ℤ) ^ 2)

/-- The defining formula of `symmetricQuartic`. -/
theorem symmetricQuartic_def (q : ℕ) (a b : ℤ) :
    symmetricQuartic q a b =
      X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C (q * a) * X + C ((q : ℤ) ^ 2) := by
  rw [symmetricQuartic]

/-- Evaluation of the symmetric quartic in a commutative ring. -/
@[simp]
theorem aeval_symmetricQuartic {R : Type*} [CommRing R] (q : ℕ) (a b : ℤ) (x : R) :
    aeval x (symmetricQuartic q a b) =
      x ^ 4 + a * x ^ 3 + b * x ^ 2 + q * a * x + (q : R) ^ 2 := by
  simp [symmetricQuartic]

/-- The image of the symmetric quartic under a ring homomorphism, for instance its reduction
modulo a prime. -/
@[simp]
theorem map_symmetricQuartic {R : Type*} [Semiring R] (f : ℤ →+* R) (q : ℕ) (a b : ℤ) :
    (symmetricQuartic q a b).map f =
      X ^ 4 + C (f a) * X ^ 3 + C (f b) * X ^ 2 + C (q * f a) * X + C ((q : R) ^ 2) := by
  simp only [symmetricQuartic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
    map_C, map_mul, map_pow, map_natCast, Polynomial.map_natCast]

/-- The symmetric quartic is monic. -/
theorem monic_symmetricQuartic (q : ℕ) (a b : ℤ) : (symmetricQuartic q a b).Monic := by
  rw [symmetricQuartic]
  monicity!

/-- The symmetric quartic has degree four. -/
@[simp]
theorem natDegree_symmetricQuartic (q : ℕ) (a b : ℤ) : (symmetricQuartic q a b).natDegree = 4 := by
  rw [symmetricQuartic]
  compute_degree!

/-- The quartic is `X² g(X + q / X)` for `g = T² + a T + (b - 2 q)`, written without division. -/
theorem symmetricQuartic_eq_add (q : ℕ) (a b : ℤ) :
    symmetricQuartic q a b =
      (X ^ 2 + C (q : ℤ)) ^ 2 + C a * X * (X ^ 2 + C (q : ℤ)) + C (b - 2 * q) * X ^ 2 := by
  simp only [symmetricQuartic, map_sub, map_mul, map_pow, map_natCast, map_ofNat]
  ring

/-- The quartic satisfies `x⁴ Q(q / x) = q² Q(x)` at every nonzero `x` of a field. -/
theorem pow_four_mul_aeval_div_symmetricQuartic {K : Type*} [Field K] (q : ℕ) (a b : ℤ) {x : K}
    (hx : x ≠ 0) :
    x ^ 4 * aeval ((q : K) / x) (symmetricQuartic q a b) =
      (q : K) ^ 2 * aeval x (symmetricQuartic q a b) := by
  simp only [aeval_symmetricQuartic]
  field_simp
  ring

/-- The product of the quadratics `X² - t₁ X + q` and `X² - t₂ X + q` is the symmetric quartic
with `a = -(t₁ + t₂)` and `b = t₁ t₂ + 2 q`. -/
theorem mul_eq_symmetricQuartic (q : ℕ) (t₁ t₂ : ℤ) :
    (X ^ 2 - C t₁ * X + C (q : ℤ)) * (X ^ 2 - C t₂ * X + C (q : ℤ)) =
      symmetricQuartic q (-(t₁ + t₂)) (t₁ * t₂ + 2 * q) := by
  simp only [symmetricQuartic, map_add, map_neg, map_mul, map_pow, map_natCast, map_ofNat]
  ring

/-- Replacing `a` by `-a` substitutes `-X` for `X`: this is the effect on Frobenius polynomials of
the twist by the unramified quadratic character. -/
theorem symmetricQuartic_neg (q : ℕ) (a b : ℤ) :
    symmetricQuartic q (-a) b = (symmetricQuartic q a b).comp (-X) := by
  simp only [symmetricQuartic, add_comp, mul_comp, X_pow_comp, X_comp, C_comp, map_neg, map_mul,
    map_natCast, natCast_comp]
  ring

/-- A real root `u` of a monic real quadratic `T² + a T + c` lies in `[-2 s, 2 s]` when
`|a| ≤ 4 s` and the quadratic is nonnegative at `± 2 s`. -/
private lemma sq_le_of_quadratic {u a c s : ℝ} (hu : u ^ 2 + a * u + c = 0)
    (ha : a ^ 2 ≤ 4 * (2 * s) ^ 2) (hs : 0 ≤ s) (hpos : 0 ≤ (2 * s) ^ 2 + a * (2 * s) + c)
    (hneg : 0 ≤ (2 * s) ^ 2 - a * (2 * s) + c) : u ^ 2 ≤ (2 * s) ^ 2 := by
  -- The other root is `-a - u`; a root beyond `± 2 s` forces the other one beyond it too.
  have hc : c = u * (-a - u) := by linarith
  have ha' := abs_le_of_sq_le_sq' (show a ^ 2 ≤ (4 * s) ^ 2 by linarith) (by positivity)
  subst hc
  apply sq_le_sq'
  · by_contra! h
    nlinarith
  · by_contra! h
    nlinarith

/-- If `z² - t z + q = 0`, the quartic at `z` is `z² g(t)` with `g = T² + a T + (b - 2 q)`. -/
private lemma aeval_symmetricQuartic_eq_mul {q : ℕ} {a b : ℤ} {z t : ℂ}
    (hz : z ^ 2 - t * z + q = 0) :
    aeval z (symmetricQuartic q a b) = z ^ 2 * (t ^ 2 + a * t + (b - 2 * q)) := by
  rw [aeval_symmetricQuartic]
  linear_combination (z ^ 2 + t * z + q + a * z) * hz

/-- For a Weil quartic, every complex root `t` of `T² + a T + (b - 2 q)` is a real number with
`t² ≤ 4 q`. -/
private lemma exists_real_of_isWeilPolynomial {q : ℕ} {a b : ℤ}
    (h : IsWeilPolynomial q (symmetricQuartic q a b)) {t : ℂ}
    (ht : t ^ 2 + a * t + (b - 2 * q) = 0) : ∃ u : ℝ, t = u ∧ u ^ 2 ≤ 4 * q := by
  have hroot {z : ℂ} (hz : z ^ 2 - t * z + q = 0) : ‖z‖ = √q :=
    h.norm_eq_of_mem_aroots <| mem_aroots.mpr
      ⟨(monic_symmetricQuartic q a b).ne_zero, by rw [aeval_symmetricQuartic_eq_mul hz, ht,
        mul_zero]⟩
  obtain ⟨z, hz⟩ := exists_quadratic_eq_zero (a := (1 : ℂ)) (b := -t) (c := q) one_ne_zero
    (IsAlgClosed.isSquare _)
  replace hz : z ^ 2 - t * z + q = 0 := by linear_combination hz
  have hnorm : Complex.normSq z = q := by
    rw [← Complex.sq_norm, hroot hz, Real.sq_sqrt (Nat.cast_nonneg _)]
  rcases eq_or_ne z 0 with rfl | hz0
  · -- Then `q = 0`, so `t` itself is a root of `X² - t X + q`, hence of norm `0`.
    have hq : (q : ℂ) = 0 := by simpa using hz
    have ht0 : ‖t‖ = 0 := by
      rw [hroot (z := t) (by rw [hq]; ring)]
      simp [show q = 0 by exact_mod_cast hq]
    exact ⟨0, by simpa using ht0, by rw [sq, zero_mul]; positivity⟩
  · -- Otherwise `z conj z = q` and `t z = z² + q` give `t = z + conj z = 2 Re z`.
    have htz : t = z + conj z := by
      apply mul_right_cancel₀ hz0
      rw [add_mul, mul_comm (conj z), Complex.mul_conj, hnorm]
      linear_combination -hz
    refine ⟨2 * z.re, by simp [htz, Complex.add_conj], ?_⟩
    nlinarith [Complex.re_sq_le_normSq z]

/-- The coefficients of a Weil quartic satisfy the integer inequalities of
`isWeilPolynomial_symmetricQuartic_iff`. -/
private lemma conditions_of_isWeilPolynomial {q : ℕ} {a b : ℤ}
    (h : IsWeilPolynomial q (symmetricQuartic q a b)) :
    a ^ 2 ≤ 16 * q ∧ 4 * (b - 2 * q) ≤ a ^ 2 ∧ 0 ≤ b + 2 * q ∧
      4 * q * a ^ 2 ≤ (b + 2 * q) ^ 2 := by
  -- The two roots `u`, `v` of `T² + a T + (b - 2 q)` are real, of square at most `4 q`.
  obtain ⟨t, ht⟩ := exists_quadratic_eq_zero (a := (1 : ℂ)) (b := a) (c := b - 2 * q)
    one_ne_zero (IsAlgClosed.isSquare _)
  replace ht : t ^ 2 + a * t + (b - 2 * q) = 0 := by linear_combination ht
  obtain ⟨u, rfl, hu⟩ := exists_real_of_isWeilPolynomial h ht
  obtain ⟨v, hv', hv⟩ := exists_real_of_isWeilPolynomial (t := -a - u) h
    (by linear_combination ht)
  have ha : (a : ℝ) = -(u + v) := by
    exact_mod_cast (by linear_combination -hv' : (a : ℂ) = -(u + v))
  have hb : (b : ℝ) = u * v + 2 * q := by
    exact_mod_cast (by linear_combination u * hv' + ht : (b : ℂ) = u * v + 2 * q)
  have key₁ : (a : ℝ) ^ 2 ≤ 16 * q := by rw [ha]; nlinarith [sq_nonneg (u - v)]
  have key₂ : 4 * ((b : ℝ) - 2 * q) ≤ a ^ 2 := by rw [ha, hb]; nlinarith [sq_nonneg (u - v)]
  have key₃ : 0 ≤ (b : ℝ) + 2 * q := by rw [hb]; nlinarith [sq_nonneg (u + v)]
  -- `(b + 2 q)² - 4 q a² = (4 q - u²) (4 q - v²)`.
  have key₄ : 4 * q * (a : ℝ) ^ 2 ≤ (b + 2 * q) ^ 2 := by
    rw [ha, hb]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
  exact ⟨by exact_mod_cast key₁, by exact_mod_cast key₂, by exact_mod_cast key₃,
    by exact_mod_cast key₄⟩

/-- Under the integer inequalities of `isWeilPolynomial_symmetricQuartic_iff`, every complex
root of the quartic has absolute value `√q`. -/
private lemma norm_eq_sqrt_of_conditions {q : ℕ} {a b : ℤ} (h₁ : a ^ 2 ≤ 16 * q)
    (h₂ : 4 * (b - 2 * q) ≤ a ^ 2) (h₃ : 0 ≤ b + 2 * q) (h₄ : 4 * q * a ^ 2 ≤ (b + 2 * q) ^ 2)
    {z : ℂ} (hz : aeval z (symmetricQuartic q a b) = 0) : ‖z‖ = √q := by
  rcases eq_or_ne z 0 with rfl | hz0
  · have hq : (q : ℂ) = 0 := by simpa using hz
    simp [show q = 0 by exact_mod_cast hq]
  -- The number `t = z + q / z` is a root of `T² + a T + (b - 2 q)`.
  set t : ℂ := z + q / z with ht_def
  have hzt : z ^ 2 - t * z + q = 0 := by
    rw [ht_def]
    field_simp
    ring
  have hg : t ^ 2 + a * t + (b - 2 * q) = 0 := by
    rw [aeval_symmetricQuartic_eq_mul hzt] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hz0)
  clear_value t
  -- It is real, since `(2 t + a)²` is the nonnegative discriminant `d`.
  set d : ℝ := a ^ 2 - 4 * (b - 2 * q) with hd_def
  have hd : 0 ≤ d := by rw [hd_def]; exact_mod_cast sub_nonneg.mpr h₂
  have hsq : (2 * t + a) ^ 2 = ((√d : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hd, hd_def]
    push_cast
    linear_combination 4 * hg
  obtain ⟨u, rfl⟩ : ∃ u : ℝ, t = u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨(√d - a) / 2, by push_cast; linear_combination h / 2⟩
    · exact ⟨(-√d - a) / 2, by push_cast; linear_combination h / 2⟩
  have hu : u ^ 2 + a * u + (b - 2 * q) = 0 := by exact_mod_cast hg
  -- It lies in `[-2 √q, 2 √q]`, so `z` has absolute value `√q`.
  have h2s : (2 * √(q : ℝ)) ^ 2 = 4 * q := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num
  have hab : |(a : ℝ) * (2 * √q)| ≤ b + 2 * q := by
    apply abs_le_of_sq_le_sq _ (by exact_mod_cast h₃)
    rw [mul_pow, h2s]
    have h₄' : 4 * q * (a : ℝ) ^ 2 ≤ (b + 2 * q) ^ 2 := by exact_mod_cast h₄
    linarith
  rw [abs_le] at hab
  have h₁' : (a : ℝ) ^ 2 ≤ 16 * q := by exact_mod_cast h₁
  have hu' := sq_le_of_quadratic hu (by rw [h2s]; linarith) (Real.sqrt_nonneg _)
    (by rw [h2s]; linarith) (by rw [h2s]; linarith)
  exact norm_eq_sqrt_of_sq_sub_mul_add_eq_zero (by rw [h2s] at hu'; linarith) hzt

/-- **Weil quartics.** For every `q`, the symmetric quartic `X⁴ + a X³ + b X² + q a X + q²` is a
Weil `q`-polynomial if and only if `a² ≤ 16 q`, `4 (b - 2 q) ≤ a²`, `0 ≤ b + 2 q` and
`4 q a² ≤ (b + 2 q)²`; that is, `|a| ≤ 4 √q` and `2 |a| √q - 2 q ≤ b ≤ a² / 4 + 2 q`. -/
theorem isWeilPolynomial_symmetricQuartic_iff {q : ℕ} {a b : ℤ} :
    IsWeilPolynomial q (symmetricQuartic q a b) ↔
      a ^ 2 ≤ 16 * q ∧ 4 * (b - 2 * q) ≤ a ^ 2 ∧ 0 ≤ b + 2 * q ∧
        4 * q * a ^ 2 ≤ (b + 2 * q) ^ 2 :=
  ⟨conditions_of_isWeilPolynomial, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨monic_symmetricQuartic q a b,
    fun _ hz ↦ norm_eq_sqrt_of_conditions h₁ h₂ h₃ h₄ (mem_aroots.mp hz).2⟩⟩

/-- The Weil quartics are stable under `a ↦ -a`, the twist by the unramified quadratic character
(see `symmetricQuartic_neg`). -/
@[simp]
theorem isWeilPolynomial_symmetricQuartic_neg_iff {q : ℕ} {a b : ℤ} :
    IsWeilPolynomial q (symmetricQuartic q (-a) b) ↔
      IsWeilPolynomial q (symmetricQuartic q a b) := by
  simp only [isWeilPolynomial_symmetricQuartic_iff, neg_sq]

/-- The coefficient `b` of a Weil quartic satisfies `|b| ≤ 6 q`. -/
theorem abs_le_of_isWeilPolynomial_symmetricQuartic {q : ℕ} {a b : ℤ}
    (h : IsWeilPolynomial q (symmetricQuartic q a b)) : |b| ≤ 6 * q := by
  obtain ⟨h₁, h₂, h₃, -⟩ := isWeilPolynomial_symmetricQuartic_iff.mp h
  rw [abs_le]
  constructor <;> linarith

/-- The coefficients of a Weil quartic lie in the box `|a| ≤ 4 q`, `|b| ≤ 6 q`. -/
private lemma mem_box_of_isWeilPolynomial {q : ℕ} {a b : ℤ}
    (h : IsWeilPolynomial q (symmetricQuartic q a b)) :
    (a, b) ∈ Finset.Icc (-(4 * q : ℤ)) (4 * q) ×ˢ Finset.Icc (-(6 * q : ℤ)) (6 * q) := by
  have ha := (isWeilPolynomial_symmetricQuartic_iff.mp h).1
  have hb := abs_le_of_isWeilPolynomial_symmetricQuartic h
  have ha' : |a| ≤ 4 * q :=
    abs_le_of_sq_le_sq (by nlinarith [Int.le_self_sq q]) (by linarith [Int.natCast_nonneg q])
  simp only [Finset.mem_product, Finset.mem_Icc, ← abs_le]
  exact ⟨ha', hb⟩

/-- For every `q` there are only finitely many Weil quartics `X⁴ + a X³ + b X² + q a X + q²`. -/
theorem finite_setOf_isWeilPolynomial_symmetricQuartic (q : ℕ) :
    {x : ℤ × ℤ | IsWeilPolynomial q (symmetricQuartic q x.1 x.2)}.Finite :=
  (Finset.finite_toSet _).subset fun _ hx ↦ mem_box_of_isWeilPolynomial hx

/-- The product `(X² - t₁ X + q) (X² - t₂ X + q)` (see `mul_eq_symmetricQuartic`) is a Weil
`q`-polynomial if and only if `t₁² ≤ 4 q` and `t₂² ≤ 4 q`. -/
theorem isWeilPolynomial_symmetricQuartic_neg_add_iff {q : ℕ} {t₁ t₂ : ℤ} :
    IsWeilPolynomial q (symmetricQuartic q (-(t₁ + t₂)) (t₁ * t₂ + 2 * q)) ↔
      t₁ ^ 2 ≤ 4 * q ∧ t₂ ^ 2 ≤ 4 * q := by
  rw [isWeilPolynomial_symmetricQuartic_iff]
  have hq : (0 : ℤ) ≤ q := Nat.cast_nonneg q
  constructor
  · rintro ⟨h₁, -, h₃, h₄⟩
    -- The last condition reads `0 ≤ (4 q - t₁²) (4 q - t₂²)`.
    have key : (t₁ * t₂ + 2 * q + 2 * q) ^ 2 - 4 * q * (-(t₁ + t₂)) ^ 2 =
        (4 * q - t₁ ^ 2) * (4 * q - t₂ ^ 2) := by ring
    have hprod : 0 ≤ (4 * q - t₁ ^ 2) * (4 * q - t₂ ^ 2) := by linarith [key, h₄]
    by_contra! hne
    -- Otherwise `t₁², t₂² ≥ 4 q`, one strictly, so `|t₁ t₂| > 4 q`; this contradicts `h₁` if
    -- `t₁ t₂ ≥ 0` and `h₃` if not.
    have hboth : 4 * q ≤ t₁ ^ 2 ∧ 4 * q ≤ t₂ ^ 2 := by
      by_cases h : t₁ ^ 2 ≤ 4 * q
      · exact ⟨by nlinarith [hne h, hprod], (hne h).le⟩
      · push Not at h
        exact ⟨h.le, by nlinarith [hprod, h]⟩
    have hsq : 16 * (q : ℤ) ^ 2 < (t₁ * t₂) ^ 2 := by
      rcases le_or_gt (t₁ ^ 2) (4 * q) with h | h
      · nlinarith [hne h, hboth, hq]
      · nlinarith [hboth, h, hq]
    rcases le_or_gt 0 (t₁ * t₂) with h | h
    · nlinarith [hsq, h, h₁, hq]
    · nlinarith [hsq, h, h₃, hq]
  · rintro ⟨h₁, h₂⟩
    refine ⟨by nlinarith [sq_nonneg (t₁ - t₂)], by nlinarith [sq_nonneg (t₁ - t₂)],
      by nlinarith [sq_nonneg (t₁ + t₂)], ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

/-- For a prime `p`, `IsOrdinaryWeilQuartic p a b` says that `X⁴ + a X³ + b X² + p a X + p²` is an
ordinary Weil `p`-polynomial: its complex roots have absolute value `√p` and `p ∤ b`, so that its
`p`-rank is two. By the Honda–Tate theorem, which this file does not formalize, these are the
Frobenius polynomials of the isogeny classes of ordinary abelian surfaces over `𝔽_p`. -/
structure IsOrdinaryWeilQuartic (p : ℕ) (a b : ℤ) : Prop where
  /-- The characteristic `p` is prime. -/
  prime : p.Prime
  /-- The quartic is a Weil `p`-polynomial. -/
  isWeilPolynomial : IsWeilPolynomial p (symmetricQuartic p a b)
  /-- The middle coefficient is prime to `p`. -/
  not_dvd : ¬ (p : ℤ) ∣ b

/-- Ordinary Weil quartics are characterized by integer inequalities in their coefficients. -/
theorem isOrdinaryWeilQuartic_iff {p : ℕ} {a b : ℤ} :
    IsOrdinaryWeilQuartic p a b ↔
      p.Prime ∧ a ^ 2 ≤ 16 * p ∧ 4 * (b - 2 * p) ≤ a ^ 2 ∧ 0 ≤ b + 2 * p ∧
        4 * p * a ^ 2 ≤ (b + 2 * p) ^ 2 ∧ ¬ (p : ℤ) ∣ b := by
  constructor
  · rintro ⟨hp, hW, hb⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := isWeilPolynomial_symmetricQuartic_iff.mp hW
    exact ⟨hp, h₁, h₂, h₃, h₄, hb⟩
  · rintro ⟨hp, h₁, h₂, h₃, h₄, hb⟩
    exact ⟨hp, isWeilPolynomial_symmetricQuartic_iff.mpr ⟨h₁, h₂, h₃, h₄⟩, hb⟩

/-- The ordinary Weil quartics are stable under `a ↦ -a`, the twist by the unramified quadratic
character (see `symmetricQuartic_neg`). -/
@[simp]
theorem isOrdinaryWeilQuartic_neg_iff {p : ℕ} {a b : ℤ} :
    IsOrdinaryWeilQuartic p (-a) b ↔ IsOrdinaryWeilQuartic p a b :=
  ⟨fun ⟨hp, hW, hb⟩ ↦ ⟨hp, isWeilPolynomial_symmetricQuartic_neg_iff.mp hW, hb⟩,
    fun ⟨hp, hW, hb⟩ ↦ ⟨hp, isWeilPolynomial_symmetricQuartic_neg_iff.mpr hW, hb⟩⟩

/-- The product `(X² - t₁ X + p) (X² - t₂ X + p)` of the Weil polynomials of two elliptic curves
over `𝔽_p`, of traces `t₁` and `t₂`, is an ordinary Weil quartic if and only if both curves are
ordinary, that is, `t₁² ≤ 4 p`, `t₂² ≤ 4 p` and `p` divides neither trace. -/
theorem isOrdinaryWeilQuartic_neg_add_iff {p : ℕ} (hp : p.Prime) {t₁ t₂ : ℤ} :
    IsOrdinaryWeilQuartic p (-(t₁ + t₂)) (t₁ * t₂ + 2 * p) ↔
      (t₁ ^ 2 ≤ 4 * p ∧ ¬ (p : ℤ) ∣ t₁) ∧ (t₂ ^ 2 ≤ 4 * p ∧ ¬ (p : ℤ) ∣ t₂) := by
  have hdvd : (p : ℤ) ∣ t₁ * t₂ + 2 * p ↔ (p : ℤ) ∣ t₁ ∨ (p : ℤ) ∣ t₂ := by
    rw [dvd_add_left (dvd_mul_left _ _)]
    exact (Nat.prime_iff_prime_int.mp hp).dvd_mul
  constructor
  · intro h
    have := isWeilPolynomial_symmetricQuartic_neg_add_iff.mp h.isWeilPolynomial
    have hn := h.not_dvd
    rw [hdvd, not_or] at hn
    exact ⟨⟨this.1, hn.1⟩, this.2, hn.2⟩
  · rintro ⟨⟨h₁, hn₁⟩, h₂, hn₂⟩
    exact ⟨hp, isWeilPolynomial_symmetricQuartic_neg_add_iff.mpr ⟨h₁, h₂⟩,
      by rw [hdvd]; tauto⟩

/-- The ordinary Weil quartics for a prime `p` form the subset of the box `|a| ≤ 4 p`, `|b| ≤ 6 p`
cut out by the integer conditions of `isOrdinaryWeilQuartic_iff`. -/
private lemma setOf_isOrdinaryWeilQuartic_eq_filter {p : ℕ} (hp : p.Prime) :
    {x : ℤ × ℤ | IsOrdinaryWeilQuartic p x.1 x.2} =
      ↑((Finset.Icc (-(4 * p : ℤ)) (4 * p) ×ˢ Finset.Icc (-(6 * p : ℤ)) (6 * p)).filter
        fun x : ℤ × ℤ ↦ x.1 ^ 2 ≤ 16 * p ∧ 4 * (x.2 - 2 * p) ≤ x.1 ^ 2 ∧ 0 ≤ x.2 + 2 * p ∧
          4 * p * x.1 ^ 2 ≤ (x.2 + 2 * p) ^ 2 ∧ ¬ (p : ℤ) ∣ x.2) := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, isOrdinaryWeilQuartic_iff, hp, true_and]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨mem_box_of_isWeilPolynomial (isWeilPolynomial_symmetricQuartic_iff.mpr
      ⟨h₁, h₂, h₃, h₄⟩), h₁, h₂, h₃, h₄, h₅⟩
  · exact fun h ↦ h.2

/-- **The sixteen ordinary Weil quartics at `2`.** The ordinary Weil `2`-quartics
`X⁴ + a X³ + b X² + 2 a X + 4` are exactly those with `(a, b)` one of the sixteen listed pairs.
Up to `a ↦ -a`, they are `X⁴ - X² + 4`, `X⁴ ∓ 3 X³ + 5 X² ∓ 6 X + 4`, `X⁴ + X² + 4`,
`(X² ∓ X + 2)²`, `X⁴ ± X³ - X² ± 2 X + 4`, `X⁴ - 3 X² + 4`, `(X² + X + 2) (X² - X + 2)`,
`X⁴ ± X³ + X² ± 2 X + 4`, `X⁴ ∓ 2 X³ + 3 X² ∓ 4 X + 4` and `X⁴ ± X³ + 3 X² ± 2 X + 4`. -/
theorem setOf_isOrdinaryWeilQuartic_two :
    {x : ℤ × ℤ | IsOrdinaryWeilQuartic 2 x.1 x.2} =
      {(0, -1), (3, 5), (-3, 5), (0, 1), (2, 5), (-2, 5), (1, -1), (-1, -1), (0, -3), (0, 3),
        (1, 1), (-1, 1), (2, 3), (-2, 3), (1, 3), (-1, 3)} := by
  rw [setOf_isOrdinaryWeilQuartic_eq_filter Nat.prime_two]
  simp only [← Finset.coe_singleton, ← Finset.coe_insert, Finset.coe_inj]
  -- Kernel evaluation of the filter over the box, rather than elaborator reduction of the
  -- `Decidable` instance through `Finset.Icc` on `ℤ`.
  decide +kernel

/-- There are exactly sixteen ordinary Weil quartics at `2`. -/
theorem ncard_setOf_isOrdinaryWeilQuartic_two :
    {x : ℤ × ℤ | IsOrdinaryWeilQuartic 2 x.1 x.2}.ncard = 16 := by
  rw [setOf_isOrdinaryWeilQuartic_eq_filter Nat.prime_two, Set.ncard_coe_finset]
  -- Kernel evaluation of the filter over the box, rather than elaborator reduction of the
  -- `Decidable` instance through `Finset.Icc` on `ℤ`.
  decide +kernel

/-- There are exactly forty ordinary Weil quartics at `3`. -/
theorem ncard_setOf_isOrdinaryWeilQuartic_three :
    {x : ℤ × ℤ | IsOrdinaryWeilQuartic 3 x.1 x.2}.ncard = 40 := by
  rw [setOf_isOrdinaryWeilQuartic_eq_filter Nat.prime_three, Set.ncard_coe_finset]
  -- Kernel evaluation of the filter over the box, rather than elaborator reduction of the
  -- `Decidable` instance through `Finset.Icc` on `ℤ`.
  decide +kernel

end TauCeti
