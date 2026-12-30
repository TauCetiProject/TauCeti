/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.Analysis.SpecialFunctions.Lame.Hermite
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.RationalFunction
import TauCeti.Data.Nat.Factorial.DoubleFactorial

/-!
# Hermite's invariant as a polynomial in the accessory parameter

For a period pair `L`, an order `n` and a parameter `B`, let `F` be Hermite's polynomial
(`PeriodPair.lameHermitePoly`), so that `X = F(℘)` solves the product equation of Lamé's equation
`Λ′′ = (n(n + 1)℘ + B)Λ`, and let `R(B)` be the constant value of
`X′² - 2XX′′ + 4(n(n + 1)℘ + B)X²` (`PeriodPair.lameHermiteInvariant`). This file proves that
`R` is a polynomial in `B` of degree `2n + 1` with leading coefficient `4/((2n - 1)‼)⁴`, and that
`R(B) = 0` if and only if on some nonempty open set off the lattice Lamé's equation has a solution
`Λ` with `Λ² = F(℘)`.

The coefficients of `F` satisfy the recurrence `PeriodPair.coeff_lameProductOperator`, which
gives the coefficient of `X^j` as a polynomial of degree `n - j` in `B` together with its leading
coefficient. The constant term of the invariant polynomial of `F` is `4B F(0)²` plus terms of
degree at most `2n` in `B`. For the criterion, the invariant of a square `Λ²` is
`4Λ³((n(n + 1)℘ + B)Λ - Λ′′)`.

## Main definitions

* `PeriodPair.lameHermiteInvariantPoly`: the polynomial `R`.

## Main results

* `PeriodPair.exists_eval_eq_coeff_lameHermitePoly`: for `j ≤ n` the coefficient of `X^j` in
  Hermite's polynomial is a polynomial of degree `n - j` in `B`, with its leading coefficient.
* `PeriodPair.eval_lameHermiteInvariantPoly`, `PeriodPair.natDegree_lameHermiteInvariantPoly`,
  `PeriodPair.leadingCoeff_lameHermiteInvariantPoly`: the values, the degree `2n + 1` and the
  leading coefficient `4/((2n - 1)‼)⁴` of `R`; `PeriodPair.eq_lameHermiteInvariantPoly_iff`: it is
  determined by its values.
* `PeriodPair.finite_setOf_lameHermiteInvariant_eq_zero`,
  `PeriodPair.ncard_setOf_lameHermiteInvariant_eq_zero_le`: `R` has finitely many zeros, at most
  `2n + 1`.
* `PeriodPair.lameInvariant_sq`: the invariant of the square of an analytic function.
* `PeriodPair.lameHermiteInvariant_eq_zero_iff`: `R(B) = 0` if and only if a solution of Lamé's
  equation on some nonempty open set off the lattice has the square `F(℘)`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §23.7, pp. 570–572.
* F. Gesztesy and H. Holden, *Soliton Equations and Their Algebro-Geometric Solutions*, Vol. I,
  Cambridge University Press, 2003, §1.2, (1.12)–(1.14).
-/

public section

open Filter Polynomial
open scoped Nat Topology

namespace PeriodPair

variable (L : PeriodPair) (n : ℕ) (B : ℂ)

/-! ### The coefficients of Hermite's polynomial -/

/-- The coefficient of `B^r` in the coefficient of `X^j` of Hermite's polynomial of order `r + j`.
-/
private noncomputable def topCoeff (r j : ℕ) : ℂ :=
  (-2) ^ r * (r + j)! * (2 * j - 1)‼ * (r + 2 * j)! /
    ((2 * (r + j) - 1)‼ * (2 * (r + j))! * r ! * j !)

private theorem topCoeff_zero_left (j : ℕ) : topCoeff 0 j = 1 := by
  have h₁ : ((2 * j - 1)‼ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  have h₂ (m : ℕ) : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  rw [topCoeff, zero_add, zero_add, Nat.factorial_zero, div_eq_one_iff_eq (by simp [h₁, h₂])]
  push_cast
  ring

/-- The recurrence of the top coefficients: the terms with `B` in
`PeriodPair.coeff_lameProductOperator`. -/
private theorem topCoeff_succ_left (r j : ℕ) :
    2 * (2 * j + 1) * (j * (j + 1) - ((r + 1 + j : ℕ) : ℂ) * ((r + 1 + j : ℕ) + 1)) *
      topCoeff (r + 1) j = 4 * (j + 1) * topCoeff r (j + 1) := by
  have hd (m : ℕ) : (m ‼ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  have hf (m : ℕ) : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have e₁ : (2 * (j + 1) - 1)‼ = (2 * j + 1) * (2 * j - 1)‼ := by
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, Nat.doubleFactorial_add_one]
  have e₂ : (r + 2 * (j + 1))! = (r + 1 + 2 * j + 1) * (r + 1 + 2 * j)! := by
    rw [show r + 2 * (j + 1) = r + 1 + 2 * j + 1 by ring, Nat.factorial_succ]
  have hr : (r + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero r
  have hj : (j + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero j
  rw [topCoeff, topCoeff, e₁, e₂, Nat.factorial_succ r, Nat.factorial_succ j,
    show r + (j + 1) = r + 1 + j by ring, mul_div_assoc', mul_div_assoc',
    div_eq_div_iff (by simp [hd, hf, hr]) (by simp [hd, hf, hj])]
  push_cast
  ring

/-- The coefficient of `X^j` in Hermite's polynomial of order `r + j` is a polynomial in `B` of
degree at most `r`, with coefficient `topCoeff r j` at `B^r`. -/
private theorem exists_eval_eq_coeff_aux (r : ℕ) : ∀ j, r + j = n →
    ∃ p : ℂ[X], p.natDegree ≤ r ∧ p.coeff r = topCoeff r j ∧
      ∀ B, p.eval B = (L.lameHermitePoly n B).coeff j := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro j hj
  rcases r with _ | s
  · obtain rfl : j = n := by omega
    refine ⟨1, natDegree_one.le, by rw [topCoeff_zero_left, coeff_one, ite_eq_left rfl], fun B ↦ ?_⟩
    have h := (L.monic_lameHermitePoly j B).coeff_natDegree
    rw [natDegree_lameHermitePoly] at h
    rw [h, eval_one]
  -- the coefficients of `X^i`, `j + 1 < i`, have degree at most `s`
  have hlow (i : ℕ) (hi : j + 1 < i) : ∃ p : ℂ[X], p.natDegree ≤ s ∧
      ∀ B, p.eval B = (L.lameHermitePoly n B).coeff i := by
    rcases le_or_gt i n with hin | hin
    · obtain ⟨p, hp, -, hB⟩ := ih (n - i) (by omega) i (by omega)
      exact ⟨p, hp.trans (by omega), hB⟩
    · refine ⟨0, by simp, fun B ↦ ?_⟩
      rw [eval_zero, coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_lameHermitePoly])]
  obtain ⟨p₁, hp₁, hc₁, hB₁⟩ := ih s (by omega) (j + 1) (by omega)
  obtain ⟨p₂, hp₂, hB₂⟩ := hlow (j + 2) (by omega)
  obtain ⟨p₃, hp₃, hB₃⟩ := hlow (j + 3) (by omega)
  set d : ℂ := 2 * (2 * j + 1) * (j * (j + 1) - n * (n + 1)) with hd
  have hd₀ : d ≠ 0 := by
    have h : d = -(2 * (2 * j + 1) * ((s + 1) * (s + 2 * j + 2)) : ℕ) := by
      rw [hd, ← hj]
      push_cast
      ring
    rw [h, neg_ne_zero, Nat.cast_ne_zero]
    positivity
  refine ⟨C d⁻¹ * (C (4 * (j + 1) : ℂ) * (X * p₁) +
    (C (L.g₂ * (j + 1) * (j + 2) * (2 * j + 3) / 2) * p₂ +
      C (L.g₃ * (j + 1) * (j + 2) * (j + 3)) * p₃)), ?_, ?_, fun B ↦ ?_⟩
  · have hX : (X * p₁).natDegree ≤ s + 1 :=
      natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    refine (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le
      ((natDegree_C_mul_le _ _).trans hX) (natDegree_add_le_of_degree_le
        ((natDegree_C_mul_le _ _).trans (by omega)) ((natDegree_C_mul_le _ _).trans (by omega))))
  · rw [coeff_C_mul, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hp₂),
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hp₃), hc₁, inv_mul_eq_iff_eq_mul₀ hd₀, hd,
      ← hj, topCoeff_succ_left]
    ring
  · have h := L.coeff_lameProductOperator n B (L.lameHermitePoly n B) j
    rw [lameProductOperator_lameHermitePoly, coeff_zero, ← hd] at h
    rw [eval_C_mul, inv_mul_eq_iff_eq_mul₀ hd₀]
    simp only [eval_add, eval_mul, eval_C, eval_X, hB₁, hB₂, hB₃]
    linear_combination h

/-- **The coefficients of Hermite's polynomial.** For `j ≤ n`, the coefficient of `X^j` in Hermite's
polynomial of order `n` is a polynomial in `B` of degree `n - j`, with leading coefficient
`(-2)^{n-j} n! (2j - 1)‼ (n + j)! / ((2n - 1)‼ (2n)! (n - j)! j!)`. -/
theorem exists_eval_eq_coeff_lameHermitePoly {j : ℕ} (hj : j ≤ n) :
    ∃ p : ℂ[X], p.natDegree = n - j ∧
      p.leadingCoeff = (-2) ^ (n - j) * n ! * (2 * j - 1)‼ * (n + j)! /
        ((2 * n - 1)‼ * (2 * n)! * (n - j)! * j !) ∧
      ∀ B, p.eval B = (L.lameHermitePoly n B).coeff j := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨p, hp, hc, hB⟩ := L.exists_eval_eq_coeff_aux (r + j) r j rfl
  have hne : p.coeff r ≠ 0 := by
    rw [hc, topCoeff]
    simp [Nat.factorial_ne_zero, (Nat.doubleFactorial_pos _).ne']
  have hdeg : p.natDegree = r := hp.antisymm (le_natDegree_of_ne_zero hne)
  rw [Nat.add_sub_cancel]
  refine ⟨p, hdeg, ?_, hB⟩
  rw [leadingCoeff, hdeg, hc, topCoeff, add_assoc r j j, ← two_mul j]

/-! ### The invariant as a polynomial -/

/-- The constant term of the invariant polynomial of `F` is
`4B f₀² + 4g₃ f₀f₂ + g₂ f₀f₁ - g₃ f₁²`, where `f₀, f₁, f₂` are the lowest coefficients of `F`. -/
theorem coeff_zero_lameInvariantPoly (F : ℂ[X]) :
    (L.lameInvariantPoly n B F).coeff 0 = 4 * (B * F.coeff 0 ^ 2) +
      (4 * L.g₃ * (F.coeff 0 * F.coeff 2) + L.g₂ * (F.coeff 0 * F.coeff 1) -
        L.g₃ * F.coeff 1 ^ 2) := by
  have h₀ : F.eval 0 = F.coeff 0 := (coeff_zero_eq_eval_zero F).symm
  have h₁ : (derivative F).eval 0 = F.coeff 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    norm_num
  have h₂ : (derivative (derivative F)).eval 0 = 2 * F.coeff 2 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_derivative]
    norm_num
    ring
  rw [coeff_zero_eq_eval_zero, lameInvariantPoly_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, h₀, h₁, h₂]
  ring

private theorem exists_eval_eq_lameHermiteInvariant :
    ∃ R : ℂ[X], R.natDegree = 2 * n + 1 ∧ R.leadingCoeff = 4 / ((2 * n - 1)‼ : ℂ) ^ 4 ∧
      ∀ B, R.eval B = L.lameHermiteInvariant n B := by
  obtain ⟨p₀, hp₀, hl₀, hB₀⟩ := L.exists_eval_eq_coeff_lameHermitePoly n n.zero_le
  have hlow (i : ℕ) : ∃ p : ℂ[X], p.natDegree ≤ n ∧
      ∀ B, p.eval B = (L.lameHermitePoly n B).coeff i := by
    rcases le_or_gt i n with hin | hin
    · obtain ⟨p, hp, -, hB⟩ := L.exists_eval_eq_coeff_lameHermitePoly n hin
      exact ⟨p, hp.le.trans (Nat.sub_le _ _), hB⟩
    · refine ⟨0, by simp, fun B ↦ ?_⟩
      rw [eval_zero, coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_lameHermitePoly])]
  obtain ⟨p₁, hp₁, hB₁⟩ := hlow 1
  obtain ⟨p₂, hp₂, hB₂⟩ := hlow 2
  rw [Nat.sub_zero] at hp₀
  have hd : ((2 * n - 1)‼ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  have hlead : p₀.leadingCoeff ^ 2 = 1 / ((2 * n - 1)‼ : ℂ) ^ 4 := by
    have hf (m : ℕ) : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
    have h : p₀.leadingCoeff = (-1) ^ n / ((2 * n - 1)‼ : ℂ) ^ 2 := by
      have hs := hf (2 * n)
      rw [Nat.factorial_two_mul_eq_mul_doubleFactorial] at hs
      rw [hl₀, Nat.factorial_two_mul_eq_mul_doubleFactorial, neg_pow]
      simp only [Nat.sub_zero, add_zero, mul_zero, Nat.zero_sub, Nat.doubleFactorial,
        Nat.factorial_zero, Nat.cast_one, mul_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have := hf n
      field_simp
    rw [h, div_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, ← pow_mul]
  set T : ℂ[X] := C (4 * L.g₃) * (p₀ * p₂) + C L.g₂ * (p₀ * p₁) - C L.g₃ * p₁ ^ 2 with hT
  have hTdeg : T.natDegree ≤ 2 * n := by
    have h₂ := (natDegree_mul_le (p := p₀) (q := p₂)).trans (add_le_add hp₀.le hp₂)
    have h₁ := (natDegree_mul_le (p := p₀) (q := p₁)).trans (add_le_add hp₀.le hp₁)
    have h₃ := (natDegree_pow_le (p := p₁) (n := 2)).trans (Nat.mul_le_mul_left 2 hp₁)
    exact (natDegree_sub_le_of_le (natDegree_add_le_of_degree_le
      ((natDegree_C_mul_le _ _).trans h₂) ((natDegree_C_mul_le _ _).trans h₁))
      ((natDegree_C_mul_le _ _).trans h₃)).trans (by omega)
  have hne : p₀ ≠ 0 := by
    rintro rfl
    rw [leadingCoeff_zero, zero_pow two_ne_zero] at hlead
    exact div_ne_zero one_ne_zero (pow_ne_zero 4 hd) hlead.symm
  have hSdeg : (C 4 * (X * p₀ ^ 2)).natDegree = 2 * n + 1 := by
    rw [natDegree_C_mul (by norm_num : (4 : ℂ) ≠ 0), natDegree_X_mul (pow_ne_zero 2 hne),
      natDegree_pow, hp₀]
  have hlt : T.natDegree < (C 4 * (X * p₀ ^ 2)).natDegree := by omega
  refine ⟨C 4 * (X * p₀ ^ 2) + T, ?_, ?_, fun B ↦ ?_⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt hlt, hSdeg]
  · rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree hlt), leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_mul, leadingCoeff_X, leadingCoeff_pow, hlead]
    ring
  · rw [← coeff_C_zero (a := L.lameHermiteInvariant n B), ← lameInvariantPoly_lameHermitePoly,
      coeff_zero_lameInvariantPoly, hT]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, hB₀, hB₁, hB₂]

/-- **Hermite's invariant as a polynomial** `R` in the parameter `B`: the polynomial with the
values `R(B) = L.lameHermiteInvariant n B` (`PeriodPair.eval_lameHermiteInvariantPoly`,
`PeriodPair.eq_lameHermiteInvariantPoly_iff`). -/
noncomputable def lameHermiteInvariantPoly : ℂ[X] :=
  (L.exists_eval_eq_lameHermiteInvariant n).choose

/-- The values of `lameHermiteInvariantPoly` are Hermite's invariants. -/
@[simp]
theorem eval_lameHermiteInvariantPoly :
    (L.lameHermiteInvariantPoly n).eval B = L.lameHermiteInvariant n B :=
  (L.exists_eval_eq_lameHermiteInvariant n).choose_spec.2.2 B

/-- Hermite's invariant is a polynomial of degree `2n + 1` in `B`. -/
@[simp]
theorem natDegree_lameHermiteInvariantPoly :
    (L.lameHermiteInvariantPoly n).natDegree = 2 * n + 1 :=
  (L.exists_eval_eq_lameHermiteInvariant n).choose_spec.1

/-- The leading coefficient of Hermite's invariant as a polynomial in `B` is `4/((2n - 1)‼)⁴`. -/
@[simp]
theorem leadingCoeff_lameHermiteInvariantPoly :
    (L.lameHermiteInvariantPoly n).leadingCoeff = 4 / ((2 * n - 1)‼ : ℂ) ^ 4 :=
  (L.exists_eval_eq_lameHermiteInvariant n).choose_spec.2.1

theorem lameHermiteInvariantPoly_ne_zero : L.lameHermiteInvariantPoly n ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by simp)

/-- A polynomial is `lameHermiteInvariantPoly` if and only if its values are Hermite's invariants.
-/
theorem eq_lameHermiteInvariantPoly_iff {R : ℂ[X]} :
    R = L.lameHermiteInvariantPoly n ↔ ∀ B, R.eval B = L.lameHermiteInvariant n B :=
  ⟨fun h B ↦ by rw [h, eval_lameHermiteInvariantPoly],
    fun h ↦ Polynomial.funext fun B ↦ by rw [h, eval_lameHermiteInvariantPoly]⟩

/-- The parameters `B` with vanishing Hermite invariant are the roots of
`lameHermiteInvariantPoly`. -/
theorem setOf_lameHermiteInvariant_eq_zero :
    {B | L.lameHermiteInvariant n B = 0} = (L.lameHermiteInvariantPoly n).rootSet ℂ := by
  ext B
  rw [mem_rootSet_of_ne (L.lameHermiteInvariantPoly_ne_zero n), coe_aeval_eq_eval,
    eval_lameHermiteInvariantPoly, Set.mem_ofPred_eq]

/-- Hermite's invariant vanishes for finitely many values of `B`. -/
theorem finite_setOf_lameHermiteInvariant_eq_zero :
    {B | L.lameHermiteInvariant n B = 0}.Finite := by
  rw [setOf_lameHermiteInvariant_eq_zero]
  exact rootSet_finite _ _

/-- Hermite's invariant vanishes for at most `2n + 1` values of `B`. -/
theorem ncard_setOf_lameHermiteInvariant_eq_zero_le :
    {B | L.lameHermiteInvariant n B = 0}.ncard ≤ 2 * n + 1 := by
  rw [setOf_lameHermiteInvariant_eq_zero, ← natDegree_lameHermiteInvariantPoly L n]
  exact ncard_rootSet_le _ _

/-! ### The zeros of the invariant -/

/-- The invariant at `u` depends only on the germ of the function at `u`. -/
theorem lameInvariant_congr {X Y : ℂ → ℂ} {u : ℂ} (h : X =ᶠ[𝓝 u] Y) :
    L.lameInvariant n B X u = L.lameInvariant n B Y u := by
  rw [lameInvariant_def, lameInvariant_def, h.deriv.deriv_eq, h.deriv_eq, h.eq_of_nhds]

/-- **The invariant of a square**: for `Λ` analytic at `u`, the invariant
`X′² - 2XX′′ + 4(n(n + 1)℘ + B)X²` of `X = Λ²` is `4Λ³((n(n + 1)℘ + B)Λ - Λ′′)` at `u`. -/
theorem lameInvariant_sq {Λ : ℂ → ℂ} {u : ℂ} (hΛ : AnalyticAt ℂ Λ u) :
    L.lameInvariant n B (fun v ↦ Λ v ^ 2) u =
      4 * Λ u ^ 3 * (((n * (n + 1) : ℂ) * ℘[L] u + B) * Λ u - deriv (deriv Λ) u) := by
  have h₁ : deriv (fun v ↦ Λ v ^ 2) =ᶠ[𝓝 u] fun v ↦ 2 * (Λ v * deriv Λ v) := by
    filter_upwards [hΛ.eventually_analyticAt] with v hv
    rw [(hv.differentiableAt.hasDerivAt.fun_pow 2).deriv]
    push_cast
    ring
  have h₂ : deriv (fun v ↦ 2 * (Λ v * deriv Λ v)) u =
      2 * (deriv Λ u * deriv Λ u + Λ u * deriv (deriv Λ) u) :=
    ((hΛ.differentiableAt.hasDerivAt.fun_mul
      hΛ.deriv.differentiableAt.hasDerivAt).const_mul 2).deriv
  rw [lameInvariant_def, h₁.deriv_eq, h₁.eq_of_nhds, h₂]
  ring

/-- **The zeros of Hermite's invariant** (Whittaker–Watson §23.7, p. 571, case (I)). Hermite's
invariant vanishes at `B` if and only if on some nonempty open set off the lattice Lamé's equation
`Λ′′ = (n(n + 1)℘ + B)Λ` has a solution `Λ` with `Λ² = F(℘)`, `F` Hermite's polynomial. -/
theorem lameHermiteInvariant_eq_zero_iff :
    L.lameHermiteInvariant n B = 0 ↔
      ∃ U : Set ℂ, IsOpen U ∧ U.Nonempty ∧ Disjoint U L.lattice ∧ ∃ Λ : ℂ → ℂ,
        L.IsLameWeierstrassSolution n B Λ U ∧
          ∀ u ∈ U, Λ u ^ 2 = (L.lameHermitePoly n B).eval (℘[L] u) := by
  set F := L.lameHermitePoly n B with hF
  -- on `U`, the invariant of `Λ²` is Hermite's invariant
  have key {U : Set ℂ} (hU : IsOpen U) (hUL : Disjoint U L.lattice) {Λ : ℂ → ℂ}
      (hsq : ∀ u ∈ U, Λ u ^ 2 = F.eval (℘[L] u)) {u : ℂ} (hu : u ∈ U) :
      L.lameInvariant n B (fun v ↦ Λ v ^ 2) u = L.lameHermiteInvariant n B := by
    rw [L.lameInvariant_congr n B (eventually_of_mem (hU.mem_nhds hu) hsq), hF,
      L.lameInvariant_lameHermitePoly n B (Set.disjoint_left.1 hUL hu)]
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- a ball off the lattice on which `F(℘)` has no zero
    obtain ⟨u₀, hu₀, hF₀⟩ := ((L.eventually_notMem_lattice 0).and
      ((L.eventually_codiscrete_eval_weierstrassP_ne_zero
        (L.monic_lameHermitePoly n B).ne_zero).filter_mono (nhdsNE_le_codiscrete 0))).exists
    have hev : ∀ᶠ u in 𝓝 u₀, u ∉ L.lattice ∧ F.eval (℘[L] u) ≠ 0 :=
      (show ∀ᶠ u in 𝓝 u₀, u ∉ L.lattice from L.isClosed_lattice.isOpen_compl.mem_nhds hu₀).and
        ((L.hasDerivAt_eval_weierstrassP F hu₀).continuousAt.eventually_ne hF₀)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have hdiff : DifferentiableOn ℂ (fun u ↦ F.eval (℘[L] u)) (Metric.ball u₀ ε) := fun u hu ↦
      (L.hasDerivAt_eval_weierstrassP F (hball u hu).1).differentiableAt.differentiableWithinAt
    obtain ⟨Λ, hΛ, hsq⟩ := TauCeti.exists_differentiableOn_pow_eq
      (Convex.isSimplyConnected (convex_ball u₀ ε) (Metric.nonempty_ball.2 hε))
      Metric.isOpen_ball hdiff
      (by rintro ⟨u, hu, h0⟩; exact (hball u hu).2 h0) two_ne_zero
    have hdisj : Disjoint (Metric.ball u₀ ε) L.lattice :=
      Set.disjoint_left.2 fun u hu ↦ (hball u hu).1
    refine ⟨_, Metric.isOpen_ball, ⟨u₀, Metric.mem_ball_self hε⟩, hdisj, Λ,
      (L.isLameWeierstrassSolution_def n B).2 ⟨hΛ, fun u hu ↦ ?_⟩, hsq⟩
    have hΛu : Λ u ≠ 0 := fun h0 ↦ (hball u hu).2 ((hsq hu).symm.trans (by simp [h0]))
    have hinv := key Metric.isOpen_ball hdisj hsq hu
    rw [h, L.lameInvariant_sq n B (hΛ.analyticAt (Metric.isOpen_ball.mem_nhds hu)),
      mul_eq_zero, or_iff_right (mul_ne_zero (by norm_num) (pow_ne_zero 3 hΛu)),
      sub_eq_zero] at hinv
    exact hinv.symm
  · rintro ⟨U, hU, ⟨u, hu⟩, hUL, Λ, hΛ, hsq⟩
    rw [isLameWeierstrassSolution_def] at hΛ
    rw [← key hU hUL hsq hu, L.lameInvariant_sq n B (hΛ.1.analyticAt (hU.mem_nhds hu)),
      hΛ.2 u hu, sub_self, mul_zero]

end PeriodPair
