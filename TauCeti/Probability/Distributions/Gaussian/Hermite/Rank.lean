/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Hermite coefficients and Hermite rank

For a real function `f`, the `q`-th Hermite coefficient is
`a_q = (1 / q!) ∫ f He_q dγ` against the standard Gaussian measure `γ = N(0, 1)`, where `He_q` is
the probabilists' Hermite polynomial (Mathlib's `Polynomial.hermite`). For `f ∈ L²(γ)` these are
the coefficients of the expansion `f = ∑_q a_q He_q` (`TauCeti.hasSum_gaussianHermite_expansion`
writes it in the normalized basis `He_q / √(q!)`). The Hermite rank of `f` is the least `q ≥ 1`
with `a_q ≠ 0`, and `0` when every `a_q` with `q ≥ 1` vanishes. It is the rank that enters the
Breuer–Major theorem.

## Main definitions

* `TauCeti.hermiteCoeff f q`: the Hermite coefficient `a_q = (1 / q!) ∫ f He_q dγ`.
* `TauCeti.hermiteRank f`: the least `q ≥ 1` with `a_q ≠ 0`, and `0` if there is none.

## Main results

* `TauCeti.hermiteCoeff_hermite`: the coefficients of `He_n` are `δ_{nq}`.
* `TauCeti.hermiteRank_eq_iff`: `hermiteRank f = d ≥ 1` exactly when `a_d ≠ 0` and `a_q = 0`
  for `1 ≤ q < d`; `TauCeti.hermiteRank_eq_zero_iff`: the rank is `0` exactly when `a_q = 0` for
  every `q ≥ 1`.
* `TauCeti.hermiteRank_hermite`: `He_q` has Hermite rank `q`.
* `TauCeti.hermiteRank_abs_sub`: `|x| - √(2/π)` has Hermite rank `2`, with
  `a₁ = 0` and `a₂ = √(2/π) / 2`.

## References

* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, (7.2.1), Definition 7.2.1 and Example 7.2.2, p. 129.
* D. Nualart and E. Nualart, *Introduction to Malliavin Calculus*, Cambridge University Press,
  2018, p. 143.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial Real

namespace TauCeti

/-- The `q`-th Hermite coefficient `a_q = (1 / q!) ∫ f He_q dγ` of a real function `f` against
the standard Gaussian measure, so that `f = ∑_q a_q He_q` in `L²(γ)`. It is `0` when
`f He_q` is not integrable. -/
@[expose]
noncomputable def hermiteCoeff (f : ℝ → ℝ) (q : ℕ) : ℝ :=
  (∫ x, f x * aeval x (hermite q) ∂gaussianReal 0 1) / q.factorial

/-- The defining formula of `hermiteCoeff`. -/
theorem hermiteCoeff_def (f : ℝ → ℝ) (q : ℕ) :
    hermiteCoeff f q = (∫ x, f x * aeval x (hermite q) ∂gaussianReal 0 1) / q.factorial :=
  rfl

/-- The `0`-th Hermite coefficient is the Gaussian mean. -/
theorem hermiteCoeff_zero_right (f : ℝ → ℝ) :
    hermiteCoeff f 0 = ∫ x, f x ∂gaussianReal 0 1 := by
  simp [hermiteCoeff_def]

/-- The Hermite coefficients of the zero function vanish. -/
@[simp]
theorem hermiteCoeff_zero (q : ℕ) : hermiteCoeff 0 q = 0 := by
  simp [hermiteCoeff_def]

/-- Hermite coefficients are homogeneous. -/
theorem hermiteCoeff_const_mul (c : ℝ) (f : ℝ → ℝ) (q : ℕ) :
    hermiteCoeff (fun x ↦ c * f x) q = c * hermiteCoeff f q := by
  simp_rw [hermiteCoeff_def, mul_assoc, integral_const_mul, mul_div_assoc]

/-- Hermite coefficients are additive on functions `f`, `g` for which `f He_q` and `g He_q` are
integrable. -/
theorem hermiteCoeff_add {f g : ℝ → ℝ} {q : ℕ}
    (hf : Integrable (fun x ↦ f x * aeval x (hermite q)) (gaussianReal 0 1))
    (hg : Integrable (fun x ↦ g x * aeval x (hermite q)) (gaussianReal 0 1)) :
    hermiteCoeff (fun x ↦ f x + g x) q = hermiteCoeff f q + hermiteCoeff g q := by
  simp_rw [hermiteCoeff_def, add_mul, integral_add hf hg, add_div]

/-- Hermite coefficients are subtractive on functions `f`, `g` for which `f He_q` and `g He_q`
are integrable. -/
theorem hermiteCoeff_sub {f g : ℝ → ℝ} {q : ℕ}
    (hf : Integrable (fun x ↦ f x * aeval x (hermite q)) (gaussianReal 0 1))
    (hg : Integrable (fun x ↦ g x * aeval x (hermite q)) (gaussianReal 0 1)) :
    hermiteCoeff (fun x ↦ f x - g x) q = hermiteCoeff f q - hermiteCoeff g q := by
  simp_rw [hermiteCoeff_def, sub_mul, integral_sub hf hg, sub_div]

/-- The Hermite coefficients of `He_n` are `1` at `q = n` and `0` elsewhere, by the orthogonality
relation `∫ He_n He_q dγ = n! δ_{nq}`. -/
@[simp]
theorem hermiteCoeff_hermite (n q : ℕ) :
    hermiteCoeff (fun x ↦ aeval x (hermite n)) q = if n = q then 1 else 0 := by
  rw [hermiteCoeff_def, integral_hermite_mul_hermite_gaussianReal]
  split_ifs with h
  · subst h
    exact div_self (Nat.cast_ne_zero.2 n.factorial_ne_zero)
  · exact zero_div _

/-- The Hermite coefficients of a constant `c` are `c` at `q = 0` and `0` elsewhere. -/
@[simp]
theorem hermiteCoeff_const (c : ℝ) (q : ℕ) :
    hermiteCoeff (fun _ ↦ c) q = if q = 0 then c else 0 := by
  have h₁ : hermiteCoeff (fun _ ↦ 1) q = if 0 = q then 1 else 0 := by
    simpa using hermiteCoeff_hermite 0 q
  have h := hermiteCoeff_const_mul c (fun _ ↦ 1) q
  simp only [mul_one] at h
  rw [h, h₁]
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · simp [hq, Ne.symm hq]

/-- The Hermite rank of a real function `f`: the least `q ≥ 1` with a nonzero Hermite coefficient
`hermiteCoeff f q`, and `0` when every such coefficient vanishes. -/
@[expose]
noncomputable def hermiteRank (f : ℝ → ℝ) : ℕ :=
  sInf {q | 1 ≤ q ∧ hermiteCoeff f q ≠ 0}

/-- The defining formula of `hermiteRank`. -/
theorem hermiteRank_def (f : ℝ → ℝ) :
    hermiteRank f = sInf {q | 1 ≤ q ∧ hermiteCoeff f q ≠ 0} :=
  rfl

/-- The Hermite rank is at most every `q ≥ 1` with a nonzero coefficient. -/
theorem hermiteRank_le {f : ℝ → ℝ} {q : ℕ} (hq : 1 ≤ q) (h : hermiteCoeff f q ≠ 0) :
    hermiteRank f ≤ q :=
  Nat.sInf_le ⟨hq, h⟩

/-- The Hermite coefficients of order `1 ≤ q` below the rank vanish. -/
theorem hermiteCoeff_eq_zero_of_lt_hermiteRank {f : ℝ → ℝ} {q : ℕ} (hq : 1 ≤ q)
    (h : q < hermiteRank f) : hermiteCoeff f q = 0 := by
  by_contra h'
  exact (hermiteRank_le hq h').not_gt h

/-- The Hermite rank is `0` exactly when every Hermite coefficient of order `q ≥ 1` vanishes. -/
theorem hermiteRank_eq_zero_iff {f : ℝ → ℝ} :
    hermiteRank f = 0 ↔ ∀ q, 1 ≤ q → hermiteCoeff f q = 0 := by
  rw [hermiteRank_def, Nat.sInf_eq_zero]
  constructor
  · rintro (⟨h, -⟩ | h) q hq
    · exact absurd h (by norm_num)
    · by_contra h'
      exact (Set.eq_empty_iff_forall_notMem.1 h) q ⟨hq, h'⟩
  · intro h
    exact Or.inr (Set.eq_empty_iff_forall_notMem.2 fun q hq ↦ hq.2 (h q hq.1))

/-- A nonzero Hermite rank is at least `1`. -/
theorem one_le_hermiteRank {f : ℝ → ℝ} (h : hermiteRank f ≠ 0) : 1 ≤ hermiteRank f :=
  Nat.one_le_iff_ne_zero.2 h

/-- If the Hermite rank is nonzero, the coefficient of that order is nonzero. -/
theorem hermiteCoeff_hermiteRank_ne_zero {f : ℝ → ℝ} (h : hermiteRank f ≠ 0) :
    hermiteCoeff f (hermiteRank f) ≠ 0 := by
  have hne : {q | 1 ≤ q ∧ hermiteCoeff f q ≠ 0}.Nonempty := by
    by_contra hne
    exact h (by rw [hermiteRank_def, Set.not_nonempty_iff_eq_empty.1 hne, Nat.sInf_empty])
  exact (Nat.sInf_mem hne).2

/-- **Characterization of the Hermite rank.** For `d ≥ 1`, `hermiteRank f = d` exactly when the
coefficient of order `d` is nonzero and those of orders `1 ≤ q < d` vanish. -/
theorem hermiteRank_eq_iff {f : ℝ → ℝ} {d : ℕ} (hd : 1 ≤ d) :
    hermiteRank f = d ↔ hermiteCoeff f d ≠ 0 ∧ ∀ q, 1 ≤ q → q < d → hermiteCoeff f q = 0 := by
  constructor
  · rintro rfl
    exact ⟨hermiteCoeff_hermiteRank_ne_zero (by omega),
      fun q hq hlt ↦ hermiteCoeff_eq_zero_of_lt_hermiteRank hq hlt⟩
  · rintro ⟨hd', hlt⟩
    refine le_antisymm (hermiteRank_le hd hd') (le_of_not_gt fun hr ↦ ?_)
    rcases Nat.eq_zero_or_pos (hermiteRank f) with h0 | hpos
    · exact hd' (hermiteRank_eq_zero_iff.1 h0 d hd)
    · exact hermiteCoeff_hermiteRank_ne_zero hpos.ne' (hlt _ hpos hr)

/-- **The Hermite rank of `He_q`** is `q`; for `q = 0` this is the convention that a function
with no nonzero coefficient of order `≥ 1` has rank `0`. -/
theorem hermiteRank_hermite (q : ℕ) : hermiteRank (fun x ↦ aeval x (hermite q)) = q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact hermiteRank_eq_zero_iff.2 fun n hn ↦ by simp; omega
  · exact (hermiteRank_eq_iff hq).2 ⟨by simp, fun n _ hn ↦ by simp; omega⟩

/-- The first Hermite coefficient of `|x| - √(2/π)` vanishes, since `(|x| - √(2/π)) x` is odd. -/
theorem hermiteCoeff_abs_sub_one : hermiteCoeff (fun x ↦ |x| - √(2 / π)) 1 = 0 := by
  have h := IsGaussian.integral_comp_sub_eq_zero_of_odd (gaussianReal 0 1)
    (f := fun x : ℝ ↦ (|x| - √(2 / π)) * x) fun x ↦ by simp only [abs_neg]; ring
  simp only [id_eq, integral_id_gaussianReal, sub_zero] at h
  simp only [hermiteCoeff_def, hermite_one, aeval_X, Nat.factorial_one, Nat.cast_one, div_one, h]

/-- The second Hermite coefficient of `|x| - √(2/π)` is `√(2/π) / 2`: with `E|X| = √(2/π)`,
`E|X|³ = 2 √(2/π)` and `E X² = 1` for `X ∼ N(0, 1)`, `E[(|X| - √(2/π)) (X² - 1)] = √(2/π)`. -/
theorem hermiteCoeff_abs_sub_two : hermiteCoeff (fun x ↦ |x| - √(2 / π)) 2 = √(2 / π) / 2 := by
  set c := √(2 / π) with hc
  have hpt (x : ℝ) : (|x| - c) * aeval x (hermite 2) = |x| ^ 3 - |x| - c * x ^ 2 + c := by
    rw [show aeval x (hermite 2) = x ^ 2 - 1 by
      rw [hermite_add_two 0, hermite_one, hermite_zero]; simp [pow_two], ← sq_abs x]
    ring
  have h3 : ∫ x, |x| ^ 3 ∂gaussianReal 0 1 = 2 * c := by
    have h := Probability.integral_abs_sub_pow_gaussianReal 0 1 3
    simp only [sub_zero, NNReal.coe_one, mul_one, Nat.cast_ofNat] at h
    rw [h, show ((3 : ℝ) + 1) / 2 = 1 + 1 by norm_num, Gamma_add_one one_ne_zero, Gamma_one,
      mul_one, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add two_pos, rpow_one,
      ← sqrt_eq_rpow, hc, sqrt_div' _ pi_pos.le]
    ring
  have h1 : ∫ x, |x| ∂gaussianReal 0 1 = c := by
    have h := Probability.integral_abs_gaussianReal 1
    rwa [NNReal.coe_one, mul_one] at h
  have h2 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using Probability.integral_sub_pow_two_mul_gaussianReal 0 1 1
  have i3 : Integrable (fun x : ℝ ↦ |x| ^ 3) (gaussianReal 0 1) := by
    simpa using IsGaussian.hasGaussianLaw_id.integrable_abs_sub_pow_gaussianReal 0 3
  have i31 : Integrable (fun x : ℝ ↦ |x| ^ 3 - |x|) (gaussianReal 0 1) :=
    i3.sub (Probability.integrable_abs_gaussianReal 0 1)
  have i2 : Integrable (fun x : ℝ ↦ c * x ^ 2) (gaussianReal 0 1) :=
    (integrable_pow_gaussianReal 0 1 2).const_mul c
  have i312 : Integrable (fun x : ℝ ↦ |x| ^ 3 - |x| - c * x ^ 2) (gaussianReal 0 1) := i31.sub i2
  rw [hermiteCoeff_def, funext hpt, integral_add i312 (integrable_const c), integral_sub i31 i2,
    integral_sub i3 (Probability.integrable_abs_gaussianReal 0 1), integral_const_mul, h3, h1, h2,
    integral_const, probReal_univ, smul_eq_mul, one_mul, Nat.factorial_two, Nat.cast_ofNat]
  ring

/-- **The Hermite rank of `|x| - √(2/π)`** is `2`: its first coefficient vanishes and its second
is `√(2/π) / 2 ≠ 0`. -/
theorem hermiteRank_abs_sub : hermiteRank (fun x ↦ |x| - √(2 / π)) = 2 := by
  refine (hermiteRank_eq_iff one_le_two).2 ⟨?_, fun q hq hq2 ↦ ?_⟩
  · rw [hermiteCoeff_abs_sub_two]
    positivity
  · obtain rfl : q = 1 := by omega
    exact hermiteCoeff_abs_sub_one

end TauCeti
