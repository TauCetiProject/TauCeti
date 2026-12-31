/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Additive.Dissociation
public import TauCeti.MeasureTheory.Integral.AddChar
public import TauCeti.Probability.Moments.SubGaussian.Vector
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Moments.SubGaussian.EvenMoment

/-!
# Dissociated characters and Rudin's inequality

Let `G` be an abelian group with an invariant probability measure `μ`, for instance a compact
abelian group with its Haar probability measure, and let `Δ` be a finite dissociated set of
measurable characters `ψ : AddChar G Circle`: distinct subsets of `Δ` have distinct products. Such
characters behave like independent random phases. Precisely, the Riesz products
`∏ ψ ∈ Δ, (a ψ + Re (d ψ * ψ x))` have integral `∏ ψ ∈ Δ, a ψ`. Comparing exponentials with Riesz
products shows that a character sum `f = ∑ ψ ∈ Δ, c ψ * ψ` is a sub-Gaussian complex random
variable with variance proxy `‖f‖₂² = ∑ ψ ∈ Δ, ‖c ψ‖ ^ 2`, and hence that all its even moments are
controlled by the second one. This is **Rudin's inequality** `‖f‖_{2m} ≤ √(2 e m) ‖f‖₂`.

Rudin's inequality is the input to Chang's lemma on the structure of large Fourier spectra.

## Main results

* `MulDissociated.integral_prod_add_re_mul`: the integral of a Riesz product over dissociated
  characters. Mathlib's `AddDissociated.randomisation` is the analogue for averages over a finite
  group.
* `MulDissociated.integral_exp_re_sum_mul_le`: the exponential moment bound
  `∫ x, exp (Re (∑ ψ ∈ Δ, c ψ * ψ x)) ∂μ ≤ exp ((∑ ψ ∈ Δ, ‖c ψ‖ ^ 2) / 2)`.
* `MulDissociated.isSubgaussianVector_sum_mul`: a sum of dissociated characters is sub-Gaussian.
* `MulDissociated.integral_norm_sum_mul_pow_le`, `MulDissociated.eLpNorm_sum_mul_le`: Rudin's
  inequality.

## References

* W. Rudin, *Trigonometric series with gaps*, J. Math. Mech. 9 (1960), 203–227.
* T. Sanders, *The structure theory of set addition revisited*, Bull. Amer. Math. Soc. 50 (2013),
  93–127.
* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge University Press, 2006, §4.5.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal NNReal

namespace MulDissociated

variable {G : Type*} [AddCommGroup G]

/-- A product over `u` of the terms `d ψ * ψ x` and over `v` of their conjugates is a multiple of
the character `(∏ ψ ∈ u, ψ) / ∏ ψ ∈ v, ψ`. -/
private theorem prod_mul_prod_conj_eq (u v : Finset (AddChar G Circle)) (d : AddChar G Circle → ℂ)
    (x : G) :
    (∏ ψ ∈ u, d ψ * ψ x) * ∏ ψ ∈ v, conj (d ψ * ψ x) =
      ((∏ ψ ∈ u, d ψ) * ∏ ψ ∈ v, conj (d ψ)) *
        (((∏ ψ ∈ u, ψ) / ∏ ψ ∈ v, ψ : AddChar G Circle) x : ℂ) := by
  have hprod (s : Finset (AddChar G Circle)) :
      (((∏ ψ ∈ s, ψ : AddChar G Circle) x : Circle) : ℂ) = ∏ ψ ∈ s, (ψ x : ℂ) := by
    rw [AddChar.prod_eq_sum, AddChar.sum_apply]
    exact map_prod Circle.coeHom _ _
  rw [AddChar.div_apply', Circle.coe_div, div_eq_mul_inv, ← Circle.coe_inv, Circle.coe_inv_eq_conj,
    hprod, hprod, map_prod]
  simp only [map_mul, prod_mul_distrib]
  ring

variable [MeasurableSpace G] [MeasurableAdd G] {μ : Measure G} [μ.IsAddLeftInvariant]
  [IsProbabilityMeasure μ] {Δ : Finset (AddChar G Circle)}

/-- For `u ⊆ t ⊆ Δ` with `t` nonempty and `Δ` dissociated, `∏ ψ ∈ u, ψ` and `∏ ψ ∈ t \ u, ψ` are
different characters, hence orthogonal. -/
private theorem integral_prod_mul_prod_conj_eq_zero [DecidableEq (AddChar G Circle)]
    (hΔ : MulDissociated (Δ : Set (AddChar G Circle))) {t u : Finset (AddChar G Circle)}
    (ht : t ⊆ Δ) (hu : u ⊆ t) (ht₀ : t.Nonempty) (d : AddChar G Circle → ℂ) :
    ∫ x, (∏ ψ ∈ u, d ψ * ψ x) * ∏ ψ ∈ t \ u, conj (d ψ * ψ x) ∂μ = 0 := by
  have hne : ∏ ψ ∈ u, ψ ≠ ∏ ψ ∈ t \ u, ψ := fun h ↦
    sdiff_ne_right.2 (.inl ht₀.ne_empty)
      (hΔ (coe_subset.2 (hu.trans ht)) (coe_subset.2 (sdiff_subset.trans ht)) h).symm
  simp_rw [prod_mul_prod_conj_eq, integral_const_mul]
  rw [AddChar.integral_eq_ite, ite_eq_right (div_eq_one.not.2 hne), mul_zero]

/-- **Riesz products over dissociated characters.** If `Δ` is a finite dissociated set of
characters of an abelian group with invariant probability measure `μ`, then the factors
`a ψ + Re (d ψ * ψ x)`, `ψ ∈ Δ`, integrate as if they were independent:
`∫ x, ∏ ψ ∈ Δ, (a ψ + Re (d ψ * ψ x)) ∂μ = ∏ ψ ∈ Δ, a ψ`. -/
theorem integral_prod_add_re_mul (hΔ : MulDissociated (Δ : Set (AddChar G Circle)))
    (hmeas : ∀ ψ ∈ Δ, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ)
    (a : AddChar G Circle → ℝ) (d : AddChar G Circle → ℂ) :
    ∫ x, ∏ ψ ∈ Δ, (a ψ + (d ψ * ψ x).re) ∂μ = ∏ ψ ∈ Δ, a ψ := by
  classical
  -- `F t u` collects the terms `d ψ * ψ` for `ψ ∈ u` and their conjugates for `ψ ∈ t \ u`.
  let F (t u : Finset (AddChar G Circle)) (x : G) : ℂ :=
    (∏ ψ ∈ u, d ψ * ψ x) * ∏ ψ ∈ t \ u, conj (d ψ * ψ x)
  have hexp (x : G) : ((∏ ψ ∈ Δ, (a ψ + (d ψ * ψ x).re) : ℝ) : ℂ) =
      ∑ t ∈ Δ.powerset, ∑ u ∈ t.powerset, (∏ ψ ∈ Δ \ t, (a ψ : ℂ)) / 2 ^ #t * F t u x := by
    push_cast
    simp_rw [Complex.re_eq_add_conj, add_comm (a _ : ℂ), prod_add _ _ Δ, prod_div_distrib,
      prod_const, prod_add, ← mul_sum]
    exact sum_congr rfl fun t _ ↦ by ring
  have hint {t u : Finset (AddChar G Circle)} (ht : t ⊆ Δ) (hu : u ⊆ t) :
      Integrable (F t u) μ := by
    refine .of_bound (((Finset.aestronglyMeasurable_fun_prod _ fun ψ hψ ↦
      (hmeas ψ (ht (hu hψ))).const_mul _)).mul (Finset.aestronglyMeasurable_fun_prod _ fun ψ hψ ↦
        Complex.continuous_conj.comp_aestronglyMeasurable
          ((hmeas ψ (ht (sdiff_subset hψ))).const_mul _)))
      ((∏ ψ ∈ u, ‖d ψ‖) * ∏ ψ ∈ t \ u, ‖d ψ‖) (.of_forall fun x ↦ ?_)
    simp [F]
  refine Complex.ofReal_injective ?_
  rw [← integral_complex_ofReal]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun t ht ↦ integrable_finsetSum _ fun u hu ↦
    (hint (mem_powerset.1 ht) (mem_powerset.1 hu)).const_mul _]
  rw [sum_eq_single_of_mem ∅ (empty_mem_powerset Δ) fun t ht ht₀ ↦ ?_]
  · simp [F]
  · rw [integral_finsetSum _ fun u hu ↦
      (hint (mem_powerset.1 ht) (mem_powerset.1 hu)).const_mul _]
    refine sum_eq_zero fun u hu ↦ ?_
    rw [integral_const_mul, hΔ.integral_prod_mul_prod_conj_eq_zero (mem_powerset.1 ht)
      (mem_powerset.1 hu) (ne_empty_iff_nonempty.1 ht₀), mul_zero]

/-- **Exponential moments of a sum of dissociated characters.** If `Δ` is a finite dissociated set
of characters of an abelian group with invariant probability measure `μ`, then
`∫ x, exp (Re (∑ ψ ∈ Δ, c ψ * ψ x)) ∂μ ≤ exp ((∑ ψ ∈ Δ, ‖c ψ‖ ^ 2) / 2)`. -/
theorem integral_exp_re_sum_mul_le (hΔ : MulDissociated (Δ : Set (AddChar G Circle)))
    (hmeas : ∀ ψ ∈ Δ, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ) (c : AddChar G Circle → ℂ) :
    ∫ x, Real.exp (∑ ψ ∈ Δ, c ψ * ψ x).re ∂μ ≤ Real.exp ((∑ ψ ∈ Δ, ‖c ψ‖ ^ 2) / 2) := by
  -- Each factor is at most `cosh ‖c ψ‖ + Re (d ψ * ψ x)`, by convexity of the exponential.
  let d (ψ : AddChar G Circle) : ℂ := Real.sinh ‖c ψ‖ * (c ψ / ‖c ψ‖)
  have hfac (ψ : AddChar G Circle) (x : G) :
      Real.exp (c ψ * ψ x).re ≤ Real.cosh ‖c ψ‖ + (d ψ * ψ x).re := by
    have ht : |(c ψ / ‖c ψ‖ * ψ x).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (by
      simpa using div_self_le_one ‖c ψ‖)
    have hmul : (c ψ / ‖c ψ‖ * ψ x).re * ‖c ψ‖ = (c ψ * ψ x).re := by
      rw [← Complex.re_mul_ofReal, mul_right_comm]
      congr 2
      exact div_mul_cancel_of_imp fun h ↦ by simpa using h
    have hd : (d ψ * ψ x).re = (c ψ / ‖c ψ‖ * ψ x).re * Real.sinh ‖c ψ‖ := by
      rw [mul_assoc, Complex.re_ofReal_mul, mul_comm]
    rw [← hmul, hd]
    exact Real.exp_mul_le_cosh_add_mul_sinh ht _
  have hprod (x : G) : Real.exp (∑ ψ ∈ Δ, c ψ * ψ x).re ≤
      ∏ ψ ∈ Δ, (Real.cosh ‖c ψ‖ + (d ψ * ψ x).re) := by
    rw [Complex.re_sum, Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun ψ _ ↦ hfac ψ x
  have hint : Integrable (fun x ↦ ∏ ψ ∈ Δ, (Real.cosh ‖c ψ‖ + (d ψ * ψ x).re)) μ := by
    refine .of_bound (Finset.aestronglyMeasurable_fun_prod _ fun ψ hψ ↦
      aestronglyMeasurable_const.add (Complex.continuous_re.comp_aestronglyMeasurable
        ((hmeas ψ hψ).const_mul _))) (∏ ψ ∈ Δ, (Real.cosh ‖c ψ‖ + ‖d ψ‖))
      (.of_forall fun x ↦ ?_)
    rw [norm_prod]
    refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ψ _ ↦ (norm_add_le _ _).trans ?_
    rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
    gcongr
    exact (Complex.abs_re_le_norm _).trans (by simp)
  calc ∫ x, Real.exp (∑ ψ ∈ Δ, c ψ * ψ x).re ∂μ
      ≤ ∫ x, ∏ ψ ∈ Δ, (Real.cosh ‖c ψ‖ + (d ψ * ψ x).re) ∂μ :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ (Real.exp_pos _).le) hint (.of_forall hprod)
    _ = ∏ ψ ∈ Δ, Real.cosh ‖c ψ‖ := hΔ.integral_prod_add_re_mul hmeas _ _
    _ ≤ ∏ ψ ∈ Δ, Real.exp (‖c ψ‖ ^ 2 / 2) :=
        prod_le_prod₀ (fun _ _ ↦ (Real.cosh_pos _).le) fun _ _ ↦ Real.cosh_le_exp_half_sq _
    _ = Real.exp ((∑ ψ ∈ Δ, ‖c ψ‖ ^ 2) / 2) := by rw [← Real.exp_sum, sum_div]

/-- **A sum of dissociated characters is sub-Gaussian.** If `Δ` is a finite dissociated set of
characters of an abelian group with invariant probability measure `μ`, then the complex random
variable `∑ ψ ∈ Δ, c ψ * ψ` is sub-Gaussian with variance proxy `∑ ψ ∈ Δ, ‖c ψ‖ ^ 2`, its second
moment. -/
theorem isSubgaussianVector_sum_mul (hΔ : MulDissociated (Δ : Set (AddChar G Circle)))
    (hmeas : ∀ ψ ∈ Δ, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ) (c : AddChar G Circle → ℂ) :
    TauCeti.IsSubgaussianVector (fun x ↦ ∑ ψ ∈ Δ, c ψ * ψ x) (∑ ψ ∈ Δ, ‖c ψ‖₊ ^ 2) μ := by
  refine TauCeti.isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.2 fun u ↦ ?_
  have hsum (t : ℝ) (x : G) : t * (star u * ∑ ψ ∈ Δ, c ψ * ψ x).re =
      (∑ ψ ∈ Δ, (t * star u * c ψ) * ψ x).re := by
    rw [← Complex.re_ofReal_mul, mul_sum, mul_sum]
    simp only [mul_assoc]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · refine .of_bound (Real.continuous_exp.comp_aestronglyMeasurable <|
      (Complex.continuous_re.comp_aestronglyMeasurable <| (Finset.aestronglyMeasurable_fun_sum _
        fun ψ hψ ↦ (hmeas ψ hψ).const_mul _).const_mul _).const_mul _)
      (Real.exp (∑ ψ ∈ Δ, ‖t * star u * c ψ‖)) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    refine (hsum t x).trans_le ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans_eq ?_))
    simp
  · simp only [mgf, RCLike.re_eq_complex_re, hsum]
    refine (hΔ.integral_exp_re_sum_mul_le hmeas _).trans_eq ?_
    congr 1
    simp only [norm_mul, mul_pow, ← mul_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      norm_star]
    push_cast
    ring

/-- **Rudin's inequality**, moment form. If `Δ` is a finite dissociated set of characters of an
abelian group with invariant probability measure `μ`, then
`∫ x, ‖∑ ψ ∈ Δ, c ψ * ψ x‖ ^ (2m) ∂μ ≤ (2 e m ∑ ψ ∈ Δ, ‖c ψ‖ ^ 2) ^ m` for every `m`. -/
theorem integral_norm_sum_mul_pow_le (hΔ : MulDissociated (Δ : Set (AddChar G Circle)))
    (hmeas : ∀ ψ ∈ Δ, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ) (c : AddChar G Circle → ℂ)
    (m : ℕ) :
    ∫ x, ‖∑ ψ ∈ Δ, c ψ * ψ x‖ ^ (2 * m) ∂μ ≤
      (2 * Real.exp 1 * m * ∑ ψ ∈ Δ, ‖c ψ‖ ^ 2) ^ m := by
  simpa [Complex.finrank_real_complex] using
    (hΔ.isSubgaussianVector_sum_mul hmeas c).integral_norm_pow_two_mul_le m

/-- **Rudin's inequality.** If `Δ` is a finite dissociated set of characters of an abelian group
with invariant probability measure `μ`, then every `f = ∑ ψ ∈ Δ, c ψ * ψ` satisfies
`‖f‖_{2m} ≤ √(2 e m) ‖f‖₂` for every natural number `m`. -/
theorem eLpNorm_sum_mul_le (hΔ : MulDissociated (Δ : Set (AddChar G Circle)))
    (hmeas : ∀ ψ ∈ Δ, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ) (c : AddChar G Circle → ℂ)
    (m : ℕ) :
    eLpNorm (fun x ↦ ∑ ψ ∈ Δ, c ψ * ψ x) (2 * m) μ ≤
      ENNReal.ofReal √(2 * Real.exp 1 * m) * eLpNorm (fun x ↦ ∑ ψ ∈ Δ, c ψ * ψ x) 2 μ := by
  have hsub := hΔ.isSubgaussianVector_sum_mul hmeas c
  have h2 : MemLp (fun x ↦ ∑ ψ ∈ Δ, c ψ * ψ x) 2 μ := mod_cast hsub.memLp 2
  rcases eq_or_ne m 0 with rfl | hm
  · simp [eLpNorm_exponent_zero h2.aestronglyMeasurable]
  rw [MemLp.eLpNorm_two_eq_ofReal_sqrt_integral h2,
    AddChar.integral_norm_sum_mul_sq hmeas, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← Real.sqrt_mul (by positivity)]
  simpa [Complex.finrank_real_complex] using hsub.eLpNorm_two_mul_le hm

end MulDissociated
