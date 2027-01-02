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
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Combinatorics.Additive.Dissociation
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.Moments.SubGaussian.EvenMoments
import TauCeti.Topology.Algebra.AddChar

/-!
# Dissociated characters and Rudin's inequality

Let `G` be a commutative group with a translation-invariant probability measure `μ`, such as the
Haar probability measure of a compact abelian group, and let `Δ` be a finite dissociated set of
measurable characters of `G`: distinct subsets of `Δ` have distinct products. Dissociated
characters behave like independent random variables.

The basic form of this is a randomisation identity: the integral of a Riesz product
`∏ ψ ∈ Δ, (c ψ + Re (d ψ * ψ x))` is `∏ ψ ∈ Δ, c ψ`. Consequently a trigonometric polynomial
`f = ∑ ψ ∈ Δ, c ψ * ψ` is sub-Gaussian with variance proxy `‖f‖₂² = ∑ ψ ∈ Δ, ‖c ψ‖²`, which gives
Rudin's inequality `‖f‖_{2m} ≤ √(2 e m) ‖f‖₂`.

No topology on `G` is used. On a topological group with its Borel `σ`-algebra, every continuous
character is measurable.

The proof expands the Riesz product into characters. The expansion involves no measure, so it also
applies to integrals against a weight.

## Main results

* `AddChar.coe_prod_div_prod_apply`: the complex value of a quotient of products of characters.
* `AddChar.ofReal_prod_add_re_mul_eq_sum`: the expansion of a Riesz product into characters.
* `MulDissociated.integral_prod_add_re`: randomisation by a dissociated set of characters.
* `MulDissociated.isSubgaussianVector_sum_mul`: a polynomial with dissociated spectrum is
  sub-Gaussian.
* `MulDissociated.integral_exp_re_mul_sum_le`: the explicit exponential moment bound
  `∫ exp (Re (z f)) dμ ≤ exp (‖z‖² ‖f‖₂² / 2)`.
* `MulDissociated.eLpNorm_sum_mul_le`: Rudin's inequality.

## References

* W. Rudin, *Trigonometric series with gaps*, J. Math. Mech. 9 (1960), 203–227.
* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge University Press, 2006, Section 4.5.

The proof of `MulDissociated.integral_prod_add_re` follows Mathlib's
`AddDissociated.randomisation`, due to Yaël Dillies, which is the case of a finite group.
The proof of the exponential moment bound `MulDissociated.integral_exp_re_mul_sum_le` follows the
one for finite abelian groups in `APAP/Prereqs/Rudin.lean` (`rudin_exp_ineq`) of
[LeanAPAP](https://github.com/YaelDillies/LeanAPAP) (Apache 2.0), by Yaël Dillies.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal NNReal

namespace AddChar

variable {G : Type*} [AddCommGroup G]

/-- The complex value at `x` of the quotient of the products of two finite sets of characters. -/
theorem coe_prod_div_prod_apply (s t : Finset (AddChar G Circle)) (x : G) :
    (((∏ ψ ∈ s, ψ) / ∏ ψ ∈ t, ψ : AddChar G Circle) x : ℂ) =
      (∏ ψ ∈ s, (ψ x : ℂ)) * ∏ ψ ∈ t, conj (ψ x : ℂ) := by
  simp only [coe_div_apply_eq_mul_conj, prod_apply, Circle.coe_prod, map_prod]

/-- **Expansion of a Riesz product into characters.** The product
`∏ ψ ∈ Δ, (c ψ + Re (d ψ * ψ x))` is a linear combination of the characters
`(∏ ψ ∈ u, ψ) / ∏ ψ ∈ t \ u, ψ` for `u ⊆ t ⊆ Δ`. The term with `t = ∅` is `∏ ψ ∈ Δ, c ψ`. -/
theorem ofReal_prod_add_re_mul_eq_sum (Δ : Finset (AddChar G Circle)) (c : AddChar G Circle → ℝ)
    (d : AddChar G Circle → ℂ) (x : G) :
    ((∏ ψ ∈ Δ, (c ψ + (d ψ * ψ x).re) : ℝ) : ℂ) =
      ∑ t ∈ Δ.powerset, ∑ u ∈ t.powerset,
        (∏ ψ ∈ Δ \ t, (c ψ : ℂ)) * ((∏ ψ ∈ u, d ψ / 2) * ∏ ψ ∈ t \ u, conj (d ψ) / 2) *
          ((∏ ψ ∈ u, ψ) / ∏ ψ ∈ t \ u, ψ : AddChar G Circle) x := by
  push_cast
  simp_rw [add_comm (c _ : ℂ), prod_add, Complex.re_eq_add_conj, add_div, prod_add, sum_mul]
  refine sum_congr rfl fun t _ ↦ sum_congr rfl fun u _ ↦ ?_
  simp only [coe_prod_div_prod_apply, map_mul, mul_div_right_comm, prod_mul_distrib]
  ring

end AddChar

namespace MulDissociated

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G] {μ : Measure G}
  [μ.IsAddRightInvariant] [IsProbabilityMeasure μ] {Δ : Finset (AddChar G Circle)}

/-- **Randomisation by dissociated characters.** For a finite dissociated set `Δ` of characters,
the Riesz product `∏ ψ ∈ Δ, (c ψ + Re (d ψ * ψ x))` has integral `∏ ψ ∈ Δ, c ψ`. -/
theorem integral_prod_add_re (hΔ : MulDissociated (Δ : Set (AddChar G Circle)))
    (hmeas : ∀ ψ ∈ Δ, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ) (c : AddChar G Circle → ℝ)
    (d : AddChar G Circle → ℂ) :
    ∫ x, ∏ ψ ∈ Δ, (c ψ + (d ψ * ψ x).re) ∂μ = ∏ ψ ∈ Δ, c ψ := by
  have hint (t) (ht : t ∈ Δ.powerset) (u) (hu : u ∈ t.powerset) (a : ℂ) :
      Integrable (fun x ↦ a * ((∏ ψ ∈ u, ψ) / ∏ ψ ∈ t \ u, ψ : AddChar G Circle) x) μ := by
    rw [mem_powerset] at ht hu
    refine (Integrable.of_bound (C := 1) ?_ (.of_forall fun x ↦ by simp)).const_mul _
    simp_rw [AddChar.coe_prod_div_prod_apply]
    exact (Finset.aestronglyMeasurable_fun_prod _ fun ψ hψ ↦ hmeas ψ (ht (hu hψ))).mul
      (Finset.aestronglyMeasurable_fun_prod _ fun ψ hψ ↦ (hmeas ψ (ht (sdiff_subset hψ))).star)
  refine Complex.ofReal_injective ?_
  rw [← integral_complex_ofReal,
    integral_congr_ae (.of_forall (AddChar.ofReal_prod_add_re_mul_eq_sum Δ c d)),
    integral_finsetSum _ fun t ht ↦ integrable_finsetSum _ fun u hu ↦ hint t ht u hu _,
    sum_eq_single_of_mem ∅ (empty_mem_powerset Δ)]
  · simp
  · intro t ht ht0
    rw [integral_finsetSum _ fun u hu ↦ hint t ht u hu _]
    refine sum_eq_zero fun u hu ↦ ?_
    rw [integral_const_mul, AddChar.integral_eq_ite, ite_eq_right (hΔ.prod_div_prod_sdiff_ne_one
      (coe_subset.2 (mem_powerset.1 ht)) (mem_powerset.1 hu) (ne_empty_iff_nonempty.1 ht0)),
      mul_zero]

/-- The exponential moment of the real part of a polynomial with dissociated spectrum. -/
private theorem integral_exp_re_sum_le (hΔ : MulDissociated (Δ : Set (AddChar G Circle)))
    (hmeas : ∀ ψ ∈ Δ, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ) (c : AddChar G Circle → ℂ) :
    ∫ x, Real.exp (∑ ψ ∈ Δ, c ψ * ψ x).re ∂μ ≤ Real.exp ((∑ ψ ∈ Δ, ‖c ψ‖ ^ 2) / 2) := by
  -- `exp (Re (c ψ))` is at most `cosh ‖c‖ + Re (d ψ)` with `d = (sinh ‖c‖ / ‖c‖) c`.
  let d (ψ : AddChar G Circle) : ℂ := (Real.sinh ‖c ψ‖ / ‖c ψ‖ : ℝ) * c ψ
  have hpt (ψ : AddChar G Circle) (x : G) :
      Real.exp (c ψ * ψ x).re ≤ Real.cosh ‖c ψ‖ + (d ψ * ψ x).re := by
    rcases eq_or_ne (c ψ) 0 with h0 | h0
    · simp [d, h0]
    have hn : ‖c ψ‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have ht : |(c ψ * ψ x).re / ‖c ψ‖| ≤ 1 := by
      rw [abs_div, abs_norm, div_le_one (by positivity)]
      simpa using Complex.abs_re_le_norm (c ψ * ψ x)
    have := Real.exp_mul_le_cosh_add_mul_sinh ht ‖c ψ‖
    rw [div_mul_cancel₀ _ hn] at this
    refine this.trans_eq ?_
    rw [mul_assoc, Complex.re_ofReal_mul]
    ring
  have hint : Integrable (fun x ↦ ∏ ψ ∈ Δ, (Real.cosh ‖c ψ‖ + (d ψ * ψ x).re)) μ := by
    refine Integrable.of_bound (C := ∏ ψ ∈ Δ, (Real.cosh ‖c ψ‖ + ‖d ψ‖))
      (Finset.aestronglyMeasurable_fun_prod _ fun ψ hψ ↦ aestronglyMeasurable_const.add
        (Complex.continuous_re.comp_aestronglyMeasurable ((hmeas ψ hψ).const_mul _)))
      (.of_forall fun x ↦ ?_)
    rw [norm_prod]
    refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ψ _ ↦ (norm_add_le _ _).trans ?_
    gcongr
    · simp [abs_of_pos (Real.cosh_pos _)]
    · simpa using Complex.abs_re_le_norm (d ψ * ψ x)
  calc ∫ x, Real.exp (∑ ψ ∈ Δ, c ψ * ψ x).re ∂μ
      ≤ ∫ x, ∏ ψ ∈ Δ, (Real.cosh ‖c ψ‖ + (d ψ * ψ x).re) ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun x ↦ (Real.exp_pos _).le) hint
          (.of_forall fun x ↦ ?_)
        simp only [Complex.re_sum, Real.exp_sum]
        exact prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun ψ _ ↦ hpt ψ x
    _ = ∏ ψ ∈ Δ, Real.cosh ‖c ψ‖ := hΔ.integral_prod_add_re hmeas _ d
    _ ≤ ∏ ψ ∈ Δ, Real.exp (‖c ψ‖ ^ 2 / 2) :=
        prod_le_prod₀ (fun _ _ ↦ (Real.cosh_pos _).le) fun ψ _ ↦ Real.cosh_le_exp_half_sq _
    _ = Real.exp ((∑ ψ ∈ Δ, ‖c ψ‖ ^ 2) / 2) := by rw [← Real.exp_sum, sum_div]

/-- **Exponential moments of a polynomial with dissociated spectrum.** For a finite dissociated
set `Δ` of characters, `f = ∑ ψ ∈ Δ, c ψ * ψ` and `z : ℂ`,
`∫ exp (Re (z f)) dμ ≤ exp (‖z‖² (∑ ψ ∈ Δ, ‖c ψ‖²) / 2)`. By `AddChar.integral_norm_sq_sum_mul` the
sum on the right is `‖f‖₂²`. -/
theorem integral_exp_re_mul_sum_le (hΔ : MulDissociated (Δ : Set (AddChar G Circle)))
    (hmeas : ∀ ψ ∈ Δ, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ) (c : AddChar G Circle → ℂ)
    (z : ℂ) :
    ∫ x, Real.exp (z * ∑ ψ ∈ Δ, c ψ * ψ x).re ∂μ ≤
      Real.exp (‖z‖ ^ 2 * (∑ ψ ∈ Δ, ‖c ψ‖ ^ 2) / 2) := by
  simpa only [mul_sum, mul_assoc, norm_mul, mul_pow] using
    hΔ.integral_exp_re_sum_le hmeas fun ψ ↦ z * c ψ

/-- **A polynomial with dissociated spectrum is sub-Gaussian.** For a finite dissociated set `Δ`
of characters, every real projection of `f = ∑ ψ ∈ Δ, c ψ * ψ` is sub-Gaussian with variance proxy
`∑ ψ ∈ Δ, ‖c ψ‖²`, which is `‖f‖₂²` by `AddChar.integral_norm_sq_sum_mul`. -/
theorem isSubgaussianVector_sum_mul (hΔ : MulDissociated (Δ : Set (AddChar G Circle)))
    (hmeas : ∀ ψ ∈ Δ, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ) (c : AddChar G Circle → ℂ) :
    TauCeti.IsSubgaussianVector (fun x ↦ ∑ ψ ∈ Δ, c ψ * ψ x) (∑ ψ ∈ Δ, ‖c ψ‖₊ ^ 2) μ := by
  rw [TauCeti.isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul]
  intro u
  have hf : AEStronglyMeasurable (fun x ↦ ∑ ψ ∈ Δ, c ψ * ψ x) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun ψ hψ ↦ (hmeas ψ hψ).const_mul _
  have hre (t : ℝ) (x : G) : t * RCLike.re (star u * ∑ ψ ∈ Δ, c ψ * ψ x) =
      (t * star u * ∑ ψ ∈ Δ, c ψ * ψ x).re := by
    rw [RCLike.re_to_complex, mul_assoc, Complex.re_ofReal_mul]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simp_rw [hre]
    refine TauCeti.integrable_exp_of_ae_abs_le (C := ‖t * star u‖ * ∑ ψ ∈ Δ, ‖c ψ‖)
      (Complex.continuous_re.comp_aestronglyMeasurable (hf.const_mul _)).aemeasurable
      (.of_forall fun x ↦ (Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul]
    gcongr
    exact (norm_sum_le _ _).trans_eq (by simp)
  · simp only [mgf, hre]
    refine (hΔ.integral_exp_re_mul_sum_le hmeas c _).trans_eq ?_
    congr 1
    simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      NNReal.coe_sum, NNReal.coe_pow, coe_nnNorm, NNReal.coe_mul]
    ring

/-- **Rudin's inequality.** Let `Δ` be a finite dissociated set of characters of a commutative
group with an invariant probability measure. Every polynomial `f = ∑ ψ ∈ Δ, c ψ * ψ` satisfies
`‖f‖_{2m} ≤ √(2 e m) ‖f‖₂`. -/
theorem eLpNorm_sum_mul_le (hΔ : MulDissociated (Δ : Set (AddChar G Circle)))
    (hmeas : ∀ ψ ∈ Δ, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ) (c : AddChar G Circle → ℂ)
    (m : ℕ) :
    eLpNorm (fun x ↦ ∑ ψ ∈ Δ, c ψ * ψ x) (2 * m) μ ≤
      ENNReal.ofReal √(2 * Real.exp 1 * m) * eLpNorm (fun x ↦ ∑ ψ ∈ Δ, c ψ * ψ x) 2 μ := by
  have h := hΔ.isSubgaussianVector_sum_mul hmeas c
  rw [(h.memLp 2).eLpNorm_two_eq_ofReal_sqrt_integral, AddChar.integral_norm_sq_sum_mul hmeas,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity)]
  refine (h.eLpNorm_two_mul_le m).trans_eq ?_
  rw [Complex.finrank_real_complex]
  push_cast
  congr 2
  ring

end MulDissociated
