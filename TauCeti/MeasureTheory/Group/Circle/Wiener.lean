/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Wiener's lemma on the circle

For a finite measure `σ` on the unit circle with moments `σ̂(n) = ∫ zⁿ dσ(z)`, `n : ℕ`, the
Cesàro means of `|σ̂(n)|²` converge to the sum of the squared masses of the atoms of `σ`
(`MeasureTheory.Measure.tendsto_average_norm_integral_pow_sq`, **Wiener's lemma**):

`N⁻¹ ∑_{n < N} |σ̂(n)|² → ∑' z, σ({z})²` as `N → ∞`.

More generally, for two finite measures `μ` and `ν` the Cesàro means of `μ̂(n) * conj (ν̂(n))`
converge to the common-atom sum `∑' z, μ({z}) ν({z})`
(`MeasureTheory.Measure.tendsto_average_integral_pow_mul_conj`). In particular `σ` has no atoms
exactly when the Cesàro means of `|σ̂(n)|²` tend to `0`
(`MeasureTheory.Measure.tendsto_average_norm_integral_pow_sq_zero_iff`). This is the criterion
through which weak mixing of a measure-preserving map is read off the spectral measures of its
Koopman operator.

Two ingredients are of independent use.

* The twisted Cesàro means of the moments recover the atoms
  (`MeasureTheory.Measure.tendsto_average_conj_pow_mul_integral_pow`): for every `a` on the
  circle, `N⁻¹ ∑_{n < N} conj(a)ⁿ σ̂(n) → σ({a})`. The mean is the integral against `σ` of the
  kernel `N⁻¹ ∑_{n < N} (conj(a) z)ⁿ`, which is bounded by `1` and tends to the indicator of
  `{a}`.
* The product `μ̂(n) * conj (ν̂(n))` is the `n`-th moment of the law of `z / w` under `μ ⊗ ν`
  (`MeasureTheory.Measure.integral_pow_map_div_prod`), whose mass at `1` is the mass
  `∑' z, μ({z}) ν({z})` of the diagonal.

## References

* N. Wiener, *The Fourier Integral and Certain of Its Applications*, Cambridge University Press
  (1933).
* Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed., Cambridge University Press
  (2004), Chapter I, §7, for Wiener's theorem on the Fourier–Stieltjes coefficients of a measure
  on the circle.
* O. Sarig, *Lecture notes on ergodic theory* (2023), §3.2, for its use in the spectral theory of
  weak mixing.
-/

public section

open Complex ComplexConjugate Filter Finset MeasureTheory Topology

namespace MeasureTheory.Measure

variable (σ : Measure Circle) [IsFiniteMeasure σ]

/-- The moment `z ↦ zⁿ` of a finite measure on the circle is integrable. -/
theorem integrable_coe_pow (n : ℕ) : Integrable (fun z : Circle ↦ (z : ℂ) ^ n) σ :=
  (integrable_const (1 : ℝ)).mono (by fun_prop) (ae_of_all _ fun z ↦ by simp)

/-- **Atoms from twisted Cesàro means of the moments.** For a finite measure `σ` on the circle
and a point `a` of the circle, the means `N⁻¹ ∑_{n < N} conj(a)ⁿ ∫ zⁿ dσ(z)` converge to the mass
`σ({a})` as `N → ∞`. -/
theorem tendsto_average_conj_pow_mul_integral_pow (a : Circle) :
    Tendsto (fun N : ℕ ↦
        (N : ℂ)⁻¹ * ∑ n ∈ range N, conj (a : ℂ) ^ n * ∫ z : Circle, (z : ℂ) ^ n ∂σ)
      atTop (𝓝 (σ.real {a} : ℂ)) := by
  -- The mean is the integral against `σ` of the averaged kernel at `conj(a) z`.
  have hswap (N : ℕ) :
      (N : ℂ)⁻¹ * ∑ n ∈ range N, conj (a : ℂ) ^ n * ∫ z : Circle, (z : ℂ) ^ n ∂σ =
        ∫ z : Circle, (N : ℂ)⁻¹ * ∑ n ∈ range N, (conj (a : ℂ) * z) ^ n ∂σ := by
    simp_rw [mul_pow]
    rw [integral_const_mul, integral_finsetSum _ fun n _ ↦ (σ.integrable_coe_pow n).const_mul _]
    simp_rw [integral_const_mul]
  simp_rw [hswap]
  have hlim : ∫ z : Circle, ({a} : Set Circle).indicator (fun _ ↦ (1 : ℂ)) z ∂σ = σ.real {a} := by
    rw [integral_indicator_const _ (measurableSet_singleton a), real_smul, mul_one]
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1) ?_ ?_
    (integrable_const 1) (ae_of_all _ fun z ↦ ?_)
  · exact Eventually.of_forall fun N ↦ (by fun_prop : Continuous fun z : Circle ↦
      (N : ℂ)⁻¹ * ∑ n ∈ range N, (conj (a : ℂ) * z) ^ n).aestronglyMeasurable
  · -- The kernel is an average of numbers of modulus one.
    refine Eventually.of_forall fun N ↦ ae_of_all _ fun z ↦ ?_
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_one₀ (by exact_mod_cast hN)]
    refine (norm_sum_le _ _).trans ?_
    simp
  · -- Away from `a` the kernel is a Cesàro mean of a geometric sequence with ratio `≠ 1`.
    by_cases hz : z = a
    · subst hz
      have h1 : conj (z : ℂ) * z = 1 := by
        rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
      simp only [h1, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
        Set.indicator_of_mem (Set.mem_singleton z)]
      exact tendsto_const_nhds.congr' <| (eventually_ne_atTop 0).mono fun N hN ↦
        (inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN)).symm
    · have hne : conj (a : ℂ) * z ≠ 1 := by
        rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, Ne, Circle.coe_eq_one,
          inv_mul_eq_one]
        exact Ne.symm hz
      rw [Set.indicator_of_notMem (by simpa using hz)]
      refine (TauCeti.tendsto_inv_natCast_smul_geom_sum (by simp) hne).congr fun N ↦ ?_
      rw [real_smul, ofReal_inv, ofReal_natCast]

/-- The `n`-th moment of the law of `z / w` under `μ ⊗ ν` is `μ̂(n) * conj (ν̂(n))`, the product
of the `n`-th moment of `μ` and the conjugate of that of `ν`. For `ν = μ` it is the squared
modulus of the `n`-th moment of `μ`. -/
theorem integral_pow_map_div_prod (μ ν : Measure Circle) [SFinite μ] [SFinite ν] (n : ℕ) :
    ∫ z : Circle, (z : ℂ) ^ n ∂(μ.prod ν).map (fun p ↦ p.1 / p.2) =
      (∫ z : Circle, (z : ℂ) ^ n ∂μ) * conj (∫ z : Circle, (z : ℂ) ^ n ∂ν) := by
  rw [integral_map (by fun_prop) (by fun_prop), ← integral_conj, ← integral_prod_mul]
  congr 1 with p
  rw [Circle.coe_div, div_pow, map_pow, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_pow,
    div_eq_mul_inv]

/-- **Bilinear Wiener lemma** on the circle: for finite measures `μ` and `ν` on the circle, the
Cesàro means `N⁻¹ ∑_{n < N} μ̂(n) * conj (ν̂(n))` of the products of their moments converge, as
`N → ∞`, to the common-atom sum `∑' z, μ({z}) ν({z})`. -/
theorem tendsto_average_integral_pow_mul_conj (μ ν : Measure Circle) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ *
        ∑ n ∈ range N, (∫ z : Circle, (z : ℂ) ^ n ∂μ) * conj (∫ z : Circle, (z : ℂ) ^ n ∂ν))
      atTop (𝓝 ((∑' z : Circle, μ.real {z} * ν.real {z} : ℝ) : ℂ)) := by
  set ρ := (μ.prod ν).map fun p : Circle × Circle ↦ p.1 / p.2
  -- `ρ` gives the point `1`, that is the diagonal of `μ ⊗ ν`, the mass `∑' z, μ({z}) ν({z})`.
  have hρ : ρ.real {1} = ∑' z : Circle, μ.real {z} * ν.real {z} := by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_singleton 1)]
    have hpre : (fun p : Circle × Circle ↦ p.1 / p.2) ⁻¹' {1} = Set.diagonal Circle := by
      ext ⟨z, w⟩
      simp [div_eq_one]
    rw [hpre, prod_real_diagonal]
  rw [← hρ]
  refine (ρ.tendsto_average_conj_pow_mul_integral_pow 1).congr fun N ↦ ?_
  simp_rw [ρ, Circle.coe_one, map_one, one_pow, one_mul, integral_pow_map_div_prod]

/-- **Wiener's lemma** on the circle: for a finite measure `σ` on the circle, the Cesàro means
`N⁻¹ ∑_{n < N} |σ̂(n)|²` of the squared moduli of its moments `σ̂(n) = ∫ zⁿ dσ(z)` converge, as
`N → ∞`, to the sum `∑' z, σ({z})²` of the squared masses of its atoms. All but countably many
terms of the sum vanish. -/
theorem tendsto_average_norm_integral_pow_sq :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖∫ z : Circle, (z : ℂ) ^ n ∂σ‖ ^ 2)
      atTop (𝓝 (∑' z : Circle, σ.real {z} ^ 2)) := by
  have h := (continuous_re.tendsto _).comp (tendsto_average_integral_pow_mul_conj σ σ)
  simp_rw [ofReal_re, ← sq] at h
  refine h.congr fun N ↦ ?_
  simp_rw [Function.comp_apply, mul_conj', ← ofReal_pow, ← ofReal_sum, ← ofReal_natCast,
    ← ofReal_inv, ← ofReal_mul, ofReal_re]

/-- For a finite measure `σ` on the circle, the Cesàro means `N⁻¹ ∑_{n < N} |σ̂(n)|²` tend to `0`
as `N → ∞` if and only if `σ` has no atoms. -/
theorem tendsto_average_norm_integral_pow_sq_zero_iff :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖∫ z : Circle, (z : ℂ) ^ n ∂σ‖ ^ 2)
      atTop (𝓝 0) ↔ ∀ z : Circle, σ {z} = 0 := by
  have hsum : Summable fun z : Circle ↦ σ.real {z} ^ 2 := by
    simpa only [sq] using (hasSum_prod_real_diagonal σ σ).summable
  constructor
  · intro h0 z
    have htsum : ∑' x : Circle, σ.real {x} ^ 2 = 0 :=
      tendsto_nhds_unique (σ.tendsto_average_norm_integral_pow_sq) h0
    have hzero : σ.real {z} ^ 2 = 0 :=
      le_antisymm (htsum ▸ hsum.le_tsum z fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      ((pow_eq_zero_iff (by norm_num)).mp hzero)
  · intro hnull
    have htsum : ∑' z : Circle, σ.real {z} ^ 2 = 0 := by
      simp [measureReal_def, hnull]
    simpa only [htsum] using σ.tendsto_average_norm_integral_pow_sq

end MeasureTheory.Measure
