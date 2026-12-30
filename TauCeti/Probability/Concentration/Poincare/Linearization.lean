/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import TauCeti.MeasureTheory.Integral.Entropy.Perturbation
import TauCeti.Probability.Concentration.Poincare.CompactSupport

/-!
# Linearizing the logarithmic Sobolev inequality

For a probability measure, `Ent_μ(f²) ≤ 2 C ∫ ‖Df‖² dμ` implies `Var_μ(f) ≤ C ∫ ‖Df‖² dμ`.
The factor two is exactly the quadratic coefficient in the expansion of the entropy at one
(`MeasureTheory.Measure.tendsto_entropy_sq_affine_div_sq`). No sign restriction on `C` is needed.

* `MeasureTheory.Measure.variance_le_of_forall_entropy_sq_le_of_bounded` works with bounded
  `Cⁿ` tests with bounded derivative, including the case `n = 1`. On a real Hilbert space the
  operator norm of the derivative equals the norm of the gradient.
* `MeasureTheory.Measure.LogSobolevInequality.poincareInequality` gives the implication for
  the smooth, integrable test classes in finite dimension. Compactly supported smooth tests
  suffice for the conclusion, but the perturbations `1 + t f` need not have compact support.

## References

* D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer, 2014, Proposition 5.1.3 (first assertion).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Topology

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ}

/-- The logarithmic Sobolev inequality on bounded `Cⁿ` tests with bounded derivative implies
the Poincaré inequality on the same tests with the same constant. In particular one may take
`n = 1` or `n = ∞`. -/
theorem variance_le_of_forall_entropy_sq_le_of_bounded {n : ℕ∞ω}
    (h : ∀ f : E → ℝ, ContDiff ℝ n f → (∃ M, ∀ x, ‖f x‖ ≤ M) →
      (∃ K, ∀ x, ‖fderiv ℝ f x‖ ≤ K) →
      μ.entropy (fun x ↦ f x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ)
    {f : E → ℝ} (hf : ContDiff ℝ n f) (hb : ∃ M, ∀ x, ‖f x‖ ≤ M)
    (hd : ∃ K, ∀ x, ‖fderiv ℝ f x‖ ≤ K) :
    variance f μ ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨K, hK⟩ := hd
  have hf₄ : MemLp f 4 μ := .of_bound hf.continuous.aestronglyMeasurable M (.of_forall hM)
  apply le_of_mul_le_mul_left _ (two_pos (α := ℝ))
  apply le_of_tendsto (μ.tendsto_entropy_sq_affine_div_sq hf₄)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : t ≠ 0 := ht
  have hD (x : E) : ‖fderiv ℝ (fun y ↦ 1 + (t • f) y) x‖ = ‖t‖ * ‖fderiv ℝ f x‖ := by
    rw [fderiv_const_add, fderiv_const_smul_field, Pi.smul_apply, norm_smul]
  have he := h (fun x ↦ 1 + (t • f) x) (contDiff_const.add (hf.const_smul t))
    ⟨1 + ‖t‖ * M, fun x ↦ (norm_add_le _ _).trans (by
      rw [norm_one, Pi.smul_apply, norm_smul]; gcongr; exact hM x)⟩
    ⟨‖t‖ * K, fun x ↦ by rw [hD]; gcongr; exact hK x⟩
  simp_rw [hD] at he
  simp only [mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul, Pi.smul_apply,
    smul_eq_mul] at he
  rw [div_le_iff₀ (sq_pos_of_ne_zero ht₀)]
  exact he.trans_eq (by ring)

/-- **Logarithmic Sobolev implies Poincaré** with the same constant for a probability measure
on a finite-dimensional real normed space. For the linearization at the constant function `1`,
see Bakry, Gentil, and Ledoux, Proposition 5.1.3. -/
theorem LogSobolevInequality.poincareInequality [FiniteDimensional ℝ E]
    (h : LogSobolevInequality μ C) : PoincareInequality μ C := by
  apply poincareInequality_iff_forall_hasCompactSupport.mpr
  intro f hf hc
  refine variance_le_of_forall_entropy_sq_le_of_bounded ?_ hf
    (hf.continuous.bounded_above_of_compact_support hc)
    ((hf.continuous_fderiv (by simp)).bounded_above_of_compact_support (hc.fderiv ℝ))
  rintro g hg ⟨M, hM⟩ ⟨K, hK⟩
  have hg₄ : MemLp g 4 μ := .of_bound hg.continuous.aestronglyMeasurable M (.of_forall hM)
  exact h.apply g hg (.of_bound (hg.continuous_fderiv (by simp)).norm.aestronglyMeasurable K
    (.of_forall fun x ↦ by rw [norm_norm]; exact hK x))
    (hg₄.mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)).integrable_sq
    (hg₄.integrable_sq_mul_log_sq (by norm_num))

end MeasureTheory.Measure
