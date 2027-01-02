/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.MeasureTheory.Integral.Entropy.Perturbation
import TauCeti.Probability.Concentration.Poincare.Truncation

/-!
# Linearizing the logarithmic Sobolev inequality

For a probability measure, `Ent_μ(f²) ≤ 2 C ∫ ‖Df‖² dμ` implies `Var_μ(f) ≤ C ∫ ‖Df‖² dμ`.
The factor two is exactly the quadratic coefficient in the expansion of the entropy at one
(`MeasureTheory.Measure.tendsto_entropy_sq_affine_div_sq`). No sign restriction on `C` is needed.

* `MeasureTheory.MemLp.variance_le_of_frequently_entropy_sq_affine_le`: for one function
  `f ∈ L⁴(μ)`, it is enough to know the entropy bound for `1 + t f` with arbitrarily small `t ≠ 0`.
* `MeasureTheory.Measure.variance_le_of_forall_entropy_sq_le_of_bounded` works with bounded
  measurable `Cⁿ` tests with bounded derivative, including the case `n = 1`. On a real Hilbert
  space the operator norm of the derivative equals the norm of the gradient.
* `MeasureTheory.Measure.LogSobolevInequality.poincareInequality` gives the implication for
  the smooth, integrable test classes, on a real normed space of any dimension. Bounded tests
  suffice for the conclusion, and then `(1 + t f)²` has an integrable entropy integrand.

## References

* D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer, 2014, Proposition 5.1.3 (first assertion).
* The reduction to bounded tests is adapted from LML (https://github.com/anhhuyalex/LML at commit
  e3dc6da1d27aaa847ce32d7de27ab49ae4cc9dd9, Apache 2.0), file
  `LeanMachineLearning/ForMathlib/Probability/LogSobolevMoments.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Topology

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ}

/-- **Linearization of an entropy bound at the constant function `1`.** Let `μ` be a probability
measure and `f ∈ L⁴(μ)`. If there are arbitrarily small `t ≠ 0` for which `g = 1 + t f` satisfies
`Ent_μ(g²) ≤ 2 C ∫ ‖Dg‖² dμ`, then `Var_μ(f) ≤ C ∫ ‖Df‖² dμ`. -/
theorem _root_.MeasureTheory.MemLp.variance_le_of_frequently_entropy_sq_affine_le {f : E → ℝ}
    (hf : MemLp f 4 μ)
    (h : ∃ᶠ t : ℝ in 𝓝[≠] 0, μ.entropy (fun x ↦ (1 + t * f x) ^ 2) ≤
      2 * C * ∫ x, ‖fderiv ℝ (fun y ↦ 1 + t * f y) x‖ ^ 2 ∂μ) :
    variance f μ ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  refine le_of_mul_le_mul_left (le_of_tendsto_of_frequently
    (μ.tendsto_entropy_sq_affine_div_sq hf) ?_) (two_pos (α := ℝ))
  refine (h.and_eventually self_mem_nhdsWithin).mono fun t ⟨ht, ht₀⟩ ↦ ?_
  rw [div_le_iff₀ (sq_pos_of_ne_zero ht₀)]
  simp only [TauCeti.fderiv_const_add_const_mul, norm_smul, mul_pow, integral_const_mul,
    Real.norm_eq_abs, sq_abs] at ht
  exact ht.trans_eq (by ring)

/-- The logarithmic Sobolev inequality on bounded, almost everywhere measurable `Cⁿ` tests with
bounded derivative implies the Poincaré inequality on the same tests with the same constant. In
particular one may take `n = 1` or `n = ∞`. If open sets are measurable, then
`hf.continuous.aemeasurable` proves the measurability of `f`. -/
theorem variance_le_of_forall_entropy_sq_le_of_bounded {n : ℕ∞ω}
    (h : ∀ f : E → ℝ, ContDiff ℝ n f → AEMeasurable f μ → (∃ M, ∀ x, ‖f x‖ ≤ M) →
      (∃ K, ∀ x, ‖fderiv ℝ f x‖ ≤ K) →
      μ.entropy (fun x ↦ f x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ)
    {f : E → ℝ} (hf : ContDiff ℝ n f) (hfm : AEMeasurable f μ)
    (hb : ∃ M, ∀ x, ‖f x‖ ≤ M) (hd : ∃ K, ∀ x, ‖fderiv ℝ f x‖ ≤ K) :
    variance f μ ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨K, hK⟩ := hd
  have hf₄ : MemLp f 4 μ := .of_bound hfm.aestronglyMeasurable M (.of_forall hM)
  refine hf₄.variance_le_of_frequently_entropy_sq_affine_le
    (Eventually.of_forall fun t ↦ ?_).frequently
  refine h _ (contDiff_const.add (contDiff_const.mul hf)) ((hfm.const_mul t).const_add 1)
    ⟨1 + ‖t‖ * M, fun x ↦ ?_⟩ ⟨‖t‖ * K, fun x ↦ ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul]
    gcongr
    exact hM x
  · rw [TauCeti.fderiv_const_add_const_mul, norm_smul]
    gcongr
    exact hK x

/-- **Logarithmic Sobolev implies Poincaré** with the same constant, for a probability measure on a
real normed space of any dimension, with any σ-algebra. For the linearization at the constant
function `1`, see Bakry, Gentil, and Ledoux, Proposition 5.1.3. -/
theorem LogSobolevInequality.poincareInequality (h : LogSobolevInequality μ C) :
    PoincareInequality μ C := by
  refine (PoincareInequality_def μ C).2 fun f hf hfL hdf ↦
    (memLp_two_and_variance_le_of_forall_bounded (n := ⊤) (by simp) ?_ hf hfL.aemeasurable hdf).2
  rintro g hg hgm ⟨M, hM⟩ hdg
  have hg₄ : MemLp g 4 μ := .of_bound hgm.aestronglyMeasurable M (.of_forall hM)
  refine hg₄.variance_le_of_frequently_entropy_sq_affine_le
    (Eventually.of_forall fun t ↦ ?_).frequently
  have hgt : MemLp (fun x ↦ 1 + t * g x) 4 μ := (memLp_const 1).add (hg₄.const_mul t)
  refine h.apply _ (contDiff_const.add (contDiff_const.mul hg)) ?_
    (hgt.mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)).integrable_sq hgt.integrable_sq_mul_log_sq
  simpa only [TauCeti.fderiv_const_add_const_mul, norm_smul] using hdg.const_mul ‖t‖

end MeasureTheory.Measure
