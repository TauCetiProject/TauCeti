/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrability of functions of polynomial growth against Gaussian measures

A Gaussian measure on a separable Banach space has finite moments of every order, by Fernique's
theorem (Mathlib's `ProbabilityTheory.IsGaussian.memLp_id`). In particular every almost everywhere
strongly measurable function bounded by `a + b ‖x‖ + c ‖x‖²` is integrable
(`ProbabilityTheory.IsGaussian.integrable_of_norm_le_quadratic`). This covers the test functions
with bounded second derivative of Gaussian integration by parts and interpolation, and their first
and second derivatives.

More generally, `ProbabilityTheory.HasGaussianLaw.memLp_comp_of_norm_le` shows that a function
of polynomial growth of a Gaussian random variable has moments of every finite order; in particular
a function of polynomial growth is integrable for a Gaussian measure
(`ProbabilityTheory.IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow`), for instance the
polynomial weights `(1 + ‖x‖) ^ n` (`ProbabilityTheory.IsGaussian.integrable_one_add_norm_pow`).

The maximum of the coordinates of a Gaussian vector of `EuclideanSpace ℝ ι` is integrable
(`ProbabilityTheory.IsGaussian.integrable_sup'_apply`); this is the integrand of the Gaussian
comparison inequalities for expected maxima.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory.IsGaussian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
  {μ : Measure E} [IsGaussian μ]

/-- A function of at most quadratic growth is integrable for a Gaussian measure. -/
theorem integrable_of_norm_le_quadratic {g : E → F} (hg : AEStronglyMeasurable g μ) (a b c : ℝ)
    (h : ∀ x, ‖g x‖ ≤ a + b * ‖x‖ + c * ‖x‖ ^ 2) : Integrable g μ := by
  have h₁ : Integrable (fun x : E ↦ ‖x‖) μ := IsGaussian.integrable_id.norm
  have h₂ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
    simpa using (IsGaussian.memLp_two_id (μ := μ)).integrable_norm_pow (p := 2) (by norm_num)
  exact Integrable.mono' (((integrable_const a).add (h₁.const_mul b)).add (h₂.const_mul c))
    hg (ae_of_all _ h)

/-- A Lipschitz function is integrable under a Gaussian measure. -/
theorem integrable_of_lipschitzWith {K : ℝ≥0} {g : E → F} (hg : LipschitzWith K g) :
    Integrable g μ := by
  have hbound : ∀ x, ‖g x‖ ≤ ‖g 0‖ + (K : ℝ) * ‖x‖ := by
    intro x
    calc
      ‖g x‖ ≤ ‖g x - g 0‖ + ‖g 0‖ := norm_le_norm_sub_add _ _
      _ ≤ (K : ℝ) * ‖x - 0‖ + ‖g 0‖ := by gcongr; exact hg.norm_sub_le x 0
      _ = ‖g 0‖ + (K : ℝ) * ‖x‖ := by simp [add_comm]
  exact IsGaussian.integrable_of_norm_le_quadratic hg.continuous.aestronglyMeasurable _ _ 0
    (fun x => by simpa using hbound x)

end ProbabilityTheory.IsGaussian

namespace ProbabilityTheory.HasGaussianLaw

open scoped ENNReal

variable {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace E] [SecondCountableTopology E] [NormedAddCommGroup F] {X : Ω → E}

/-- A function of polynomial growth of a Gaussian random variable lies in `Lᵖ` for every
finite `p`, provided the composition is almost everywhere strongly measurable. -/
theorem memLp_comp_of_norm_le (hX : HasGaussianLaw X P) {g : E → F}
    (hg : AEStronglyMeasurable (g ∘ X) P) {C : ℝ} {m : ℕ}
    (hgC : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ m) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (g ∘ X) p P := by
  have := hX.isProbabilityMeasure
  -- The polynomial weight has every finite moment by Fernique's theorem.
  have hpow : MemLp (fun ω ↦ (1 + ‖X ω‖) ^ m) p P := by
    rcases eq_or_ne m 0 with rfl | hm
    · simpa using memLp_const (1 : ℝ)
    have h1 : MemLp (fun ω ↦ 1 + ‖X ω‖) (p * m) P :=
      (memLp_const 1).add (hX.memLp (ENNReal.mul_ne_top hp (by simp))).norm
    have h2 := h1.norm_rpow_div (q := m) (Or.inr (by simpa using hm)) (by simp)
    rw [ENNReal.mul_div_cancel_right (by simpa using hm) (by simp)] at h2
    refine h2.congr_norm (((continuous_const.add continuous_norm).pow m).comp_aestronglyMeasurable
      hX.aemeasurable.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    have h0 : 0 ≤ 1 + ‖X ω‖ := by positivity
    simp [Real.norm_of_nonneg h0]
  exact hpow.of_le_mul hg (ae_of_all _ fun ω ↦ (hgC _).trans (by
    rw [Real.norm_of_nonneg (by positivity)]))

end ProbabilityTheory.HasGaussianLaw

namespace ProbabilityTheory.IsGaussian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
  {μ : Measure E} [IsGaussian μ]

/-- A function of polynomial growth is integrable for a Gaussian measure. -/
theorem integrable_of_norm_le_mul_one_add_norm_pow {g : E → F} (hg : AEStronglyMeasurable g μ)
    {C : ℝ} {m : ℕ} (hgC : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ m) : Integrable g μ :=
  memLp_one_iff_integrable.1 (hasGaussianLaw_id.memLp_comp_of_norm_le hg hgC ENNReal.one_ne_top)

/-- The polynomial weight `(1 + ‖x‖) ^ n` is integrable for a Gaussian measure. -/
theorem integrable_one_add_norm_pow (n : ℕ) : Integrable (fun x : E ↦ (1 + ‖x‖) ^ n) μ :=
  integrable_of_norm_le_mul_one_add_norm_pow (C := 1) (m := n) (by fun_prop)
    (fun x ↦ by simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖x‖)])

end ProbabilityTheory.IsGaussian

namespace ProbabilityTheory.IsGaussian

/-- The maximum of the coordinates of a Gaussian vector is integrable. -/
theorem integrable_sup'_apply {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsGaussian μ] :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i)
      μ :=
  integrable_finset_sup' _ fun i _ ↦ IsGaussian.integrable_id.eval_piLp i

end ProbabilityTheory.IsGaussian
