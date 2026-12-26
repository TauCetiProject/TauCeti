/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.UnadjustedLangevin.Basic
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Optimization.ConvexSmooth
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Contraction
import TauCeti.Probability.Kernel.Invariance

/-!
# The invariant law of the unadjusted Langevin algorithm

Let `g` be the gradient of an `m`-strongly convex potential `U` on a Euclidean space `E` of
dimension `d`, let `g` be `L`-Lipschitz, and let `0 < h` and `h * L < 2` with `0 < m`. Then the
unadjusted Langevin kernel `TauCeti.ulaKernel g h` has exactly one invariant probability measure
`π_h`, among all probability measures and with no moment assumption. It has finite moments of all
orders. If `h * (m + L) ≤ 2`, its second moment about the minimizer of `U` is at most
`d * (m + L) / (m * L)`. In general `π_h` is not the target law with density proportional to
`exp (-U)`: the algorithm has a bias, which is bounded by
`TauCeti.wassersteinEDist_le_of_invariant_ulaKernel`.

Existence and uniqueness follow from the contraction theorem for Markov kernels,
`ProbabilityTheory.Kernel.existsUnique_invariant_of_wassersteinEDist_le`. The one-step contraction
`TauCeti.wassersteinEDist_ulaKernel_apply_le` asks for `h * (m + L) ≤ 2`; for a longer step with
`h * L < 2` it is applied with the smaller modulus of convexity `2 / h - L`. The moment bound
follows from the identity `∫ ⟪x - c, g x⟫ ∂π_h = d + h / 2 * ∫ ‖g x‖ ^ 2 ∂π_h`, which compares the
second moments of `π_h` about `c` before and after one step, and from the cocoercivity of `g`.

## Main results

* `TauCeti.existsUnique_invariant_ulaKernel`: there is exactly one invariant probability measure.
* `TauCeti.memLp_id_of_invariant_ulaKernel`: it has finite moments of all
  orders.
* `TauCeti.integral_inner_sub_of_invariant_ulaKernel`: the second-moment identity.
* `TauCeti.integral_norm_sub_sq_le_of_invariant_ulaKernel`: the second-moment bound.

## References

* A. Durmus, É. Moulines, *High-dimensional Bayesian inference via the unadjusted Langevin
  algorithm*, Bernoulli 25 (2019), 2854–2882, arXiv:1605.01559, Proposition 2. Part (ii) gives the
  existence, the uniqueness and the moment bound, as `2 d / κ` with `κ = 2 m L / (m + L)`; its proof
  is based on a small-set condition instead of the contraction theorem.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {g : E → E} {h m : ℝ} {L : ℝ≥0} {U : E → ℝ}

/-- One step with `h * L < 2` is a contraction for `W_p`, with finite moments of all orders. This
verifies the hypotheses of the contraction theorem for Markov kernels. -/
private theorem exists_wassersteinEDist_ulaKernel_apply_le (hU : StrongConvexOn univ m U)
    (hUg : ∀ x, HasFDerivAt U (innerSL ℝ (g x)) x) (hg : LipschitzWith L g) (hm : 0 < m)
    (hh : 0 < h) (hhL : h * L < 2) {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    ∃ c : ℝ≥0, c < 1 ∧
      (∀ x y, wassersteinEDist p (ulaKernel g h x) (ulaKernel g h y) ≤ c * edist x y) ∧
      ∃ x, HasFiniteMoment p (ulaKernel g h x) := by
  have := isMarkovKernel_ulaKernel hg.continuous.measurable h
  -- The potential is also `m'`-strongly convex, and `h * (m' + L) ≤ 2`.
  set m' := min m (2 / h - L)
  have hm' : 0 < m' := lt_min hm (sub_pos.2 ((lt_div_iff₀' hh).2 hhL))
  have hhmL : h * (m' + L) ≤ 2 :=
    (le_div_iff₀' hh).1 (le_sub_iff_add_le.1 (min_le_right m (2 / h - L)))
  refine ⟨(1 - h * m').toNNReal, Real.toNNReal_lt_one.2 (sub_lt_self _ (mul_pos hh hm')),
    fun x y ↦ ?_,
    0, hasFiniteMoment_iff_memLp_id.2 (memLp_ulaKernel hg.continuous.measurable h 0 hp)⟩
  rw [ENNReal.ofNNReal_toNNReal]
  exact wassersteinEDist_ulaKernel_apply_le (hU.mono (min_le_left _ _)) hUg hg hh.le hhmL hp₀ x y

/-- **The invariant law of the unadjusted Langevin algorithm.** Let `g` be the `L`-Lipschitz
gradient of an `m`-strongly convex function, with `0 < m`. For a step `0 < h` with `h * L < 2` the
kernel `ulaKernel g h` has exactly one invariant probability measure. No moment condition is
imposed on the measures that are compared. -/
theorem existsUnique_invariant_ulaKernel (hU : StrongConvexOn univ m U)
    (hUg : ∀ x, HasFDerivAt U (innerSL ℝ (g x)) x) (hg : LipschitzWith L g) (hm : 0 < m)
    (hh : 0 < h) (hhL : h * L < 2) :
    ∃! π : Measure E, IsProbabilityMeasure π ∧ (ulaKernel g h).Invariant π := by
  have := isMarkovKernel_ulaKernel hg.continuous.measurable h
  obtain ⟨c, hc, hle, hfin⟩ := exists_wassersteinEDist_ulaKernel_apply_le hU hUg hg hm hh hhL
    one_ne_zero ENNReal.one_ne_top
  exact Kernel.existsUnique_invariant_of_wassersteinEDist_le le_rfl hc hle hfin

/-- Under the hypotheses of `TauCeti.existsUnique_invariant_ulaKernel`, the invariant probability
measure of `ulaKernel g h` has finite moments of all orders. -/
theorem memLp_id_of_invariant_ulaKernel (hU : StrongConvexOn univ m U)
    (hUg : ∀ x, HasFDerivAt U (innerSL ℝ (g x)) x) (hg : LipschitzWith L g) (hm : 0 < m)
    (hh : 0 < h) (hhL : h * L < 2) {π : Measure E} [IsProbabilityMeasure π]
    (hπ : (ulaKernel g h).Invariant π) {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp id p π := by
  have := isMarkovKernel_ulaKernel hg.continuous.measurable h
  -- The contraction theorem needs an exponent that is at least `1`.
  have hp' : max p 1 ≠ ∞ := max_ne_top hp ENNReal.one_ne_top
  obtain ⟨c, hc, hle, hfin⟩ := exists_wassersteinEDist_ulaKernel_apply_le hU hUg hg hm hh hhL
    (zero_lt_one.trans_le (le_max_right p 1)).ne' hp'
  exact (hasFiniteMoment_iff_memLp_id.1 (hπ.hasFiniteMoment_of_wassersteinEDist_le
    (le_max_right p 1) hp' hc hle hfin)).mono_exponent (le_max_left p 1)

/-- **The second-moment identity.** Let `0 < h` and let `π` be an invariant probability measure of
`ulaKernel g h` with a finite second moment. For every `c`,
`∫ ⟪x - c, g x⟫ ∂π = d + h / 2 * ∫ ‖g x‖ ^ 2 ∂π`, where `d` is the dimension. For the target law of
the Langevin diffusion the last term is absent. Nothing is assumed on `g`: it is measurable, since
the kernel would be zero otherwise, and it is square integrable for `π`, since the mean
`x - h • g x` of one step is. -/
theorem integral_inner_sub_of_invariant_ulaKernel (hh : 0 < h) {π : Measure E}
    [IsProbabilityMeasure π] (hπ : (ulaKernel g h).Invariant π) (hπ₂ : MemLp id 2 π) (c : E) :
    ∫ x, ⟪x - c, g x⟫ ∂π = Module.finrank ℝ E + h / 2 * ∫ x, ‖g x‖ ^ 2 ∂π := by
  have hg : Measurable g := by
    by_contra hg
    refine IsProbabilityMeasure.ne_zero π ?_
    rw [← hπ.def, ulaKernel_of_not_measurable hg hh.ne']
    simp
  have := isMarkovKernel_ulaKernel hg h
  have hc : MemLp (fun x ↦ x - c) 2 π := hπ₂.sub (memLp_const c)
  have hmean : MemLp (fun x ↦ x - h • g x) 2 π := by
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt ?_ hπ₂.eLpNorm_lt_top)
    simpa only [id_eq, integral_id_ulaKernel hg] using
      hπ.eLpNorm_integral_le_eLpNorm (f := id) one_le_two
  have hgL : MemLp g 2 π := by
    simpa [Pi.sub_def, Pi.smul_def, inv_smul_smul₀ hh.ne'] using (hπ₂.sub hmean).const_smul h⁻¹
  have hint := hc.integrable_norm_pow two_ne_zero
  have hi₁ : Integrable (fun x ↦ ⟪x - c, g x⟫) π := hc.integrable_inner hgL
  have hi₂ : Integrable (fun x ↦ ‖g x‖ ^ 2) π := hgL.integrable_norm_pow two_ne_zero
  have hstep : ∫ x, ‖x - c‖ ^ 2 ∂π =
      ∫ x, (‖x - h • g x - c‖ ^ 2 + 2 * h * Module.finrank ℝ E) ∂π := by
    simpa only [integral_norm_sub_sq_ulaKernel hg hh.le] using (hπ.integral_integral hint).symm
  have hexp (x : E) : ‖x - h • g x - c‖ ^ 2 =
      ‖x - c‖ ^ 2 - 2 * h * ⟪x - c, g x⟫ + h ^ 2 * ‖g x‖ ^ 2 := by
    rw [sub_right_comm, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  simp only [hexp] at hstep
  have hi₃ : Integrable (fun x ↦ ‖x - c‖ ^ 2 - 2 * h * ⟪x - c, g x⟫) π :=
    hint.sub (hi₁.const_mul _)
  rw [integral_add (f := fun x ↦ ‖x - c‖ ^ 2 - 2 * h * ⟪x - c, g x⟫ + h ^ 2 * ‖g x‖ ^ 2)
      (hi₃.add (hi₂.const_mul _)) (integrable_const _), integral_add hi₃ (hi₂.const_mul _),
    integral_sub hint (hi₁.const_mul _), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul] at hstep
  refine mul_left_cancel₀ (mul_pos two_pos hh).ne' ?_
  linear_combination hstep

/-- **The second moment of the invariant law.** Let `g` be the `L`-Lipschitz gradient of an
`m`-strongly convex function, with `0 < m`, and let `0 < h` with `h * (m + L) ≤ 2`. The invariant
probability measure `π` of `ulaKernel g h` satisfies
`∫ ‖x - x₀‖ ^ 2 ∂π ≤ d * (m + L) / (m * L)`, where `d` is the dimension and `x₀` is the zero of `g`,
the minimizer of the potential. The bound does not depend on the step `h`. -/
theorem integral_norm_sub_sq_le_of_invariant_ulaKernel (hU : StrongConvexOn univ m U)
    (hUg : ∀ x, HasFDerivAt U (innerSL ℝ (g x)) x) (hg : LipschitzWith L g) (hm : 0 < m)
    (hh : 0 < h) (hhmL : h * (m + L) ≤ 2) {π : Measure E} [IsProbabilityMeasure π]
    (hπ : (ulaKernel g h).Invariant π) {x₀ : E} (hx₀ : g x₀ = 0) :
    ∫ x, ‖x - x₀‖ ^ 2 ∂π ≤ Module.finrank ℝ E * (m + L) / (m * L) := by
  have hπ₂ := memLp_id_of_invariant_ulaKernel hU hUg hg hm hh (by nlinarith [mul_pos hh hm]) hπ
    ENNReal.ofNat_ne_top (p := 2)
  have hz : MemLp (fun x ↦ x - x₀) 2 π := hπ₂.sub (memLp_const x₀)
  have hgL := hg.comp_memLp_of_isFiniteMeasure hπ₂
  have hi₀ := hz.integrable_norm_pow two_ne_zero
  have hi₁ : Integrable (fun x ↦ ⟪x - x₀, g x⟫) π := hz.integrable_inner hgL
  have hi₂ : Integrable (fun x ↦ ‖g x‖ ^ 2) π := hgL.integrable_norm_pow two_ne_zero
  have hgrad : ∇ U = g := gradient_eq fun x ↦ by
    simpa only [hasFDerivAt_iff_hasGradientAt, InnerProductSpace.toDual_symm_innerSL] using hUg x
  have hsm : LipschitzSmoothWith ℝ L U :=
    .of_lipschitzWith_gradient (fun x ↦ (hUg x).differentiableAt) (hgrad ▸ hg)
  have hco (x : E) : ‖g x‖ ^ 2 + m * L * ‖x - x₀‖ ^ 2 ≤ (m + L) * ⟪x - x₀, g x⟫ := by
    simpa only [hgrad, hx₀, sub_zero, add_comm, real_inner_comm] using
      hU.mul_norm_sub_sq_add_norm_gradient_sub_sq_le hsm x x₀
  have hle := integral_mono (hi₂.add (hi₀.const_mul (m * L))) (hi₁.const_mul (m + L)) hco
  simp only [Pi.add_apply] at hle
  rw [integral_add hi₂ (hi₀.const_mul _), integral_const_mul, integral_const_mul,
    integral_inner_sub_of_invariant_ulaKernel hh hπ hπ₂ x₀] at hle
  have hB : 0 ≤ ∫ x, ‖g x‖ ^ 2 ∂π := integral_nonneg fun x ↦ by positivity
  rcases subsingleton_or_nontrivial E with _ | _
  · simp [sub_eq_zero.2 (Subsingleton.elim _ x₀), Module.finrank_zero_of_subsingleton]
  · have hL : (0 : ℝ) < L := hm.trans_le (hU.le_of_lipschitzSmoothWith hsm nontrivial_univ)
    rw [le_div_iff₀ (mul_pos hm hL)]
    nlinarith [mul_nonneg (sub_nonneg.2 hhmL) hB]

end TauCeti
