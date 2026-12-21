/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Function.LpSeminorm.Const
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Moments of the Euclidean norm of a standard Gaussian vector

Let `g` have `n` independent standard real Gaussian coordinates. Then `‖g‖₂² / n` is the average
of `n` independent squares of standard Gaussians, each with mean one and finite moments of every
order. The law of large numbers in `Lᵖ` (`ProbabilityTheory.strong_law_Lp`) therefore makes
`‖g‖₂² / n` tend to one in every finite moment norm `p ≥ 1`. Since `|√a - 1| ≤ |a - 1|` for
`a ≥ 0`, the normalized norm `‖g‖₂ / √n` tends to one in the same moment norms, and its `p`-th
moment norm tends to one.

For a fixed vector `v`, the projection `⟪v, g⟫` has mean absolute value `√(2 / π) ‖v‖`. Hence,
for independent standard Gaussian vectors `g` and `h`, the projection of `h` on the direction of
`g` has mean absolute value at most one.

These estimates compare moment norms of Gaussian sums whose norm involves the Euclidean norm of
the coefficient vector, such as optimality tests for comparisons of real and circular Gaussian
sums.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology InnerProductSpace

namespace TauCeti.Probability

variable {p : ℝ≥0∞}

/-- **Law of large numbers for the Euclidean norm of a Gaussian vector.** For a vector of `n`
independent standard real Gaussian coordinates, `‖g‖₂ / √n` tends to one in `Lᵖ` for every
finite `p ≥ 1`. -/
theorem tendsto_eLpNorm_inv_sqrt_mul_norm_sub_one_pi_gaussianReal (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun g : Fin n → ℝ ↦ (√n)⁻¹ * ‖WithLp.toLp 2 g‖ - 1) p
      (Measure.pi fun _ ↦ gaussianReal 0 1)) atTop (𝓝 0) := by
  obtain ⟨Ω, _, P, Z, hm, hZ, hi, -⟩ := exists_iid ℕ (gaussianReal 0 1)
  -- The squares of the coordinates are independent copies of a mean-one variable in `Lᵖ`.
  have hmem : MemLp (fun ω ↦ Z 0 ω ^ 2) p P := by
    have hpoly := memLp_eval_gaussianReal 0 1 (Polynomial.X ^ 2) hp'
    simp_rw [Polynomial.eval_pow, Polynomial.eval_X] at hpoly
    exact (hZ 0).memLp_comp hpoly
  have hmean : P[fun ω ↦ Z 0 ω ^ 2] = 1 := by
    simpa using (hZ 0).integral_sq_gaussianReal
  have hlim := strong_law_Lp hp hp' (fun j ω ↦ Z j ω ^ 2) hmem
    (fun i j hij ↦ (hi.indepFun hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2))
    (fun i ↦ ((hZ i).identDistrib (hZ 0)).comp (measurable_id.pow_const 2))
  rw [hmean] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards with n
  -- Evaluate the moment norm on the first `n` coordinates of the independent sequence.
  have hlaw : HasLaw (fun ω (i : Fin n) ↦ Z i ω) (Measure.pi fun _ ↦ gaussianReal 0 1) P :=
    (hi.precomp Fin.val_injective).hasLaw_pi fun i ↦ hZ i
  have hf : Measurable fun g : Fin n → ℝ ↦ (√n)⁻¹ * ‖WithLp.toLp 2 g‖ - 1 := by fun_prop
  rw [← hlaw.map_eq, eLpNorm_map_measure (by rw [hlaw.map_eq]; exact hf.aestronglyMeasurable)
    hlaw.aemeasurable]
  refine eLpNorm_mono (hf.comp (by fun_prop)).aestronglyMeasurable fun ω ↦ ?_
  have hsum : ∑ i : Fin n, Z i ω ^ 2 = ∑ j ∈ Finset.range n, Z j ω ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun j ↦ Z j ω ^ 2) n
  have hnorm : (√n)⁻¹ * ‖WithLp.toLp 2 (fun i : Fin n ↦ Z i ω)‖ =
      √((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Z j ω ^ 2) := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_mul (by positivity), Real.sqrt_inv]
    simp only [Real.norm_eq_abs, sq_abs, hsum]
  simp only [Function.comp_apply, smul_eq_mul, Real.norm_eq_abs, hnorm]
  exact Real.abs_sqrt_sub_one_le_abs_sub_one _

/-- **Moments of the normalized Euclidean norm of a Gaussian vector.** For a vector of `n`
independent standard real Gaussian coordinates and finite `p ≥ 1`, the `p`-th moment norm of
`‖g‖₂ / √n` tends to one. -/
theorem tendsto_eLpNorm_inv_sqrt_mul_norm_pi_gaussianReal (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun g : Fin n → ℝ ↦ (√n)⁻¹ * ‖WithLp.toLp 2 g‖) p
      (Measure.pi fun _ ↦ gaussianReal 0 1)) atTop (𝓝 1) := by
  let γ (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let f (n : ℕ) (g : Fin n → ℝ) : ℝ := (√n)⁻¹ * ‖WithLp.toLp 2 g‖
  have h := tendsto_eLpNorm_inv_sqrt_mul_norm_sub_one_pi_gaussianReal hp hp'
  have hone (n : ℕ) : eLpNorm (fun _ : Fin n → ℝ ↦ (1 : ℝ)) p (γ n) = 1 := by
    simpa using
      eLpNorm_const_of_isProbabilityMeasure (μ := γ n) (1 : ℝ) (zero_lt_one.trans_le hp).ne'
  -- Squeeze between `1 - εₙ` and `1 + εₙ` by the triangle inequality.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inl ENNReal.one_ne_top))
    (by simpa using tendsto_const_nhds.add h) (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [tsub_le_iff_right, ← hone n]
    calc
      eLpNorm (fun _ ↦ (1 : ℝ)) p (γ n) = eLpNorm (f n - fun g ↦ f n g - 1) p (γ n) := by
        congr 1
        funext g
        simp
      _ ≤ _ := eLpNorm_sub_le hp
  · calc
      eLpNorm (f n) p (γ n) = eLpNorm ((fun _ ↦ (1 : ℝ)) + fun g ↦ f n g - 1) p (γ n) := by
        congr 1
        funext g
        simp
      _ ≤ _ := eLpNorm_add_le hp
      _ = _ := by rw [hone]

section Projection

variable {ι : Type*} [Fintype ι]

/-- **Projections of a Gaussian vector.** For a vector `g` of independent standard real Gaussian
coordinates and a fixed vector `v`, the mean of `|⟪v, g⟫|` is `√(2 / π) ‖v‖`. -/
theorem _root_.EuclideanSpace.lintegral_enorm_inner_pi_gaussianReal (v : EuclideanSpace ℝ ι) :
    ∫⁻ h : ι → ℝ, ‖⟪v, WithLp.toLp 2 h⟫_ℝ‖ₑ ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ENNReal.ofReal (√(2 / Real.pi) * ‖v‖) := by
  rw [← lintegral_map (f := fun y : EuclideanSpace ℝ ι ↦ ‖⟪v, y⟫_ℝ‖ₑ) (by fun_prop)
      (by fun_prop), map_pi_eq_stdGaussian, ← ofReal_integral_norm_eq_lintegral_eNorm
      ((memLp_inner_stdGaussian v 1 ENNReal.one_ne_top).integrable le_rfl)]
  simp_rw [Real.norm_eq_abs]
  rw [integral_abs_inner_stdGaussian]

/-- **Projection on an independent Gaussian direction.** For independent vectors `g` and `h` of
independent standard real Gaussian coordinates, the projection of `h` on the direction
`g / ‖g‖₂` has mean absolute value at most one. -/
theorem lintegral_enorm_inner_inv_norm_smul_prod_pi_gaussianReal_le_one :
    ∫⁻ z : (ι → ℝ) × (ι → ℝ),
        ‖⟪‖WithLp.toLp 2 z.1‖⁻¹ • WithLp.toLp 2 z.1, WithLp.toLp 2 z.2⟫_ℝ‖ₑ
        ∂((Measure.pi fun _ ↦ gaussianReal 0 1).prod (Measure.pi fun _ ↦ gaussianReal 0 1)) ≤
      1 := by
  have hm : Measurable fun z : (ι → ℝ) × (ι → ℝ) ↦
      ‖⟪‖WithLp.toLp 2 z.1‖⁻¹ • WithLp.toLp 2 z.1, WithLp.toLp 2 z.2⟫_ℝ‖ₑ := by
    have h1 : Continuous fun z : (ι → ℝ) × (ι → ℝ) ↦ ‖WithLp.toLp 2 z.1‖ := by fun_prop
    have h2 : Continuous fun z : (ι → ℝ) × (ι → ℝ) ↦
        ⟪WithLp.toLp 2 z.1, WithLp.toLp 2 z.2⟫_ℝ := by fun_prop
    simp_rw [real_inner_smul_left]
    exact (h1.measurable.inv.mul h2.measurable).eNorm
  rw [lintegral_prod _ hm.aemeasurable]
  calc
    _ ≤ ∫⁻ _ : ι → ℝ, 1 ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
      refine lintegral_mono fun g ↦ ?_
      have hsqrt : √(2 / Real.pi) ≤ 1 :=
        Real.sqrt_le_one.2 ((div_le_one Real.pi_pos).2 Real.two_le_pi)
      calc
        _ = ENNReal.ofReal (√(2 / Real.pi) * ‖‖WithLp.toLp 2 g‖⁻¹ • WithLp.toLp 2 g‖) :=
          EuclideanSpace.lintegral_enorm_inner_pi_gaussianReal _
        _ ≤ 1 := ENNReal.ofReal_le_one.2 <| (mul_le_mul hsqrt
          (mem_closedBall_zero_iff.mp (inv_norm_smul_mem_unitClosedBall _)) (norm_nonneg _)
          zero_le_one).trans_eq (one_mul 1)
    _ = 1 := by simp

end Projection

end TauCeti.Probability
