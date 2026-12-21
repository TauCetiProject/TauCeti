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
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Moments of the Euclidean norm of a standard Gaussian vector

Let `g` have `n` independent standard real Gaussian coordinates. Then `‖g‖₂² / n` is the average
of `n` independent squares of standard Gaussians, each with mean one and finite moments of every
order. The law of large numbers in `Lᵖ` (`ProbabilityTheory.strong_law_Lp`) therefore makes
`‖g‖₂² / n` tend to one in every finite moment norm `p ≥ 1`. Since `|√a - 1| ≤ |a - 1|` for
`a ≥ 0`, the normalized norm `‖g‖₂ / √n` tends to one in the same moment norms, and its `p`-th
moment norm tends to one.

These asymptotics compare moment norms of Gaussian sums whose norm involves the Euclidean norm of
the coefficient vector, such as optimality tests for comparisons of real and circular Gaussian
sums.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace TauCeti.Probability

variable {p : ℝ≥0∞}

/-- For `a ≥ 0`, the square root of `a` is at least as close to one as `a` itself. -/
private theorem abs_sqrt_sub_one_le {a : ℝ} (ha : 0 ≤ a) : |√a - 1| ≤ |a - 1| := by
  have h : a - 1 = (√a - 1) * (√a + 1) := by
    nlinarith [Real.sq_sqrt ha]
  rw [h, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _)
    (by rw [abs_of_pos (by positivity)]; linarith [Real.sqrt_nonneg a])

/-- **Law of large numbers for the Euclidean norm of a Gaussian vector.** For a vector of `n`
independent standard real Gaussian coordinates, `‖g‖₂ / √n` tends to one in `Lᵖ` for every
finite `p ≥ 1`. -/
theorem tendsto_eLpNorm_inv_sqrt_mul_norm_sub_one_pi_gaussianReal (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun g : Fin n → ℝ ↦ (√n)⁻¹ * ‖WithLp.toLp 2 g‖ - 1) p
      (Measure.pi fun _ ↦ gaussianReal 0 1)) atTop (𝓝 0) := by
  obtain ⟨Ω, _, P, Z, hm, hZ, hi, -⟩ := exists_iid ℕ (gaussianReal 0 1)
  -- The squares of the coordinates are independent copies of a mean-one variable in `Lᵖ`.
  have hmem : MemLp (fun ω ↦ Z 0 ω ^ 2) p P := by
    have h := ((hZ 0).memLp (memLp_id_gaussianReal' (2 * p)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp'))).norm_rpow_div
      (q := 2) (Or.inr two_ne_zero) ENNReal.ofNat_ne_top
    rw [ENNReal.mul_div_right_comm, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top,
      one_mul] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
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
  exact abs_sqrt_sub_one_le (by positivity)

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
    rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (IsProbabilityMeasure.ne_zero _)]
    simp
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

end TauCeti.Probability
