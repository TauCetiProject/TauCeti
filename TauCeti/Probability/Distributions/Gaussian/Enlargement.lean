/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
import TauCeti.Probability.Cdf
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate

/-!
# Gaussian enlargement by interpolation with balls

For a convex set of Gaussian mass at least `Φ(a)`, the sharp enlargement bound
`Φ(a + r)` follows from Ehrhard interpolation just with large balls centered at a
point of the set. This allows one to treat the set and its transverse sections
using the same interpolation inequality. The interpolation test itself descends
to subspaces by taking inverse images under orthogonal projection.

The key is the coefficient one in the radius of a ball of mass at least `Φ(t)`.
The one-sided concentration inequality
`TauCeti.Probability.measureReal_sub_integral_ge_le_of_lipschitzWith_stdGaussian`
gives radius `t + O(1)`. The bounded error disappears as the interpolation weight
of the ball tends to zero.

## References

* A. Ehrhard, *Symétrisation dans l'espace de Gauss*, Math. Scand. 53 (1983),
  281–301, Theorem 3.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Metric Set Real
open scoped Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace TauCeti.Probability

/-- A ball of radius `t` plus a fixed offset has standard Gaussian mass at least `Φ(t)`
for all sufficiently large `t`. The offset is the mean distance to the center plus two. -/
theorem eventually_cdf_le_measureReal_stdGaussian_closedBall (z : E) :
    ∀ᶠ t : ℝ in atTop, cdf (gaussianReal 0 1) t ≤
      (stdGaussian E).real (closedBall z (t + ((∫ y, dist y z ∂stdGaussian E) + 2))) := by
  filter_upwards [eventually_ge_atTop (√(2 * π))] with t ht
  have ht0 := (sqrt_nonneg _).trans ht
  have htail := mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal 1 ht0 (t := 1)
  rw [one_mul, Measure.measureReal_Ioi_eq_one_sub_cdf] at htail
  have hφ : exp (-(t + 2) ^ 2 / 2) ≤ gaussianPDFReal 0 1 (t + 1) := by
    rw [gaussianPDFReal_zero_one, ← div_eq_inv_mul, le_div_iff₀ (by positivity),
      mul_comm, ← le_div_iff₀ (exp_pos _), ← exp_sub]
    refine ht.trans (le_trans ?_ (add_one_le_exp _))
    linarith
  have h := measureReal_sub_integral_ge_le_of_lipschitzWith_stdGaussian E
    (LipschitzWith.dist_left z) (t := t + 2) (by linarith)
  simp only [NNReal.coe_one, one_pow, mul_one] at h
  rw [← sub_le_sub_iff_left (1 : ℝ), ← probReal_compl_eq_one_sub measurableSet_closedBall]
  refine le_trans (measureReal_mono ?_) (h.trans (hφ.trans htail))
  intro x hx
  simp only [mem_compl_iff, mem_closedBall, not_le] at hx
  simp only [mem_ofPred_eq]
  linarith

end TauCeti.Probability

open TauCeti.Probability

/-- **Gaussian enlargement from ball interpolation.** Suppose a convex set satisfies
Ehrhard's inequality at level `a` with closed balls centered at one of its points.
Its open `r`-neighborhood has mass at least `Φ(a + r)` for every `r > 0`.
It suffices to test positive weights strictly below one. -/
theorem Convex.cdf_add_le_measureReal_stdGaussian_thickening_of_ball_interpolation
    {C : Set E} (hC : Convex ℝ C) {z : E} (hz : z ∈ C) {a : ℝ}
    (h : ∀ R b : ℝ, cdf (gaussianReal 0 1) b ≤ (stdGaussian E).real (closedBall z R) →
      ∀ θ ∈ Ioo (0 : ℝ) 1, cdf (gaussianReal 0 1) ((1 - θ) * a + θ * b) ≤
        (stdGaussian E).real ((1 - θ) • C + θ • closedBall z R))
    {r : ℝ} (hr : 0 < r) :
    cdf (gaussianReal 0 1) (a + r) ≤ (stdGaussian E).real (Metric.thickening r C) := by
  let M := (∫ y, dist y z ∂stdGaussian E) + 2
  let θ (t : ℝ) := r / (t + M + 1)
  have hθ : Tendsto θ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1
      (tendsto_atTop_add_const_right _ M tendsto_id))
  have hlim : Tendsto (fun t ↦ a + r - θ t * (a + M + 1)) atTop (𝓝 (a + r)) := by
    simpa using (hθ.mul_const (a + M + 1)).const_sub (a + r)
  apply le_of_tendsto ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).continuousAt.tendsto.comp
    hlim)
  filter_upwards [eventually_cdf_le_measureReal_stdGaussian_closedBall z,
    eventually_gt_atTop (-M), hθ.eventually (gt_mem_nhds zero_lt_one)] with t ht htM ht1
  have hpos : 0 < t + M + 1 := by linarith
  have ht0 : 0 < θ t := div_pos hr hpos
  have he : θ t * (t + M + 1) = r := div_mul_cancel₀ _ hpos.ne'
  have heq : a + r - θ t * (a + M + 1) = (1 - θ t) * a + θ t * t := by linarith
  rw [Function.comp_apply, heq]
  refine (h (t + M) t ht (θ t) ⟨ht0, ht1⟩).trans (measureReal_mono ?_)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  refine mem_thickening_iff.mpr ⟨_, hC hx hz (sub_nonneg.mpr ht1.le) ht0.le
    (sub_add_cancel _ _), ?_⟩
  rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) ht0.le).trans_lt (by linarith)

/-- Ehrhard interpolation for closed convex sets in a real inner product space
descends to every subspace, with its own standard Gaussian measure. -/
theorem Submodule.cdf_le_measureReal_stdGaussian_smul_add_smul_of_interpolation
    (F : Submodule ℝ E)
    (hinterp : ∀ A B : Set E, IsClosed A → Convex ℝ A → IsClosed B → Convex ℝ B →
      ∀ u v : ℝ, cdf (gaussianReal 0 1) u ≤ (stdGaussian E).real A →
        cdf (gaussianReal 0 1) v ≤ (stdGaussian E).real B →
      ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 →
        cdf (gaussianReal 0 1) (s * u + t * v) ≤ (stdGaussian E).real (s • A + t • B))
    (A B : Set F)
    (hA : IsClosed A) (hAc : Convex ℝ A) (hB : IsClosed B) (hBc : Convex ℝ B)
    (u v : ℝ) (hu : cdf (gaussianReal 0 1) u ≤ (stdGaussian F).real A)
    (hv : cdf (gaussianReal 0 1) v ≤ (stdGaussian F).real B)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    cdf (gaussianReal 0 1) (s * u + t * v) ≤ (stdGaussian F).real (s • A + t • B) := by
  let P := F.orthogonalProjectionOnto
  have hm (S : Set F) : (stdGaussian E).real (P ⁻¹' S) = (stdGaussian F).real S :=
    congrArg ENNReal.toReal (F.stdGaussian_preimage_orthogonalProjectionOnto S)
  rw [← hm] at hu hv ⊢
  refine (hinterp _ _ (hA.preimage P.continuous) (hAc.linear_preimage P.toLinearMap)
    (hB.preimage P.continuous) (hBc.linear_preimage P.toLinearMap) u v hu hv s t hs ht hst).trans
      (measureReal_mono ?_)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  rw [mem_preimage, map_add, map_smul, map_smul]
  exact ⟨_, ⟨P x, hx, rfl⟩, _, ⟨P y, hy, rfl⟩, rfl⟩
