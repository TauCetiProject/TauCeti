/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Divergence.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.InnerProductSpace.ObliqueProjection
import TauCeti.Analysis.PDE.EllipticSystem.Divergence

/-!
# Stokes pressure comparison

A single velocity test controls the pressure error in terms of the velocity error
and the distance to an arbitrary pressure approximant. The residual version of Kato's
length exchange (`TauCeti.mul_norm_le_norm_sub_add_of_inner_le`) counts the approximation
error only once. No choice of discrete spaces is required.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Lemma 50.2 and Remarks 54.6 and 54.10.
* J. Xu and L. Zikatanov, *Some observations on Babuška and Brezzi theories*, Numer. Math.
  94 (2003), 195–202, Lemma 5.
-/

public section

open MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)}

/-- **Stokes pressure comparison.** For an L² approximation `q` of the pressure `p`,
a zero-boundary velocity `v` lifting `q - ph` suffices to bound the error in the discrete
pressure `ph` by the approximation error and the gradient seminorm of the velocity error
`e`. Only the momentum error equation tested at `v` is required. -/
theorem mul_norm_sub_le_of_stokes_lift
    {p q ph : Lp ℝ 2 (μ.restrict (Ω : Set (EuclideanSpace ℝ ι)))}
    {β ν : ℝ} (hβ : β ≤ 1) {e v : ι → W1p μ Ω 2} (hv : ∀ i, v i ∈ w1p0Submodule μ Ω 2)
    (hn : √(∑ i, ‖W1p.gradient (v i)‖ ^ 2) ≤ ‖q - ph‖)
    (hl : β * ‖q - ph‖ ^ 2 ≤ ⟪q - ph, W1p.divergenceL v⟫)
    (hgal : ⟪p - ph, W1p.divergenceL v⟫ =
      ν * ∑ i, ⟪W1p.gradient (e i), W1p.gradient (v i)⟫) :
    β * ‖p - ph‖ ≤
      ‖p - q‖ + |ν| * √(∑ i, ‖W1p.gradient (e i)‖ ^ 2) := by
  have hsum : |∑ i, ⟪W1p.gradient (e i), W1p.gradient (v i)⟫| ≤
      √(∑ i, ‖W1p.gradient (e i)‖ ^ 2) * ‖q - ph‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _).trans ?_
    exact (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
      (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _))
  have hr : ⟪p - ph, W1p.divergenceL v⟫ ≤
      |ν| * √(∑ i, ‖W1p.gradient (e i)‖ ^ 2) * ‖q - ph‖ := by
    rw [hgal, mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
  have h := mul_norm_le_norm_sub_add_of_inner_le (𝕜 := ℝ) hβ (by positivity)
    ((W1p.norm_divergenceL_le hv).trans hn) hl hr
  rwa [sub_sub_sub_cancel_right] at h

end TauCeti
