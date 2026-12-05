/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance

/-!
# Gradient lower bound from distance increments

If a differentiable function attains an increment equal to the distance from a point
on arbitrarily small spheres around it, the gradient at that point has norm at least one.
The proof uses exact radial distances in normal coordinates.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 2.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- If a real function attains an increment of `r` at distance `r` from `x` for arbitrarily
small positive radii, its gradient at a differentiable point has norm at least one. -/
theorem one_le_norm_mgradient_of_frequently_exists_dist_eq {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hcal : ∃ᶠ r in 𝓝[>] (0 : ℝ), ∃ y : M, dist x y = r ∧ f y = f x + r) :
    1 ≤ ‖mgradient I f x‖ := by
  rw [norm_mgradient_eq_norm_mvfderiv]
  by_contra! hlt
  obtain ⟨R, hR, hN⟩ := exists_isNormalDomain_ball (I := I) x
  let ε := (1 - ‖mvfderiv I f x‖) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  have herror := (Asymptotics.isLittleO_iff.1
    (hasFDerivAt_comp_riemannianExp_zero hf).isLittleO) hε
  obtain ⟨δ, hδ, herr⟩ := Metric.eventually_nhds_iff_ball.mp herror
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (min R δ) :=
    Ioo_mem_nhdsGT (lt_min hR hδ)
  obtain ⟨r, ⟨y, hxy, hfy⟩, hr⟩ := (hcal.and_eventually hsmall).exists
  obtain ⟨v, hv, hveq⟩ := hN.mem_image_riemannianExp_ball subset_rfl
    (hxy.trans_lt (hr.2.trans_le (min_le_left _ _)))
  have hvnorm : ‖v‖ = r := by
    rw [← hN.dist_riemannianExp_eq_of_mem_ball subset_rfl hv, hveq, hxy]
  have hvδ : v ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, dist_zero_right, hvnorm]
    exact hr.2.trans_le (min_le_right _ _)
  have he := herr v hvδ
  simp only [Function.comp_apply, riemannianExp_zero, hveq, hfy, add_sub_cancel_left,
    sub_zero, hvnorm] at he
  have hlin := (mvfderiv I f x).le_opNorm v
  rw [hvnorm] at hlin
  have hbound : r ≤ ε * r + ‖mvfderiv I f x‖ * r := by
    calc
      r = ‖r‖ := (Real.norm_of_nonneg hr.1.le).symm
      _ = ‖r - mvfderiv I f x v + mvfderiv I f x v‖ := by rw [sub_add_cancel]
      _ ≤ ‖r - mvfderiv I f x v‖ + ‖mvfderiv I f x v‖ := norm_add_le _ _
      _ ≤ _ := add_le_add he hlin
  have hfactor : ε + ‖mvfderiv I f x‖ < 1 := by
    dsimp only [ε]
    linarith
  rw [← add_mul] at hbound
  exact (not_lt_of_ge hbound) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hfactor hr.1)

end TauCeti.Manifold
