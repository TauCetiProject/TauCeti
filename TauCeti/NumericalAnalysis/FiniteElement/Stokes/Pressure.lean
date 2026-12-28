/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EllipticSystem.Divergence
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Projection
import TauCeti.Analysis.InnerProductSpace.ObliqueProjection

/-!
# Pressure error for the Stokes equations

For a conforming velocity test space and a continuous Lagrange pressure space with
discrete inf-sup constant `0 < β ≤ 1`, the momentum error equation gives

`β ‖p - pₕ‖₂ ≤ C h^r |p|_{Hʳ} + |ν| ‖∇(u - uₕ)‖₂`,

where `ν` is the viscosity. The result separates the approximation of the pressure from
the velocity error. It applies to both MINI (`r = 1`) and Taylor–Hood (`r = 2`) as soon
as their respective stability and velocity estimates are available.

Only the difference between the L² projection of the pressure and the discrete pressure
needs a velocity lift. This difference has zero integral because the Lagrange projection
preserves the integral. Using its orthogonality to the projection error lets us apply
`TauCeti.mul_norm_le_norm_sub_add_of_inner_le`, the residual version of Kato's length
exchange, without an extra copy of the best approximation error.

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

open PDE

section Comparison

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)}

/-- **Stokes pressure comparison.** Let `q` be the L² projection of the exact pressure `p`
onto the trial space containing `ph`. A single zero-boundary velocity `v` lifting `q - ph`
suffices to control the pressure error by the projection error and the gradient seminorm
of the velocity error `e`. Only the momentum error equation tested at `v` is required. -/
theorem mul_norm_sub_le_of_stokes_lift {Q : Submodule ℝ (W1p μ Ω 2)}
    {p : Lp ℝ 2 (μ.restrict (Ω : Set (EuclideanSpace ℝ ι)))} {q ph : W1p μ Ω 2}
    (hq : IsPivotProjection W1p.value.toLinearMap Q p q) (hph : ph ∈ Q)
    {β ν : ℝ} (hβ : β ≤ 1) {e v : ι → W1p μ Ω 2} (hv : ∀ i, v i ∈ w1p0Submodule μ Ω 2)
    (hn : √(∑ i, ‖W1p.gradient (v i)‖ ^ 2) ≤ ‖W1p.value (q - ph)‖)
    (hl : β * ‖W1p.value (q - ph)‖ ^ 2 ≤ ⟪W1p.value (q - ph), W1p.divergenceL v⟫)
    (hgal : ⟪p - W1p.value ph, W1p.divergenceL v⟫ =
      ν * ∑ i, ⟪W1p.gradient (e i), W1p.gradient (v i)⟫) :
    β * ‖p - W1p.value ph‖ ≤
      ‖p - W1p.value q‖ + |ν| * √(∑ i, ‖W1p.gradient (e i)‖ ^ 2) := by
  -- The discrete pressure difference is the pivot projection of the full error.
  have hm : ‖W1p.value (q - ph)‖ ≤ ‖p - W1p.value ph‖ := by
    apply norm_le_of_isPivotProjection (ι := W1p.value.toLinearMap) (S := Q)
    refine ⟨Q.sub_mem hq.mem hph, fun {χ} hχ ↦ ?_⟩
    simp only [map_sub, inner_sub_left, hq.inner_eq hχ]
    rw [ContinuousLinearMap.coe_coe]
  have hsum : |∑ i, ⟪W1p.gradient (e i), W1p.gradient (v i)⟫| ≤
      √(∑ i, ‖W1p.gradient (e i)‖ ^ 2) * ‖W1p.value (q - ph)‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _).trans ?_
    exact (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
      (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _))
  have hr : ⟪p - W1p.value ph, W1p.divergenceL v⟫ ≤
      |ν| * √(∑ i, ‖W1p.gradient (e i)‖ ^ 2) * ‖W1p.value (q - ph)‖ := by
    rw [hgal, mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
  have h := mul_norm_le_norm_sub_add_of_inner_le (𝕜 := ℝ) hβ (by positivity) hm
    ((W1p.norm_divergenceL_le hv).trans hn) hl hr
  rwa [map_sub, sub_sub_sub_cancel_right] at h

end Comparison

namespace SimplicialMesh

variable {d : ℕ} [NeZero d]

/-- **Pressure error for stable pairs with continuous Lagrange pressures.** On shape-regular
meshes with connected stars, let the velocity error `e` and pressure error satisfy the Stokes
momentum error equation against the discrete velocities, and let the pressures have the
same integral. For positive pressure degree `k ≥ s`, the pressure approximation term has
order `s + 1`, uniformly in the mesh, degree, viscosity and velocity space. The stability
constant is capped at one to include a trivial mean-zero pressure space. -/
theorem exists_mul_norm_sub_le_of_stokes_infSup (σ : ℝ) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ k : ℕ, 0 < k → s ≤ k → ∀ (V : Submodule ℝ (W1p0 volume M.domainOpens 2)) (β : ℝ),
      (∀ r ∈ M.lagrangeSubmoduleW1p k M.domainOpens 2,
        (∫ x in M.domainOpens, W1p.value r x) = 0 →
        ∃ v : Fin d → W1p0 volume M.domainOpens 2, (∀ i, v i ∈ V) ∧
          √(∑ i, ‖W1p.gradient (v i : W1p volume M.domainOpens 2)‖ ^ 2) ≤ ‖W1p.value r‖ ∧
          β * ‖W1p.value r‖ ^ 2 ≤ ∫ x in M.domainOpens,
            (∑ i, W1p.gradient (v i : W1p volume M.domainOpens 2) x i) * W1p.value r x) →
      ∀ (ν : ℝ) (e : Fin d → W1p volume M.domainOpens 2)
        (p : Wkp volume M.domainOpens 2 (s + 1)) (ph : W1p volume M.domainOpens 2),
      ph ∈ M.lagrangeSubmoduleW1p k M.domainOpens 2 →
      (∫ x in M.domainOpens, Wkp.value (s + 1) p x) = ∫ x in M.domainOpens, W1p.value ph x →
      (∀ v : Fin d → W1p0 volume M.domainOpens 2, (∀ i, v i ∈ V) →
        ⟪Wkp.value (s + 1) p - W1p.value ph, W1p.divergenceL fun i ↦
          (v i : W1p volume M.domainOpens 2)⟫ =
          ν * ∑ i, ⟪W1p.gradient (e i), W1p.gradient (v i : W1p volume M.domainOpens 2)⟫) →
      min β 1 * ‖Wkp.value (s + 1) p - W1p.value ph‖ ≤
        C * M.meshSize ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl p +
          |ν| * √(∑ i, ‖W1p.gradient (e i)‖ ^ 2) := by
  obtain ⟨C, hC, happ⟩ := exists_norm_sub_value_le_of_isPivotProjection (d := d) σ s
  refine ⟨C, hC, fun M hσ hM k hk hs V β hstable ν e p ph hph hmean hgal ↦ ?_⟩
  obtain ⟨q, hq, -⟩ := existsUnique_isPivotProjection (ι := W1p.value.toLinearMap)
    (S := M.lagrangeSubmoduleW1p k M.domainOpens 2) W1p.value_injective.injOn (Wkp.value (s + 1) p)
  have hz : ∫ x in M.domainOpens, W1p.value (q - ph) x = 0 := by
    rw [← W1p.integralL_apply, map_sub, sub_eq_zero]
    simpa only [W1p.integralL_apply] using
      (M.setIntegral_value_eq_of_isPivotProjection hq).trans hmean
  obtain ⟨v, hv, hn, hl⟩ := hstable (q - ph) (Submodule.sub_mem _ hq.mem hph) hz
  refine (mul_norm_sub_le_of_stokes_lift hq hph (min_le_right β 1)
    (fun i ↦ (v i).property) hn ?_ (hgal v hv)).trans
      (add_le_add_left (happ M hσ hM k hk hs p q hq) _)
  rw [W1p.inner_divergenceL]
  exact (mul_le_mul_of_nonneg_right (min_le_left β 1) (sq_nonneg _)).trans hl

end SimplicialMesh

end TauCeti
