/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.ProjectionError
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Error
import TauCeti.NumericalAnalysis.FiniteElement.JumpPoincare
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Divergence.Lift
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.PressureJump

/-!
# Pressure error from flux error in the mixed Poisson method

The pressure error splits into an L² projection error and a broken polynomial.
The latter pairs with every discrete divergence through the flux error. Lowest-order
flux tests control jumps of its cell means, and bubble tests control its oscillations.
The discrete Poincaré inequality thus gives a uniform bound in terms of the flux
error alone for this polynomial, without constructing a global divergence lift.

For an Hʳ pressure, the total pressure error is consequently of order `r` whenever
the flux error is, for `r ≤ k + 1`. Only the upper bound on the compliance enters
this implication.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Theorem 51.16 (ii), pp. 388–389.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace TauCeti.SimplicialMesh

open PDE

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => MvPolynomial (Fin d) ℝ

/-- A bound on the pairing with every Raviart–Thomas divergence controls the L² norm
of a broken polynomial. After scaling by the domain diameter, the constant depends
only on dimension, polynomial degree and the shape bound. -/
theorem exists_norm_le_of_inner_rtDivergenceGraph_le (k : ℕ) (ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d),
      (∀ i, (M.cell i).cellDiam ≤ ρ * (M.cell i).cellInball) →
      ∀ {e : Lp ℝ 2 (volume.restrict M.domainOpens)}, e ∈ M.brokenPolyLp 2 k →
      ∀ {R : ℝ}, 0 ≤ R →
      (∀ v q, (v, q) ∈ M.rtDivergenceGraph k → ⟪q, e⟫ ≤ R * ‖v‖) →
      ‖e‖ ≤ C * Metric.diam M.domain * R := by
  obtain ⟨L, hL, hosc⟩ := exists_sum_inv_cellDiam_sq_mul_sub_average_sq_le (d := d) k
  let B := (d : ℝ) * |ρ|
  let C := 2 * (4 * B ^ 2 + B) * (4 * (((d : ℝ) + 1) / d ^ 2)) + L
  have hC : 0 ≤ C := by unfold C B; positivity
  refine ⟨√C, by positivity, fun M hρ e he R hR ht ↦ ?_⟩
  rw [brokenPolyLp_def, Submodule.mem_map] at he
  obtain ⟨a, ha, rfl⟩ := he
  have hj := M.sum_min_mul_sub_setAverage_sq_le (q := M.brokenPolyToLp 2 a) (k := k)
    (R := R) fun v q hv ↦ (real_inner_comm _ _).le.trans (ht v q hv)
  have hav (i) := average_congr (M.coeFn_brokenPolyToLp 2 a i)
  dsimp only at hj
  simp_rw [hav] at hj
  have hest := (M.norm_sq_le_sum_jump_sq_add_sum_oscillation hρ
    (M.coeFn_brokenPolyToLp 2 a)).trans (add_le_add
      (mul_le_mul_of_nonneg_left hj (by positivity))
      (mul_le_mul_of_nonneg_left (hosc M a ha R ht) (sq_nonneg _)))
  refine le_of_sq_le_sq ?_ (by positivity)
  refine hest.trans_eq ?_
  simp only [mul_pow, Real.sq_sqrt hC]
  unfold C B
  ring

namespace IsMixedPoissonSolution

/-- For fixed degree and shape bound, the distance from the computed pressure to the
projection of the exact pressure is bounded uniformly by the L² flux error times the
domain diameter and the essential upper bound on the compliance. -/
theorem exists_norm_starProjection_sub_pressure_le (k : ℕ) (ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d),
      (∀ i, (M.cell i).cellDiam ≤ ρ * (M.cell i).cellInball) →
      ∀ {A : E → Matrix (Fin d) (Fin d) ℝ} {g : E → ℝ}
        {σ : Fin M.numCells → Fin d → P} {p : Fin M.numCells → P},
      M.IsMixedPoissonSolution k A g σ p →
      AEStronglyMeasurable A (volume.restrict M.domainOpens) → ∀ {Lam : ℝ},
      (∀ᵐ x ∂volume.restrict M.domainOpens, ‖matrixBilinearForm (A x)‖ ≤ Lam) →
      ∀ (s : Lp E 2 (volume.restrict M.domainOpens)) (r : Lp ℝ 2 (volume.restrict M.domainOpens)),
      (∀ (v : Lp E 2 (volume.restrict M.domainOpens)) (q : Lp ℝ 2 (volume.restrict M.domainOpens)),
        HasWeakDivergenceOn volume M.domainOpens v q →
        (∫ x in M.domainOpens, (matrixBilinearForm (A x) (v x) (s x) - q x * r x)) = 0) →
      ‖(M.brokenPolyLp 2 k).starProjection r - M.brokenPolyToLp 2 p‖ ≤
        C * Metric.diam M.domain * |Lam| * ‖s - M.brokenPolyFieldToL2 σ‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_le_of_inner_rtDivergenceGraph_le (d := d) k ρ
  refine ⟨C, hC, fun M hρ A g σ p h hm Lam hb s r hw ↦ ?_⟩
  rw [mul_assoc (C * Metric.diam M.domain)]
  exact hbound M hρ (sub_mem ((M.brokenPolyLp 2 k).starProjection_apply_mem r)
    (M.brokenPolyToLp_mem_brokenPolyLp.mpr h.pressure_mem)) (by positivity)
    fun _ _ hv ↦ h.inner_starProjection_sub_pressure_le hm hw hb hv

/-- **Pressure estimate for the mixed Poisson method.** For an Hʳ pressure,
`r ≤ k + 1`, the L² error is bounded by an order-`r` approximation term plus the
flux error scaled by the compliance bound and the domain diameter. The constant
is uniform over all meshes with the given shape bound. -/
theorem exists_norm_sub_pressure_le {k r : ℕ} (hr : r ≤ k + 1) (ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d),
      (∀ i, (M.cell i).cellDiam ≤ ρ * (M.cell i).cellInball) →
      ∀ {A : E → Matrix (Fin d) (Fin d) ℝ} {g : E → ℝ}
        {σ : Fin M.numCells → Fin d → P} {p : Fin M.numCells → P},
      M.IsMixedPoissonSolution k A g σ p →
      AEStronglyMeasurable A (volume.restrict M.domainOpens) → ∀ {Lam : ℝ},
      (∀ᵐ x ∂volume.restrict M.domainOpens, ‖matrixBilinearForm (A x)‖ ≤ Lam) →
      ∀ (s : Lp E 2 (volume.restrict M.domainOpens)) (u : Wkp volume M.domainOpens 2 r),
      (∀ (v : Lp E 2 (volume.restrict M.domainOpens)) (q : Lp ℝ 2 (volume.restrict M.domainOpens)),
        HasWeakDivergenceOn volume M.domainOpens v q →
        (∫ x in M.domainOpens, (matrixBilinearForm (A x) (v x) (s x) -
          q x * Wkp.value r u x)) = 0) →
      ‖Wkp.value r u - M.brokenPolyToLp 2 p‖ ≤
        C * (M.meshSize ^ r * Wkp.seminorm r r le_rfl u +
          Metric.diam M.domain * |Lam| * ‖s - M.brokenPolyFieldToL2 σ‖) := by
  obtain ⟨U, hU, hproj⟩ := exists_norm_sub_starProjection_brokenPolyLp_le (d := d) ρ r
  obtain ⟨V, _, hflux⟩ := exists_norm_starProjection_sub_pressure_le (d := d) k ρ
  refine ⟨max U V, hU.trans (le_max_left _ _), fun M hρ A g σ p h hm Lam hb s u hw ↦ ?_⟩
  have h₁ := hproj M hρ k hr u
  have h₂ := hflux M hρ h hm hb s _ hw
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  have := M.meshSize_nonneg
  have := apply_nonneg (Wkp.seminorm r r le_rfl) u
  gcongr
  · exact le_max_left _ _
  · exact le_max_right _ _

end IsMixedPoissonSolution

end TauCeti.SimplicialMesh
