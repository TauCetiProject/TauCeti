/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Projection
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.Approximation
import TauCeti.NumericalAnalysis.FiniteElement.SobolevSeminorm

/-!
# L² projection onto continuous Lagrange functions

The Stokes pressure has zero integral. Its best L² approximation in the entire continuous
Lagrange space already satisfies this constraint, since constants are valid tests. We use
`TauCeti.PDE.IsPivotProjection` with the value map so the projected pressure remains available
as a Sobolev function, as required for the discrete inf-sup condition.

Comparison with Scott–Zhang interpolation bounds the error by the order-`r` seminorm times
`h^r` for positive degrees at least `r - 1`. In particular the same continuous piecewise
affine pressure space gives order one for MINI and order two for Taylor–Hood.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Remarks 54.6 and 54.10.
* L. R. Scott and S. Zhang, *Finite element interpolation of nonsmooth functions satisfying
  boundary conditions*, Math. Comp. 54 (1990), 483–493, Section 4.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.SimplicialMesh

open PDE

variable {d k : ℕ} (M : SimplicialMesh d)

/-- The L² projection onto continuous piecewise polynomials preserves the integral.
Thus mean-zero data have the same best approximation with or without the mean constraint. -/
theorem setIntegral_value_eq_of_isPivotProjection
    {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
    {q : W1p volume M.domainOpens 2}
    (hq : IsPivotProjection W1p.value.toLinearMap (M.lagrangeSubmoduleW1p k M.domainOpens 2) f q) :
    ∫ x in M.domainOpens, W1p.value q x = ∫ x in M.domainOpens, f x := by
  have h := hq.inner_eq (M.const_mem_lagrangeSubmoduleW1p 1)
  simpa only [ContinuousLinearMap.coe_coe,
    real_inner_comm (W1p.value (W1p.const 1 : W1p volume M.domainOpens 2)),
    W1p.inner_value_const, one_mul] using h

variable [NeZero d]

/-- **L² approximation by the continuous Lagrange projection.** For order `s + 1`, the
constant depends only on dimension, order and shape bound. It works on every mesh with
connected stars satisfying this bound and for every positive degree `k ≥ s`. -/
theorem exists_norm_sub_value_le_of_isPivotProjection (σ : ℝ) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ k : ℕ, 0 < k → s ≤ k → ∀ (u : Wkp volume M.domainOpens 2 (s + 1))
        (q : W1p volume M.domainOpens 2),
        IsPivotProjection W1p.value.toLinearMap (M.lagrangeSubmoduleW1p k M.domainOpens 2)
          (Wkp.value (s + 1) u) q →
        ‖Wkp.value (s + 1) u - W1p.value q‖ ≤
          C * M.meshSize ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl u := by
  obtain _ | n := d
  · exact (NeZero.ne 0 rfl).elim
  -- Compare at the smallest admissible degree so the constant is independent of k.
  have hp : (2 : ℝ≥0∞) ≠ ∞ := by simp
  have hk₀ : 0 < max 1 s := by omega
  obtain ⟨C, hC, hI⟩ := exists_scottZhang (n := n) hp hk₀ σ
  refine ⟨C ^ (2 : ℝ≥0∞).toReal⁻¹, Real.rpow_nonneg hC _,
    fun M hσ hM k hk hs u q hq ↦ ?_⟩
  obtain ⟨I, hmem, -, -, herr⟩ := hI M hσ hM
  let v := I (Wkp.firstOrder s u)
  have hv : v ∈ M.lagrangeSubmoduleW1p k M.domainOpens 2 := by
    obtain ⟨w, hw, he⟩ := M.mem_lagrangeSubmoduleW1p_iff.mp (hmem (Wkp.firstOrder s u))
    exact M.mem_lagrangeSubmoduleW1p_iff.mpr ⟨w, M.lagrangeSpace_mono (by omega) hw, he⟩
  refine le_trans (b := ‖Wkp.value (s + 1) u - W1p.value v‖) ?_ ?_
  · have he := (isPivotProjection_iff.mp hq).2
    rw [ContinuousLinearMap.coe_coe] at he
    rw [he, ← dist_eq_norm, ← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
    exact Metric.infDist_le_dist_of_mem (Submodule.mem_map_of_mem hv)
  let e := Wkp.firstOrder s u - v
  have h := M.norm_le_mul_meshSize_pow_of_sum_le hp hC u (W1p.value e)
    (fun i ↦ W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) e))
    (fun i ↦ W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) e)
    (herr s (le_max_right _ _) u).1
  simpa only [e, map_sub, Wkp.value_firstOrder] using h

end TauCeti.SimplicialMesh
