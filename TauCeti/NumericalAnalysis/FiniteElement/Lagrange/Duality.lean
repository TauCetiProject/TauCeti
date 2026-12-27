/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.Approximation
import TauCeti.NumericalAnalysis.FiniteElement.SobolevSeminorm

/-!
# Aubin–Nitsche duality for conforming Lagrange elements

Adjoint `H²` regularity gives an extra factor of the mesh size in the `L²` error of the
Dirichlet Galerkin solution. The adjoint solution has zero boundary values, so its
Scott–Zhang interpolant is an admissible test function. The gradient estimate for this
interpolant uses only degree one of approximation, even for higher degree elements.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed PDEs*,
  Springer, 2021, Lemma 32.11 and (32.18), p. 122.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, (4.8.7)–(4.8.16), pp. 122–123, and (5.4.7)–(5.4.8), p. 137.
* The Dirichlet duality estimate used here is
  `TauCeti.IsGalerkinSolution.norm_value_sub_le_of_hasAdjointH2Regularity`.
  The abstract argument was also formalized in [lean-NASC](https://github.com/bjbraams/lean-NASC),
  commit `8efdbf7`, `NASC/Galerkin.lean`, `NASC.norm_weak_galerkinError_le_of_dualApproximation`.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal Matrix

namespace TauCeti

open PDE

/-- **Aubin–Nitsche estimate.** In positive dimension, let `A` be bounded by `Lam` and almost
everywhere strongly measurable on `Ω`. Suppose the adjoint Dirichlet problem has `H²` regularity
with constant `Creg`. For every positive degree `k` and shape bound `σ`, there is a constant
`C ≥ 0` uniform over all mesh families covering `Ω` with shape bound `σ` and connected stars.
For every weak Dirichlet solution `u` of `-div(A ∇u) = f` and conforming Lagrange Galerkin
solution `uh` of degree `k` on a mesh of the family, the error satisfies
`‖u - uh‖_{L²} ≤ C h ‖∇(u - uh)‖_{L²}`, where `h` is the mesh size. -/
theorem exists_aubinNitsche {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Lam σ Creg : ℝ} {k : ℕ} (hk : 1 ≤ k) (hLam : 0 ≤ Lam)
    (hA_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ eta xi : EuclideanSpace ℝ (Fin d),
      |eta ⬝ᵥ (A x *ᵥ xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hreg : HasAdjointH2Regularity volume Ω A Creg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ → SimplicialMesh d, (∀ n, (T n).domainOpens = Ω) →
      IsShapeRegular T σ → (∀ n, (T n).HasConnectedStars) →
      ∀ {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
        {u : W1p0 volume Ω 2}, IsWeakSolutionDirichlet A 0 0 f u →
        ∀ n (uh : W1p0 volume Ω 2),
          IsGalerkinSolution A 0 0 f ((T n).lagrangeSubmoduleW1p0 k Ω 2) uh →
          ‖W1p.value ((u : W1p volume Ω 2) - (uh : W1p volume Ω 2))‖ ≤
            C * (T n).meshSize * ‖W1p.gradient ((u : W1p volume Ω 2) - (uh : W1p volume Ω 2))‖ := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    have hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    obtain ⟨B, hB, hSZ⟩ := SimplicialMesh.exists_scottZhang (n := m) hp hk σ
    let D := B ^ (2 : ℝ≥0∞).toReal⁻¹
    have hD : 0 ≤ D := Real.rpow_nonneg hB _
    refine ⟨Lam * (D * |Creg|), mul_nonneg hLam (mul_nonneg hD (abs_nonneg _)),
      fun T hT hσ hstars f u hu n uh huh ↦ ?_⟩
    let M := T n
    have hΩ : M.domainOpens = Ω := hT n
    subst Ω
    obtain ⟨I, hmem, -, hzero, herr, -⟩ := hSZ M (fun i ↦ by
      rw [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def]
      exact isShapeRegular_iff.mp hσ n i) (hstars n)
    have h := huh.norm_value_sub_le_of_hasAdjointH2Regularity hLam hAm
      hA_bound hu (mul_nonneg hD M.meshSize_nonneg)
      (hreg.mono (le_abs_self Creg)) (fun w z hw ↦ by
        refine ⟨⟨I z, hzero _ z.property⟩, M.mem_lagrangeSubmoduleW1p0_iff.mpr (hmem _), ?_⟩
        simpa only [Subtype.coe_mk, hw, pow_one] using
          M.norm_le_mul_meshSize_pow_of_sum_le hp hB w _ _
            (fun i ↦ W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) _) (herr 1 hk w).2)
    rw [mul_right_comm D M.meshSize |Creg|, ← mul_assoc Lam] at h
    simpa only [M] using h

end TauCeti
