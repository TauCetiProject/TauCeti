/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Parabolic.EllipticInverse
public import TauCeti.NumericalAnalysis.Parabolic.Semidiscrete.InverseError
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.NormConvergence

/-!
# Semidiscrete heat error for square-integrable initial data

Let `Ω` be a bounded open set of positive dimension with adjoint `H²` regularity, and let the
trial spaces `S h`, `0 < h < 1`, be finite-dimensional with approximation order two. Let `u` be
the exact homogeneous heat solution on positive times with right limit `v` in `L²(Ω)`, and `uₕ`
the Galerkin solution on `S h` starting at the `L²` projection of `v`. Then the error is bounded
by `C h² / (t + h²) ‖v‖` at positive times. The spatial operator estimate bounds the difference
of the exact and discrete elliptic inverses. Positive-time smoothing and a backward trial
solution transfer this bound to the evolution. Contractivity supplies the bound for short times.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Theorem 3.2, pp. 43–44.
-/

public section

open Bornology ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace TauCeti.PDE
open scoped InnerProductSpace Topology

namespace TauCeti

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- On a bounded open set of positive dimension with adjoint `H²` regularity, a trial family of
approximation order two that is finite-dimensional for `0 < h < 1` gives the nonsmooth-data
semidiscrete error bound `C' h² / (t + h²) ‖v‖` for `0 < h < 1` and `t > 0`. The exact
homogeneous heat solution has right limit `v` in `L²(Ω)`, and the Galerkin solution starts at
the `L²` projection of `v` onto the trial space. -/
theorem exists_nonsmooth_error_le (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {C Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg)
    {S : ℝ → Submodule ℝ (W1p0 volume Ω 2)} (hS : HasApproximationOrder Ω 2 C S)
    (hfin : ∀ h ∈ Ioo (0 : ℝ) 1, FiniteDimensional ℝ (S h)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ h ∈ Ioo (0 : ℝ) 1,
      ∀ (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (u uh : ℝ → W1p0 volume Ω 2),
      IsStrongSolution W1p0.valueL (dirichletFormH1L0 Ω) 0 (Ioi 0) u →
      Tendsto (W1p0.valueL ∘ u) (𝓝[>] 0) (𝓝 v) →
      IsSemidiscreteSolution W1p0.valueL (dirichletFormH1L0 Ω) (S h) 0 uh →
      PDE.IsPivotProjection (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) : _ →ₗ[ℝ] _) (S h) v
        (uh 0) →
      ∀ t > 0, ‖W1p0.valueL (uh t - u t)‖ ≤ C' * h ^ 2 / (t + h ^ 2) * ‖v‖ := by
  obtain ⟨K, hK, hKbound⟩ := exists_norm_sub_ellipticInverse_le hΩ hreg hS
  let P := dirichletLaplacianFormPair hΩ
  have hB : IsCoercive P.form := by
    simpa only [P, dirichletLaplacianFormPair_form] using isCoercive_dirichletFormH1L0 hΩ
  obtain ⟨α, hα, hcoer⟩ := id hB
  have hc (w : W1p0 volume Ω 2) : α * ‖w‖ ^ 2 ≤ P.energy w := by
    simpa only [CompactFormPair.energy_def, RCLike.re_to_real, pow_two, mul_assoc] using hcoer w
  refine ⟨18 * K + 2, by positivity, fun h hh v u uh hu hv huh hπ t ht ↦ ?_⟩
  let := hfin h hh
  obtain ⟨Uh, hUh, -⟩ := P.existsUnique_isSolutionMap hα (fun w _ ↦ hc w)
    (Submodule.isClosed_of_finiteDimensional (S h))
  let U := hB.formSolutionMap P.inclusion
  have hU : P.IsSolutionMap ⊤ U := P.isSolutionMap_top_formSolutionMap hB
  let x := Function.update (P.inclusion ∘ u) 0 v
  have hx0 : x 0 = v := Function.update_self ..
  have hxt : x t = P.inclusion (u t) := Function.update_of_ne ht.ne' _ _
  have hinc : P.inclusion = W1p0.valueL := dirichletLaplacianFormPair_inclusion hΩ
  have hform : P.form = dirichletFormH1L0 Ω := dirichletLaplacianFormPair_form hΩ
  have hu' : IsStrongSolution P.inclusion P.form 0 (Ioi 0) u := by simpa only [hinc, hform] using hu
  have huh' : IsSemidiscreteSolution P.inclusion P.form (S h) 0 uh := by
    simpa only [hinc, hform] using huh
  have hπ' : PDE.IsPivotProjection (P.inclusion : W1p0 volume Ω 2 →ₗ[ℝ] _) (S h) (x 0) (uh 0) := by
    simpa only [hinc, hx0] using hπ
  obtain ⟨hxc, hxd, hxe⟩ := hu'.continuousOn_and_apply_deriv_add_eq hU
    (by simpa only [hinc] using hv)
  simp only [Pi.zero_apply, map_zero] at hxe
  have hpos (z : W1p0 volume Ω 2) : 0 ≤ P.energy z :=
    (by positivity : 0 ≤ α * ‖z‖ ^ 2).trans (hc z)
  have hlong := norm_semidiscrete_sub_le (x := x) hU hUh hpos hxc hxd hxe huh' hπ' ht
  have hshort := norm_semidiscrete_sub_le_two_mul (x := x) hU hpos hxc hxd hxe huh' hπ' ht.le
  rw [hx0, hxt, hinc, ← map_sub] at hlong hshort
  have hlong' : ‖W1p0.valueL (uh t - u t)‖ * t ≤ 18 * K * h ^ 2 * ‖v‖ := by
    rw [← le_div_iff₀ ht]
    refine hlong.trans ?_
    calc
      _ ≤ 18 * (K * h ^ 2) / t * ‖v‖ := by gcongr; exact hKbound h hh hU hUh
      _ = _ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < t + h ^ 2), mul_add]
  exact (add_le_add hlong' (mul_le_mul_of_nonneg_right hshort (sq_nonneg h))).trans_eq (by ring)

end TauCeti
