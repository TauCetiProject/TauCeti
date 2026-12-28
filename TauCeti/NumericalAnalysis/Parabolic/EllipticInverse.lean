/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Parabolic.RitzError

/-!
# Elliptic inverse approximation for the heat equation

On a bounded open set, the Dirichlet form and the value inclusion form the compact form pair
`TauCeti.dirichletLaplacianFormPair`. Given a variational solution map `U` of this pair on
`H¹₀(Ω)` and a solution map `Uₕ` on a trial subspace, write `T` and `Tₕ` for their compositions
with the value map into `L²(Ω)`; `T` is the inverse of the weak Dirichlet Laplacian. Under adjoint
`H²` regularity and approximation order two, `‖Tₕ - T‖ ≤ K h²` for `0 < h < 1`. The bound is
stated for given solution maps; in positive dimension every closed subspace of `H¹₀(Ω)` has exactly
one (`TauCeti.existsUnique_isSolutionMap_dirichletLaplacianFormPair`). This operator norm controls
the forcing in the semidiscrete heat error equation.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Chapters 2–3, in particular the discrete elliptic inverse in Chapter 2 and the use of its
  approximation error in Theorem 3.2.
* The variational solution maps are those of `TauCeti.CompactFormPair.IsSolutionMap`.
-/

public section

open Bornology MeasureTheory Set TopologicalSpace TauCeti.PDE
open scoped InnerProductSpace

namespace TauCeti

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- On a bounded open set of positive dimension, the Dirichlet Laplacian has exactly one variational
solution map on each closed subspace of `H¹₀(Ω)`: the inverse of the weak Dirichlet Laplacian on
the whole space, and its Galerkin approximation on a closed trial space. -/
theorem existsUnique_isSolutionMap_dirichletLaplacianFormPair [NeZero d]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {S : Submodule ℝ (W1p0 volume Ω 2)}
    (hS : IsClosed (S : Set (W1p0 volume Ω 2))) :
    ∃! U, (dirichletLaplacianFormPair hΩ).IsSolutionMap S U := by
  obtain ⟨α, hα, hcoer⟩ := isCoercive_dirichletFormH1L0 hΩ
  refine (dirichletLaplacianFormPair hΩ).existsUnique_isSolutionMap hα (fun u _ ↦ ?_) hS
  simpa only [CompactFormPair.energy_def, dirichletLaplacianFormPair_form, RCLike.re_to_real,
    pow_two, mul_assoc] using hcoer u

/-- Under adjoint `H²` regularity and approximation order two, the value compositions of any
variational solution maps `U` on `H¹₀(Ω)` and `Uₕ` on the trial space `S h` differ by at most
`K h²` in the `L²` operator norm for `0 < h < 1`. Here `Ω` is bounded; the solution maps are
hypotheses, supplied by `TauCeti.existsUnique_isSolutionMap_dirichletLaplacianFormPair` on closed
trial spaces in positive dimension. -/
theorem exists_norm_sub_ellipticInverse_le
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {C Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg)
    {S : ℝ → Submodule ℝ (W1p0 volume Ω 2)} (hS : HasApproximationOrder Ω 2 C S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h ∈ Ioo (0 : ℝ) 1, ∀ {U Uh},
      (dirichletLaplacianFormPair hΩ).IsSolutionMap ⊤ U →
      (dirichletLaplacianFormPair hΩ).IsSolutionMap (S h) Uh →
      ‖W1p0.valueL.comp Uh - W1p0.valueL.comp U‖ ≤ K * h ^ 2 := by
  obtain ⟨C', hC', hR⟩ := exists_ritz_error_le le_rfl hreg hS
  refine ⟨C' * max Creg 0, by positivity, fun h hh U Uh hU hUh ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  obtain ⟨z, hz, w, hw, hseminorm⟩ :=
    hasAdjointH2Regularity_iff.1 (hreg.mono (le_max_left Creg 0)) f
  have hzU : z = U f := by
    refine hU.eq_apply_of_mem Submodule.mem_top (f := f) fun v _ ↦ ?_
    have hz' : IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 f z := by
      simpa only [Matrix.transpose_one] using hz
    rw [dirichletLaplacianFormPair_form, dirichletLaplacianFormPair_inclusion,
      dirichletFormH1L0_apply, W1p0.valueL_apply]
    exact (isWeakSolutionDirichlet_iff_inner f z).mp hz' v
  have hRitz : IsRitzProjection (dirichletFormH1L0 Ω) (S h) (U f) (Uh f) := by
    refine ⟨hUh.apply_mem f, fun v hv ↦ ?_⟩
    simpa only [dirichletLaplacianFormPair_form] using
      (hUh.form_apply f hv).trans (hU.form_apply f Submodule.mem_top).symm
  have hwValue : Wkp.value 2 w = W1p.value (U f : W1p volume Ω 2) := by
    rw [← Wkp.value_firstOrder, hw, hzU]
  have hbound := hR h hh 2 one_le_two le_rfl (U f) w hwValue (Uh f) hRitz
  rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← map_sub, W1p0.valueL_apply, Submodule.coe_sub]
  calc
    _ ≤ C' * h ^ 2 * Wkp.seminorm 2 2 le_rfl w :=
      (le_add_of_nonneg_right (mul_nonneg hh.1.le (norm_nonneg _))).trans hbound
    _ ≤ C' * h ^ 2 * (max Creg 0 * ‖f‖) := by gcongr
    _ = (C' * max Creg 0 * h ^ 2) * ‖f‖ := by ring

end TauCeti
