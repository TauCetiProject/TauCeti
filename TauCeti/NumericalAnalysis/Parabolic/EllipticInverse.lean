/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SolutionMap
public import TauCeti.NumericalAnalysis.Parabolic.RitzError
import TauCeti.Analysis.PDE.DirichletProblem.Poincare
import TauCeti.Analysis.Sobolev.RellichKondrachov

/-!
# Elliptic inverse approximation for the heat equation

On a bounded open set of positive dimension, the Dirichlet form and the value inclusion
form a compact form pair. Write `T` for the inverse of the weak Dirichlet Laplacian on
`L²(Ω)` and `Tₕ` for the operator obtained by solving the Dirichlet problem on a trial
subspace of `H¹₀(Ω)` and taking its value. Under adjoint `H²` regularity and approximation
order two, `‖Tₕ - T‖ ≤ K h²` for `0 < h < 1`. This operator norm controls the forcing in
the semidiscrete heat error equation.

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

/-- The Dirichlet form of the Laplacian is coercive on a bounded open set of positive dimension. -/
theorem isCoercive_dirichletFormH1L0 [NeZero d]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCoercive (dirichletFormH1L0 Ω) := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    obtain ⟨_, h⟩ := exists_isCoercive_laplacian_of_isBounded hΩ
    rwa [dirichletFormH1L0_def]

/-- The compact form pair of the Dirichlet Laplacian on a bounded open set in positive dimension,
with form domain `H¹₀(Ω)` and pivot `L²(Ω)`. -/
noncomputable def dirichletLaplacianFormPair [NeZero d]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    CompactFormPair ℝ (W1p0 volume Ω 2)
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) where
  inclusion := W1p0.valueL
  injective := W1p0.valueL_injective
  denseRange := W1p0.denseRange_valueL_two
  isCompactOperator := W1p0.isCompactOperator_valueL (by simp) hΩ
  form := dirichletFormH1L0 Ω
  hermitian u v := by simpa only [star_trivial] using dirichletFormH1L0_comm u v
  exists_shifted_coercive := by
    obtain ⟨α, hα, h⟩ := isCoercive_dirichletFormH1L0 hΩ
    refine ⟨α, hα, 0, fun u ↦ ?_⟩
    simpa only [RCLike.re_to_real, zero_mul, add_zero, pow_two, mul_assoc] using h u

/-- The inclusion of the Dirichlet Laplacian form pair sends a Sobolev jet to its value. -/
@[simp]
theorem dirichletLaplacianFormPair_inclusion [NeZero d]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    (dirichletLaplacianFormPair hΩ).inclusion = W1p0.valueL :=
  (rfl)

/-- The form of the Dirichlet Laplacian form pair is the Dirichlet form. -/
@[simp]
theorem dirichletLaplacianFormPair_form [NeZero d]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    (dirichletLaplacianFormPair hΩ).form = dirichletFormH1L0 Ω :=
  (rfl)

/-- Under adjoint `H²` regularity and approximation order two, the weak Dirichlet inverse
and the Galerkin inverses on the trial spaces differ by at most `K h²` in the `L²` operator norm
for `0 < h < 1`. Here `Ω` is bounded and the ambient dimension is positive. -/
theorem exists_norm_sub_ellipticInverse_le [NeZero d]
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
  obtain ⟨α, hα, hac⟩ := isCoercive_dirichletFormH1L0 hΩ
  have hzU : z = U f := by
    refine hU.eq_apply_of_mem hα (fun v _ ↦ ?_) Submodule.mem_top (f := f) fun v _ ↦ ?_
    · simpa only [CompactFormPair.energy_def, dirichletLaplacianFormPair_form, RCLike.re_to_real,
        pow_two, mul_assoc] using hac v
    · have hz' : IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 f z := by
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
