/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeTwo
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Basic
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Bound

/-!
# Bounds for a smooth two-form and its derivatives on a closed manifold

On a compact Riemannian manifold a smooth two-form `ν` is bounded, and so are its covariant
derivative `∇ν` for the Levi-Civita connection and the two-form `d d* ν`. These are the bounds
required of the forcing of the perturbed Seiberg–Witten equations in
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.Basic`, so every fixed smooth two-form
is an admissible forcing.

## Main results

* `TauCeti.SmoothForm.exists_forall_abs_apply_le`: a smooth two-form is bounded.
* `TauCeti.SmoothForm.exists_abs_apply_le_and_abs_derivBilinearTensor_le_and_abs_codifferential_le`:
  one constant bounds `ν`, `∇ν` and `d d* ν`.
-/

public section

open Bundle CovariantDerivative
open scoped ContDiff Manifold

namespace TauCeti.SmoothForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- A smooth two-form `ν` on a compact Riemannian manifold is bounded: `|ν(u, w)| ≤ C |u| |w|`. -/
theorem exists_forall_abs_apply_le (ν : SmoothForm I M ℝ 2) :
    ∃ C ≥ 0, ∀ x (u w : TangentSpace I x), |ν.val x ![u, w]| ≤ C * ‖u‖ * ‖w‖ := by
  obtain ⟨C, hC⟩ := (ν.isSmoothForm.of_le bot_le).exists_bound_norm_of_isCompact isCompact_univ
  refine ⟨C, C.coe_nonneg, fun x u w ↦ ?_⟩
  simpa [Fin.prod_univ_two, mul_assoc] using (ν.val x).le_of_opNorm_le (hC x trivial) ![u, w]

/-- **A smooth two-form on a closed manifold is bounded with its derivatives**: `ν`, `∇ν` and
`d d* ν` are bounded by one constant, for the Levi-Civita connection `∇`. -/
theorem exists_abs_apply_le_and_abs_derivBilinearTensor_le_and_abs_codifferential_le [T2Space M]
    {m l : ℕ} (o : Manifold.Orientation I M (Fin m)) (hl : 1 + 1 + l = m)
    (ν : SmoothForm I M ℝ 2) :
    ∃ C ≥ 0, (∀ x (u w : TangentSpace I x), |ν.val x ![u, w]| ≤ C * ‖u‖ * ‖w‖) ∧
      (∀ x (u w v : TangentSpace I x), |(leviCivitaConnection I M).derivBilinearTensor
        (SmoothBundleForm.toBilinearSection ν) x u w v| ≤ C * ‖u‖ * ‖w‖ * ‖v‖) ∧
      ∀ x (u w : TangentSpace I x),
        |(mextDerivₗ I 1 (codifferential o hl ν)).val x ![u, w]| ≤ C * ‖u‖ * ‖w‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := ν.exists_forall_abs_apply_le
  obtain ⟨C₂, hC₂, h₂⟩ := (leviCivitaConnection I M).exists_abs_derivBilinearTensor_le_of_isCompact
    ((SmoothBundleForm.toBilinearSection ν).contMDiff.of_le (by simp)) isCompact_univ
  obtain ⟨C₃, hC₃, h₃⟩ := (mextDerivₗ I 1 (codifferential o hl ν)).exists_forall_abs_apply_le
  exact ⟨C₁ + C₂ + C₃, by positivity, fun x u w ↦ (h₁ x u w).trans (by gcongr; linarith),
    fun x u w v ↦ (h₂ x trivial u w v).trans (by gcongr; linarith),
    fun x u w ↦ (h₃ x u w).trans (by gcongr; linarith)⟩

end TauCeti.SmoothForm
