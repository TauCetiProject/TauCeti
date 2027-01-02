/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Alternating
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Equiv

/-!
# Sobolev spaces of one-forms

A real one-form on a manifold `M` can be read as a section of the bundle `Λ¹ T*M` of alternating
maps in one variable, as for forms of any degree, or as a section of the bundle of linear maps
`T_x M → ℝ`, as for the covariant derivative `∇f` of a function. On smooth forms the two readings
are identified by `TauCeti.SmoothForm.degreeOneEquiv`. This file extends the identification to an
isomorphism `H^s(Λ¹ T*M) ≃ H^s(T*M)` of Sobolev spaces on a compact manifold
(`TauCeti.SquareChartPartition.sobolevOneFormEquiv`), whose values on smooth forms are given by
`TauCeti.SquareChartPartition.sobolevOneFormEquiv_ofContMDiffSection` and
`TauCeti.SquareChartPartition.sobolevOneFormEquiv_symm_ofContMDiffSection`. It is an instance of
the general isomorphism `TauCeti.SquareChartPartition.sobolevSpaceMapEquiv`
(`TauCeti.SquareChartPartition.sobolevOneFormEquiv_def`), and it commutes with the inclusions of
Sobolev spaces (`TauCeti.SquareChartPartition.inclusion_sobolevOneFormEquiv`).

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §2 (Sobolev spaces of sections and the action of differential operators).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.SquareChartPartition

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  (A : SquareChartPartition ι 𝓘(ℝ, E) ((E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x)
  (B : SquareChartPartition κ 𝓘(ℝ, E) ((E →L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] Trivial M ℝ x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (s : ℝ)

/-- **The two Sobolev spaces of one-forms are isomorphic**: the isomorphism
`H^s(Λ¹ T*M) ≃ H^s(T*M)` which identifies an alternating map in one variable with a linear map. On
smooth forms it is `TauCeti.SmoothForm.degreeOneEquiv`
(`TauCeti.SquareChartPartition.sobolevOneFormEquiv_ofContMDiffSection`). -/
def sobolevOneFormEquiv : A.sobolevSpace s ≃L[ℝ] B.sobolevSpace s :=
  A.sobolevSpaceMapEquiv B (ContMDiffSection.ofSubsingletonEquiv 𝓘(ℝ, E) E ∞
    (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) (Fin 1) 0).symm s

/-- `TauCeti.SquareChartPartition.sobolevOneFormEquiv` is the isomorphism of Sobolev spaces induced
by the identification of alternating maps in one variable with linear maps. -/
theorem sobolevOneFormEquiv_def :
    A.sobolevOneFormEquiv B s = A.sobolevSpaceMapEquiv B (ContMDiffSection.ofSubsingletonEquiv
      𝓘(ℝ, E) E ∞ (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) (Fin 1) 0).symm s :=
  (rfl)

/-- The isomorphisms `TauCeti.SquareChartPartition.sobolevOneFormEquiv` of different orders are
compatible with the inclusions `H^s ⊆ H^r`. -/
@[simp]
theorem inclusion_sobolevOneFormEquiv {r : ℝ} (hrs : r ≤ s) (u : A.sobolevSpace s) :
    B.inclusion hrs (A.sobolevOneFormEquiv B s u) =
      A.sobolevOneFormEquiv B r (A.inclusion hrs u) :=
  inclusion_sobolevSpaceMapEquiv A B _ hrs u

/-- On smooth one-forms, `TauCeti.SquareChartPartition.sobolevOneFormEquiv` is
`TauCeti.SmoothForm.degreeOneEquiv`. -/
@[simp]
theorem sobolevOneFormEquiv_ofContMDiffSection (θ : SmoothForm 𝓘(ℝ, E) M ℝ 1) :
    A.sobolevOneFormEquiv B s
        (A.ofContMDiffSection s (SmoothBundleForm.toContMDiffSection θ)) =
      B.ofContMDiffSection s (SmoothForm.degreeOneEquiv θ) := by
  rw [sobolevOneFormEquiv_def, sobolevSpaceMapEquiv_ofContMDiffSection]
  refine congrArg _ (ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_)
  rw [SmoothForm.degreeOneEquiv_apply_apply]
  exact (ContMDiffSection.ofSubsingletonEquiv_symm_apply (I := 𝓘(ℝ, E)) (n := ∞) 0 _ x v).trans
    (DFunLike.congr_fun (SmoothBundleForm.toContMDiffSection_apply θ x) _)

/-- On smooth one-forms, the inverse of `TauCeti.SquareChartPartition.sobolevOneFormEquiv` is the
inverse of `TauCeti.SmoothForm.degreeOneEquiv`. -/
@[simp]
theorem sobolevOneFormEquiv_symm_ofContMDiffSection (θ : SmoothForm 𝓘(ℝ, E) M ℝ 1) :
    (A.sobolevOneFormEquiv B s).symm (B.ofContMDiffSection s (SmoothForm.degreeOneEquiv θ)) =
      A.ofContMDiffSection s (SmoothBundleForm.toContMDiffSection θ) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, sobolevOneFormEquiv_ofContMDiffSection]

end TauCeti.SquareChartPartition
