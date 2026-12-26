/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Complexification
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Existence

/-!
# Existence of smooth Hermitian connections

Let `E` be a smooth vector bundle of finite rank with a smooth fibre metric over a σ-compact
Hausdorff manifold, and `J` a smooth orthogonal complex structure on `E`. The complex-linear part
`∇ᶜ = ∇ - (1 / 2) J (∇J)` (`CovariantDerivative.complexLinearPart`) of a smooth metric connection
`∇` on `E` is smooth, still metric, and makes `J` parallel, so Hermitian connections exist:

* `CovariantDerivative.exists_contMDiffCovariantDerivative_isMetricCompatible_and_apply_comm`, for a
  real bundle with a complex structure `J`;
* `CovariantDerivative.exists_contMDiffCovariantDerivative_isMetricCompatible_and_I_smul`, for a
  complex vector bundle with a Hermitian metric, `J` being multiplication by `i`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969,
  Chapter IX, §3 (almost complex connections).
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B] {F : Type*} [NormedAddCommGroup F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]

/-- **Smooth metric connections with a parallel complex structure exist.** Let `E` be a smooth real
vector bundle of finite rank with a smooth fibre metric over a σ-compact Hausdorff manifold modelled
on a finite-dimensional space, and `J` a smooth complex structure on `E`, `J² = -1`, which is
orthogonal, `⟪J u, w⟫ = -⟪u, J w⟫`. Then there is a smooth metric connection `∇` on `E` for which
`J` is parallel: `∇ (J σ) = J ∇ σ` at every point at which the section `σ` is differentiable. -/
theorem exists_contMDiffCovariantDerivative_isMetricCompatible_and_apply_comm
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E]
    [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB] [IsContMDiffRiemannianBundle IB ∞ F E]
    {J : ∀ x, E x →L[ℝ] E x}
    (hJ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ E y →L[ℝ] E y) x (J x)))
    (hJ2 : ∀ y, (J y).comp (J y) = -ContinuousLinearMap.id ℝ (E y))
    (hskew : ∀ y (u w : E y), inner ℝ (J y u) w = -inner ℝ u (J y w)) :
    ∃ cov : CovariantDerivative IB F E, ContMDiffCovariantDerivative cov ∞ ∧
      cov.IsMetricCompatible ∧
      ∀ {σ : ∀ x, E x} {x : B}, MDiffAt (T% σ) x → ∀ v : TangentSpace IB x,
        cov (fun z ↦ J z (σ z)) x v = J x (cov σ x v) := by
  have hJd (x : B) := (hJ x).mdifferentiableAt (by simp)
  obtain ⟨cov, hcov, hmet⟩ := exists_contMDiffCovariantDerivative_isMetricCompatible
    (I := IB) (F := F) (V := E) (n := ⊤) (k := ∞) (by simp)
  exact ⟨cov.complexLinearPart J, contMDiffCovariantDerivative_complexLinearPart hJ,
    hmet.complexLinearPart hJd hJ2 hskew, fun hσ v ↦ complexLinearPart_apply_comm (hJd _) hJ2 hσ v⟩

/-- **Smooth complex-linear metric connections exist.** A smooth complex vector bundle of finite
rank over a σ-compact Hausdorff manifold modelled on a finite-dimensional space, with a Hermitian
metric whose real part is a smooth Riemannian metric, carries a smooth connection `∇` which is
metric and complex linear: `∇ (i σ) = i ∇ σ` at every point at which the section `σ` is
differentiable. -/
theorem exists_contMDiffCovariantDerivative_isMetricCompatible_and_I_smul
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle F E]
    [VectorBundle ℝ F E] [VectorBundle ℂ F E] [ContMDiffVectorBundle ∞ F E IB]
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle IB ∞ F E) :
    ∃ cov : CovariantDerivative IB F E, ContMDiffCovariantDerivative cov ∞ ∧
      (letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x); cov.IsMetricCompatible) ∧
      ∀ {σ : ∀ x, E x} {x : B},
        MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun z ↦ TotalSpace.mk' F z (σ z)) x →
        ∀ v : TangentSpace IB x, cov (Complex.I • σ) x v = Complex.I • cov σ x v := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  -- Multiplication by `i` is skew-adjoint for the real part of the Hermitian metric.
  obtain ⟨cov, hcov, hmet, hI⟩ :=
    exists_contMDiffCovariantDerivative_isMetricCompatible_and_apply_comm (IB := IB)
      (TauCeti.contMDiff_smulIEquiv_bundle (IB := IB) (G := F) (W := E) (n := ∞))
      (fun y ↦ by ext u; simp [smul_smul]) fun y u w ↦ by
        simpa only [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply] using
          TauCeti.real_inner_I_smul_left
            (TauCeti.real_inner_smul_smul_of_norm_eq_one Complex.norm_I) u w
  exact ⟨cov, hcov, hmet, fun hσ v ↦ by simpa [Pi.smul_def] using hI hσ v⟩

end CovariantDerivative
