/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane.Basic
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.NormDet
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.MeasureTheory.Function.SpecialFunctions.FrameSign
import TauCeti.MeasureTheory.Function.SpecialFunctions.GramSchmidt.Basic

/-!
# Signed pullbacks of orthonormal tangent frames

On a measurable parameter domain, comparison of an orthonormal tangent frame with the derivative
of a parametrization produces a measurable signed integer multiplicity preserving absolute value.
The resulting identity for alternating forms includes the Jacobian factor and holds simultaneously
for all forms at almost every parameter
(`TauCeti.exists_integer_multiplicity_pullback_of_tangent_frame`). It supplies the orientation
comparison used in signed chart integrals for integer-rectifiable currents.

## References

* H. Federer, *Geometric Measure Theory*, §§3.2.19, 4.1.28.
-/

public noncomputable section

open Filter Function InnerProductSpace MeasureTheory Module Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin k)

/-- On a measurable parameter domain, the Jacobian times the multiplicity-weighted evaluation on
an orthonormal tangent frame equals a measurable integer multiplicity `m` times evaluation on the
derivative of the parametrization, with `|m| = |θ ∘ f|`. The tangent-cone hypothesis requires
density zero outside cones about the span of the frame wherever the multiplicity is nonzero.
The identity holds simultaneously for all alternating forms at almost every parameter. -/
theorem exists_integer_multiplicity_pullback_of_tangent_frame
    {θ : V → ℤ} {τ : V → Fin k → V} {B : Set D} {f : D → V}
    (hθ : Measurable (θ ∘ f)) (hτ : Measurable (τ ∘ f)) (hB : MeasurableSet B)
    (hτo : ∀ᵐ u ∂volume.restrict B, θ (f u) ≠ 0 → Orthonormal ℝ (τ (f u)))
    (htan : ∀ᵐ y ∂μHE[k], y ∈ f '' B → θ y ≠ 0 →
      DensityZeroOutsideCones k (f '' B) y (Submodule.span ℝ (range (τ y)))) :
    ∃ m : D → ℤ, Measurable m ∧ (∀ u, |m u| = |θ (f u)|) ∧
      ∀ᵐ u ∂volume.restrict B, ∀ ω : V [⋀^Fin k]→L[ℝ] ℝ,
        (fderiv ℝ f u).normDet * ((θ (f u) : ℝ) * ω (τ (f u))) =
          (m u : ℝ) * ω (fderiv ℝ f u ∘ EuclideanSpace.basisFun (Fin k) ℝ) := by
  set b := EuclideanSpace.basisFun (Fin k) ℝ
  let e (u : D) := gramSchmidtNormed ℝ ((fderiv ℝ f u) ∘ b)
  have hem (i : Fin k) : Measurable fun u ↦ e u i :=
    Measurable.gramSchmidtNormed (fun j ↦ measurable_fderiv_apply_const ℝ f (b j)) i
  have he : Measurable e := Measurable.of_eval hem
  let m (u : D) := frameSign (e u) (τ (f u)) * θ (f u)
  refine ⟨m, (he.frameSign hτ).mul hθ, fun u ↦ by simp [m, abs_mul, abs_frameSign], ?_⟩
  filter_upwards [ae_eq_range_fderiv_of_densityZeroOutsideCones hB htan, hτo] with u hu hτu ω
  have hω : ω ((fderiv ℝ f u) ∘ b) = (fderiv ℝ f u).normDet * ω (e u) :=
    ω.apply_comp_orthonormalBasis_eq_normDet_mul_gramSchmidtNormed (fderiv ℝ f u).toLinearMap b
  rw [hω]
  by_cases hz : θ (f u) = 0
  · have hm : m u = 0 := by simp [m, hz]
    simp [hm, hz]
  by_cases hJ : (fderiv ℝ f u).normDet = 0
  · simp [hJ]
  have hinj := ((fderiv ℝ f u).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp hJ
  have ho := hτu hz
  have hrange := hu hJ hz (by simpa using (finrank_span_eq_card ho.linearIndependent).le)
  have heo : Orthonormal ℝ (e u) := gramSchmidtNormed_orthonormal
    (b.toBasis.linearIndependent.map_injOn (fderiv ℝ f u).toLinearMap hinj.injOn)
  have hspan_range : Submodule.span ℝ (range (e u)) = (fderiv ℝ f u).range := by
    dsimp only [e]
    rw [span_gramSchmidtNormed_range, span_gramSchmidt]
    simpa only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe] using
      (b.toBasis.range_eq_span_comp (fderiv ℝ f u).toLinearMap).symm
  have hspan : ∀ j, τ (f u) j ∈ Submodule.span ℝ (range (e u)) := by
    intro j
    rw [hspan_range, ← hrange]
    exact Submodule.subset_span (mem_range_self j)
  have hpair : ω (τ (f u)) = (frameSign (e u) (τ (f u)) : ℝ) * ω (e u) := by
    simpa [zsmul_eq_mul] using ω.toAlternatingMap.map_eq_frameSign_smul_of_mem_span heo ho hspan
  rw [hpair]
  simp [m, mul_comm, mul_assoc, mul_left_comm]

end TauCeti
