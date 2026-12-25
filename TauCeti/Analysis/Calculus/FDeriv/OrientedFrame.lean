/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.NormDet
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.MeasureTheory.Function.SpecialFunctions.GramSchmidt.Basic

/-!
# Measurable oriented frames on images of regular parametrizations

For an injective continuous parametrization `f : ℝᵏ → V` of a measurable set `s` with injective
derivative at every point of `s`, normalized Gram–Schmidt applied to the derivative images of the
standard basis gives an orthonormal frame at each point of the image `f '' s`. The frame spans the
derivative range, and its orientation is that of the derivative: a `k`-form evaluated on the
derivative images of the standard basis is the Jacobian `normDet` times its value on the frame.

Gram–Schmidt preserves measurable families, and the Lusin–Souslin theorem makes `f` a measurable
embedding of `s`, so the frame descends to a measurable function on the ambient space.

## Main results

* `TauCeti.exists_measurable_oriented_frame_of_continuousOn`: a measurable orthonormal frame on
  the image of a regular parametrization, with the derivative's span and orientation.
-/

public section

open Function Set

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin k)

/-- An injective continuous parametrization with injective derivatives has a measurable oriented
orthonormal frame on its image. The frame pairs with test forms via the derivative and its
Jacobian, in any ambient dimension. -/
theorem exists_measurable_oriented_frame_of_continuousOn {f : D → V} {s : Set D}
    (hf : ContinuousOn f s) (hs : MeasurableSet s) (hi : InjOn f s)
    (hD : ∀ x ∈ s, Injective (fderiv ℝ f x)) :
    ∃ τ : V → Fin k → V, Measurable τ ∧
      (∀ y ∈ f '' s, Orthonormal ℝ (τ y)) ∧
      ∀ x ∈ s, Submodule.span ℝ (range (τ (f x))) = (fderiv ℝ f x).range ∧
        ∀ ω : V [⋀^Fin k]→L[ℝ] ℝ,
          ω (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ) =
            (fderiv ℝ f x).normDet * ω (τ (f x)) := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let v (i : Fin k) (x : D) := fderiv ℝ f x (b i)
  let A (x : s) := InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ v i x)
  have hm (i : Fin k) : Measurable (v i) :=
    measurable_fderiv_apply_const ℝ f (b i)
  have hA : Measurable A := by
    refine Measurable.of_eval fun i ↦ ?_
    exact (Measurable.gramSchmidtNormed hm i).comp measurable_subtypeVal
  have he := hf.measurableEmbedding hs hi
  obtain ⟨τ, hτm, hτ⟩ := he.exists_measurable_extend hA (fun _ ↦ ⟨0⟩)
  have hτ_at (x : D) (hx : x ∈ s) : τ (f x) = A ⟨x, hx⟩ :=
    congrFun hτ ⟨x, hx⟩
  have hA_at (x : D) (hx : x ∈ s) :
      A ⟨x, hx⟩ = InnerProductSpace.gramSchmidtNormed ℝ (⇑(fderiv ℝ f x) ∘ b) := rfl
  refine ⟨τ, hτm, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hτ_at x hx]
    exact InnerProductSpace.gramSchmidtNormed_orthonormal
      (b.toBasis.linearIndependent.map_injOn (fderiv ℝ f x).toLinearMap (hD x hx).injOn)
  · intro x hx
    rw [hτ_at x hx, hA_at x hx]
    refine ⟨?_, fun ω ↦
      ω.apply_comp_orthonormalBasis_eq_normDet_mul_gramSchmidtNormed (fderiv ℝ f x).toLinearMap b⟩
    rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
    simpa only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe] using
      (b.toBasis.range_eq_span_comp (fderiv ℝ f x).toLinearMap).symm

end TauCeti
