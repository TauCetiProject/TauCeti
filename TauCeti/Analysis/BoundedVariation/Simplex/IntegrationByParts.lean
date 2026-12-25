/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Simplex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Integration by parts on a simplex

Let `K` be an `n`-simplex spanning a real inner product space of dimension `n ≥ 1`, with closed
facets `Fᵢ` and outward unit facet normals `nᵢ`. For a function `φ` and a vector field `u` that are
`C¹` near the closed simplex,

`∫_K φ div u + ∫_K Dφ(u) = ∑ᵢ ∫_{Fᵢ} φ ⟪u, nᵢ⟫ dHⁿ⁻¹`

(`Affine.Simplex.setIntegral_mul_trace_fderiv_add_setIntegral_fderiv_eq_sum_setIntegral_mul_inner`).
This is the divergence theorem on the simplex for the field `φ u`. Consequently the moment
`∫_K φ div u` depends on `u` only through the facet moments of its normal components against `φ`
and the moment `∫_K Dφ(u)` (`Affine.Simplex.setIntegral_mul_trace_fderiv_congr`).
-/

public section

open MeasureTheory Module
open scoped RealInnerProductSpace

namespace Affine.Simplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} [NeZero n] (K : Simplex ℝ E n)

/-- **Integration by parts on a simplex.** Let `K` be an `n`-simplex in a real inner product space
of dimension `n ≥ 1`. For a function `φ` and a vector field `u` that are `C¹` at every point of the
closed simplex, the integral of `φ div u` over the closed simplex, plus that of `Dφ(u)`, is the sum
over the closed facets of the integrals of `φ ⟪u, nᵢ⟫`, with `nᵢ` the outward unit normal. -/
theorem setIntegral_mul_trace_fderiv_add_setIntegral_fderiv_eq_sum_setIntegral_mul_inner
    (hrank : finrank ℝ E = n) {φ : E → ℝ} {u : E → E}
    (hφ : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 φ x)
    (hu : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 u x) :
    (∫ x in K.closedInterior, φ x * LinearMap.trace ℝ E (fderiv ℝ u x : E →ₗ[ℝ] E)) +
        ∫ x in K.closedInterior, fderiv ℝ φ x (u x) =
      ∑ i, ∫ x in (K.faceOpposite i).closedInterior, φ x * ⟪u x, K.facetNormal i⟫ ∂μHE[n - 1] := by
  have hK := K.isCompact_closedInterior
  have h₁ : IntegrableOn (fun x ↦ φ x * LinearMap.trace ℝ E (fderiv ℝ u x : E →ₗ[ℝ] E))
      K.closedInterior := ContinuousOn.integrableOn_compact hK fun x hx ↦
    ((hφ x hx).continuousAt.mul (TauCeti.continuous_trace.continuousAt.comp
      ((hu x hx).continuousAt_fderiv one_ne_zero))).continuousWithinAt
  have h₂ : IntegrableOn (fun x ↦ fderiv ℝ φ x (u x)) K.closedInterior :=
    ContinuousOn.integrableOn_compact hK fun x hx ↦
      (((hφ x hx).continuousAt_fderiv one_ne_zero).clm_apply
        (hu x hx).continuousAt).continuousWithinAt
  have hdiv := K.setIntegral_trace_fderiv_eq_sum_setIntegral_inner hrank
    (u := fun x ↦ φ x • u x) fun x hx ↦ (hφ x hx).smul (hu x hx)
  simp only [real_inner_smul_left] at hdiv
  rw [← integral_add h₁ h₂, ← hdiv]
  refine setIntegral_congr_fun hK.isClosed.measurableSet fun x hx ↦ ?_
  exact (TauCeti.trace_fderiv_smul ((hφ x hx).differentiableAt one_ne_zero)
    ((hu x hx).differentiableAt one_ne_zero)).symm

/-- The moment `∫_K φ div u` of the divergence of a `C¹` field `u` on a simplex `K` is determined by
the moments of the normal components of `u` against `φ` on the facets and by `∫_K Dφ(u)`. -/
theorem setIntegral_mul_trace_fderiv_congr {φ : E → ℝ} {u v : E → E}
    (hφ : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 φ x)
    (hu : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 v x)
    (hfacet : ∀ i, ∫ x in (K.faceOpposite i).closedInterior,
        φ x * ⟪u x, K.facetNormal i⟫ ∂μHE[n - 1] =
      ∫ x in (K.faceOpposite i).closedInterior, φ x * ⟪v x, K.facetNormal i⟫ ∂μHE[n - 1])
    (hcell : ∫ x in K.closedInterior, fderiv ℝ φ x (u x) =
      ∫ x in K.closedInterior, fderiv ℝ φ x (v x)) :
    ∫ x in K.closedInterior, φ x * LinearMap.trace ℝ E (fderiv ℝ u x : E →ₗ[ℝ] E) =
      ∫ x in K.closedInterior, φ x * LinearMap.trace ℝ E (fderiv ℝ v x : E →ₗ[ℝ] E) := by
  -- A simplex that does not span the space is a null set.
  by_cases hK : affineSpan ℝ (Set.range K.points) = ⊤
  swap
  · have h0 : volume K.closedInterior = 0 :=
      measure_mono_null K.closedInterior_subset_affineSpan (Measure.addHaar_affineSubspace _ _ hK)
    simp [Measure.restrict_eq_zero.2 h0]
  have hrank : finrank ℝ E = n := by
    simpa using (K.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.1 hK).symm
  have hu' := K.setIntegral_mul_trace_fderiv_add_setIntegral_fderiv_eq_sum_setIntegral_mul_inner
    hrank hφ hu
  have hv' := K.setIntegral_mul_trace_fderiv_add_setIntegral_fderiv_eq_sum_setIntegral_mul_inner
    hrank hφ hv
  rw [Finset.sum_congr rfl fun i _ ↦ hfacet i, ← hv', hcell] at hu'
  exact add_right_cancel hu'

end Affine.Simplex
