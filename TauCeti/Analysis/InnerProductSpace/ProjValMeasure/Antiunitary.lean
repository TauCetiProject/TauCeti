/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
import TauCeti.Analysis.InnerProductSpace.Isometry
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Transport of a projection-valued measure by an antiunitary operator

Let `P` be a projection-valued measure on a complex Hilbert space `H` and `J : H ≃ₗᵢ⋆[ℂ] H'` an
antiunitary operator, that is, a surjective conjugate-linear isometry. The projections `J (P B) J⁻¹`
form a projection-valued measure on `H'`, whose scalar measure at `ξ` is that of `P` at `J⁻¹ ξ`.
Since `J` is conjugate-linear, its spectral integrals carry the conjugate symbol:
`∫ f d(J P J⁻¹) = J (∫ conj f dP) J⁻¹`, for bounded and for unbounded `f`. For real `f` the symbol
is unchanged.

The transport by a unitary operator is in
`TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Conj`.

## Main definitions

* `TauCeti.ProjValMeasure.antiunitaryConj`: the projection-valued measure `J P J⁻¹`.

## Main results

* `TauCeti.ProjValMeasure.integral_antiunitaryConj_apply`: bounded spectral integrals of `J P J⁻¹`.
* `TauCeti.ProjValMeasure.mem_graph_spectralIntegral_antiunitaryConj_iff`: unbounded spectral
  integrals of `J P J⁻¹`, with their domains.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace TauCeti.ProjValMeasure

variable {X : Type*} [MeasurableSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- The transport `J (P B) J⁻¹` of a projection-valued measure `P` by an antiunitary operator
`J : H ≃ₗᵢ⋆[ℂ] H'`. -/
noncomputable def antiunitaryConj (P : ProjValMeasure X H) (J : H ≃ₗᵢ⋆[ℂ] H') :
    ProjValMeasure X H' where
  proj B hB := (J.toContinuousLinearEquiv : H →L⋆[ℂ] H').comp
    ((P.proj B hB).comp (J.symm.toContinuousLinearEquiv : H' →L⋆[ℂ] H))
  diag ξ := P.diag (J.symm ξ)
  diag_finite ξ := P.diag_finite (J.symm ξ)
  inner_proj B hB ξ := by
    have h := J.toLinearIsometry.inner_map_map_eq_conj (J.symm ξ) (P.proj B hB (J.symm ξ))
    rw [P.inner_proj, Complex.conj_ofReal] at h
    simpa using h
  proj_univ := by
    ext ξ
    simp [P.proj_univ]
  proj_inter B₁ B₂ hB₁ hB₂ := by
    ext ξ
    simp [← P.proj_inter B₁ B₂ hB₁ hB₂]

variable (P : ProjValMeasure X H) (J : H ≃ₗᵢ⋆[ℂ] H')

@[simp]
theorem antiunitaryConj_diag (ξ : H') : (P.antiunitaryConj J).diag ξ = P.diag (J.symm ξ) :=
  (rfl)

@[simp]
theorem antiunitaryConj_proj_apply (B : Set X) (hB : MeasurableSet B) (ξ : H') :
    (P.antiunitaryConj J).proj B hB ξ = J (P.proj B hB (J.symm ξ)) :=
  (rfl)

/-- Transport by `J` and then by `J⁻¹` leaves the projection-valued measure unchanged. -/
@[simp]
theorem antiunitaryConj_antiunitaryConj_symm :
    (P.antiunitaryConj J).antiunitaryConj J.symm = P := by
  ext B hB
  simp

/-- Transport by `J⁻¹` and then by `J` leaves the projection-valued measure unchanged. -/
@[simp]
theorem antiunitaryConj_symm_antiunitaryConj (P : ProjValMeasure X H) (J : H' ≃ₗᵢ⋆[ℂ] H) :
    (P.antiunitaryConj J.symm).antiunitaryConj J = P := by
  simpa using P.antiunitaryConj_antiunitaryConj_symm J.symm

/-- Bounded spectral integrals of the transported measure: `∫ f d(J P J⁻¹) = J (∫ conj f dP) J⁻¹`.
The symbol is conjugated because `J` is antilinear. -/
theorem integral_antiunitaryConj_apply (f : BoundedBorelFunction X) (ξ : H') :
    (P.antiunitaryConj J).integral f ξ = J (P.integral (star f) (J.symm ξ)) := by
  let T : H' →L[ℂ] H' := (J.toContinuousLinearEquiv : H →L⋆[ℂ] H').comp
    ((P.integral (star f)).comp (J.symm.toContinuousLinearEquiv : H' →L⋆[ℂ] H))
  have hT (η : H') : T η = J (P.integral (star f) (J.symm η)) := rfl
  -- Both sides have the quadratic form `η ↦ ∫ f dμ`, where `μ` is the diagonal measure at `J⁻¹ η`.
  have h : (P.antiunitaryConj J).integral f = T := by
    refine ContinuousLinearMap.coe_injective ((ext_inner_map _ _).1 fun η ↦ ?_)
    have h₁ := (P.antiunitaryConj J).integral_diag_eq_inner_integral f η
    have h₂ := J.toLinearIsometry.inner_map_map_eq_conj (J.symm η)
      (P.integral (star f) (J.symm η))
    rw [← P.integral_diag_eq_inner_integral, ← integral_conj] at h₂
    have h₃ : ⟪η, T η⟫_ℂ = ⟪η, (P.antiunitaryConj J).integral f η⟫_ℂ := by
      rw [← h₁, hT]
      simpa using h₂
    rw [← inner_conj_symm, ← inner_conj_symm (𝕜 := ℂ) (T.toLinearMap η)]
    exact congrArg conj h₃.symm
  rw [h, hT]

/-- The domain of an unbounded spectral integral of the transported measure. The symbol may be
conjugated or not, since the domain only depends on its modulus. -/
theorem mem_spectralIntegral_antiunitaryConj_domain_iff {f : X → ℂ} (hf : Measurable f) (ξ : H') :
    ξ ∈ ((P.antiunitaryConj J).spectralIntegral f hf).domain ↔
      J.symm ξ ∈ (P.spectralIntegral (star f) (continuous_star.measurable.comp hf)).domain := by
  rw [mem_spectralIntegral_domain_iff, mem_spectralIntegral_domain_iff, antiunitaryConj_diag]
  simp [Pi.star_apply]

/-- **Unbounded spectral integrals of the transported measure**:
`∫ f d(J P J⁻¹) = J (∫ conj f dP) J⁻¹`, stated for the graphs. -/
theorem mem_graph_spectralIntegral_antiunitaryConj_iff {f : X → ℂ} (hf : Measurable f)
    {x y : H'} :
    (x, y) ∈ ((P.antiunitaryConj J).spectralIntegral f hf).graph ↔
      (J.symm x, J.symm y) ∈
        (P.spectralIntegral (star f) (continuous_star.measurable.comp hf)).graph := by
  -- The truncations of the two integrals at `x` correspond under `J`, and so do their limits.
  have key (hx : x ∈ ((P.antiunitaryConj J).spectralIntegral f hf).domain)
      (hx' : J.symm x ∈
        (P.spectralIntegral (star f) (continuous_star.measurable.comp hf)).domain) :
      (P.antiunitaryConj J).spectralIntegral f hf ⟨x, hx⟩ =
        J (P.spectralIntegral (star f) (continuous_star.measurable.comp hf) ⟨J.symm x, hx'⟩) := by
    refine tendsto_nhds_unique
      ((P.antiunitaryConj J).tendsto_integral_truncate_spectralIntegral hf ⟨x, hx⟩)
      (((J.continuous.tendsto _).comp (P.tendsto_integral_truncate_spectralIntegral
        (continuous_star.measurable.comp hf) ⟨J.symm x, hx'⟩)).congr fun M ↦ ?_)
    exact (congrArg (fun g ↦ J (P.integral g (J.symm x)))
      (BoundedBorelFunction.star_truncate f hf M).symm).trans
      (P.integral_antiunitaryConj_apply J _ x).symm
  rw [← LinearPMap.exists_apply_eq_iff_mem_graph, ← LinearPMap.exists_apply_eq_iff_mem_graph]
  constructor
  · rintro ⟨hx, rfl⟩
    have hx' := (P.mem_spectralIntegral_antiunitaryConj_domain_iff J hf x).1 hx
    exact ⟨hx', by rw [key hx hx', J.symm_apply_apply]⟩
  · rintro ⟨hx', hy⟩
    have hx := (P.mem_spectralIntegral_antiunitaryConj_domain_iff J hf x).2 hx'
    exact ⟨hx, by rw [key hx hx', hy, J.apply_symm_apply]⟩

end TauCeti.ProjValMeasure
