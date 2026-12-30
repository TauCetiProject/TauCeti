/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.L1Space.OrderIso
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.MeasureAlgebraHom
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Representing densities under an isometric order isomorphism

Let `e` identify the metric quotients of finite-measure sets. The scalar L¹ transport induced
by `e` intertwines two operators represented by bounded integrable densities exactly when the
Bochner L¹ transport identifies their densities. On finite measure spaces this preserves
representability of each operator, without any Radon–Nikodým assumption on the target.

We use the set integral criterion
`TauCeti.IsMeasureAlgebraHom.representableOperatorMap_comp_transportL1_eq_iff`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Definition 1.3.15 and the proof of Theorem 1.3.26.
-/

public section

open MeasureTheory SeparationQuotient TauCeti TauCeti.FiniteMeasuredSets
open scoped ENNReal

namespace OrderIso

variable {S T X 𝕜 : Type*} [MeasurableSpace S] [MeasurableSpace T] {μ : Measure S} {ν : Measure T}
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X] [SMulCommClass ℝ 𝕜 X] [CompleteSpace X]
  (e : SeparationQuotient (FiniteMeasuredSets μ) ≃o SeparationQuotient (FiniteMeasuredSets ν))
  (he : Isometry e)

/-- For bounded integrable densities, the represented operators correspond under scalar L¹
transport if and only if the densities correspond under Bochner L¹ transport. -/
theorem representableOperatorMap_comp_transportL1Equiv_eq_iff
    {g : Lp X ∞ μ} {g' : Lp X ∞ ν} {f : Lp X 1 μ} {f' : Lp X 1 ν}
    (hf : (f : S → X) =ᵐ[μ] g) (hf' : (f' : T → X) =ᵐ[ν] g') :
    representableOperatorMap 𝕜 g' ∘L
        (e.transportL1Equiv he 𝕜).toLinearIsometry.toContinuousLinearMap =
      representableOperatorMap 𝕜 g ↔ e.transportL1Equiv he 𝕜 f = f' := by
  obtain ⟨θ, hθ, h⟩ := e.isometry_iff_exists_isMeasureAlgebraHom.mp he
  rw [e.transportL1Equiv_toLinearIsometry he hθ (fun a b ↦ (h a b).mp),
    hθ.representableOperatorMap_comp_transportL1_eq_iff, e.transportL1Equiv_apply_eq_iff he]
  constructor
  · intro hint s t hst
    rw [integral_congr_ae (ae_restrict_of_ae hf'), integral_congr_ae (ae_restrict_of_ae hf),
      ← setIntegral_congr_set ((h s t).mp hst)]
    exact hint s s.measurableSet s.measure_ne_top
  · intro hfg s hs hμs
    obtain ⟨t, ht⟩ := surjective_mk (e (mk (ofMeasurableSet s hs hμs)))
    have hst := (h _ _).mp ht.symm
    simp only [coe_ofMeasurableSet] at hst
    rw [setIntegral_congr_set hst, ← integral_congr_ae (ae_restrict_of_ae hf'),
      ← integral_congr_ae (ae_restrict_of_ae hf)]
    simpa only [coe_ofMeasurableSet] using hfg _ _ ht.symm

/-- Transport an integrable, essentially bounded representing density from the pullback
of an operator to the operator itself. -/
private theorem mem_image_representableOperatorMap_of_comp_transportL1Equiv
    {A : Lp 𝕜 1 ν →L[𝕜] X}
    (hA : A.comp (e.transportL1Equiv he 𝕜).toLinearIsometry.toContinuousLinearMap ∈
      representableOperatorMap 𝕜 '' {g : Lp X ∞ μ | Integrable g μ}) :
    A ∈ representableOperatorMap 𝕜 '' {g : Lp X ∞ ν | Integrable g ν} := by
  obtain ⟨g, (hg : Integrable g μ), hgA⟩ := hA
  let f := e.transportL1Equiv he 𝕜 (hg.toL1 g)
  have hf : MemLp f ∞ ν := by
    rw [memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero, e.eLpNorm_top_transportL1Equiv he,
      eLpNorm_congr_ae hg.coeFn_toL1]
    exact Lp.eLpNorm_lt_top g
  refine ⟨hf.toLp f, (L1.integrable_coeFn f).congr hf.coeFn_toLp.symm, ?_⟩
  have h := (e.representableOperatorMap_comp_transportL1Equiv_eq_iff he hg.coeFn_toL1
    hf.coeFn_toLp.symm).2 rfl
  exact (ContinuousLinearMap.cancel_right (e.transportL1Equiv he 𝕜).surjective).mp (h.trans hgA)

/-- Having a bounded integrable representing density is invariant under scalar L¹ transport. -/
theorem comp_transportL1Equiv_mem_image_representableOperatorMap_iff {A : Lp 𝕜 1 ν →L[𝕜] X} :
    A.comp (e.transportL1Equiv he 𝕜).toLinearIsometry.toContinuousLinearMap ∈
        representableOperatorMap 𝕜 '' {g : Lp X ∞ μ | Integrable g μ} ↔
      A ∈ representableOperatorMap 𝕜 '' {g : Lp X ∞ ν | Integrable g ν} := by
  refine ⟨e.mem_image_representableOperatorMap_of_comp_transportL1Equiv he, fun hA ↦ ?_⟩
  apply e.symm.mem_image_representableOperatorMap_of_comp_transportL1Equiv
    (he.right_inv e.apply_symm_apply)
  simpa only [transportL1Equiv_symm, ContinuousLinearMap.comp_assoc,
    LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
    LinearIsometryEquiv.toContinuousLinearEquiv_symm, ContinuousLinearEquiv.coe_comp_coe_symm,
    ContinuousLinearMap.comp_id] using hA

/-- If `μ` is finite and `ν` is σ-finite, an operator is representable exactly when its
pullback along the scalar L¹ equivalence is representable. The isometric order isomorphism
forces `ν` to be finite as well. -/
theorem comp_transportL1Equiv_mem_range_representableOperatorMap_iff
    [IsFiniteMeasure μ] [SigmaFinite ν] {A : Lp 𝕜 1 ν →L[𝕜] X} :
    A.comp (e.transportL1Equiv he 𝕜).toLinearIsometry.toContinuousLinearMap ∈
        Set.range (representableOperatorMap 𝕜) ↔
      A ∈ Set.range (representableOperatorMap 𝕜) := by
  have : IsFiniteMeasure ν := by
    obtain ⟨θ, hθ, h⟩ := e.isometry_iff_exists_isMeasureAlgebraHom.mp he
    refine ⟨(hθ.measure_univ_le ?_).trans_lt IsFiniteMeasure.measure_univ_lt_top⟩
    intro t ht hνt
    obtain ⟨s, hs⟩ := (e.surjective.comp surjective_mk) (mk (ofMeasurableSet t ht hνt))
    refine ⟨s, s.measurableSet, s.measure_ne_top, ?_⟩
    simpa only [coe_ofMeasurableSet] using (h s _).mp hs
  have hμ (g : Lp X ∞ μ) : Integrable g μ := (Lp.memLp g).integrable le_top
  have hν (g : Lp X ∞ ν) : Integrable g ν := (Lp.memLp g).integrable le_top
  simpa only [hμ, hν, Set.ofPred_true, Set.image_univ] using
    e.comp_transportL1Equiv_mem_image_representableOperatorMap_iff he (A := A)

end OrderIso
