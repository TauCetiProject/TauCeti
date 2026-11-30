/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.Analysis.Distribution.Rectifiable.IntegerRectifiable
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.NormDet
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Function.SpecialFunctions.GramSchmidt

/-!
# Oriented frames on Lipschitz patches

A one-to-one regular Lipschitz parametrization orients its image by the ordered
derivative of the coordinate frame. Normalized Gram–Schmidt gives a measurable
orthonormal frame on the image, with its orientation fixed by the derivative wedge.
The area formula transfers the integral of a test form on that frame to the
parametrizing domain.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace exteriorPower
open scoped Distributions ENNReal NNReal Topology

namespace Distribution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin k)

omit [MeasurableSpace V] [BorelSpace V] in
private theorem eval_derivative_frame (L : D →L[ℝ] V)
    (ω : V [⋀^Fin k]→L[ℝ] ℝ) :
    ω (L ∘ EuclideanSpace.basisFun (Fin k) ℝ) = L.normDet *
      ω (InnerProductSpace.gramSchmidtNormed ℝ (L ∘ EuclideanSpace.basisFun (Fin k) ℝ)) := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let v := L ∘ b
  have h := congrArg (formVectorPairing ω)
    (exteriorPower.ιMulti_eq_norm_smul_gramSchmidtNormed v)
  simpa [v, b, L.toLinearMap.normDet_eq_norm_ιMulti b] using h

/-- An injective Lipschitz parametrization with injective derivatives has a measurable oriented
orthonormal frame on its image. The frame pairs with test forms via the derivative and its
Jacobian, in any ambient dimension. -/
theorem exists_measurable_oriented_frame_of_lipschitz {f : D → V} {s : Set D} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hs : MeasurableSet s) (hi : InjOn f s)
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
  have he := hf.continuous.continuousOn.measurableEmbedding hs hi
  obtain ⟨τ, hτm, hτ⟩ := he.exists_measurable_extend hA (fun _ ↦ ⟨0⟩)
  refine ⟨τ, hτm, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [show τ (f x) = A ⟨x, hx⟩ from congrFun hτ ⟨x, hx⟩]
    exact InnerProductSpace.gramSchmidtNormed_orthonormal
      (b.toBasis.linearIndependent.map_injOn (fderiv ℝ f x).toLinearMap (hD x hx).injOn)
  · intro x hx
    rw [show τ (f x) = A ⟨x, hx⟩ from congrFun hτ ⟨x, hx⟩]
    refine ⟨?_, eval_derivative_frame (fderiv ℝ f x)⟩
    rw [show A ⟨x, hx⟩ = InnerProductSpace.gramSchmidtNormed ℝ (⇑(fderiv ℝ f x) ∘ b)
      from rfl, InnerProductSpace.span_gramSchmidtNormed_range,
      InnerProductSpace.span_gramSchmidt, range_comp]
    change Submodule.span ℝ ((fderiv ℝ f x).toLinearMap '' range b.toBasis) = _
    rw [← Submodule.map_span, b.toBasis.span_eq, ← LinearMap.range_eq_map]

/-- Integration over one regular bi-Lipschitz patch of finite Hausdorff measure defines an
integer-rectifiable current. Its evaluation is the integral of the pulled-back test form
over the original measurable parameter domain. -/
theorem exists_integerRectifiable_of_lipschitzPatch {Ω : Opens V} {f : D → V} {s : Set D}
    {K L : ℝ≥0} (hf : LipschitzWith K f) (hs : MeasurableSet s)
    (hi : AntilipschitzWith L (s.domRestrict f))
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) (hD : ∀ x ∈ s, Injective (fderiv ℝ f x))
    (hfin : μHE[k] (f '' s) ≠ ∞) :
    ∃ T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ, IsIntegerRectifiable T ∧
      ∀ ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ),
        T ω = ∫ x in s, ω (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ) := by
  classical
  have hfi := injOn_iff_injective.mpr hi.injective
  have hm := (hf.continuous.continuousOn.measurableEmbedding hs hfi).measurableSet_range
  rw [range_domRestrict] at hm
  obtain ⟨τ, hτm, hτo, hτ⟩ := exists_measurable_oriented_frame_of_lipschitz hf hs hfi hD
  let θ : V → ℤ := (f '' s).indicator 1
  have hθ : (fun y ↦ (θ y : ℝ)) = (f '' s).indicator 1 := by
    funext y
    by_cases hy : y ∈ f '' s <;> simp [θ, hy]
  have hS : {y | θ y ≠ 0} = f '' s := by
    ext y
    change (f '' s).indicator (1 : V → ℤ) y ≠ 0 ↔ y ∈ f '' s
    by_cases hy : y ∈ f '' s
    · rw [indicator_of_mem hy, Pi.one_apply]
      exact ⟨fun _ ↦ hy, fun _ ↦ one_ne_zero⟩
    · rw [indicator_of_notMem hy]
      exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (hy h).elim⟩
  have hθi : LocallyIntegrableOn (fun y ↦ (θ y : ℝ)) Ω μHE[k] := by
    rw [hθ]
    exact ((integrable_indicator_iff hm).2 (integrableOn_const hfin)).locallyIntegrable
      |>.locallyIntegrableOn _
  refine ⟨frameCurrent (fun y ↦ (θ y : ℝ)) τ, ?_, ?_⟩
  · apply isIntegerRectifiable_iff.mpr
    refine ⟨θ, τ, measurable_const.indicator hm, hτm, ?_, hθi, ?_, ?_, rfl⟩
    · rw [hS]
      exact CountablyRectifiable.of_lipschitzOnWith hf.lipschitzOnWith
    · exact fun y hy ↦ hτo y (hS ▸ hy)
    · exact ae_of_all _ fun y _ hy ↦ by
        rw [hS]
        obtain ⟨x, hx, rfl⟩ := (hS ▸ hy : y ∈ f '' s)
        rw [(hτ x hx).1]
        simpa only [finrank_euclideanSpace_fin] using
          (hd x hx).hasFDerivAt.hasFDerivWithinAt.densityZeroOutsideCones_range
            (E := f '' s) hi hx (by simp)
  · intro ω
    rw [hθ, frameCurrent_indicator_one_apply hm (hθ ▸ hθi) hτm hτo]
    have ha := integral_image_eq_integral_normDet_fderiv_smul hs hd hD hfi (fun y ↦ ω y (τ y))
    simp only [finrank_euclideanSpace_fin] at ha
    exact ha.trans (setIntegral_congr_fun hs fun x hx ↦ ((hτ x hx).2 (ω (f x))).symm)

/-- Integration over a measurable bi-Lipschitz patch of finite parameter volume gives an
integer-rectifiable current. The derivative is used almost everywhere, as in the area formula. -/
theorem exists_integerRectifiable_of_bilipschitz {Ω : Opens V} {f : D → V} {s : Set D}
    {K L : ℝ≥0} (hf : LipschitzWith K f) (hs : MeasurableSet s)
    (hi : AntilipschitzWith L (s.domRestrict f)) (hvol : volume s ≠ ∞) :
    ∃ T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ, IsIntegerRectifiable T ∧
      ∀ ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ),
        T ω = ∫ x in s, ω (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ) := by
  let G := {x | DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).normDet ≠ 0}
  let t := s ∩ G
  have ht : MeasurableSet t := hs.inter (measurableSet_setOf_differentiableAt_normDet_ne_zero f)
  have hst : t ⊆ s := inter_subset_left
  have hi' : AntilipschitzWith L (t.domRestrict f) := fun x y ↦
    hi (⟨x, hst x.property⟩ : s) (⟨y, hst y.property⟩ : s)
  have hle := (hf.lipschitzOnWith (s := s)).euclideanHausdorffMeasure_image_le k
  have hμ : (μHE[k] : Measure D) = volume := by
    simpa only [finrank_euclideanSpace_fin] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := D))
  rw [hμ] at hle
  have hfin : μHE[k] (f '' t) ≠ ∞ :=
    ne_of_lt ((measure_mono (image_mono hst)).trans_lt (hle.trans_lt
      (ENNReal.mul_lt_top (by finiteness) hvol.lt_top)))
  obtain ⟨T, hT, hω⟩ := exists_integerRectifiable_of_lipschitzPatch (Ω := Ω) hf ht hi'
    (fun x hx ↦ hx.2.1) (fun x hx ↦
      ((fderiv ℝ f x).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp hx.2.2) hfin
  refine ⟨T, hT, fun ω ↦ (hω ω).trans ?_⟩
  symm
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hs.nullMeasurableSet hst ?_
  filter_upwards [hf.ae_differentiableAt] with x hx hbad
  have hzero : (fderiv ℝ f x).normDet = 0 := by
    by_contra hne
    exact hbad.2 ⟨hbad.1, hx, hne⟩
  rw [eval_derivative_frame, hzero, zero_mul]

end Distribution
