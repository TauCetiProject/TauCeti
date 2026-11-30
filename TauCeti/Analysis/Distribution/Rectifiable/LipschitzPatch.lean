/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.NormDet
public import TauCeti.Analysis.Distribution.Rectifiable.IntegerRectifiable
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Function.SpecialFunctions.GramSchmidt
import TauCeti.Topology.MetricSpace.Antilipschitz

/-!
# Integer-rectifiable currents of bi-Lipschitz patches

A map `f : ℝᵏ → V`, Lipschitz on all of `ℝᵏ` and antilipschitz on a measurable parameter set
`s` of finite volume, in any codimension, defines an integer-rectifiable `k`-current acting on a
test form `ω` by the pullback integral `∫ x in s, ω (f x) (Df(x) e₁, …, Df(x) eₖ)`. The current
constructed is the frame current of the indicator of the image of the regular part of `s`, where
`f` is differentiable with nonzero Jacobian, against a measurable orthonormal frame oriented by
the derivative of `f`.

The construction first treats regular patches, those differentiable with injective derivative
at every point of `s`. There the derivative orients the image: normalized Gram–Schmidt gives a
measurable orthonormal frame on the image, with its orientation fixed by the derivative wedge,
and the area formula transfers the integral of a test form on that frame to the parametrizing
domain. The general patch, globally Lipschitz and antilipschitz on `s`, needs no
differentiability or injective-derivative hypothesis: restricting to the points where the
Jacobian is nonzero reduces it to a regular patch, and the discarded points contribute nothing
to the pullback integral.

## Main results

* `Distribution.exists_measurable_oriented_frame_of_continuousOn`: a measurable orthonormal
  frame on the image of a regular patch, with the derivative's span and orientation.
* `Distribution.exists_isIntegerRectifiable_of_bilipschitz_of_injective_fderiv`: a regular
  bi-Lipschitz patch with image of finite Hausdorff measure defines an integer-rectifiable
  current acting by the pullback integral.
* `Distribution.exists_isIntegerRectifiable_of_bilipschitz`: the same for any `f` Lipschitz on
  all of `ℝᵏ` and antilipschitz on a measurable `s` of finite volume.

## References

* H. Federer, *Geometric Measure Theory*, §§3.2.3, 4.1.24.
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §3.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace Distribution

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

/-- Integration over one regular bi-Lipschitz patch of finite Hausdorff measure defines an
integer-rectifiable current. Its evaluation is the integral of the pulled-back test form
over the original measurable parameter domain. -/
theorem exists_isIntegerRectifiable_of_bilipschitz_of_injective_fderiv {Ω : Opens V}
    {f : D → V} {s : Set D} {K L : ℝ≥0} (hf : LipschitzOnWith K f s) (hs : MeasurableSet s)
    (hi : AntilipschitzWith L (s.domRestrict f))
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) (hD : ∀ x ∈ s, Injective (fderiv ℝ f x))
    (hfin : μHE[k] (f '' s) ≠ ∞) :
    ∃ T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ, IsIntegerRectifiable T ∧
      ∀ ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ),
        T ω = ∫ x in s, ω (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ) := by
  classical
  have hfi := injOn_iff_injective.mpr hi.injective
  have hm := (hf.continuousOn.measurableEmbedding hs hfi).measurableSet_range
  rw [range_domRestrict] at hm
  obtain ⟨τ, hτm, hτo, hτ⟩ :=
    exists_measurable_oriented_frame_of_continuousOn hf.continuousOn hs hfi hD
  let θ : V → ℤ := (f '' s).indicator 1
  have hθ : (fun y ↦ (θ y : ℝ)) = (f '' s).indicator 1 := by
    funext y
    by_cases hy : y ∈ f '' s <;> simp [θ, hy]
  have hS : {y | θ y ≠ 0} = f '' s := by
    ext y
    simp [θ]
  have hθi : LocallyIntegrableOn (fun y ↦ (θ y : ℝ)) Ω μHE[k] := by
    rw [hθ]
    exact ((integrable_indicator_iff hm).2 (integrableOn_const hfin)).locallyIntegrable
      |>.locallyIntegrableOn _
  refine ⟨frameCurrent (fun y ↦ (θ y : ℝ)) τ, ?_, ?_⟩
  · apply isIntegerRectifiable_iff.mpr
    refine ⟨θ, τ, measurable_const.indicator hm, hτm, ?_, hθi, ?_, ?_, rfl⟩
    · rw [hS]
      exact CountablyRectifiable.of_lipschitzOnWith hf
    · exact fun y hy ↦ hτo y (hS.subset hy)
    · rw [hS]
      refine ae_of_all _ ?_
      intro y _ hy
      obtain ⟨x, hx, rfl⟩ := hS.subset hy
      rw [(hτ x hx).1]
      simpa only [finrank_euclideanSpace_fin] using
        (hd x hx).hasFDerivAt.hasFDerivWithinAt.densityZeroOutsideCones_range
          (E := f '' s) hi hx (by simp)
  · intro ω
    rw [hθ, frameCurrent_indicator_one_apply hm (hθ ▸ hθi) hτm hτo]
    have ha := integral_image_eq_integral_normDet_fderiv_smul hs hd hD hfi (fun y ↦ ω y (τ y))
    simp only [finrank_euclideanSpace_fin] at ha
    exact ha.trans (setIntegral_congr_fun hs fun x hx ↦ ((hτ x hx).2 (ω (f x))).symm)

/-- For `f` Lipschitz on all of `ℝᵏ` and antilipschitz on a measurable `s` of finite volume,
integration over the patch gives an integer-rectifiable current. The derivative is used almost
everywhere, as in the area formula. -/
theorem exists_isIntegerRectifiable_of_bilipschitz {Ω : Opens V} {f : D → V} {s : Set D}
    {K L : ℝ≥0} (hf : LipschitzWith K f) (hs : MeasurableSet s)
    (hi : AntilipschitzWith L (s.domRestrict f)) (hvol : volume s ≠ ∞) :
    ∃ T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ, IsIntegerRectifiable T ∧
      ∀ ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ),
        T ω = ∫ x in s, ω (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ) := by
  let G := {x | DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).normDet ≠ 0}
  let t := s ∩ G
  have ht : MeasurableSet t := hs.inter (measurableSet_setOf_differentiableAt_normDet_ne_zero f)
  have hst : t ⊆ s := inter_subset_left
  have hi' : AntilipschitzWith L (t.domRestrict f) := hi.domRestrict_mono hst
  have hle := (hf.lipschitzOnWith (s := s)).euclideanHausdorffMeasure_image_le k
  have hμ : (μHE[k] : Measure D) = volume := by
    simpa only [finrank_euclideanSpace_fin] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := D))
  rw [hμ] at hle
  have hfin : μHE[k] (f '' t) ≠ ∞ :=
    ne_of_lt ((measure_mono (image_mono hst)).trans_lt (hle.trans_lt
      (ENNReal.mul_lt_top (by finiteness) hvol.lt_top)))
  obtain ⟨T, hT, hω⟩ :=
    exists_isIntegerRectifiable_of_bilipschitz_of_injective_fderiv (Ω := Ω) hf.lipschitzOnWith
      ht hi'
    (fun x hx ↦ hx.2.1) (fun x hx ↦
      ((fderiv ℝ f x).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp hx.2.2) hfin
  refine ⟨T, hT, fun ω ↦ (hω ω).trans ?_⟩
  symm
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hs.nullMeasurableSet hst ?_
  filter_upwards [hf.ae_differentiableAt] with x hx hbad
  have hzero : (fderiv ℝ f x).normDet = 0 := by
    by_contra hne
    exact hbad.2 ⟨hbad.1, hx, hne⟩
  have h := (ω (f x)).apply_comp_orthonormalBasis_eq_normDet_mul_gramSchmidtNormed
    (fderiv ℝ f x).toLinearMap (EuclideanSpace.basisFun (Fin k) ℝ)
  rw [hzero, zero_mul] at h
  exact h

end Distribution
