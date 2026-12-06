/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.NormDet
public import TauCeti.Analysis.Distribution.Rectifiable.IntegerRectifiable
public import TauCeti.Analysis.Distribution.Mass.Measure
import Aesop.Main
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Calculus.FDeriv.Antilipschitz
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Calculus.FDeriv.OrientedFrame
import TauCeti.Analysis.Distribution.Rectifiable.Restriction
import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz

/-!
# Integer-rectifiable currents of bi-Lipschitz patches

A map `f : ℝᵏ → V`, Lipschitz on all of `ℝᵏ` and antilipschitz on a measurable parameter set
`s`, in any codimension, defines an integer-rectifiable `k`-current acting on a
test form `ω` by the pullback integral `∫ x in s, ω (f x) (Df(x) e₁, …, Df(x) eₖ)`. The current
constructed is the frame current of the indicator of the image of the regular part of `s`, where
`f` is differentiable with nonzero Jacobian, against a measurable orthonormal frame oriented by
the derivative of `f`.

The construction first treats regular patches, those differentiable with injective derivative
at every point of `s`. Its mass measure is the restriction of normalized Hausdorff measure
to the image. There the derivative orients the image: normalized Gram–Schmidt gives a
measurable orthonormal frame on the image, with its orientation fixed by the derivative wedge
(`TauCeti.exists_measurable_oriented_frame_of_continuousOn`), and the area formula transfers
the integral of a test form on that frame to the parametrizing domain. The general patch,
globally Lipschitz and antilipschitz on `s`, needs no differentiability or injective-derivative
hypothesis: restricting to the points where the Jacobian is nonzero reduces it to a regular
patch, and the discarded points contribute nothing to the pullback integral.

## Main results

* `Distribution.exists_isIntegerRectifiable_of_bilipschitz_of_injective_fderiv`: a regular
  bi-Lipschitz patch defines an integer-rectifiable current acting by the pullback integral,
  with mass measure the normalized Hausdorff measure of the image in the open domain.
* `Distribution.exists_isIntegerRectifiable_of_bilipschitz`: the same for any `f` Lipschitz on
  all of `ℝᵏ` and antilipschitz on a measurable `s`.

## References

* H. Federer, *Geometric Measure Theory*, §§3.2.3, 4.1.24.
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §3.
-/

public section

noncomputable section

open Filter Function Metric MeasureTheory Set TauCeti TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace Distribution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin k)

private theorem locallyIntegrable_indicator_image_of_bilipschitz
    {f : D → V} {s : Set D} {K L : ℝ≥0} (hm : MeasurableSet (f '' s))
    (hf : LipschitzOnWith K f s) (hi : AntilipschitzWith L (s.domRestrict f)) :
    LocallyIntegrable ((f '' s).indicator (1 : V → ℝ)) μHE[k] := by
  refine locallyIntegrable_iff.mpr fun A hA ↦
    (integrableOn_indicator_iff hm.nullMeasurableSet).mpr ?_
  have hb : Bornology.IsBounded (s ∩ f ⁻¹' A) := by
    have hb' := (LipschitzWith.subtypeVal s).isBounded_image (hi.isBounded_preimage hA.isBounded)
    change Bornology.IsBounded (((↑) : s → D) '' ((↑) ⁻¹' (f ⁻¹' A))) at hb'
    simpa only [image_preimage_eq_inter_range, Subtype.range_coe, inter_comm] using hb'
  have hle := (hf.mono (inter_subset_left : s ∩ f ⁻¹' A ⊆ s)).euclideanHausdorffMeasure_image_le k
  have hvolume : (μHE[k] : Measure D) = volume := by
    simpa only [finrank_euclideanSpace_fin] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := D))
  rw [hvolume, image_inter_preimage] at hle
  exact integrableOn_const (hle.trans_lt (ENNReal.mul_lt_top (by finiteness)
    (hb.measure_lt_top (μ := volume)))).ne

/-- Integration over one regular bi-Lipschitz patch defines an integer-rectifiable current.
Its mass measure is normalized Hausdorff measure on the image in the open domain. Its
evaluation is the integral of the pulled-back test form over the measurable parameter domain. -/
theorem exists_isIntegerRectifiable_of_bilipschitz_of_injective_fderiv {Ω : Opens V}
    {f : D → V} {s : Set D} {K L : ℝ≥0} (hf : LipschitzOnWith K f s) (hs : MeasurableSet s)
    (hi : AntilipschitzWith L (s.domRestrict f))
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) (hD : ∀ x ∈ s, Injective (fderiv ℝ f x)) :
    ∃ T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ, IsIntegerRectifiable T ∧
      massMeasure T = (μHE[k].restrict (f '' s)).comap ((↑) : Ω → V) ∧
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
    exact (locallyIntegrable_indicator_image_of_bilipschitz hm hf hi).locallyIntegrableOn _
  have hθo (y : V) (hy : θ y ≠ 0) : Orthonormal ℝ (τ y) := hτo y (hS.subset hy)
  refine ⟨frameCurrent (fun y ↦ (θ y : ℝ)) τ, ?_, ?_, ?_⟩
  · apply isIntegerRectifiable_iff.mpr
    refine ⟨θ, τ, measurable_const.indicator hm, hτm, ?_, hθi, hθo, ?_, rfl⟩
    · rw [hS]
      exact CountablyRectifiable.of_lipschitzOnWith hf
    · rw [hS]
      refine ae_of_all _ ?_
      intro y _ hy
      obtain ⟨x, hx, rfl⟩ := hS.subset hy
      rw [(hτ x hx).1]
      simpa only [finrank_euclideanSpace_fin] using
        (hd x hx).hasFDerivAt.hasFDerivWithinAt.densityZeroOutsideCones_range
          (E := f '' s) hi hx (by simp)
  · rw [massMeasure_frameCurrent_intCast hθi hτm hθo]
    have hθabs : (fun y ↦ ((θ y).natAbs : ℝ≥0∞)) = (f '' s).indicator 1 := by
      funext y
      by_cases hy : y ∈ f '' s <;> simp [θ, hy]
    simp [hθabs, withDensity_indicator hm]
  · intro ω
    rw [hθ, frameCurrent_indicator_one_apply hm (hθ ▸ hθi) hτm hτo]
    have ha := integral_image_eq_integral_normDet_fderiv_smul hs hd hD hfi (fun y ↦ ω y (τ y))
    simp only [finrank_euclideanSpace_fin] at ha
    exact ha.trans (setIntegral_congr_fun hs fun x hx ↦ ((hτ x hx).2 (ω (f x))).symm)

/-- For `f` Lipschitz on all of `ℝᵏ` and antilipschitz on a measurable `s`,
integration over the patch gives an integer-rectifiable current. The derivative is used almost
everywhere, as in the area formula. -/
theorem exists_isIntegerRectifiable_of_bilipschitz {Ω : Opens V} {f : D → V} {s : Set D}
    {K L : ℝ≥0} (hf : LipschitzWith K f) (hs : MeasurableSet s)
    (hi : AntilipschitzWith L (s.domRestrict f)) :
    ∃ T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ, IsIntegerRectifiable T ∧
      ∀ ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ),
        T ω = ∫ x in s, ω (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ) := by
  let G := {x | DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).normDet ≠ 0}
  let t := s ∩ G
  have ht : MeasurableSet t := hs.inter (measurableSet_setOf_differentiableAt_normDet_ne_zero f)
  have hst : t ⊆ s := inter_subset_left
  have hi' : AntilipschitzWith L (t.domRestrict f) := hi.domRestrict_mono hst
  obtain ⟨T, hT, _, hω⟩ :=
    exists_isIntegerRectifiable_of_bilipschitz_of_injective_fderiv (Ω := Ω) hf.lipschitzOnWith
      ht hi' (fun x hx ↦ hx.2.1) (fun x hx ↦
        ((fderiv ℝ f x).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp hx.2.2)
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

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem exists_antilipschitzWith_of_contDiff_injOn
    {f : D → V} {s : Set D} (hs : IsCompact s) (hf : ContDiff ℝ 1 f)
    (hi : InjOn f s) (hD : ∀ x ∈ s, Injective (fderiv ℝ f x)) :
    ∃ L : ℝ≥0, AntilipschitzWith L (s.domRestrict f) := by
  have hDf := hf.continuous_fderiv one_ne_zero
  have hcont : Continuous fun p : D × D ↦ ‖fderiv ℝ f p.1 p.2‖ :=
    ((hDf.comp continuous_fst).clm_apply continuous_snd).norm
  obtain ⟨c, hc, hcD⟩ := (hs.prod (isCompact_sphere (0 : D) 1)).exists_forall_le'
    hcont.continuousOn (a := 0) fun p hp ↦ by
      have hp₂ : ‖p.2‖ = 1 := by simpa [mem_sphere] using hp.2
      apply norm_pos_iff.mpr
      intro hzero
      simp [(hD p.1 hp.1) (hzero.trans (map_zero _).symm)] at hp₂
  have hbound (x : D) (hx : x ∈ s) (v : D) : c * ‖v‖ ≤ ‖fderiv ℝ f x v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    have hp := norm_pos_iff.mpr hv
    have hu : ‖v‖⁻¹ • v ∈ sphere (0 : D) 1 := by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_cancel₀ hp.ne']
    have hb := hcD (x, ‖v‖⁻¹ • v) ⟨hx, hu⟩
    change c ≤ ‖fderiv ℝ f x (‖v‖⁻¹ • v)‖ at hb
    rwa [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      ← div_eq_inv_mul, le_div_iff₀ hp] at hb
  obtain ⟨δ, hδ, hest⟩ := (hs.convexHull (𝕜 := ℝ)).exists_pos_forall_norm_image_sub_sub_le
    (convex_convexHull ℝ s) (fun x _ ↦
      ((hf.differentiable one_ne_zero x).hasFDerivAt).hasFDerivWithinAt)
    hDf.continuousOn (half_pos hc)
  obtain ⟨L, _, hL⟩ := hs.exists_antilipschitzWith_of_locally hf.continuous.continuousOn hi
    (half_pos hc) hδ (fun x hx y hy hxy ↦ by
      rw [dist_comm, dist_eq_norm] at hxy
      have he := hest x (subset_convexHull ℝ s hx) y (subset_convexHull ℝ s hy) hxy
      have hl := hbound x hx (y - x)
      have htriangle := norm_sub_norm_le (fderiv ℝ f x (y - x)) (f y - f x)
      rw [norm_sub_rev (fderiv ℝ f x (y - x))] at htriangle
      simp only [dist_eq_norm, norm_sub_rev x y, norm_sub_rev (f x) (f y)]
      linarith)
  exact ⟨L, hL⟩

/-- A compact part of a regular injective Euclidean parametrization defines an
integer-rectifiable current acting by pullback. Its mass measure is exactly the
normalized Hausdorff measure of the image. -/
theorem exists_isIntegerRectifiable_massMeasure_of_contDiff {f : D → V} {s : Set D}
    (hs : IsCompact s) (hf : ContDiff ℝ 1 f)
    (hi : InjOn f s) (hD : ∀ x ∈ s, Injective (fderiv ℝ f x)) :
    ∃ T : 𝓓((⊤ : Opens V), V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ, IsIntegerRectifiable T ∧
      (massMeasure T).map ((↑) : (⊤ : Opens V) → V) = μHE[k].restrict (f '' s) ∧
      ∀ φ : 𝓓((⊤ : Opens V), V [⋀^Fin k]→L[ℝ] ℝ),
        T φ = ∫ x in s, φ (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ) := by
  obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_convexHull ℝ s) hs.convexHull
  obtain ⟨L, hL⟩ := exists_antilipschitzWith_of_contDiff_injOn hs hf hi hD
  obtain ⟨T, hT, hmass, hTapply⟩ := exists_isIntegerRectifiable_of_bilipschitz_of_injective_fderiv
    (Ω := ⊤) (hK.mono (subset_convexHull ℝ s)) hs.measurableSet hL
    (fun x _ ↦ hf.differentiable one_ne_zero x) hD
  refine ⟨T, hT, ?_, hTapply⟩
  rw [hmass]
  calc
    _ = (μHE[k].restrict (f '' s)).restrict ((⊤ : Opens V) : Set V) :=
      map_comap_subtypeVal (⊤ : Opens V).isOpen.measurableSet _
    _ = _ := by simp

end Distribution
