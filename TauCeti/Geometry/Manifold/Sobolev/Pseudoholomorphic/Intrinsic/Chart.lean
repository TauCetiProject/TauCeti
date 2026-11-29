/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic.Intrinsic
public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Chart
import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Calculus
import TauCeti.Geometry.Manifold.Measure.Differentiable
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Chart expressions of the intrinsic weak pseudoholomorphic equation

The intrinsic equation on a fixed real surface atlas is the existing planar weak equation
when the source charts are isothermal. Testing the tangent map at the first coordinate vector
suffices because both sides are complex-antilinear. The chart-null condition sees the
interior of a bordered chart, and the Sobolev condition retains the bounds up to its boundary.

## Main result

* `TauCeti.isWeakPseudoholomorphicOnGroupoid_iff_chartEquation`: comparison with planar weak
  Cauchy–Riemann equations in isothermal charts.
-/

public section

open Bundle Complex ContinuousLinearMap Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

section Frame

variable {T U E : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
  [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [IsTopologicalAddGroup U] [ContinuousSMul ℝ U]
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private theorem equation_iff_eval_frame (a : ℂ ≃L[ℝ] T) (b : U ≃L[ℝ] E)
    (j : T →L[ℝ] T) (J : U →L[ℝ] U) (K : E →L[ℝ] E) (L N : T →L[ℝ] U)
    (hj : ∀ w, j (j w) = -w) (hJ : ∀ v, J (J v) = -v)
    (hN : ∀ w, N (j w) = -J (N w)) (ha : a Complex.I = j (a 1))
    (hb : ∀ w, b (J w) = K (b w)) :
    L + J.comp (L.comp j) = (2 : ℝ) • N ↔
      b (L (a 1)) + K (b (L (a Complex.I))) = (2 : ℝ) • b (N (a 1)) := by
  let P := L + J.comp (L.comp j)
  let Q := (2 : ℝ) • N
  have hP (w : T) : P (j w) = -J (P w) := by
    simp only [P, add_apply, ContinuousLinearMap.comp_apply, hj, map_neg, map_add, hJ]
    abel
  have hQ (w : T) : Q (j w) = -J (Q w) := by
    simp [Q, hN]
  have h₁ : P (a 1) = Q (a 1) ↔
      b (L (a 1)) + K (b (L (a Complex.I))) = (2 : ℝ) • b (N (a 1)) := by
    rw [← b.injective.eq_iff]
    simp only [P, Q, add_apply, ContinuousLinearMap.comp_apply, map_add, map_smul,
      smul_apply, ← ha, hb]
  change P = Q ↔ _
  rw [← h₁]
  refine ⟨fun h ↦ DFunLike.congr_fun h _, fun h ↦ ?_⟩
  have hI : P (a Complex.I) = Q (a Complex.I) := by rw [ha, hP, hQ, h]
  ext w
  obtain ⟨z, rfl⟩ := a.surjective w
  have hc (A : T →L[ℝ] U) : A (a z) = z.re • A (a 1) + z.im • A (a Complex.I) :=
    (A.comp a.toContinuousLinearMap).toLinearMap.apply_eq_re_smul_one_add_im_smul_I z
  rw [hc P, hc Q, h, hI]

end Frame

section Charts

variable {HX X : Type*} [TopologicalSpace HX] [TopologicalSpace X] [ChartedSpace HX X]
  {IX : ModelWithCorners ℝ ℂ HX} [IsManifold IX ∞ X]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [IsManifold I ∞ M] {ℓ : ℕ∞}
  {j : ContMDiffAlmostComplexStructure IX ℓ X}
  {J : ContMDiffAlmostComplexStructureFamily I M IX X ℓ}
  {ν : InhomogeneousTerm j J} {u : X → M} {s A : Set X}
  {du : ∀ x, TangentSpace IX x →L[ℝ] TangentSpace I (u x)}
  {φ : OpenPartialHomeomorph X HX} {ψ : OpenPartialHomeomorph M H}

private def chartDomain (IX : ModelWithCorners ℝ ℂ HX) (φ : OpenPartialHomeomorph X HX)
    (ψ : OpenPartialHomeomorph M H) (u : X → M) (s : Set X) : Set ℂ :=
  (φ.extend IX).target ∩ (φ.extend IX).symm ⁻¹' (s ∩ u ⁻¹' ψ.source)

omit [ChartedSpace H M] in
private theorem ae_chart_compl_of_isNullSet (hA : IsNullSet IX A)
    (hφ : φ ∈ IsManifold.maximalAtlas IX 1 X) :
    ∀ᵐ z ∂volume.restrict (interior (chartDomain IX φ ψ u s)), (φ.extend IX).symm z ∉ A := by
  rw [ae_restrict_iff' isOpen_interior.measurableSet]
  filter_upwards [compl_mem_ae_iff.2 (hA.measure_inter_preimage_extend_symm_eq_zero hφ volume)]
    with z hz hdom hzA
  exact hz ⟨(interior_subset hdom).1, hzA⟩

omit [IsManifold IX ∞ X] in
private theorem isNullSet_of_ae_chart_compl (hAs : A ⊆ s) (hs : IsOpen s) (hu : ContinuousOn u s)
    (hA : ∀ a : X, ∀ b : M,
      ∀ᵐ z ∂volume.restrict (interior (chartDomain IX (chartAt HX a) (chartAt H b) u s)),
        (extChartAt IX a).symm z ∉ A) : IsNullSet IX A := by
  rw [isNullSet_iff]
  intro a μ _
  let e := extChartAt IX a
  let W := e.target ∩ e.symm ⁻¹' s
  let V (b : M) := interior W ∩ (u ∘ e.symm) ⁻¹' (chartAt H b).source
  have hVo (b : M) : IsOpen (V b) :=
    (hu.comp ((continuousOn_extChartAt_symm a).mono (interior_subset.trans inter_subset_left))
      fun _ hz ↦ (interior_subset hz).2).isOpen_inter_preimage
        isOpen_interior (chartAt H b).open_source
  have hVsub (b : M) : V b ⊆ interior (chartDomain IX (chartAt HX a) (chartAt H b) u s) :=
    interior_maximal (fun _ hz ↦ ⟨(interior_subset hz.1).1, (interior_subset hz.1).2, hz.2⟩) (hVo b)
  have hVnull (b : M) : μ (V b ∩ e.symm ⁻¹' A) = 0 := by
    apply Measure.absolutelyContinuous_isAddHaarMeasure μ volume
    have h := (ae_restrict_iff' isOpen_interior.measurableSet).1 (hA a b)
    refine measure_mono_null (t := {z | z ∈ _ → e.symm z ∉ A}ᶜ) ?_ (mem_ae_iff.1 h)
    exact fun z hz hi ↦ hi (hVsub b hz.1) hz.2
  obtain ⟨B, hB, hBcov⟩ := isOpen_iUnion_countable V hVo
  have hWnull : μ (W \ interior W) = 0 := (chartAt HX a).measure_diff_interior_extend_eq_zero hs μ
  refine measure_mono_null ?_ (measure_union_null hWnull
    ((measure_biUnion_null_iff hB).2 fun b _ ↦ hVnull b))
  rintro z ⟨x, ⟨hxA, hxe⟩, rfl⟩
  have hzx : e.symm (e x) = x := e.left_inv hxe
  have hzW : e x ∈ W := ⟨e.map_source hxe, by simpa only [mem_preimage, hzx] using hAs hxA⟩
  by_cases hzi : e x ∈ interior W
  · have hzV : e x ∈ V (u x) := ⟨hzi, by
      simpa only [mem_preimage, Function.comp_apply, hzx] using mem_chart_source H (u x)⟩
    have hmem : e x ∈ ⋃ b, V b := mem_iUnion.2 ⟨u x, hzV⟩
    obtain ⟨b, hb, hzVb⟩ := mem_iUnion₂.1 (hBcov ▸ hmem)
    have hpre : e x ∈ e.symm ⁻¹' A := by rwa [mem_preimage, hzx]
    exact Or.inr (mem_iUnion₂.2 ⟨b, hb, hzVb, hpre⟩)
  · exact Or.inl ⟨hzW, hzi⟩

omit [IsManifold IX ∞ X] in
private theorem chartField_apply_mvfderiv (hψ : ψ ∈ IsManifold.maximalAtlas I ∞ M)
    {z : ℂ} (hy : u ((φ.extend IX).symm z) ∈ ψ.source)
    (b : TangentSpace I (u ((φ.extend IX).symm z)) ≃L[ℝ] E)
    (hb : b.toContinuousLinearMap =
      mfderiv I 𝓘(ℝ, E) (ψ.extend I) (u ((φ.extend IX).symm z))) :
    let x := (φ.extend IX).symm z
    let ψE := ψ.extendTrans I (Homeomorph.refl E)
    ∀ w, b (J.tangentEndomorphism (x, u x) w) =
      J.chartField φ ψE (IX.symm z) (ψE (u x)) (b w) := by
  let x := (φ.extend IX).symm z
  let ψE := ψ.extendTrans I (Homeomorph.refl E)
  have hy' : u x ∈ ψE.source := by simpa [ψE, x] using hy
  dsimp only
  intro w
  have hψd := ((ψ.contMDiffOn_extendTrans hψ (Ψ := Homeomorph.refl E)
    contDiff_id).contMDiffAt (ψE.open_source.mem_nhds hy')).mdifferentiableAt (by simp)
  have hψs := ((ψ.contMDiffOn_extendTrans_symm hψ (Ψ := Homeomorph.refl E)
    contDiff_id).contMDiffAt (ψE.open_target.mem_nhds (ψE.map_source hy'))).mdifferentiableAt
      (by simp)
  have h := DFunLike.congr_fun
    ((J.freeze x).mfderiv_comp_toEndomorphism ψE hy' hψd hψs) w
  have hφz : φ.symm (IX.symm z) = x := rfl
  have hb' : mfderiv I 𝓘(ℝ, E) ψE (u x) = b.toContinuousLinearMap := by
    rw [show ⇑ψE = ψ.extend I from ψ.coe_extendTrans_refl I]
    exact hb.symm
  have hbAt (w : TangentSpace I (u x)) : mfderiv I 𝓘(ℝ, E) ψE (u x) w = b w :=
    DFunLike.congr_fun hb' w
  have hFreeze : (J.freeze x).toEndomorphism (u x) = J.tangentEndomorphism (x, u x) :=
    ContinuousLinearMap.ext fun v ↦ J.freeze_apply x (u x) v
  rw [hFreeze] at h
  change mfderiv I 𝓘(ℝ, E) ψE (u x) (J.tangentEndomorphism (x, u x) w) =
    (J.freeze x).chartPushforward ψE (ψE (u x)) (mfderiv I 𝓘(ℝ, E) ψE (u x) w) at h
  rw [hbAt, hbAt] at h
  rw [J.chartField_apply, hφz]
  exact h

private theorem equation_iff_chartEquation
    (hφ : φ ∈ IsManifold.maximalAtlas IX 1 X) (hψ : ψ ∈ IsManifold.maximalAtlas I ∞ M)
    {z : ℂ} (hz : z ∈ (φ.extend IX).target) (hy : u ((φ.extend IX).symm z) ∈ ψ.source)
    (hj : mfderivWithin 𝓘(ℝ, ℂ) IX (φ.extend IX).symm (range IX) z Complex.I =
      j ((φ.extend IX).symm z) (mfderivWithin 𝓘(ℝ, ℂ) IX (φ.extend IX).symm (range IX) z (1 : ℂ))) :
    let x := (φ.extend IX).symm z
    let ψE := ψ.extendTrans I (Homeomorph.refl E)
    let D := chartTangentHom IX I φ ψ u du z
    du x + (J.tangentEndomorphism (x, u x)).comp ((du x).comp (j.toEndomorphism x)) =
        (2 : ℝ) • ν.val.tangentHom (x, u x) ↔
      D 1 + J.chartField φ ψE (IX.symm z) (ψE (u x)) (D Complex.I) =
        ν.chartTermExtend φ ψE z (ψE (u x)) := by
  let x := (φ.extend IX).symm z
  let ψE := ψ.extendTrans I (Homeomorph.refl E)
  have hy' : u x ∈ ψE.source := by simpa [ψE, x] using hy
  have hψ₁ : ψ ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hψ
  obtain ⟨a, ha⟩ := isInvertible_mfderivWithin_extend_symm hφ hz
  obtain ⟨b, hb⟩ := isInvertible_mfderiv_extend hψ₁ hy
  have hJ := chartField_apply_mvfderiv (J := J) hψ hy b hb
  have hjSq : ∀ v, j.toEndomorphism x (j.toEndomorphism x v) = -v := j.apply_apply x
  have hν : ∀ v, ν.val.tangentHom (x, u x) (j.toEndomorphism x v) =
      -J.tangentEndomorphism (x, u x) (ν.val.tangentHom (x, u x) v) := ν.tangentHom_apply_j _
  have haI : a Complex.I = j.toEndomorphism x (a (1 : ℂ)) := by
    simpa only [← ha, ContinuousLinearEquiv.coe_coe] using hj
  have hbMv (w : TangentSpace I (u x)) : mvfderiv I (ψ.extend I) (u x) w = b w := by
    rw [mvfderiv_apply_eq_mfderiv_apply]
    exact DFunLike.congr_fun hb.symm w
  have hD (v : ℂ) : chartTangentHom IX I φ ψ u du z v = b (du x (a v)) := by
    rw [chartTangentHom_apply]
    change mvfderiv I (ψ.extend I) (u x) (du x
      (mfderivWithin 𝓘(ℝ, ℂ) IX (φ.extend IX).symm (range IX) z
        ((NormedSpace.fromTangentSpace z).symm v))) = _
    rw [NormedSpace.fromTangentSpace_symm_apply, hbMv]
    exact congrArg (fun w ↦ b (du x w)) (DFunLike.congr_fun ha.symm (v : ℂ))
  dsimp only
  change _ ↔ chartTangentHom IX I φ ψ u du z 1 +
    J.chartField φ ψE (IX.symm z) (ψE (u x)) (chartTangentHom IX I φ ψ u du z Complex.I) =
      ν.chartTermExtend φ ψE z (ψE (u x))
  have hTerm : ν.chartTermExtend φ ψE z (ψE (u x)) =
      (2 : ℝ) • b (ν.val.tangentHom (x, u x) (a (1 : ℂ))) := by
    rw [ν.chartTermExtend_apply, ψE.left_inv hy']
    have hψE : ⇑ψE = ψ.extend I := ψ.coe_extendTrans_refl I
    rw [hψE, hbMv]
    exact congrArg (fun w ↦ (2 : ℝ) • b (ν.val.tangentHom (x, u x) w))
      (DFunLike.congr_fun ha.symm (1 : ℂ))
  rw [hD, hD, hTerm]
  exact equation_iff_eval_frame a b (j.toEndomorphism x) (J.tangentEndomorphism (x, u x))
    _ (du x) (ν.val.tangentHom (x, u x)) hjSq (J.tangentEndomorphism_apply_apply _) hν haI hJ

private theorem weakEquation_chart {G : StructureGroupoid HX} {p : ENNReal}
    (h : IsWeakPseudoholomorphicOnGroupoid G ν p u s)
    (hφ : φ ∈ G.maximalAtlas X) (hφ₁ : φ ∈ IsManifold.maximalAtlas IX 1 X)
    (hψ : ψ ∈ IsManifold.maximalAtlas I ∞ M)
    (hj : ∀ z ∈ interior (φ.extend IX).target,
      mfderivWithin 𝓘(ℝ, ℂ) IX (φ.extend IX).symm (range IX) z Complex.I =
        j ((φ.extend IX).symm z)
          (mfderivWithin 𝓘(ℝ, ℂ) IX (φ.extend IX).symm (range IX) z (1 : ℂ))) :
    IsWeakCauchyRiemannOn p (chartDomain IX φ ψ u s)
      (J.chartField φ (ψ.extendTrans I (Homeomorph.refl E)) ∘ IX.symm)
      (ν.chartTermExtend φ (ψ.extendTrans I (Homeomorph.refl E)))
      (ψ.extendTrans I (Homeomorph.refl E) ∘ u ∘ (φ.extend IX).symm) := by
  obtain ⟨hu, du, hdu, heq⟩ := h
  rw [ψ.coe_extendTrans_refl]
  apply isWeakCauchyRiemannOn_iff_forall_hasWeakFDerivOn.2
  refine ⟨φ.continuousOn_extend_comp_symm ψ hu.continuousOn Subset.rfl,
    hu.memWkpLoc_chart hφ hψ, fun D hD ↦ ?_⟩
  have ha := ae_chart_compl_of_isNullSet (ψ := ψ) (u := u) (s := s) heq hφ₁
  have hD' : ∀ᵐ z ∂volume.restrict (interior (chartDomain IX φ ψ u s)),
      D z = chartTangentHom IX I φ ψ u du z := hD.ae_eq (hdu.hasWeakFDerivOn_chart hφ hψ)
  rw [ae_restrict_iff' isOpen_interior.measurableSet] at ha hD' ⊢
  filter_upwards [ha, hD'] with z hzEq hzD hz
  have hp := interior_subset hz
  have htz : z ∈ interior (φ.extend IX).target := (interior_mono inter_subset_left) hz
  rw [hzD hz]
  have hchart := (equation_iff_chartEquation (du := du) (ν := ν) hφ₁ hψ hp.1 hp.2.2
    (hj z htz)).1 (not_not.1 fun hne ↦ hzEq hz ⟨hp.2.1, hne⟩)
  simpa only [ψ.coe_extendTrans_refl, Function.comp_apply] using hchart

/-- For a fixed groupoid, if inverse charts intertwine `i` with the source structure in their
interiors, the intrinsic equation is equivalent to the planar weak equations in those charts.
The local Sobolev condition is measured on their full overlaps, including the boundary. -/
theorem isWeakPseudoholomorphicOnGroupoid_iff_chartEquation {G : StructureGroupoid HX}
    [HasGroupoid X G] [LindelofSpace X] {p : ENNReal} (hs : IsOpen s)
    (hG : G.maximalAtlas X ⊆ IsManifold.maximalAtlas IX 1 X)
    (hj : ∀ φ ∈ G.maximalAtlas X, ∀ z ∈ interior (φ.extend IX).target,
      mfderivWithin 𝓘(ℝ, ℂ) IX (φ.extend IX).symm (range IX) z Complex.I =
        j ((φ.extend IX).symm z)
          (mfderivWithin 𝓘(ℝ, ℂ) IX (φ.extend IX).symm (range IX) z (1 : ℂ))) :
    IsWeakPseudoholomorphicOnGroupoid G ν p u s ↔
      MemWkpLocMapOnGroupoid G IX I p 1 u s ∧
        ∀ φ ∈ G.maximalAtlas X, ∀ ψ ∈ IsManifold.maximalAtlas I ∞ M,
          IsWeakCauchyRiemannOn p
            ((φ.extend IX).target ∩ (φ.extend IX).symm ⁻¹' (s ∩ u ⁻¹' ψ.source))
            (J.chartField φ (ψ.extendTrans I (Homeomorph.refl E)) ∘ IX.symm)
            (ν.chartTermExtend φ (ψ.extendTrans I (Homeomorph.refl E)))
            (ψ.extendTrans I (Homeomorph.refl E) ∘ u ∘ (φ.extend IX).symm) := by
  refine ⟨fun h ↦ ⟨h.1, fun φ hφ ψ hψ ↦ weakEquation_chart h hφ (hG hφ) hψ (hj φ hφ)⟩,
    fun ⟨hu, heq⟩ ↦ ?_⟩
  obtain ⟨du, hdu⟩ := hu.exists_hasWeakMFDerivOnGroupoid hG hs
  refine ⟨hu, du, hdu, ?_⟩
  refine isNullSet_of_ae_chart_compl (H := H) (fun _ hx ↦ hx.1) hs hu.continuousOn ?_
  intro a b
  let φ := chartAt HX a
  let ψ := chartAt H b
  have hφ : φ ∈ G.maximalAtlas X := StructureGroupoid.chart_mem_maximalAtlas G a
  have hψ : ψ ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas b
  have h := heq φ hφ ψ hψ
  rw [ψ.coe_extendTrans_refl] at h
  have hae := h.ae_eq_of_hasWeakFDerivOn (hdu.hasWeakFDerivOn_chart hφ hψ)
  rw [ae_restrict_iff' isOpen_interior.measurableSet] at hae ⊢
  filter_upwards [hae] with z hzEq hz hbad
  have hp : z ∈ chartDomain IX φ ψ u s := interior_subset hz
  have htz : z ∈ interior (φ.extend IX).target := (interior_mono inter_subset_left) hz
  apply hbad.2
  apply (equation_iff_chartEquation (du := du) (ν := ν) (hG hφ) hψ hp.1 hp.2.2 (hj φ hφ z htz)).2
  simpa only [ψ.coe_extendTrans_refl, Function.comp_apply] using hzEq hz

end Charts

end TauCeti
