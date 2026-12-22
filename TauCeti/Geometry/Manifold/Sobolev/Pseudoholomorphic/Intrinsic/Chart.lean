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
import TauCeti.Geometry.Manifold.Measure.Atlas
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family.Chart
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Chart expressions of the intrinsic weak pseudoholomorphic equation

The intrinsic equation on a fixed real surface atlas is the existing planar weak equation
when the source charts are isothermal. Testing the tangent map at the first coordinate vector
suffices because both sides are complex-antilinear. The chart-null condition sees the
interior of a bordered chart, and the Sobolev condition retains the bounds up to its boundary.

## Main result

* `TauCeti.isWeakPseudoholomorphicOnGroupoid_iff_memWkpLocMapOnGroupoid_isWeakCauchyRiemannOn`:
  comparison with planar weak Cauchy–Riemann equations in isothermal charts.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 and Appendix B.
-/

public section

open Bundle Complex ContinuousLinearMap Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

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

omit [IsManifold IX ∞ X] in
/-- The target structure read in the extended chart of `ψ`: the chart derivative intertwines
`J.tangentEndomorphism` with `J.chartField`. -/
private theorem chartField_extendTrans_apply (hψ : ψ ∈ IsManifold.maximalAtlas I ∞ M) (z : HX)
    {y : M} (hy : y ∈ ψ.source) (w : TangentSpace I y) :
    mvfderiv I (ψ.extend I) y (J.tangentEndomorphism (φ.symm z, y) w) =
      J.chartField φ (ψ.extendTrans I (Homeomorph.refl E)) z
        (ψ.extendTrans I (Homeomorph.refl E) y) (mvfderiv I (ψ.extend I) y w) := by
  let ψE := ψ.extendTrans I (Homeomorph.refl E)
  have hy' : y ∈ ψE.source := by simpa [ψE] using hy
  have hψd := ((ψ.contMDiffOn_extendTrans hψ (Ψ := Homeomorph.refl E)
    contDiff_id.contDiffOn).contMDiffAt (ψE.open_source.mem_nhds hy')).mdifferentiableAt (by simp)
  have hψs := ((ψ.contMDiffOn_extendTrans_symm hψ (Ψ := Homeomorph.refl E)
    contDiff_id.contDiffOn).contMDiffAt
      (ψE.open_target.mem_nhds (ψE.map_source hy'))).mdifferentiableAt (by simp)
  have hm : mvfderiv I ψE y = mvfderiv I (ψ.extend I) y := by rw [ψ.coe_extendTrans_refl I]
  have h := (J.chartField_apply_mvfderiv φ ψE z hy' hψd hψs w).symm
  rwa [hm] at h

/-- The inhomogeneous term read in the extended chart of `ψ` is twice the chart derivative of
`ν` applied to the source chart's first frame vector. -/
private theorem chartTermExtend_extendTrans_apply (z : ℂ) {y : M} (hy : y ∈ ψ.source) :
    ν.chartTermExtend φ (ψ.extendTrans I (Homeomorph.refl E)) z
        (ψ.extendTrans I (Homeomorph.refl E) y) =
      (2 : ℝ) • mvfderiv I (ψ.extend I) y (ν.val.tangentHom ((φ.extend IX).symm z, y)
        (mfderivWithin 𝓘(ℝ, ℂ) IX (φ.extend IX).symm (range IX) z (1 : ℂ))) := by
  have hy' : y ∈ (ψ.extendTrans I (Homeomorph.refl E)).source := by simpa using hy
  rw [ν.chartTermExtend_apply, (ψ.extendTrans I (Homeomorph.refl E)).left_inv hy',
    ψ.coe_extendTrans_refl I]

/-- The intrinsic equation at a point is the chart equation there. Both are read through the
invertible chart derivatives `a` (source) and `b` (target), which turn the tangent map, the
target structure and the inhomogeneous term into their chart readings (`hD`, `hJ`, `hTerm`); the
two complex-antilinear identities then agree once they agree at the first frame vector. -/
private theorem equation_iff_chartEquation
    (hφ : φ ∈ IsManifold.maximalAtlas IX 1 X) (hψ : ψ ∈ IsManifold.maximalAtlas I ∞ M)
    {z : ℂ} (hz : z ∈ (φ.extend IX).target) (hy : u ((φ.extend IX).symm z) ∈ ψ.source)
    (hj : mfderivWithin 𝓘(ℝ, ℂ) IX (φ.extend IX).symm (range IX) z Complex.I =
      j ((φ.extend IX).symm z) (mfderivWithin 𝓘(ℝ, ℂ) IX (φ.extend IX).symm (range IX) z (1 : ℂ))) :
    let x := (φ.extend IX).symm z
    let ψE := ψ.extendTrans I (Homeomorph.refl E)
    du x + (J.tangentEndomorphism (x, u x)).comp ((du x).comp (j.toEndomorphism x)) =
        (2 : ℝ) • ν.val.tangentHom (x, u x) ↔
      chartTangentHom IX I φ ψ u du z 1 +
        J.chartField φ ψE (IX.symm z) (ψE (u x)) (chartTangentHom IX I φ ψ u du z Complex.I) =
        ν.chartTermExtend φ ψE z (ψE (u x)) := by
  let x := (φ.extend IX).symm z
  let ψE := ψ.extendTrans I (Homeomorph.refl E)
  have hψ₁ : ψ ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hψ
  obtain ⟨a, ha⟩ := isInvertible_mfderivWithin_extend_symm hφ hz
  obtain ⟨b, hb⟩ := isInvertible_mfderiv_extend hψ₁ hy
  have haI : a Complex.I = j.toEndomorphism x (a (1 : ℂ)) := by
    simpa only [← ha, ContinuousLinearEquiv.coe_coe] using hj
  have hbMv (w : TangentSpace I (u x)) : mvfderiv I (ψ.extend I) (u x) w = b w := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
    exact DFunLike.congr_fun hb.symm w
  have hD (v : ℂ) : chartTangentHom IX I φ ψ u du z v = b (du x (a v)) := by
    rw [chartTangentHom_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      NormedSpace.fromTangentSpace_symm_apply]
    rw [hbMv]
    exact congrArg (fun w ↦ b (du x w)) (DFunLike.congr_fun ha.symm v)
  have hJ (w : TangentSpace I (u x)) :
      (b (J.tangentEndomorphism (x, u x) w) : E) =
        J.chartField φ ψE (IX.symm z) (ψE (u x)) (b w) := by
    -- The extended source chart applies the inverse model map before the inverse chart.
    have hx : φ.symm (IX.symm z) = x := (congrFun (φ.extend_coe_symm (I := IX)) z).symm
    have h := chartField_extendTrans_apply (J := J) (φ := φ) hψ (IX.symm z) hy w
    rwa [hbMv, hbMv, hx] at h
  have hTerm : ν.chartTermExtend φ ψE z (ψE (u x)) =
      (2 : ℝ) • b (ν.val.tangentHom (x, u x) (a (1 : ℂ))) := by
    rw [chartTermExtend_extendTrans_apply (ν := ν) (φ := φ) z hy, hbMv]
    exact congrArg (fun w ↦ (2 : ℝ) • b (ν.val.tangentHom (x, u x) w))
      (DFunLike.congr_fun ha.symm (1 : ℂ))
  dsimp only
  rw [hD, hD, hTerm, ← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_smul]
  exact LinearMap.add_comp_comp_eq_smul_iff_apply_one a.toLinearEquiv.toLinearMap a.surjective
    b.toLinearEquiv.toLinearMap b.injective (j.toEndomorphism x).toLinearMap
    (J.tangentEndomorphism (x, u x)).toLinearMap _ (du x).toLinearMap
    (ν.val.tangentHom (x, u x)).toLinearMap (j.apply_apply x) (J.tangentEndomorphism_apply_apply _)
    (ν.tangentHom_apply_j _) haI hJ

private theorem weakEquation_chart {G : StructureGroupoid HX} {p : ENNReal}
    (h : IsWeakPseudoholomorphicOnGroupoid G ν p u s)
    (hφ : φ ∈ G.maximalAtlas X) (hφ₁ : φ ∈ IsManifold.maximalAtlas IX 1 X)
    (hψ : ψ ∈ IsManifold.maximalAtlas I ∞ M)
    (hj : ∀ z ∈ interior (φ.extend IX).target,
      mfderivWithin 𝓘(ℝ, ℂ) IX (φ.extend IX).symm (range IX) z Complex.I =
        j ((φ.extend IX).symm z)
          (mfderivWithin 𝓘(ℝ, ℂ) IX (φ.extend IX).symm (range IX) z (1 : ℂ))) :
    IsWeakCauchyRiemannOn p
      ((φ.extend IX).target ∩ (φ.extend IX).symm ⁻¹' (s ∩ u ⁻¹' ψ.source))
      (J.chartField φ (ψ.extendTrans I (Homeomorph.refl E)) ∘ IX.symm)
      (ν.chartTermExtend φ (ψ.extendTrans I (Homeomorph.refl E)))
      (ψ.extendTrans I (Homeomorph.refl E) ∘ u ∘ (φ.extend IX).symm) := by
  obtain ⟨hu, du, hdu, heq⟩ := isWeakPseudoholomorphicOnGroupoid_iff.1 h
  rw [ψ.coe_extendTrans_refl]
  apply isWeakCauchyRiemannOn_iff_forall_hasWeakFDerivOn.2
  refine ⟨hu.continuousOn.extend_comp_extend_symm φ ψ,
    hu.memWkpLoc_chart hφ hψ, fun D hD ↦ ?_⟩
  have ha := Manifold.ae_extend_of_ae (isCauchyRiemannEquationAEOn_iff.1 heq).compl_mem_ae hφ₁
    volume
  have hD' : ∀ᵐ z ∂volume.restrict
      (interior ((φ.extend IX).target ∩ (φ.extend IX).symm ⁻¹' (s ∩ u ⁻¹' ψ.source))),
      D z = chartTangentHom IX I φ ψ u du z := hD.ae_eq (hdu.hasWeakFDerivOn_chart hφ hψ)
  rw [ae_restrict_iff' isOpen_interior.measurableSet] at hD' ⊢
  filter_upwards [ha, hD'] with z hzEq hzD hz
  have hp := interior_subset hz
  have htz : z ∈ interior (φ.extend IX).target := (interior_mono inter_subset_left) hz
  rw [hzD hz]
  have hchart := (equation_iff_chartEquation (du := du) (ν := ν) hφ₁ hψ hp.1 hp.2.2
    (hj z htz)).1 (not_not.1 fun hne ↦ hzEq hp.1 ⟨hp.2.1, hne⟩)
  simpa only [ψ.coe_extendTrans_refl, Function.comp_apply] using hchart

/-- For a fixed groupoid, if in the interior of each chart target the derivative of the inverse
chart sends multiplication by `Complex.I` to the source structure `j`, the intrinsic equation is
equivalent to the planar weak equations in those charts.
The local Sobolev condition is measured on their full overlaps, including the boundary. -/
theorem isWeakPseudoholomorphicOnGroupoid_iff_memWkpLocMapOnGroupoid_isWeakCauchyRiemannOn
    {G : StructureGroupoid HX}
    [HasGroupoid X G] {p : ENNReal} (hs : IsOpen s)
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
  refine ⟨fun h ↦ ⟨h.memWkpLocMapOnGroupoid, fun φ hφ ψ hψ ↦
    weakEquation_chart h hφ (hG hφ) hψ (hj φ hφ)⟩,
    fun ⟨hu, heq⟩ ↦ ?_⟩
  obtain ⟨du, hdu⟩ := hu.exists_hasWeakMFDerivOnGroupoid hG hs
  refine IsWeakPseudoholomorphicOnGroupoid.intro hu hdu (isCauchyRiemannEquationAEOn_iff.2 ?_)
  refine isNullSet_of_forall_ae_extChartAt_symm_notMem (H' := H) (fun _ hx ↦ hx.1) hs
    hu.continuousOn volume ?_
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
  have hp := interior_subset hz
  have htz : z ∈ interior (φ.extend IX).target := (interior_mono inter_subset_left) hz
  apply hbad.2
  apply (equation_iff_chartEquation (du := du) (ν := ν) (hG hφ) hψ hp.1 hp.2.2 (hj φ hφ z htz)).2
  simpa only [ψ.coe_extendTrans_refl, Function.comp_apply] using hzEq hz

end Charts

end TauCeti
