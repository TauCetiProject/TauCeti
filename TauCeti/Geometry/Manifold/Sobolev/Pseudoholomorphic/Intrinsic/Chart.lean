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
  have hFrame : P = Q ↔ P (a 1) = Q (a 1) :=
    ⟨fun h ↦ DFunLike.congr_fun h _, fun h ↦ ContinuousLinearMap.coe_inj.1 <|
      LinearMap.eq_of_apply_eq_of_anticommute a.toLinearEquiv.toLinearMap a.surjective
        j.toLinearMap J.toLinearMap ha hP hQ h⟩
  exact hFrame.trans h₁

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
  have hy' : u x ∈ ψE.source := by simpa [ψE, x] using hy
  have hψ₁ : ψ ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hψ
  obtain ⟨a, ha⟩ := isInvertible_mfderivWithin_extend_symm hφ hz
  obtain ⟨b, hb⟩ := isInvertible_mfderiv_extend hψ₁ hy
  have hjSq : ∀ v, j.toEndomorphism x (j.toEndomorphism x v) = -v := j.apply_apply x
  have hν : ∀ v, ν.val.tangentHom (x, u x) (j.toEndomorphism x v) =
      -J.tangentEndomorphism (x, u x) (ν.val.tangentHom (x, u x) v) := ν.tangentHom_apply_j _
  have haI : a Complex.I = j.toEndomorphism x (a (1 : ℂ)) := by
    simpa only [← ha, ContinuousLinearEquiv.coe_coe] using hj
  have hbMv (w : TangentSpace I (u x)) : mvfderiv I (ψ.extend I) (u x) w = b w := by
    rw [mvfderiv_apply_eq_mfderiv_apply]
    exact DFunLike.congr_fun hb.symm w
  have haAt (v : ℂ) :
      mfderivWithin 𝓘(ℝ, ℂ) IX (φ.extend IX).symm (range IX) z v = a v :=
    DFunLike.congr_fun ha.symm v
  have hD (v : ℂ) : chartTangentHom IX I φ ψ u du z v = b (du x (a v)) := by
    rw [chartTangentHom_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      NormedSpace.fromTangentSpace_symm_apply]
    rw [hbMv]
    exact congrArg (fun w ↦ b (du x w)) (haAt v)
  have hψE : ⇑ψE = ψ.extend I := ψ.coe_extendTrans_refl I
  have hbAt (w : TangentSpace I (u x)) : mvfderiv I ψE (u x) w = b w := by
    rw [hψE, hbMv]
  have hψd := ((ψ.contMDiffOn_extendTrans hψ (Ψ := Homeomorph.refl E)
    contDiff_id).contMDiffAt (ψE.open_source.mem_nhds hy')).mdifferentiableAt (by simp)
  have hψs := ((ψ.contMDiffOn_extendTrans_symm hψ (Ψ := Homeomorph.refl E)
    contDiff_id).contMDiffAt (ψE.open_target.mem_nhds (ψE.map_source hy'))).mdifferentiableAt
      (by simp)
  have hJ (w : TangentSpace I (u x)) :
      (b (J.tangentEndomorphism (x, u x) w) : E) =
        J.chartField φ ψE (IX.symm z) (ψE (u x)) (b w) := by
    -- The extended source chart applies the inverse model map before the inverse chart.
    have hx : φ.symm (IX.symm z) = x := (congrFun (φ.extend_coe_symm (I := IX)) z).symm
    have h := (J.chartField_apply_mvfderiv φ ψE (IX.symm z) hy' hψd hψs w).symm
    rw [hbAt, hbAt, hx] at h
    exact h
  have hTerm : ν.chartTermExtend φ ψE z (ψE (u x)) =
      (2 : ℝ) • b (ν.val.tangentHom (x, u x) (a (1 : ℂ))) := by
    rw [ν.chartTermExtend_apply, ψE.left_inv hy']
    rw [hψE, hbMv]
    exact congrArg (fun w ↦ (2 : ℝ) • b (ν.val.tangentHom (x, u x) w)) (haAt 1)
  dsimp only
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
  obtain ⟨hu, du, hdu, heq⟩ := isWeakPseudoholomorphicOnGroupoid_iff.1 h
  rw [ψ.coe_extendTrans_refl]
  apply isWeakCauchyRiemannOn_iff_forall_hasWeakFDerivOn.2
  refine ⟨φ.continuousOn_extend_comp_symm ψ hu.continuousOn Subset.rfl,
    hu.memWkpLoc_chart hφ hψ, fun D hD ↦ ?_⟩
  have ha := (isCauchyRiemannEquationAEOn_iff.1 heq).ae_extend_symm_notMem hφ₁ volume
  have hD' : ∀ᵐ z ∂volume.restrict (interior (chartDomain IX φ ψ u s)),
      D z = chartTangentHom IX I φ ψ u du z := hD.ae_eq (hdu.hasWeakFDerivOn_chart hφ hψ)
  rw [ae_restrict_iff' isOpen_interior.measurableSet] at hD' ⊢
  filter_upwards [ha, hD'] with z hzEq hzD hz
  have hp := interior_subset hz
  have htz : z ∈ interior (φ.extend IX).target := (interior_mono inter_subset_left) hz
  rw [hzD hz]
  have hchart := (equation_iff_chartEquation (du := du) (ν := ν) hφ₁ hψ hp.1 hp.2.2
    (hj z htz)).1 (not_not.1 fun hne ↦ hzEq hp.1 ⟨hp.2.1, hne⟩)
  simpa only [ψ.coe_extendTrans_refl, Function.comp_apply] using hchart

/-- For a fixed groupoid, if inverse charts intertwine `i` with the source structure in their
interiors, the intrinsic equation is equivalent to the planar weak equations in those charts.
The local Sobolev condition is measured on their full overlaps, including the boundary. -/
theorem isWeakPseudoholomorphicOnGroupoid_iff_memWkpLocMapOnGroupoid_isWeakCauchyRiemannOn
    {G : StructureGroupoid HX}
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
  refine ⟨fun h ↦ ⟨h.memWkpLocMapOnGroupoid, fun φ hφ ψ hψ ↦
    weakEquation_chart h hφ (hG hφ) hψ (hj φ hφ)⟩,
    fun ⟨hu, heq⟩ ↦ ?_⟩
  obtain ⟨du, hdu⟩ := hu.exists_hasWeakMFDerivOnGroupoid hG hs
  refine IsWeakPseudoholomorphicOnGroupoid.intro hu hdu (isCauchyRiemannEquationAEOn_iff.2 ?_)
  refine isNullSet_of_forall_ae_extChartAt_symm_notMem (H := H) (fun _ hx ↦ hx.1) hs
    hu.continuousOn ?_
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
