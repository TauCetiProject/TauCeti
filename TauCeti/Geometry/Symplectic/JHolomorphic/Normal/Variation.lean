/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Operator
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann

/-!
# Variations through pseudoholomorphic maps lie in the kernel of the normal operator

Let `f : M → X` be a `C²` embedding, pseudoholomorphic for almost complex structures `j` on `M`
and `J` on `X`, and let `F t`, `t ∈ ℝ`, be a family of maps `M → X`, jointly `C²` in `(t, y)`,
with `F 0 = f` and each `F t` pseudoholomorphic at `x`. The variation `∂ₜ F t y` at `t = 0` is a
vector field along `f`; its class in the normal bundle `N_y = T_{f y} X ⧸ range (df_y)` is the
normal variation of the family. This file proves that the normal Cauchy–Riemann operator of `f`
(`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`) vanishes at `x` on the normal variation
(`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator_eq_zero_of_variation`). So the
infinitesimal deformations of `f` through pseudoholomorphic maps, read in the normal bundle, are
solutions of `D_N ν = 0`: for a family of embedded curves, their normal variations are elements of
the kernel of the normal operator. The target `J` need not be integrable, and the family need not
consist of embeddings or of reparametrizations of `f`.

**The proof.** In the charts at `x` and at `f x` the maps of the family read as a jointly `C²`
family `u t` of maps between normed spaces, and every `u t` solves the Cauchy–Riemann equation
`du ∘ j_x - J'(u) ∘ du = 0` at the chart centre, the source structure being read at its value
`j_x` there. Differentiating this identity in `t`, the linearization of the Cauchy–Riemann defect
at `u 0` vanishes in the direction `ξ = ∂ₜ u` of the family
(`TauCeti.cauchyRiemannLinearization_eq_zero_of_eventually_cauchyRiemannOperator_eq_zero`). In the
tangent trivialization at `f x` the field `ξ` lifts the normal variation, and the normal class of
the linearization does not depend on the lift
(`TauCeti.SmoothEmbedding.normalClass_cauchyRiemannLinearization_eq_of_lift`), so the normal
operator vanishes.

## Main results

* `TauCeti.SmoothEmbedding.normalCauchyRiemannOperator_eq_zero_of_variation`: the normal
  Cauchy–Riemann operator of a pseudoholomorphic embedding vanishes on the normal variation of a
  family of maps pseudoholomorphic at the point.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 3.1 (the linearized operator as the derivative of
  the Cauchy–Riemann section, and the normal bundle of an embedded curve).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893 (the normal operator of an embedded curve and its
  kernel).
-/

public section

noncomputable section

open Bundle Set Module Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothEmbedding

variable {E V P G H H' M X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V H'} [I.Boundaryless] [I'.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X] {n : ℕ∞ω}
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]
  {f : SmoothEmbedding I I' n M X} {hn : n ≠ 0}
  {j : SmoothAlmostComplexStructure I M} {J : SmoothAlmostComplexStructure I' X}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [I.Boundaryless] [I'.Boundaryless]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)] in
/-- Near `x`, the variation `∂ₜ F t y` at `t = 0` of a family `F` with `F 0 = g`, jointly `C²` at
`(0, x)`, is the tangent vector at `g y` whose coordinates in the tangent trivialization at `g x`
are the `t`-derivative of the family read in the chart at `g x`. -/
private theorem eventually_trivializationAt_symm_fderiv_eq_mfderiv {F : ℝ → M → X} {g : M → X}
    (hg : F 0 = g) {x : M}
    (hF : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 2 (Function.uncurry F) (0, x)) :
    ∀ᶠ y in 𝓝 x, (trivializationAt V (TangentSpace I') (g x)).symm (g y)
      (fderiv ℝ (fun t ↦ extChartAt I' (g x) (F t y)) 0 1) =
      mfderiv 𝓘(ℝ, ℝ) I' (fun t ↦ F t y) 0 (1 : ℝ) := by
  have hFy : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 2 (Function.uncurry F) (0, y) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hF)
  have hgc : ContinuousAt g x := by
    rw [← hg]
    exact ContinuousAt.comp (g := Function.uncurry F) (f := fun y : M ↦ ((0 : ℝ), y))
      hF.continuousAt (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [hFy, hgc.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I') (g x))]
    with y hy hys
  have hγ : ContinuousAt (fun t ↦ F t y) 0 :=
    ContinuousAt.comp (g := Function.uncurry F) (f := fun t : ℝ ↦ (t, y)) hy.continuousAt
      (continuous_id.prodMk continuous_const).continuousAt
  exact hγ.trivializationAt_symm_fderiv_extChartAt_comp_apply (congrFun hg y) hys (1 : ℝ)

/-- **Variations through pseudoholomorphic maps lie in the kernel of the normal operator.** Let
`f` be a `C²` embedding, pseudoholomorphic near `x`, and let `F t` be maps `M → X` with
`F 0 = f`, jointly `C²` in `(t, y)` at `(0, x)`, and pseudoholomorphic at `x` for `t` near `0`.
If a section `ν` of the complex normal bundle, differentiable at `x`, is near `x` the normal class
of the variation `∂ₜ F t y` at `t = 0`, then the normal Cauchy–Riemann operator of `f` vanishes on
`ν` at `x`. -/
theorem normalCauchyRiemannOperator_eq_zero_of_variation (h2 : 2 ≤ n)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    {x : M} (hf : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j J f y)
    {F : ℝ → M → X} (hF₀ : F 0 = f)
    (hF : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 2 (Function.uncurry F) (0, x))
    (hFhol : ∀ᶠ t in 𝓝 0, IsPseudoholomorphicAt j J (F t) x)
    {ν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (f.normalComplexStructure hn J hdim hJ).Fiber x}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ν y)) x)
    (hνF : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ∀ᶠ y in 𝓝 x, (f.normalComplexStructure hn J hdim hJ).fiberEquiv y (ν y) =
        f.isImmersion.normalClass y hn (mfderiv 𝓘(ℝ, ℝ) I' (fun t ↦ F t y) 0 (1 : ℝ))) :
    f.normalCauchyRiemannOperator P hn j J hdim hJ ν x = 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  set φ := extChartAt I x
  set c := φ x
  set ψ := extChartAt I' (f x)
  -- The family read in the charts at `x` and at `f x` is jointly `C²`.
  set u : ℝ → E → V := fun t z ↦ ψ (F t (φ.symm z)) with hu_def
  have hu : ContDiffAt ℝ 2 (Function.uncurry u) (0, c) := by
    have h := hF.contDiffAt_extChartAt_comp_prod_extChartAt_symm
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
      id_eq, Function.uncurry_apply_pair, congrFun hF₀ x] at h
    exact h
  have hu₀ : u 0 = writtenInExtChartAt I I' x f := by
    funext z
    simp [hu_def, writtenInExtChartAt, hF₀, φ, ψ]
  -- Every map of the family solves the Cauchy–Riemann equation at the chart centre, so the
  -- linearization vanishes in the direction of the variation `ξ = ∂ₜ u`.
  have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), F t x ∈ ψ.source :=
    (ContinuousAt.comp (g := Function.uncurry F) (f := fun t : ℝ ↦ (t, x)) hF.continuousAt
      (continuous_id.prodMk continuous_const).continuousAt).preimage_mem_nhds
      (by simpa only [Function.comp_apply, Function.uncurry_apply_pair, congrFun hF₀ x] using
        extChartAt_source_mem_nhds (I := I') (f x))
  have hhol : ∀ᶠ t in 𝓝 (0 : ℝ),
      cauchyRiemannOperator (j.inChart x c) (J.inChart (f x)) (u t) c = 0 := by
    filter_upwards [hFhol, hsrc] with t ht hts
    exact IsPseudoholomorphicAt.cauchyRiemannOperator_extChartAt_comp_eq_zero_of_mem (x := x)
      (f x) (mem_extChartAt_target x) (by rwa [extChartAt_to_inv x])
      (by rwa [extChartAt_to_inv x])
  have hJd : DifferentiableAt ℝ (J.inChart (f x)) (u 0 c) := by
    rw [hu₀, writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)]
    exact ((J.contDiffOn_inChart (f x)).contDiffAt
      (extChartAt_target_mem_nhds (f x))).differentiableAt (by simp)
  have hL := cauchyRiemannLinearization_eq_zero_of_eventually_cauchyRiemannOperator_eq_zero
    (j.inChart x c) (J.inChart (f x)) u 0 c hu hJd hhol 1
  -- The variation `ξ` lifts `ν` in the tangent trivialization at `f x`, so the normal class of the
  -- chart linearization of `ν` vanishes.
  have hlift : ∀ᶠ z in 𝓝 c, f.isImmersion.normalClass (φ.symm z) hn
      ((trivializationAt V (TangentSpace I') (f x)).symm (f (φ.symm z))
        (fderiv ℝ (fun t ↦ u t z) 0 1)) =
      (f.normalComplexStructure hn J hdim hJ).fiberEquiv (φ.symm z) (ν (φ.symm z)) := by
    filter_upwards [extChartAt_preimage_mem_nhds hνF, extChartAt_preimage_mem_nhds
      (eventually_trivializationAt_symm_fderiv_eq_mfderiv hF₀ hF)] with z hzν hzv
    rw [hzν]
    exact congrArg _ hzv
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hN := normalClass_cauchyRiemannLinearization_eq_of_lift h2 hdim hf
    (mdifferentiableAt_section_fiberEquiv h2 hdim hJ hν)
    (hasFDerivAt_parameterFDeriv_apply (F := fun w ↦ u w.1 w.2) hu 1).differentiableAt hlift v
  rw [← hu₀, hL] at hN
  have h0 : f.isImmersion.normalClass x hn (f.normalChartLinearization hn j J
      (fun y ↦ (f.normalComplexStructure hn J hdim hJ).fiberEquiv y (ν y)) x v) = 0 :=
    hN.symm.trans ((congrArg _ (zero_apply v)).trans (map_zero _))
  rw [zero_apply]
  apply ((f.normalComplexStructure hn J hdim hJ).fiberEquiv x).injective
  rw [fiberEquiv_normalCauchyRiemannOperator_apply, h0, map_zero, smul_zero, map_zero]

end TauCeti.SmoothEmbedding
