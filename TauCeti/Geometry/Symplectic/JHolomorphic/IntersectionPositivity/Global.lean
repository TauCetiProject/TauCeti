/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IntersectionIndex
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Homological
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.IntersectionNumber
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Support
import TauCeti.Analysis.Calculus.FDeriv.PullbackEnd
import TauCeti.Geometry.Manifold.MFDeriv.ModelProd
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import TauCeti.Geometry.Symplectic.JHolomorphic.IntersectionPositivity.CriticalBranch
import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.EulerClass
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.LocalIndex
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity

/-!
# Positivity of intersections of pseudoholomorphic curves, singular curves included

Let `X` be a four-manifold with a smooth almost complex structure `J`, not necessarily integrable
or tamed, oriented by `J`. Let `f : S₁ → X` and `g : S₂ → X` be `J`-holomorphic maps from Riemann
surfaces. This file proves that the intersection index of `f` and `g`
(`TauCeti.HomologicalOrientation.intersectionIndex`) at an isolated solution `(a, b)` of
`f(a) = g(b)` is positive. No immersion hypothesis is made: `f` may be critical at `a` and `g` at
`b`, and either may be multiply covered. With `g = f` and `a ≠ b` this applies to the double points
of one curve.

For compact `S₁` and `S₂` and finitely many coincidences, the homological intersection number
`f_*[S₁] · g_*[S₂]` is the sum of the intersection indices. It is therefore at least the number of
coincident pairs, and it vanishes only for disjoint curves.

When one of the curves is embedded, the first statement also follows from a tube around that curve
(`ncard_preimage_range_le_intersectionForm_mapFundamentalClass` in the namespace
`TauCeti.EmbeddedPseudoholomorphicCurve`). A curve with critical points has no
such tube, and the argument here is local at each coincidence.

## Proof

In charts of the Riemann surfaces at `a` and `b`, a chart of `X` at `f(a)` and a complex frame of
the tangent space there, the two curves become discs in `ℂ²` that are holomorphic for a structure
equal to `i` at the intersection point. All these coordinates are compatible with the complex
orientations, so the intersection index is the local index of the difference of the two discs,
which is positive by `TauCeti.localIndex_pos_of_eventually_eq_sub_of_cauchyRiemann`.

## Main results

* `TauCeti.intersectionIndex_pos_of_isPseudoholomorphic`: the intersection index at an isolated
  coincidence is positive.
* `TauCeti.intersectionIndex_pos_iff_of_isPseudoholomorphic`,
  `TauCeti.intersectionIndex_nonneg_of_isPseudoholomorphic`: it is nonnegative at every pair of
  points, and positive exactly at the isolated coincidences.
* `TauCeti.ncard_le_intersectionForm_mapFundamentalClass_of_isPseudoholomorphic`: closed curves
  with finitely many coincidences have at most `f_*[S₁] · g_*[S₂]` of them.
* `TauCeti.intersectionForm_mapFundamentalClass_eq_zero_iff_of_isPseudoholomorphic`: this number
  vanishes exactly when the images are disjoint.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985), 307–347,
  2.1.C.
* D. McDuff, *The local behaviour of holomorphic curves in almost complex 4-manifolds*,
  J. Differential Geom. 34 (1991), 143–164.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Theorem 2.6.3 and Appendix E.
-/

public section

noncomputable section

open Filter Function Module Set TopologicalSpace Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

/-! ### Curves read in a complex frame at the intersection point -/

section Planar

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}

/-- The structure `J` read in the chart at `x₀` and in the frame `Φ`, that is its pullback along
`Φ`, is `Φ⁻¹ ∘ J ∘ Φ`. -/
private theorem pullbackEnd_frame_apply (x₀ : X) (Φ : (ℂ × ℂ) ≃L[ℝ] E) (y v : ℂ × ℂ) :
    Φ.toHomeomorph.toOpenPartialHomeomorph.pullbackEnd (J.inChart x₀) y v =
      Φ.symm (J.inChart x₀ (Φ y) (Φ v)) := by
  simp [Φ.fderiv, Φ.symm.fderiv]

variable [I.Boundaryless]

/-- The properties of the structure `J` read in the chart at `x₀` and in the frame `Φ` required
for the local theorem. -/
private theorem pullbackEnd_frame_props (x₀ : X) {Φ : (ℂ × ℂ) ≃L[ℝ] E}
    (hΦ : ∀ v, J.toEndomorphism x₀ (Φ v) = Φ (Complex.I • v)) :
    ContDiffAt ℝ 3 (Φ.toHomeomorph.toOpenPartialHomeomorph.pullbackEnd (J.inChart x₀))
        (Φ.symm (extChartAt I x₀ x₀)) ∧
      (∀ v, Φ.toHomeomorph.toOpenPartialHomeomorph.pullbackEnd (J.inChart x₀)
        (Φ.symm (extChartAt I x₀ x₀)) v = Complex.I • v) ∧
      ∀ᶠ y in 𝓝 (Φ.symm (extChartAt I x₀ x₀)), ∀ v,
        Φ.toHomeomorph.toOpenPartialHomeomorph.pullbackEnd (J.inChart x₀) y
          (Φ.toHomeomorph.toOpenPartialHomeomorph.pullbackEnd (J.inChart x₀) y v) = -v := by
  set e := Φ.toHomeomorph.toOpenPartialHomeomorph
  have hx : Φ (Φ.symm (extChartAt I x₀ x₀)) = extChartAt I x₀ x₀ := Φ.apply_symm_apply _
  -- The frame carries a neighbourhood of the base point into the chart target.
  have hs : IsOpen (Φ ⁻¹' (extChartAt I x₀).target) :=
    (isOpen_extChartAt_target x₀).preimage Φ.continuous
  have hxs : Φ.symm (extChartAt I x₀ x₀) ∈ Φ ⁻¹' (extChartAt I x₀).target := by
    rw [mem_preimage, hx]
    exact mem_extChartAt_target x₀
  refine ⟨?_, fun v ↦ ?_, ?_⟩
  · refine (e.contDiffOn_pullbackEnd_of_mapsTo (ℓ := ω) (subset_univ _)
      Φ.contDiff.contDiffOn Φ.symm.contDiff.contDiffOn
      ((J.contDiffOn_inChart x₀).of_le (WithTop.coe_le_coe.2 le_top)) (fun _ hy ↦ hy)
      le_top).contDiffAt (hs.mem_nhds hxs)
  · rw [pullbackEnd_frame_apply, hx, J.inChart_extChartAt_self]
    exact (congrArg Φ.symm (hΦ v)).trans (Φ.symm_apply_apply _)
  · filter_upwards [hs.mem_nhds hxs] with y hy v
    exact e.pullbackEnd_apply_pullbackEnd_apply (mem_univ y) Φ.differentiableAt
      Φ.symm.differentiableAt (J.inChart_inChart x₀ hy) v

/-- The curve `u` read in the preferred chart at `x`, in the chart at `x₀` and in the frame `Φ`. -/
private def frameCurve {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    (I : ModelWithCorners ℝ E H) (x₀ : X) (Φ : (ℂ × ℂ) ≃L[ℝ] E) (u : S → X) (x : S) (z : ℂ) :
    ℂ × ℂ :=
  Φ.symm (extChartAt I x₀ (u ((chartAt ℂ x).symm z)))

/-- A pseudoholomorphic curve read in charts and in a frame is smooth and solves the
Cauchy–Riemann equation for the structure read in this frame. -/
private theorem frameCurve_props [FiniteDimensional ℝ E] {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] {u : S → X} (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) {x : S} {x₀ : X} (hx : u x = x₀)
    (Φ : (ℂ × ℂ) ≃L[ℝ] E) :
    ContDiffAt ℝ 4 (frameCurve I x₀ Φ u x) (chartAt ℂ x x) ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ x x), fderiv ℝ (frameCurve I x₀ Φ u x) z 1 +
        Φ.toHomeomorph.toOpenPartialHomeomorph.pullbackEnd (J.inChart x₀)
          (frameCurve I x₀ Φ u x z) (fderiv ℝ (frameCurve I x₀ Φ u x) z Complex.I) = 0 := by
  subst hx
  obtain ⟨B, hBo, -, hxB, -, -, hcd, hJ, hCR⟩ :=
    hJu.exists_isOpen_contDiffOn_cauchyRiemann_writtenInExtChartAt ∞ (hJu.contMDiff hu) x
  set w := writtenInExtChartAt 𝓘(ℝ, ℂ) I x u
  have hw : frameCurve I (u x) Φ u x = fun z ↦ Φ.symm (w z) := by
    funext z
    simp [frameCurve, w, writtenInExtChartAt]
  have hxB' : chartAt ℂ x x ∈ B := by simpa using hxB
  rw [hw]
  refine ⟨Φ.symm.contDiff.contDiffAt.comp _
    ((hcd.contDiffAt (hBo.mem_nhds hxB')).of_le (WithTop.coe_le_coe.2 le_top)), ?_⟩
  filter_upwards [hBo.mem_nhds hxB'] with z hz
  -- The Cauchy–Riemann equation `∂ₜw = J(w) ∂ₛw` gives `∂ₛw + J(w) ∂ₜw = 0`.
  have hJ₁ := congr($((hJ z hz).2) (fderiv ℝ w z 1))
  simp only [ContinuousLinearMap.comp_apply, ← hCR z hz] at hJ₁
  exact Φ.toHomeomorph.toOpenPartialHomeomorph.fderiv_symm_comp_add_pullbackEnd_eq_zero
    (mem_univ _) ((hcd.contDiffAt (hBo.mem_nhds hz)).differentiableAt (by simp))
    Φ.differentiableAt Φ.symm.differentiableAt (by rw [hJ₁]; simp)

end Planar

/-! ### The intersection index in the frame -/

section Index

variable {E X : Type} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [ChartedSpace E X] [IsManifold I ∞ X]
  {J : SmoothAlmostComplexStructure I X}

/-- The product of the complex orientations of the two factors of `ℂ²`. -/
private def orientationSq : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) (2 + 2) :=
  (complexHomologicalOrientation ℂ).prod Complex.finrank_real_complex
    (complexHomologicalOrientation ℂ)

/-- The constant structure on `E` given by `J` at `x₀`. -/
private abbrev constAt (J : SmoothAlmostComplexStructure I X) (x₀ : X) :
    SmoothAlmostComplexStructure 𝓘(ℝ, E) E :=
  AlmostComplexStructure.constSmooth (V := E) (J.almostComplexStructureAt x₀)

/-- A map `ℂ → E` with derivative complex linear for the complex structure `K` of `E`, as a map of
almost complex manifolds. -/
private theorem mfderiv_apply_commute_of_hasFDerivAt (K : AlmostComplexStructure E) {F : ℂ → E}
    {ψ : ℂ →L[ℝ] E} {z : ℂ} (hF : HasFDerivAt F ψ z)
    (hψ : ∀ w, ψ (Complex.I * w) = K (ψ w)) (w : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F z (ofComplexManifold ℂ ℂ z w) =
      K.constSmooth (F z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F z w) := by
  have h : IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) K.constSmooth F z :=
    isPseudoholomorphicAt_of_hasMFDerivAt hF.hasMFDerivAt fun w ↦
      (congrArg ψ (ofComplexManifold_apply (E := ℂ) z w)).trans
        ((hψ w).trans (AlmostComplexStructure.constSmooth_apply K (F z) (ψ w)).symm)
  exact h.mfderiv_apply_commute w

/-- A complex frame `ℂ² ≃ E` has local index one for the complex orientations. -/
private theorem localIndex_frame_eq_one (hE : finrank ℝ E = 4) (K : AlmostComplexStructure E)
    (Φ : (ℂ × ℂ) ≃L[ℝ] E) (hΦ : ∀ v, K (Φ v) = Φ (Complex.I • v)) (v : ℂ × ℂ) :
    orientationSq.localIndex ((K.constSmooth.orientation hE).toHomologicalOrientation hE)
      ⟨Φ, Φ.continuous⟩ v = 1 := by
  have horient : orientationSq = (((ofComplexManifold ℂ ℂ).orientation
      Complex.finrank_real_complex).prod ((ofComplexManifold ℂ ℂ).orientation
        Complex.finrank_real_complex)).toHomologicalOrientation (n := 3) (by simp) := by
    rw [orientationSq, Manifold.Orientation.toHomologicalOrientation_prod
      Complex.finrank_real_complex Complex.finrank_real_complex,
      toHomologicalOrientation_orientation_ofComplexManifold]
  have hd : mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) Φ v = (Φ : ℂ × ℂ →L[ℝ] E) :=
    (mfderiv_modelProd_eq_fderiv Φ v).trans Φ.fderiv
  have hinj : Injective (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) Φ v) := by
    rw [hd]
    exact Φ.injective
  rw [horient]
  refine Manifold.Orientation.localIndex_toHomologicalOrientation_of_isOrientationPreservingAt _ hE
    _ _ _ ((ofComplexManifold ℂ ℂ).isOrientationPreservingAt_prod_orientation
      Complex.finrank_real_complex (ofComplexManifold ℂ ℂ) Complex.finrank_real_complex hE
      (x := v.1) (y := v.2)
      (mfderiv_apply_commute_of_hasFDerivAt K ((Φ.hasFDerivAt (x := (v.1, v.2))).comp v.1
        (hasFDerivAt_prodMk_left v.1 v.2)) fun w ↦ by simpa using (hΦ (w, 0)).symm)
      (fun ν ↦ ⟨0, ?_⟩) hinj)
  -- The derivative along the second factor is exactly complex linear.
  rw [map_zero, eq_comm, sub_eq_zero]
  exact (mfderiv_apply_commute_of_hasFDerivAt K ((Φ.hasFDerivAt (x := (v.1, v.2))).comp v.2
    (hasFDerivAt_prodMk_right v.1 v.2)) (fun w ↦ by simpa using (hΦ (0, w)).symm) ν).symm

/-- The preferred chart of `X` at `x₀` has local index one there, for the complex orientation of
`X` and the orientation of `E` given by `J` at `x₀`. -/
private theorem localIndex_chart_eq_one (hE : finrank ℝ E = 4) (x₀ : X) {S : Opens X}
    {φS : C(S, E)} (hφS : ∀ x, φS x = extChartAt I x₀ x) (hx₀ : x₀ ∈ S) :
    (((J.orientation hE).toHomologicalOrientation hE).comap S.isOpenEmbedding').localIndex
      (((constAt J x₀).orientation hE).toHomologicalOrientation hE) φS ⟨x₀, hx₀⟩ = 1 := by
  have hfun : ⇑φS = extChartAt I x₀ ∘ (Subtype.val : S → X) := funext hφS
  have hext : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I x₀) x₀ (ContinuousLinearMap.id ℝ E) :=
    hasMFDerivAt_extChartAt_self x₀
  have hval : HasMFDerivAt I I (Subtype.val : S → X) ⟨x₀, hx₀⟩
      (mfderiv I I (Subtype.val : S → X) ⟨x₀, hx₀⟩) :=
    (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hd := HasMFDerivAt.comp (x := (⟨x₀, hx₀⟩ : S)) (g := extChartAt I x₀)
    (f := (Subtype.val : S → X)) hext hval
  have hextJ : IsPseudoholomorphicAt J (constAt J x₀) (extChartAt I x₀) x₀ :=
    isPseudoholomorphicAt_of_hasMFDerivAt hext fun w ↦
      ((AlmostComplexStructure.constSmooth_apply (V := E) (J.almostComplexStructureAt x₀)
        (extChartAt I x₀ x₀) w).trans (J.almostComplexStructureAt_apply x₀ w)).symm
  have hJ := hextJ.comp (isPseudoholomorphic_iff.1 (J.isPseudoholomorphic_subtype_val S) ⟨x₀, hx₀⟩)
  rw [Manifold.Orientation.comap_subtypeVal_toHomologicalOrientation, restrict_orientation]
  rw [← hfun] at hJ hd
  refine localIndex_toHomologicalOrientation_orientation_eq_one hE hE φS hJ.mfderiv_apply_commute ?_
  rw [hd.mfderiv]
  exact Manifold.mfderiv_subtype_val_injective _

variable {S₁ S₂ : Type} [TopologicalSpace S₁] [T2Space S₁] [ChartedSpace ℂ S₁]
  [IsManifold 𝓘(ℂ) ∞ S₁] [TopologicalSpace S₂] [T2Space S₂] [ChartedSpace ℂ S₂]
  [IsManifold 𝓘(ℂ) ∞ S₂] [ChartedSpace (ℂ × ℂ) (S₁ × S₂)]

/-- **Reading a local index on a product of Riemann surfaces in the charts.** A map `δ` on an open
subset `W` of `S₁ × S₂` which reads `ψ` in the charts at `a` and `b` has the local index of a
continuous map of `ℂ²` agreeing with `ψ` near the chart image of `(a, b)`. -/
private theorem exists_eventuallyEq_and_localIndex_prod_eq {W : Opens (S₁ × S₂)} {a : S₁} {b : S₂}
    (hab : (a, b) ∈ W) (δ : C(W, ℂ × ℂ)) {ψ : ℂ × ℂ → ℂ × ℂ}
    (hψ : ∀ᶠ q in 𝓝 (⟨(a, b), hab⟩ : W), ψ (chartAt ℂ a q.val.1, chartAt ℂ b q.val.2) = δ q) :
    ∃ G : C(ℂ × ℂ, ℂ × ℂ), G =ᶠ[𝓝 (chartAt ℂ a a, chartAt ℂ b b)] ψ ∧
      (((complexHomologicalOrientation S₁).prod Complex.finrank_real_complex
        (complexHomologicalOrientation S₂)).comap W.isOpenEmbedding').localIndex orientationSq δ
          ⟨(a, b), hab⟩ =
        orientationSq.localIndex orientationSq G (chartAt ℂ a a, chartAt ℂ b b) := by
  have hdim : finrank ℝ (ℂ × ℂ) = 2 + 2 := by simp
  -- A product of open subsets of the chart sources inside `W`.
  obtain ⟨T₁, hT₁, T₂, hT₂, hT⟩ := mem_nhds_prod_iff.1 (W.isOpen.mem_nhds hab)
  let V₁ : Opens S₁ := ⟨interior T₁ ∩ (chartAt ℂ a).source,
    isOpen_interior.inter (chartAt ℂ a).open_source⟩
  let V₂ : Opens S₂ := ⟨interior T₂ ∩ (chartAt ℂ b).source,
    isOpen_interior.inter (chartAt ℂ b).open_source⟩
  let ha : V₁ := ⟨a, mem_interior_iff_mem_nhds.2 hT₁, mem_chart_source ℂ a⟩
  let hb : V₂ := ⟨b, mem_interior_iff_mem_nhds.2 hT₂, mem_chart_source ℂ b⟩
  let _ : ChartedSpace (ℂ × ℂ) (V₁ × V₂) := prodChartedSpace ℂ V₁ ℂ V₂
  have hj : IsOpenEmbedding (Prod.map Subtype.val Subtype.val : V₁ × V₂ → S₁ × S₂) :=
    V₁.isOpenEmbedding'.prodMap V₂.isOpenEmbedding'
  have hV₁ : (V₁ : Set S₁) ⊆ (chartAt ℂ a).source := inter_subset_right
  have hV₂ : (V₂ : Set S₂) ⊆ (chartAt ℂ b).source := inter_subset_right
  have hk₁ := (chartAt ℂ a).isOpenEmbedding_comp V₁.isOpenEmbedding' (by simpa using hV₁)
  have hk₂ := (chartAt ℂ b).isOpenEmbedding_comp V₂.isOpenEmbedding' (by simpa using hV₂)
  let i : C(V₁ × V₂, W) := ⟨fun q ↦ ⟨(q.1, q.2),
    hT ⟨interior_subset q.1.property.1, interior_subset q.2.property.1⟩⟩, by fun_prop⟩
  have hsource := HomologicalOrientation.localIndex_comap_opens
    ((complexHomologicalOrientation S₁).prod Complex.finrank_real_complex
      (complexHomologicalOrientation S₂)) orientationSq hdim hj (i := i) (fun _ ↦ rfl) (f := δ)
      (f' := δ.comp i) (fun _ ↦ rfl) (ha, hb)
  obtain ⟨G, hG, hGi⟩ := HomologicalOrientation.exists_eventuallyEq_and_localIndex_comap_eq
    orientationSq orientationSq hdim (hk₁.prodMap hk₂) IsOpenEmbedding.id (f := δ.comp i)
    (φ := ψ) (x := (ha, hb)) ((i.continuous.tendsto (ha, hb)).eventually hψ)
  refine ⟨G, hG, hsource.symm.trans (Eq.trans ?_ hGi)⟩
  -- The orientations of `V₁ × V₂` restricted from `S₁ × S₂` and read in the charts agree.
  rw [HomologicalOrientation.comap_id, orientationSq,
    HomologicalOrientation.comap_prodMap_prod V₁.isOpenEmbedding' V₂.isOpenEmbedding',
    HomologicalOrientation.comap_prodMap_prod hk₁ hk₂,
    comap_subtypeVal_complexHomologicalOrientation, comap_subtypeVal_complexHomologicalOrientation,
    comap_complexHomologicalOrientation_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas a) hV₁,
    comap_complexHomologicalOrientation_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas b) hV₂]

/-- **The intersection index in a complex frame.** Let `f` and `g` be continuous maps of Riemann
surfaces with `f a = g b = x₀`, and let `Φ : ℂ² ≃ E` be a complex frame for `J` at `x₀`. Then the
intersection index at `(a, b)` is the local index of a continuous map of `ℂ²` which near the chart
image of `(a, b)` is the difference of the two maps read in charts and in the frame. -/
private theorem exists_eventuallyEq_and_intersectionIndex_eq (hE : finrank ℝ E = 4) (f : C(S₁, X))
    (g : C(S₂, X)) {a : S₁} {b : S₂} (hab : f a = g b) (Φ : (ℂ × ℂ) ≃L[ℝ] E)
    (hΦ : ∀ v, J.toEndomorphism (f a) (Φ v) = Φ (Complex.I • v)) :
    ∃ G : C(ℂ × ℂ, ℂ × ℂ), (G =ᶠ[𝓝 (chartAt ℂ a a, chartAt ℂ b b)] fun q ↦
        frameCurve I (f a) Φ f a q.1 - frameCurve I (f a) Φ g b q.2) ∧
      ((complexHomologicalOrientation S₁).prod Complex.finrank_real_complex
        (complexHomologicalOrientation S₂)).intersectionIndex
          ((J.orientation hE).toHomologicalOrientation hE) (f.comp .fst) (g.comp .snd) (a, b) =
        orientationSq.localIndex orientationSq G (chartAt ℂ a a, chartAt ℂ b b) := by
  let φ : OpenPartialHomeomorph X E :=
    (extChartPartialDiffeomorph I ∞ (f a)).toOpenPartialHomeomorph
  have hφ (x : X) : φ x = extChartAt I (f a) x :=
    congrFun (coe_extChartPartialDiffeomorph I ∞ (f a)) x
  let S : Opens X := ⟨φ.source, φ.open_source⟩
  have hS : f a ∈ S := mem_extChartPartialDiffeomorph_source_self I ∞ (f a)
  let W : Opens (S₁ × S₂) := ⟨{q | f q.1 ∈ S ∧ g q.2 ∈ S},
    (S.isOpen.preimage (by fun_prop)).inter (S.isOpen.preimage (by fun_prop))⟩
  have hW : (a, b) ∈ W := ⟨hS, hab ▸ hS⟩
  have hc : Continuous fun x : S ↦ φ x := φ.continuousOn.domRestrict
  let φS : C(S, E) := ⟨fun x ↦ φ x, hc⟩
  have hc₁ : Continuous fun q : W ↦ φ (f q.val.1) :=
    hc.comp (f := fun q : W ↦ (⟨f q.val.1, q.property.1⟩ : S)) (by fun_prop)
  have hc₂ : Continuous fun q : W ↦ φ (g q.val.2) :=
    hc.comp (f := fun q : W ↦ (⟨g q.val.2, q.property.2⟩ : S)) (by fun_prop)
  let δ : C(W, ℂ × ℂ) := ⟨fun q ↦ Φ.symm (φ (f q.val.1) - φ (g q.val.2)),
    Φ.symm.continuous.comp (hc₁.sub hc₂)⟩
  let ΦC : C(ℂ × ℂ, E) := ⟨Φ, Φ.continuous⟩
  let oP := (complexHomologicalOrientation S₁).prod Complex.finrank_real_complex
    (complexHomologicalOrientation S₂)
  let oE := ((constAt J (f a)).orientation hE).toHomologicalOrientation hE
  have h₁ := oP.intersectionIndex_eq_localIndex_sub
    ((J.orientation hE).toHomologicalOrientation hE) (f.comp .fst) (g.comp .snd) hE oE (φ := φ)
    (S := S) subset_rfl (φS := φS) (fun _ ↦ rfl) (p := (a, b)) hS
    (localIndex_chart_eq_one hE (f a) (fun x ↦ hφ x) hS) hab (W := W) hW (δ := ΦC.comp δ)
    (.of_forall fun q ↦ Φ.apply_symm_apply _)
  have h₂ := (oP.comap W.isOpenEmbedding').localIndex_comp orientationSq oE hE (f := δ) (g := ΦC)
    (x := ⟨(a, b), hW⟩) (eventually_mem_nhdsWithin.mono fun z hz h ↦ hz (Φ.injective h))
  obtain ⟨G, hG, hGi⟩ := exists_eventuallyEq_and_localIndex_prod_eq hW δ (ψ := fun q ↦
    frameCurve I (f a) Φ f a q.1 - frameCurve I (f a) Φ g b q.2) (by
      have h₁ : ∀ᶠ q in 𝓝 (⟨(a, b), hW⟩ : W), q.val.1 ∈ (chartAt ℂ a).source :=
        (by fun_prop : Continuous fun q : W ↦ q.val.1).continuousAt.eventually_mem
          (chart_source_mem_nhds ℂ a)
      have h₂ : ∀ᶠ q in 𝓝 (⟨(a, b), hW⟩ : W), q.val.2 ∈ (chartAt ℂ b).source :=
        (by fun_prop : Continuous fun q : W ↦ q.val.2).continuousAt.eventually_mem
          (chart_source_mem_nhds ℂ b)
      filter_upwards [h₁, h₂] with q hq₁ hq₂
      simp [frameCurve, δ, hφ, (chartAt ℂ a).left_inv hq₁, (chartAt ℂ b).left_inv hq₂])
  refine ⟨G, hG, h₁.trans (h₂.trans ?_)⟩
  rw [localIndex_frame_eq_one hE (J.almostComplexStructureAt (f a)) Φ
    fun v ↦ (J.almostComplexStructureAt_apply (f a) (Φ v)).trans (hΦ v), one_mul]
  exact hGi

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [ChartedSpace E X] [IsManifold I ∞ X]
  [T2Space S₁] [IsManifold 𝓘(ℂ) ∞ S₁] [T2Space S₂] [IsManifold 𝓘(ℂ) ∞ S₂]
  [ChartedSpace (ℂ × ℂ) (S₁ × S₂)] in
/-- An isolated coincidence of two maps is an isolated coincidence of the maps read in charts and
in a frame. -/
private theorem eventually_frameCurve_sub_ne_zero {f : S₁ → X} {g : S₂ → X} (hf : Continuous f)
    (hg : Continuous g) {a : S₁} {b : S₂} (hab : f a = g b) (Φ : (ℂ × ℂ) ≃L[ℝ] E)
    (hiso : ∀ᶠ q in 𝓝[≠] (a, b), f q.1 ≠ g q.2) :
    ∀ᶠ q in 𝓝[≠] (chartAt ℂ a a, chartAt ℂ b b),
      frameCurve I (f a) Φ f a q.1 - frameCurve I (f a) Φ g b q.2 ≠ 0 := by
  let e := (chartAt ℂ a).prod (chartAt ℂ b)
  have hq₀ : (chartAt ℂ a a, chartAt ℂ b b) ∈ e.target :=
    ⟨mem_chart_target ℂ a, mem_chart_target ℂ b⟩
  have hesymm : e.symm (chartAt ℂ a a, chartAt ℂ b b) = (a, b) := by simp [e]
  have hsymm : Tendsto e.symm (𝓝 (chartAt ℂ a a, chartAt ℂ b b)) (𝓝 (a, b)) := by
    simpa only [hesymm] using (e.continuousAt_symm hq₀).tendsto
  have hs : ∀ᶠ q in 𝓝 (a, b), f q.1 ∈ (extChartAt I (f a)).source ∧
      g q.2 ∈ (extChartAt I (f a)).source :=
    ((hf.comp continuous_fst).continuousAt.eventually_mem (extChartAt_source_mem_nhds (f a))).and
      ((hg.comp continuous_snd).continuousAt.eventually_mem
        (by simpa [hab] using extChartAt_source_mem_nhds (I := I) (g b)))
  have hiso' := eventually_nhdsWithin_iff.1 hiso
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [hsymm.eventually hiso', hsymm.eventually hs, e.open_target.mem_nhds hq₀]
    with q hq hqs hqt hne h
  refine hq (fun heq ↦ hne ?_) ((extChartAt I (f a)).injOn hqs.1 hqs.2
    (Φ.symm.injective (sub_eq_zero.1 h)))
  rw [mem_singleton_iff, ← hesymm] at heq
  exact e.symm.injOn hqt hq₀ heq

/-! ### Positivity -/

/-- **Positivity of intersections of pseudoholomorphic curves, singular branches included.** Let
`X` be a manifold of dimension four with a smooth almost complex structure `J`, and let `f` and `g`
be `J`-holomorphic maps of class `C¹` from Riemann surfaces. If `(a, b)` is an isolated solution of
`f(a) = g(b)`, then the intersection index of `f` and `g` at `(a, b)`, for the complex orientations,
is positive. Both curves may be critical at the intersection point. -/
theorem intersectionIndex_pos_of_isPseudoholomorphic (hE : finrank ℝ E = 4) (f : C(S₁, X))
    (hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f) (hJf : IsPseudoholomorphic (ofComplexManifold ℂ S₁) J f)
    (g : C(S₂, X)) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S₂) J g) {a : S₁} {b : S₂} (hab : f a = g b)
    (hiso : ∀ᶠ q in 𝓝[≠] (a, b), f q.1 ≠ g q.2) :
    0 < ((complexHomologicalOrientation S₁).prod Complex.finrank_real_complex
      (complexHomologicalOrientation S₂)).intersectionIndex
        ((J.orientation hE).toHomologicalOrientation hE) (f.comp .fst) (g.comp .snd) (a, b) := by
  obtain ⟨Φ, hΦ'⟩ :=
    ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_comp_I_smul_of_finrank_eq
      (V := ℂ × ℂ) (E := E) (J.toEndomorphism (f a))
      (ContinuousLinearMap.ext fun v ↦ J.apply_apply (f a) v)
      ((by simp : finrank ℝ (ℂ × ℂ) = 4).trans hE.symm)
  have hΦ (v : ℂ × ℂ) : J.toEndomorphism (f a) (Φ v) = Φ (Complex.I • v) := congr($hΦ' v)
  obtain ⟨G, hG, hGi⟩ := exists_eventuallyEq_and_intersectionIndex_eq (J := J) hE f g hab Φ hΦ
  rw [hGi]
  have ha₀ : frameCurve I (f a) Φ f a (chartAt ℂ a a) = Φ.symm (extChartAt I (f a) (f a)) := by
    simp [frameCurve]
  have hb₀ : frameCurve I (f a) Φ g b (chartAt ℂ b b) = Φ.symm (extChartAt I (f a) (f a)) := by
    simp [frameCurve, ← hab]
  obtain ⟨hK, hKi, hKK⟩ := pullbackEnd_frame_props (f a) hΦ
  obtain ⟨hu₁, hCR₁⟩ := frameCurve_props hf hJf rfl Φ
  obtain ⟨hu₂, hCR₂⟩ := frameCurve_props hg hJg hab.symm Φ
  refine localIndex_pos_of_eventually_eq_sub_of_cauchyRiemann (by simp) orientationSq
    (ha₀ ▸ hK) (ha₀ ▸ hKi) (ha₀ ▸ hKK) hu₁ hCR₁ hu₂ hCR₂ (ha₀.trans hb₀.symm) hG ?_
  filter_upwards [eventually_frameCurve_sub_ne_zero (I := I) f.continuous g.continuous hab Φ hiso,
    hG.filter_mono nhdsWithin_le_nhds] with q hq hGq
  rwa [hGq]

/-- **The sign of the intersection index of pseudoholomorphic curves.** The intersection index of
two `J`-holomorphic curves in dimension four, for the complex orientations, is positive exactly at
the isolated coincidences. With `TauCeti.intersectionIndex_nonneg_of_isPseudoholomorphic`, it
vanishes at all other pairs of points. -/
theorem intersectionIndex_pos_iff_of_isPseudoholomorphic (hE : finrank ℝ E = 4) (f : C(S₁, X))
    (hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f) (hJf : IsPseudoholomorphic (ofComplexManifold ℂ S₁) J f)
    (g : C(S₂, X)) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S₂) J g) (p : S₁ × S₂) :
    0 < ((complexHomologicalOrientation S₁).prod Complex.finrank_real_complex
      (complexHomologicalOrientation S₂)).intersectionIndex
        ((J.orientation hE).toHomologicalOrientation hE) (f.comp .fst) (g.comp .snd) p ↔
      f p.1 = g p.2 ∧ ∀ᶠ q in 𝓝[≠] p, f q.1 ≠ g q.2 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦
    intersectionIndex_pos_of_isPseudoholomorphic hE f hf hJf g hg hJg h.1 h.2⟩
  · by_contra hne
    exact h.ne' (HomologicalOrientation.intersectionIndex_of_ne _ _ _ _ hne)
  · by_contra hfr
    exact h.ne' (HomologicalOrientation.intersectionIndex_of_frequently_eq _ _ _ _
      (by simpa using hfr))

/-- The intersection index of two pseudoholomorphic curves in dimension four, for the complex
orientations, is nonnegative at every pair of points. -/
theorem intersectionIndex_nonneg_of_isPseudoholomorphic (hE : finrank ℝ E = 4) (f : C(S₁, X))
    (hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f) (hJf : IsPseudoholomorphic (ofComplexManifold ℂ S₁) J f)
    (g : C(S₂, X)) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S₂) J g) (p : S₁ × S₂) :
    0 ≤ ((complexHomologicalOrientation S₁).prod Complex.finrank_real_complex
      (complexHomologicalOrientation S₂)).intersectionIndex
        ((J.orientation hE).toHomologicalOrientation hE) (f.comp .fst) (g.comp .snd) p := by
  by_cases hp : f p.1 = g p.2 ∧ ∀ᶠ q in 𝓝[≠] p, f q.1 ≠ g q.2
  · exact (intersectionIndex_pos_of_isPseudoholomorphic hE f hf hJf g hg hJg hp.1 hp.2).le
  · rcases not_and_or.1 hp with h | h
    · exact (HomologicalOrientation.intersectionIndex_of_ne _ _ _ _ h).ge
    · exact (HomologicalOrientation.intersectionIndex_of_frequently_eq _ _ _ _
        (by simpa using h)).ge

end Index

/-! ### Closed curves -/

section Closed

variable {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace H X]
  [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  {S₁ S₂ : Type} [TopologicalSpace S₁] [T2Space S₁] [CompactSpace S₁] [ChartedSpace ℂ S₁]
  [IsManifold 𝓘(ℂ) ∞ S₁] [TopologicalSpace S₂] [T2Space S₂] [CompactSpace S₂] [ChartedSpace ℂ S₂]
  [IsManifold 𝓘(ℂ) ∞ S₂]

/-- The intersection number of two closed pseudoholomorphic curves is the sum of the intersection
indices, and each of these is positive. -/
private theorem exists_intersectionForm_eq_sum (hE : finrank ℝ E = 4) (f : C(S₁, X))
    (hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f) (hJf : IsPseudoholomorphic (ofComplexManifold ℂ S₁) J f)
    (g : C(S₂, X)) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S₂) J g)
    (hfin : {q : S₁ × S₂ | f q.1 = g q.2}.Finite) :
    ∃ m : S₁ × S₂ → ℤ, (∀ q ∈ hfin.toFinset, 0 < m q) ∧
      ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl
        ((complexHomologicalOrientation S₁).mapFundamentalClass Complex.finrank_real_complex f)
        ((complexHomologicalOrientation S₂).mapFundamentalClass Complex.finrank_real_complex g) =
      ∑ q ∈ hfin.toFinset, m q := by
  let _ : ChartedSpace (ℂ × ℂ) (S₁ × S₂) := prodChartedSpace ℂ S₁ ℂ S₂
  have : Orientable I X := ⟨⟨J.orientation rfl⟩⟩
  refine ⟨_, fun q hq ↦ ?_,
    HomologicalOrientation.intersectionForm_mapFundamentalClass_eq_sum_intersectionIndex I _ hE
      _ _ Complex.finrank_real_complex Complex.finrank_real_complex f g hfin⟩
  exact intersectionIndex_pos_of_isPseudoholomorphic hE f hf hJf g hg hJg
    (hfin.mem_toFinset.1 hq) (nhdsNE_le_cofinite q hfin.compl_mem_cofinite)

/-- **Positivity of intersections of closed pseudoholomorphic curves.** Let `X` be a closed
connected four-manifold oriented by an almost complex structure `J`, and let `f : S₁ → X` and
`g : S₂ → X` be `J`-holomorphic maps from compact Riemann surfaces, which may be singular or
multiply covered. If `f x = g y` for only finitely many pairs `(x, y)`, then the number of these
pairs is at most the homological intersection number `f_*[S₁] · g_*[S₂]`. -/
theorem ncard_le_intersectionForm_mapFundamentalClass_of_isPseudoholomorphic
    (hE : finrank ℝ E = 4) (f : C(S₁, X)) (hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f)
    (hJf : IsPseudoholomorphic (ofComplexManifold ℂ S₁) J f) (g : C(S₂, X))
    (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g) (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S₂) J g)
    (hfin : {q : S₁ × S₂ | f q.1 = g q.2}.Finite) :
    ({q : S₁ × S₂ | f q.1 = g q.2}.ncard : ℤ) ≤
      ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl
        ((complexHomologicalOrientation S₁).mapFundamentalClass Complex.finrank_real_complex f)
        ((complexHomologicalOrientation S₂).mapFundamentalClass
          Complex.finrank_real_complex g) := by
  obtain ⟨m, hm, hsum⟩ := exists_intersectionForm_eq_sum hE f hf hJf g hg hJg hfin
  rw [hsum, ncard_eq_toFinset_card _ hfin, Finset.cast_card]
  exact Finset.sum_le_sum fun q hq ↦ Int.add_one_le_of_lt (hm q hq)

/-- **Closed pseudoholomorphic curves with intersection number zero are disjoint.** Under the
hypotheses of `TauCeti.ncard_le_intersectionForm_mapFundamentalClass_of_isPseudoholomorphic`, the
intersection number of two closed pseudoholomorphic curves vanishes exactly when their images are
disjoint. -/
theorem intersectionForm_mapFundamentalClass_eq_zero_iff_of_isPseudoholomorphic
    (hE : finrank ℝ E = 4) (f : C(S₁, X)) (hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f)
    (hJf : IsPseudoholomorphic (ofComplexManifold ℂ S₁) J f) (g : C(S₂, X))
    (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g) (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S₂) J g)
    (hfin : {q : S₁ × S₂ | f q.1 = g q.2}.Finite) :
    ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl
        ((complexHomologicalOrientation S₁).mapFundamentalClass Complex.finrank_real_complex f)
        ((complexHomologicalOrientation S₂).mapFundamentalClass Complex.finrank_real_complex g) =
      0 ↔ Disjoint (range f) (range g) := by
  have hempty : Disjoint (range f) (range g) ↔ {q : S₁ × S₂ | f q.1 = g q.2} = ∅ := by
    rw [disjoint_range_iff, eq_empty_iff_forall_notMem]
    exact ⟨fun h q ↦ h q.1 q.2, fun h x y ↦ h (x, y)⟩
  refine ⟨fun h ↦ ?_, fun hd ↦
    HomologicalOrientation.intersectionForm_mapFundamentalClass_eq_zero_of_disjoint _ hE _ _ _ _
      rfl hd⟩
  have hle := ncard_le_intersectionForm_mapFundamentalClass_of_isPseudoholomorphic hE f hf hJf g
    hg hJg hfin
  rw [h] at hle
  exact hempty.2 ((ncard_eq_zero hfin).1 (by lia))

end Closed

end TauCeti
