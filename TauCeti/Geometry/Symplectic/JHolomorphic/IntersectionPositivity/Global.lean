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
import TauCeti.Analysis.Complex.RiemannSurface.HomologicalDegree
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import TauCeti.Geometry.Symplectic.JHolomorphic.IntersectionPositivity.CriticalBranch
import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.LocalIndex
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity
import TauCeti.Topology.OpenPartialHomeomorph.Continuity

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

When one of the curves is embedded, the bound on the number of coincidences also follows from a tube
around that curve (`ncard_preimage_range_le_intersectionForm_mapFundamentalClass` in the namespace
`TauCeti.EmbeddedPseudoholomorphicCurve`). A curve with critical points has no
such tube, and the argument here is local at each coincidence.

## Proof

In charts of the Riemann surfaces at `a` and `b`, a chart of `X` at `f(a)` and a complex frame of
the tangent space there, the two curves become discs in `ℂ²` that are holomorphic for a structure
equal to `i` at the intersection point. All these coordinates are compatible with the complex
orientations, so the intersection index is the local index of the difference of the two discs
(`TauCeti.exists_eventuallyEq_and_intersectionIndex_eq`, for arbitrary continuous maps), which is
positive by `TauCeti.localIndex_pos_of_eventually_eq_sub_of_cauchyRiemann`.

## Main results

* `TauCeti.exists_eventuallyEq_and_intersectionIndex_eq`: the intersection index of two continuous
  maps of Riemann surfaces into `X` is a local index in `ℂ²`, computed in the charts and in a
  complex frame.
* `TauCeti.intersectionIndex_pos_of_isPseudoholomorphic`: the intersection index at an isolated
  coincidence is positive.
* `TauCeti.intersectionIndex_pos_iff_of_isPseudoholomorphic`,
  `TauCeti.intersectionIndex_nonneg_of_isPseudoholomorphic`: it is nonnegative at every pair of
  points, and positive exactly at the isolated coincidences.
* `TauCeti.ncard_le_intersectionForm_mapFundamentalClass_of_isPseudoholomorphic`: closed curves
  with finitely many coincidences have at most `f_*[S₁] · g_*[S₂]` of them.
* `TauCeti.intersectionForm_mapFundamentalClass_eq_zero_iff_of_isPseudoholomorphic`: this number
  vanishes exactly when the images are disjoint.
* `TauCeti.intersectionForm_mapFundamentalClass_nonneg_of_range_ne`,
  `TauCeti.intersectionForm_mapFundamentalClass_eq_zero_iff_of_range_ne`: for two immersed closed
  curves with distinct images there are finitely many coincidences, so `f_*[S₁] · g_*[S₂]` is
  nonnegative, and it vanishes exactly when the images are disjoint.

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

variable {S₁ S₂ : Type} [TopologicalSpace S₁] [T2Space S₁] [ChartedSpace ℂ S₁]
  [IsManifold 𝓘(ℂ) ∞ S₁] [TopologicalSpace S₂] [T2Space S₂] [ChartedSpace ℂ S₂]
  [IsManifold 𝓘(ℂ) ∞ S₂] [ChartedSpace (ℂ × ℂ) (S₁ × S₂)]

/-- **The intersection index in charts and a complex frame.** Let `f` and `g` be continuous maps
from Riemann surfaces to an almost complex four-manifold `X` with `f a = g b = x₀`, and let
`Φ : ℂ² ≃ E` be a complex frame for `J` at `x₀`. Read `f` in the preferred charts at `a` and `x₀`
and in the frame, and `g` in the preferred charts at `b` and `x₀` and in the frame. The intersection
index of `f` and `g` at `(a, b)`, for the complex orientations, is the local index, for the product
orientation of `ℂ²`, of a continuous map `G : ℂ² → ℂ²` that near the chart image of `(a, b)` is the
difference `(z, w) ↦ f(z) - g(w)` of the two readings. -/
theorem exists_eventuallyEq_and_intersectionIndex_eq (hE : finrank ℝ E = 4) (f : C(S₁, X))
    (g : C(S₂, X)) {a : S₁} {b : S₂} (hab : f a = g b) (Φ : (ℂ × ℂ) ≃L[ℝ] E)
    (hΦ : ∀ v, J.toEndomorphism (f a) (Φ v) = Φ (Complex.I • v)) :
    ∃ G : C(ℂ × ℂ, ℂ × ℂ), (G =ᶠ[𝓝 (chartAt ℂ a a, chartAt ℂ b b)] fun q ↦
        Φ.symm (extChartAt I (f a) (f ((chartAt ℂ a).symm q.1))) -
          Φ.symm (extChartAt I (f a) (g ((chartAt ℂ b).symm q.2)))) ∧
      ((complexHomologicalOrientation S₁).prod Complex.finrank_real_complex
        (complexHomologicalOrientation S₂)).intersectionIndex
          ((J.orientation hE).toHomologicalOrientation hE) (f.comp .fst) (g.comp .snd) (a, b) =
        ((complexHomologicalOrientation ℂ).prod Complex.finrank_real_complex
          (complexHomologicalOrientation ℂ)).localIndex
            ((complexHomologicalOrientation ℂ).prod Complex.finrank_real_complex
              (complexHomologicalOrientation ℂ)) G (chartAt ℂ a a, chartAt ℂ b b) := by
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
  let oE := ((J.almostComplexStructureAt (f a)).constSmooth (V := E).orientation hE)
    |>.toHomologicalOrientation hE
  have h₁ := oP.intersectionIndex_eq_localIndex_sub
    ((J.orientation hE).toHomologicalOrientation hE) (f.comp .fst) (g.comp .snd) hE oE (φ := φ)
    (S := S) subset_rfl (φS := φS) (fun _ ↦ rfl) (p := (a, b)) hS
    (J.localIndex_extChartAt_eq_one hE hS (φ := φS) (.of_forall fun x ↦ hφ x)) hab (W := W) hW
    (δ := ΦC.comp δ)
    (.of_forall fun q ↦ Φ.apply_symm_apply _)
  let oQ := (complexHomologicalOrientation ℂ).prod Complex.finrank_real_complex
    (complexHomologicalOrientation ℂ)
  have h₂ := (oP.comap W.isOpenEmbedding').localIndex_comp oQ oE hE (f := δ) (g := ΦC)
    (x := ⟨(a, b), hW⟩) (eventually_mem_nhdsWithin.mono fun z hz h ↦ hz (Φ.injective h))
  obtain ⟨G, hG, hGi⟩ := RiemannSurface.exists_eventuallyEq_and_localIndex_prod_eq oQ (by simp)
    hW δ (ψ := fun q ↦ Φ.symm (extChartAt I (f a) (f ((chartAt ℂ a).symm q.1))) -
      Φ.symm (extChartAt I (f a) (g ((chartAt ℂ b).symm q.2)))) (by
      have h₁ : ∀ᶠ q in 𝓝 (⟨(a, b), hW⟩ : W), q.val.1 ∈ (chartAt ℂ a).source :=
        (by fun_prop : Continuous fun q : W ↦ q.val.1).continuousAt.eventually_mem
          (chart_source_mem_nhds ℂ a)
      have h₂ : ∀ᶠ q in 𝓝 (⟨(a, b), hW⟩ : W), q.val.2 ∈ (chartAt ℂ b).source :=
        (by fun_prop : Continuous fun q : W ↦ q.val.2).continuousAt.eventually_mem
          (chart_source_mem_nhds ℂ b)
      filter_upwards [h₁, h₂] with q hq₁ hq₂
      simp [δ, hφ, (chartAt ℂ a).left_inv hq₁, (chartAt ℂ b).left_inv hq₂])
  refine ⟨G, hG, h₁.trans (h₂.trans ?_)⟩
  rw [AlmostComplexStructure.localIndex_complexFrame_eq_one (E := E)
    (J.almostComplexStructureAt (f a)) hE Φ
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
  have hs : ∀ᶠ q in 𝓝 (a, b), f q.1 ∈ (extChartAt I (f a)).source ∧
      g q.2 ∈ (extChartAt I (f a)).source :=
    ((hf.comp continuous_fst).continuousAt.eventually_mem (extChartAt_source_mem_nhds (f a))).and
      ((hg.comp continuous_snd).continuousAt.eventually_mem
        (by simpa [hab] using extChartAt_source_mem_nhds (I := I) (g b)))
  have hsymm : Tendsto e.symm (𝓝[≠] (chartAt ℂ a a, chartAt ℂ b b)) (𝓝[≠] (a, b)) :=
    e.tendsto_symm_nhdsNE (x := (a, b)) ⟨mem_chart_source ℂ a, mem_chart_source ℂ b⟩
  filter_upwards [hsymm.eventually (hiso.and (hs.filter_mono nhdsWithin_le_nhds))] with q hq h
  exact hq.1 ((extChartAt I (f a)).injOn hq.2.1 hq.2.2 (Φ.symm.injective (sub_eq_zero.1 h)))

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
  refine localIndex_pos_of_eventually_eq_sub_of_cauchyRiemann (by simp) _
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

variable [PreconnectedSpace S₁] [PreconnectedSpace S₂]

omit [CompactSpace X] [ConnectedSpace X] [ChartedSpace E X] [T2Space S₁] [T2Space S₂] in
/-- Two immersed closed `C¹` pseudoholomorphic curves with distinct images have finitely many
coincidences; by elliptic regularity they are smooth. -/
private theorem finite_setOf_apply_eq_of_injective_mfderiv {f : C(S₁, X)}
    (hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f) (hJf : IsPseudoholomorphic (ofComplexManifold ℂ S₁) J f)
    (hdf : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I f x)) {g : C(S₂, X)} (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S₂) J g)
    (hdg : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I g x)) (hne : range f ≠ range g) :
    {q : S₁ × S₂ | f q.1 = g q.2}.Finite :=
  finite_setOf_apply_eq_of_range_ne ((hJf.contMDiff hf).of_le (by simp)) hJf
    (fun x ↦ mfderiv_ne_zero_of_injective (hdf x)) ((hJg.contMDiff hg).of_le (by simp)) hJg
    (fun x ↦ mfderiv_ne_zero_of_injective (hdg x)) hne

/-- **Immersed closed curves with distinct images have nonnegative intersection number.** Let `X` be
a closed connected four-manifold oriented by an almost complex structure `J`, and let `f : S₁ → X`
and `g : S₂ → X` be immersed `J`-holomorphic curves from compact connected Riemann surfaces. If
their images are distinct, then `0 ≤ f_*[S₁] · g_*[S₂]`. -/
theorem intersectionForm_mapFundamentalClass_nonneg_of_range_ne
    (hE : finrank ℝ E = 4) (f : C(S₁, X)) (hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f)
    (hJf : IsPseudoholomorphic (ofComplexManifold ℂ S₁) J f)
    (hdf : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I f x)) (g : C(S₂, X)) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S₂) J g)
    (hdg : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I g x)) (hne : range f ≠ range g) :
    0 ≤ ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl
        ((complexHomologicalOrientation S₁).mapFundamentalClass Complex.finrank_real_complex f)
        ((complexHomologicalOrientation S₂).mapFundamentalClass Complex.finrank_real_complex g) :=
  (Nat.cast_nonneg _).trans <| ncard_le_intersectionForm_mapFundamentalClass_of_isPseudoholomorphic
    hE f hf hJf g hg hJg (finite_setOf_apply_eq_of_injective_mfderiv hf hJf hdf hg hJg hdg hne)

/-- **Immersed closed curves with distinct images and intersection number zero are disjoint.** Under
the hypotheses of `TauCeti.intersectionForm_mapFundamentalClass_nonneg_of_range_ne`, the
intersection number `f_*[S₁] · g_*[S₂]` vanishes exactly when the images are disjoint. -/
theorem intersectionForm_mapFundamentalClass_eq_zero_iff_of_range_ne
    (hE : finrank ℝ E = 4) (f : C(S₁, X)) (hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f)
    (hJf : IsPseudoholomorphic (ofComplexManifold ℂ S₁) J f)
    (hdf : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I f x)) (g : C(S₂, X)) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S₂) J g)
    (hdg : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I g x)) (hne : range f ≠ range g) :
    ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl
        ((complexHomologicalOrientation S₁).mapFundamentalClass Complex.finrank_real_complex f)
        ((complexHomologicalOrientation S₂).mapFundamentalClass Complex.finrank_real_complex g) =
      0 ↔ Disjoint (range f) (range g) :=
  intersectionForm_mapFundamentalClass_eq_zero_iff_of_isPseudoholomorphic hE f hf hJf g hg hJg
    (finite_setOf_apply_eq_of_injective_mfderiv hf hJf hdf hg hJg hdg hne)

end Closed

end TauCeti
