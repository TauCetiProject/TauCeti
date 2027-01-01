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
import Mathlib.Topology.DerivedSet
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Support
import TauCeti.Analysis.Calculus.FDeriv.PullbackEnd
import TauCeti.Analysis.Complex.RiemannSurface.HomologicalDegree
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Connected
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
of one curve. If `g` is critical at `b`, the index is at least two.

For compact `S₁` and `S₂` and finitely many coincidences, the homological intersection number
`f_*[S₁] · g_*[S₂]` is the sum of the intersection indices. It is therefore at least the number of
coincident pairs, and it vanishes only for disjoint curves. If it is at most one in absolute value,
then there is at most one coincidence `f(a) = g(b)`, and `g` is immersed at `b`; exchanging the two
curves, `f` is immersed at `a`.

For compact connected `S₁` and `S₂` and a nonconstant `f`, either there are finitely many
coincidences or the image of `g` is contained in that of `f`.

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

For the dichotomy, let `D` be the set of accumulation points of the closed set of coincidences. It
has no isolated points, since isolated coincidences do not accumulate at a coincidence
(`TauCeti.eventually_ne_of_eventually_isolated_of_isPseudoholomorphic`). So if `D` is not empty,
then it contains a pair `(a, b)` such that `f(a)` is none of the finitely many critical values of
`f`. By unique continuation the projection of `D` to `S₂` is open at such points. As it is closed,
and `S₂` without finitely many points is connected, it is all of `S₂`.

## Main results

* `TauCeti.exists_eventuallyEq_and_intersectionIndex_eq`: the intersection index of two continuous
  maps of Riemann surfaces into `X` is a local index in `ℂ²`, computed in the charts and in a
  complex frame.
* `TauCeti.intersectionIndex_pos_of_isPseudoholomorphic`: the intersection index at an isolated
  coincidence is positive.
* `TauCeti.intersectionIndex_pos_iff_of_isPseudoholomorphic`,
  `TauCeti.intersectionIndex_nonneg_of_isPseudoholomorphic`: it is nonnegative at every pair of
  points, and positive exactly at the isolated coincidences.
* `TauCeti.one_lt_intersectionIndex_of_isPseudoholomorphic`: it is at least two at an isolated
  coincidence where the second curve is critical.
* `TauCeti.finite_setOf_apply_eq_or_range_subset_range_of_isPseudoholomorphic`: closed curves have
  finitely many coincidences, or the image of one is contained in that of the other.
* `TauCeti.ncard_le_intersectionForm_mapFundamentalClass_of_isPseudoholomorphic`: closed curves
  with finitely many coincidences have at most `f_*[S₁] · g_*[S₂]` of them.
* `TauCeti.mfderiv_ne_zero_and_eq_of_abs_intersectionForm_mapFundamentalClass_le_one`: if
  `|f_*[S₁] · g_*[S₂]| ≤ 1`, then there is at most one coincidence, and `g` is immersed there.
* `TauCeti.intersectionForm_mapFundamentalClass_eq_zero_iff_of_isPseudoholomorphic`: for closed
  curves with finitely many coincidences, `f_*[S₁] · g_*[S₂]` vanishes exactly when the images are
  disjoint.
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

omit [I.Boundaryless] in
/-- In dimension four there is a complex frame for `J` at every point. -/
private theorem exists_frame [FiniteDimensional ℝ E] (hE : finrank ℝ E = 4) (x₀ : X) :
    ∃ Φ : (ℂ × ℂ) ≃L[ℝ] E, ∀ v, J.toEndomorphism x₀ (Φ v) = Φ (Complex.I • v) := by
  obtain ⟨Φ, hΦ⟩ :=
    ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_comp_I_smul_of_finrank_eq
      (V := ℂ × ℂ) (E := E) (J.toEndomorphism x₀)
      (ContinuousLinearMap.ext fun v ↦ J.apply_apply x₀ v)
      ((by simp : finrank ℝ (ℂ × ℂ) = 4).trans hE.symm)
  exact ⟨Φ, fun v ↦ congr($hΦ v)⟩

/-- The properties of the structure `J` read in the chart at `x₀` and in the frame `Φ` required
for the local theorem. -/
private theorem pullbackEnd_frame_props (x₀ : X) {Φ : (ℂ × ℂ) ≃L[ℝ] E}
    (hΦ : ∀ v, J.toEndomorphism x₀ (Φ v) = Φ (Complex.I • v)) :
    ContDiffAt ℝ 4 (Φ.toHomeomorph.toOpenPartialHomeomorph.pullbackEnd (J.inChart x₀))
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

omit [IsManifold I ∞ X] [I.Boundaryless] in
private theorem frameCurve_chartAt {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {u : S → X}
    {x : S} {x₀ : X} (Φ : (ℂ × ℂ) ≃L[ℝ] E) (hx : u x = x₀) :
    frameCurve I x₀ Φ u x (chartAt ℂ x x) = Φ.symm (extChartAt I x₀ x₀) := by
  simp [frameCurve, hx]

omit [IsManifold I ∞ X] [I.Boundaryless] in
/-- At a critical point of a curve, its expression in charts and in a frame is critical. -/
private theorem fderiv_frameCurve_eq_zero [IsManifold I 1 X] {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S] {u : S → X} {x : S} (hu : ContinuousAt u x)
    (h : mfderiv 𝓘(ℝ, ℂ) I u x = 0) {x₀ : X} (hx : u x = x₀) (Φ : (ℂ × ℂ) ≃L[ℝ] E) :
    fderiv ℝ (frameCurve I x₀ Φ u x) (chartAt ℂ x x) = 0 := by
  subst hx
  have hw : frameCurve I (u x) Φ u x =
      Φ.symm ∘ extChartAt I (u x) ∘ u ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm := by
    funext z
    simp [frameCurve]
  have h' := (hu.fderivWithin_extChartAt_comp_extChartAt_symm_eq_zero_iff
    (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) x) (mem_extChartAt_source (I := I) (u x))).2 h
  rw [ModelWithCorners.range_eq_univ, fderivWithin_univ] at h'
  rw [hw, Φ.symm.comp_fderiv]
  exact (congrArg _ h').trans (ContinuousLinearMap.comp_zero _)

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

/-- Two discs `u₁` and `u₂` in `ℂ²` with `u₁(a) = u₂(b)`, of class `C⁴` and holomorphic near `a` and
`b` for an almost complex structure `K` of class `C⁴` which is `i` at the common point. -/
private structure IsDiscPair (K : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (u₁ u₂ : ℂ → ℂ × ℂ) (a b : ℂ) :
    Prop where
  structure_contDiffAt : ContDiffAt ℝ 4 K (u₁ a)
  structure_center (v : ℂ × ℂ) : K (u₁ a) v = Complex.I • v
  sq_eq : ∀ᶠ x in 𝓝 (u₁ a), ∀ v, K x (K x v) = -v
  contDiffAt_left : ContDiffAt ℝ 4 u₁ a
  cauchyRiemann_left : ∀ᶠ z in 𝓝 a, fderiv ℝ u₁ z 1 + K (u₁ z) (fderiv ℝ u₁ z Complex.I) = 0
  contDiffAt_right : ContDiffAt ℝ 4 u₂ b
  cauchyRiemann_right : ∀ᶠ z in 𝓝 b, fderiv ℝ u₂ z 1 + K (u₂ z) (fderiv ℝ u₂ z Complex.I) = 0
  apply_eq : u₁ a = u₂ b

/-- At a coincidence, two pseudoholomorphic curves in dimension four read in charts and in a
suitable complex frame are a pair of pseudoholomorphic discs in `ℂ²`. -/
private theorem exists_isDiscPair_frameCurve [FiniteDimensional ℝ E] (hE : finrank ℝ E = 4)
    {S₁ S₂ : Type*} [TopologicalSpace S₁] [ChartedSpace ℂ S₁] [IsManifold 𝓘(ℂ) ∞ S₁]
    [TopologicalSpace S₂] [ChartedSpace ℂ S₂] [IsManifold 𝓘(ℂ) ∞ S₂] {f : S₁ → X} {g : S₂ → X}
    (hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f) (hJf : IsPseudoholomorphic (ofComplexManifold ℂ S₁) J f)
    (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g) (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S₂) J g)
    {a : S₁} {b : S₂} (hab : f a = g b) :
    ∃ (Φ : (ℂ × ℂ) ≃L[ℝ] E) (K : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ),
      (∀ v, J.toEndomorphism (f a) (Φ v) = Φ (Complex.I • v)) ∧
      IsDiscPair K (frameCurve I (f a) Φ f a) (frameCurve I (f a) Φ g b)
        (chartAt ℂ a a) (chartAt ℂ b b) := by
  obtain ⟨Φ, hΦ⟩ := exists_frame (J := J) hE (f a)
  have ha₀ := frameCurve_chartAt (I := I) (u := f) (x := a) Φ rfl
  have hb₀ := frameCurve_chartAt (I := I) Φ hab.symm
  obtain ⟨hK, hKi, hKK⟩ := pullbackEnd_frame_props (f a) hΦ
  obtain ⟨hu₁, hCR₁⟩ := frameCurve_props hf hJf rfl Φ
  obtain ⟨hu₂, hCR₂⟩ := frameCurve_props hg hJg hab.symm Φ
  exact ⟨Φ, _, hΦ, ha₀ ▸ hK, ha₀ ▸ hKi, ha₀ ▸ hKK, hu₁, hCR₁, hu₂, hCR₂, ha₀.trans hb₀.symm⟩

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

/-- The intersection index of two pseudoholomorphic curves at an isolated coincidence is the local
index, at an isolated zero, of the difference of a pair of pseudoholomorphic discs in `ℂ²`. -/
private theorem exists_isDiscPair_and_intersectionIndex_eq (hE : finrank ℝ E = 4) (f : C(S₁, X))
    (hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f) (hJf : IsPseudoholomorphic (ofComplexManifold ℂ S₁) J f)
    (g : C(S₂, X)) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S₂) J g) {a : S₁} {b : S₂} (hab : f a = g b)
    (hiso : ∀ᶠ q in 𝓝[≠] (a, b), f q.1 ≠ g q.2) :
    ∃ (Φ : (ℂ × ℂ) ≃L[ℝ] E) (K : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (G : C(ℂ × ℂ, ℂ × ℂ)),
      IsDiscPair K (frameCurve I (f a) Φ f a) (frameCurve I (f a) Φ g b)
        (chartAt ℂ a a) (chartAt ℂ b b) ∧
      (∀ᶠ q in 𝓝 (chartAt ℂ a a, chartAt ℂ b b),
        G q = frameCurve I (f a) Φ f a q.1 - frameCurve I (f a) Φ g b q.2) ∧
      (∀ᶠ q in 𝓝[≠] (chartAt ℂ a a, chartAt ℂ b b), G q ≠ 0) ∧
      ((complexHomologicalOrientation S₁).prod Complex.finrank_real_complex
        (complexHomologicalOrientation S₂)).intersectionIndex
          ((J.orientation hE).toHomologicalOrientation hE) (f.comp .fst) (g.comp .snd) (a, b) =
        ((complexHomologicalOrientation ℂ).prod Complex.finrank_real_complex
          (complexHomologicalOrientation ℂ)).localIndex
            ((complexHomologicalOrientation ℂ).prod Complex.finrank_real_complex
              (complexHomologicalOrientation ℂ)) G (chartAt ℂ a a, chartAt ℂ b b) := by
  obtain ⟨Φ, K, hΦ, hK⟩ := exists_isDiscPair_frameCurve (J := J) hE hf hJf hg hJg hab
  obtain ⟨G, hG, hGi⟩ := exists_eventuallyEq_and_intersectionIndex_eq (J := J) hE f g hab Φ hΦ
  refine ⟨Φ, K, G, hK, hG, ?_, hGi⟩
  filter_upwards [eventually_frameCurve_sub_ne_zero (I := I) f.continuous g.continuous hab Φ hiso,
    hG.filter_mono nhdsWithin_le_nhds] with q hq hGq
  rwa [hGq]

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
  obtain ⟨Φ, K, G, h, hG, hG0, hGi⟩ :=
    exists_isDiscPair_and_intersectionIndex_eq hE f hf hJf g hg hJg hab hiso
  rw [hGi]
  exact localIndex_pos_of_eventually_eq_sub_of_cauchyRiemann (by simp) _
    (h.structure_contDiffAt.of_le (by norm_num)) h.structure_center h.sq_eq h.contDiffAt_left
    h.cauchyRiemann_left h.contDiffAt_right h.cauchyRiemann_right h.apply_eq hG hG0

/-- **Critical branches meet with multiplicity.** Let `X` be a manifold of dimension four with a
smooth almost complex structure `J`, and let `f` and `g` be `J`-holomorphic maps of class `C¹` from
Riemann surfaces. If `(a, b)` is an isolated solution of `f(a) = g(b)` and `b` is a critical point
of `g`, then the intersection index of `f` and `g` at `(a, b)`, for the complex orientations, is at
least two. The curve `f` may be critical at `a` too. -/
theorem one_lt_intersectionIndex_of_isPseudoholomorphic (hE : finrank ℝ E = 4) (f : C(S₁, X))
    (hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f) (hJf : IsPseudoholomorphic (ofComplexManifold ℂ S₁) J f)
    (g : C(S₂, X)) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S₂) J g) {a : S₁} {b : S₂} (hab : f a = g b)
    (hcrit : mfderiv 𝓘(ℝ, ℂ) I g b = 0) (hiso : ∀ᶠ q in 𝓝[≠] (a, b), f q.1 ≠ g q.2) :
    1 < ((complexHomologicalOrientation S₁).prod Complex.finrank_real_complex
      (complexHomologicalOrientation S₂)).intersectionIndex
        ((J.orientation hE).toHomologicalOrientation hE) (f.comp .fst) (g.comp .snd) (a, b) := by
  obtain ⟨Φ, K, G, h, hG, hG0, hGi⟩ :=
    exists_isDiscPair_and_intersectionIndex_eq hE f hf hJf g hg hJg hab hiso
  rw [hGi]
  exact one_lt_localIndex_of_eventually_eq_sub_of_cauchyRiemann (by simp) _
    h.structure_contDiffAt h.structure_center h.sq_eq h.contDiffAt_left h.cauchyRiemann_left
    h.contDiffAt_right h.cauchyRiemann_right h.apply_eq
    (fderiv_frameCurve_eq_zero g.continuous.continuousAt hcrit hab.symm Φ) hG hG0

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

/-! ### Finiteness of coincidences -/

section Finiteness

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  {S₁ S₂ : Type*} [TopologicalSpace S₁] [ChartedSpace ℂ S₁] [IsManifold 𝓘(ℂ) ∞ S₁]
  [TopologicalSpace S₂] [ChartedSpace ℂ S₂] [IsManifold 𝓘(ℂ) ∞ S₂] {f : S₁ → X} {g : S₂ → X}

/-- **Isolated coincidences of pseudoholomorphic curves do not accumulate at a coincidence.** Let
`f` and `g` be `J`-holomorphic maps of class `C¹` from Riemann surfaces to an almost complex
four-manifold, with `f(a) = g(b)`. If the coincidences near `(a, b)`, other than `(a, b)`, are
isolated, then so is `(a, b)`. Both curves may be critical there. -/
theorem eventually_ne_of_eventually_isolated_of_isPseudoholomorphic (hE : finrank ℝ E = 4)
    (hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f) (hJf : IsPseudoholomorphic (ofComplexManifold ℂ S₁) J f)
    (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g) (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S₂) J g)
    {a : S₁} {b : S₂} (hab : f a = g b)
    (hiso : ∀ᶠ q in 𝓝[≠] (a, b), f q.1 = g q.2 → ∀ᶠ p in 𝓝[≠] q, f p.1 ≠ g p.2) :
    ∀ᶠ q in 𝓝[≠] (a, b), f q.1 ≠ g q.2 := by
  obtain ⟨Φ, K, -, h⟩ := exists_isDiscPair_frameCurve (J := J) hE hf hJf hg hJg hab
  let e := (chartAt ℂ a).prod (chartAt ℂ b)
  have heab : (a, b) ∈ e.source := ⟨mem_chart_source ℂ a, mem_chart_source ℂ b⟩
  -- Near `(a, b)`, coincidences of the curves are coincidences of the curves read in charts.
  have hs : ∀ᶠ q in 𝓝 (a, b), q ∈ e.source ∧ (frameCurve I (f a) Φ f a (e q).1 =
      frameCurve I (f a) Φ g b (e q).2 ↔ f q.1 = g q.2) := by
    filter_upwards [e.open_source.mem_nhds heab,
      (hf.continuous.comp continuous_fst).continuousAt.eventually_mem
        (extChartAt_source_mem_nhds (I := I) (f a)),
      (hg.continuous.comp continuous_snd).continuousAt.eventually_mem
        (hab ▸ extChartAt_source_mem_nhds (I := I) (f a) :
          (extChartAt I (f a)).source ∈ 𝓝 (g b))] with q hq hq₁ hq₂
    have h₁ : (chartAt ℂ a).symm (e q).1 = q.1 := (chartAt ℂ a).left_inv hq.1
    have h₂ : (chartAt ℂ b).symm (e q).2 = q.2 := (chartAt ℂ b).left_inv hq.2
    rw [frameCurve, frameCurve, h₁, h₂, Φ.symm.injective.eq_iff]
    exact ⟨hq, (extChartAt I (f a)).injOn.eq_iff hq₁ hq₂⟩
  have hsymm := e.tendsto_symm_nhdsNE heab
  have key := eventually_ne_of_eventually_isolated_of_cauchyRiemann h.structure_contDiffAt
    h.structure_center h.sq_eq h.contDiffAt_left h.cauchyRiemann_left h.contDiffAt_right
    h.cauchyRiemann_right h.apply_eq (by
      filter_upwards [hsymm.eventually (hiso.and (hs.eventually_nhds.filter_mono
        nhdsWithin_le_nhds)), mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds
          (e.map_source heab))] with q hq hqt heq
      have hqs := hq.2.self_of_nhds
      have hqe : e (e.symm q) = q := e.right_inv hqt
      have hiso' := hq.1 (hqs.2.1 (hqe.symm ▸ heq))
      have ht := e.tendsto_symm_nhdsNE hqs.1
      rw [hqe] at ht
      filter_upwards [ht.eventually (hiso'.and (hq.2.filter_mono nhdsWithin_le_nhds)),
        mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds hqt)] with p hp hpt hpeq
      exact hp.1 (hp.2.2.1 ((e.right_inv hpt).symm ▸ hpeq)))
  have ht : Tendsto e (𝓝[≠] (a, b)) (𝓝[≠] (chartAt ℂ a a, chartAt ℂ b b)) :=
    e.tendsto_nhdsNE heab
  filter_upwards [ht.eventually key, hs.filter_mono nhdsWithin_le_nhds] with q hq hqs heq
  exact hq (hqs.2.2 heq)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ X] [IsManifold 𝓘(ℂ) ∞ S₁]
  [IsManifold 𝓘(ℂ) ∞ S₂] [ChartedSpace H X] [TopologicalSpace X] in
/-- If the germ of `g` at `b` factors through the germ of `f` at `a`, then coincidences of `f` and
`g` accumulate at `(a, b)`. -/
private theorem accPt_of_germFactorsThrough {a : S₁} {b : S₂}
    (h : RiemannSurface.GermFactorsThrough g b f a) :
    AccPt (a, b) (𝓟 {q : S₁ × S₂ | f q.1 = g q.2}) := by
  have : PerfectSpace S₂ := ChartedSpace.perfectSpace (H := ℂ)
  have : (𝓝[≠] b).NeBot := perfectSpace_iff_forall_not_isolated.1 this b
  obtain ⟨φ, rfl, hφ, hφg⟩ := RiemannSurface.germFactorsThrough_iff.1 h
  have ht : Tendsto (fun y ↦ (φ y, y)) (𝓝[≠] b) (𝓝[≠] (φ b, b)) := tendsto_nhdsWithin_iff.2
    ⟨(hφ.self_of_nhds.continuousAt.prodMk continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ h h' ↦ h (congrArg Prod.snd h')⟩
  exact accPt_iff_frequently_nhdsNE.2 (ht.frequently
    ((hφg.mono fun y hy ↦ hy.symm).filter_mono nhdsWithin_le_nhds).frequently)

/-- At an accumulation point `(a, b)` of coincidences where `f` is immersed, all points near `b` are
second coordinates of accumulation points. -/
private theorem eventually_mem_image_snd_derivedSet [T2Space X] (hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f)
    (hJf : IsPseudoholomorphic (ofComplexManifold ℂ S₁) J f) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S₂) J g) {a : S₁} {b : S₂}
    (hfib : (f ⁻¹' {g b}).Finite) (hdf : mfderiv 𝓘(ℝ, ℂ) I f a ≠ 0)
    (hacc : AccPt (a, b) (𝓟 {q : S₁ × S₂ | f q.1 = g q.2})) :
    ∀ᶠ y in 𝓝 b, y ∈ Prod.snd '' derivedSet {q : S₁ × S₂ | f q.1 = g q.2} := by
  have : T1Space S₁ := ChartedSpace.t1Space ℂ S₁
  have hgerm : RiemannSurface.GermFactorsThrough g b f a := by
    refine germFactorsThrough_of_frequently_mem_image ((hJf.contMDiff hf).of_le (by simp)) hJf hg
      hJg hdf fun s hs ↦ ?_
    -- Coincidences near `(a, b)` have second coordinate `b` only at `(a, b)`.
    have hfib' : ∀ᶠ x in 𝓝 a, f x = g b → x = a := by
      filter_upwards [(hfib.subset (sdiff_subset (t := {a}))).isClosed.isOpen_compl.mem_nhds
        (x := a) fun h ↦ h.2 rfl] with x hx hxb
      exact by_contra fun hne ↦ hx ⟨hxb, hne⟩
    have hev : ∀ᶠ q in 𝓝[≠] (a, b), f q.1 = g q.2 → g q.2 ∈ f '' s ∧ q.2 ∈ ({b}ᶜ : Set S₂) := by
      filter_upwards [((continuousAt_fst (p := (a, b))).eventually (hfib'.and hs)).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hqab heq
      exact ⟨⟨q.1, hq.2, heq⟩, fun hqb ↦ hqab (Prod.ext (hq.1 (hqb ▸ heq)) hqb)⟩
    exact frequently_nhdsWithin_iff.2 ((continuousAt_snd (p := (a, b))).tendsto.frequently
      (((accPt_iff_frequently_nhdsNE.1 hacc).mp hev).filter_mono nhdsWithin_le_nhds))
  filter_upwards [hgerm.eventually_exists_germFactorsThrough univ_mem] with y hy
  obtain ⟨x, -, hx⟩ := hy
  exact ⟨(x, y), accPt_of_germFactorsThrough hx, rfl⟩

/-- The set of accumulation points of coincidences has no isolated points. -/
private theorem accPt_derivedSet (hE : finrank ℝ E = 4) (hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f)
    (hJf : IsPseudoholomorphic (ofComplexManifold ℂ S₁) J f) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S₂) J g) {q : S₁ × S₂} (hq : f q.1 = g q.2)
    (hacc : AccPt q (𝓟 {q : S₁ × S₂ | f q.1 = g q.2})) :
    AccPt q (𝓟 (derivedSet {q : S₁ × S₂ | f q.1 = g q.2})) := by
  by_contra h
  rw [accPt_iff_frequently_nhdsNE, not_frequently] at h
  refine accPt_iff_frequently_nhdsNE.1 hacc
    (eventually_ne_of_eventually_isolated_of_isPseudoholomorphic hE hf hJf hg hJg hq
      (h.mono fun p hp _ ↦ ?_))
  exact not_frequently.1 fun h' ↦ hp (accPt_iff_frequently_nhdsNE.2 h')

/-- **Closed pseudoholomorphic curves, singular ones included, meet finitely often or overlap.** Let
`f : S₁ → X` and `g : S₂ → X` be `J`-holomorphic maps of class `C¹` from compact connected Riemann
surfaces to an almost complex four-manifold, with `f` nonconstant. Both may have critical points.
Then there are finitely many pairs `(x, y)` with `f x = g y`, or the image of `g` is contained in
the image of `f`. -/
theorem finite_setOf_apply_eq_or_range_subset_range_of_isPseudoholomorphic [T2Space X]
    [CompactSpace S₁] [PreconnectedSpace S₁] [CompactSpace S₂] [PreconnectedSpace S₂]
    (hE : finrank ℝ E = 4) (hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f)
    (hJf : IsPseudoholomorphic (ofComplexManifold ℂ S₁) J f) (hfne : ∃ x₁ x₂, f x₁ ≠ f x₂)
    (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g) (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S₂) J g) :
    {q : S₁ × S₂ | f q.1 = g q.2}.Finite ∨ range g ⊆ range f := by
  set C := {q : S₁ × S₂ | f q.1 = g q.2}
  refine or_iff_not_imp_left.2 fun hinf ↦ ?_
  have hC : IsClosed C := isClosed_eq (hf.continuous.comp continuous_fst)
    (hg.continuous.comp continuous_snd)
  have hDC : derivedSet C ⊆ C := (isClosed_iff_derivedSet_subset C).1 hC
  obtain ⟨q₀, -, hq₀⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_univ
    (subset_univ C)
  by_cases hgne : ∃ y₁ y₂, g y₁ ≠ g y₂
  swap
  · push Not at hgne
    rintro _ ⟨y, rfl⟩
    exact ⟨q₀.1, (hDC hq₀).trans (hgne _ _)⟩
  have : T1Space S₁ := ChartedSpace.t1Space ℂ S₁
  have : T1Space S₂ := ChartedSpace.t1Space ℂ S₂
  have : PerfectSpace S₂ := ChartedSpace.perfectSpace (H := ℂ)
  have := perfectSpace_iff_forall_not_isolated.1 this
  -- The finitely many points of `S₂` mapped to critical values of `f`.
  set F : Set S₂ := g ⁻¹' (f '' {x | mfderiv 𝓘(ℝ, ℂ) I f x = 0})
  have hfibf := finite_preimage_singleton_of_isPseudoholomorphic hf hJf hfne
  have hF : F.Finite := ((finite_setOf_mfderiv_eq_zero_of_isPseudoholomorphic hf hJf
    hfne).image f).preimage' fun y _ ↦
      finite_preimage_singleton_of_isPseudoholomorphic hg hJg hgne y
  -- The second coordinates of the accumulation points form a closed set, open away from `F`.
  set A : Set S₂ := Prod.snd '' derivedSet C
  have hA : IsClosed A := isClosedMap_snd_of_compactSpace _ (isClosed_derivedSet C)
  have hAF {y : S₂} (hy : y ∈ A) (hyF : y ∉ F) : y ∈ interior A := by
    obtain ⟨q, hq, rfl⟩ := hy
    exact mem_interior_iff_mem_nhds.2 (eventually_mem_image_snd_derivedSet hf hJf hg hJg
      (hfibf _) (fun h ↦ hyF ⟨q.1, h, hDC hq⟩) hq)
  -- Accumulation points do not all lie over `F`, as they accumulate themselves.
  have hne : (Fᶜ ∩ interior A).Nonempty := by
    obtain ⟨q, hq, hqF⟩ : ∃ q ∈ derivedSet C, q.2 ∉ F := by
      by_contra! h
      refine Set.Infinite.of_accPt (accPt_derivedSet hE hf hJf hg hJg (hDC hq₀) hq₀) ?_
      refine (((hF.image g).preimage' fun y _ ↦ hfibf y).prod hF).subset fun q hq ↦ ?_
      exact ⟨⟨q.2, h q hq, (hDC hq).symm⟩, h q hq⟩
    exact ⟨q.2, hqF, hAF ⟨q, hq, rfl⟩ hqF⟩
  have hsub : Fᶜ ⊆ interior A := (isPreconnected_compl_of_isDiscrete_of_one_lt_rank (E := ℂ)
    (by simp) hF.isClosed hF.isDiscrete).subset_of_closure_inter_subset isOpen_interior hne
      fun y hy ↦ hAF (closure_minimal interior_subset hA hy.1) hy.2
  have hAu : A = univ := by
    refine eq_univ_of_univ_subset ?_
    rw [← (dense_univ.sdiff_finite hF).closure_eq, ← compl_eq_univ_sdiff]
    exact closure_minimal (hsub.trans interior_subset) hA
  rintro _ ⟨y, rfl⟩
  obtain ⟨q, hq, rfl⟩ : y ∈ A := hAu ▸ mem_univ y
  exact ⟨q.1, hDC hq⟩

end Finiteness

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
indices. Each of these is positive, and greater than one at the critical points of the second
curve. -/
private theorem exists_intersectionForm_eq_sum (hE : finrank ℝ E = 4) (f : C(S₁, X))
    (hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f) (hJf : IsPseudoholomorphic (ofComplexManifold ℂ S₁) J f)
    (g : C(S₂, X)) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S₂) J g)
    (hfin : {q : S₁ × S₂ | f q.1 = g q.2}.Finite) :
    ∃ m : S₁ × S₂ → ℤ, (∀ q ∈ hfin.toFinset, 0 < m q) ∧
      (∀ q ∈ hfin.toFinset, mfderiv 𝓘(ℝ, ℂ) I g q.2 = 0 → 1 < m q) ∧
      ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl
        ((complexHomologicalOrientation S₁).mapFundamentalClass Complex.finrank_real_complex f)
        ((complexHomologicalOrientation S₂).mapFundamentalClass Complex.finrank_real_complex g) =
      ∑ q ∈ hfin.toFinset, m q := by
  let _ : ChartedSpace (ℂ × ℂ) (S₁ × S₂) := prodChartedSpace ℂ S₁ ℂ S₂
  have : Orientable I X := ⟨⟨J.orientation rfl⟩⟩
  exact ⟨_, fun q hq ↦ intersectionIndex_pos_of_isPseudoholomorphic hE f hf hJf g hg hJg
      (hfin.mem_toFinset.1 hq) (nhdsNE_le_cofinite q hfin.compl_mem_cofinite),
    fun q hq hcrit ↦ one_lt_intersectionIndex_of_isPseudoholomorphic hE f hf hJf g hg hJg
      (hfin.mem_toFinset.1 hq) hcrit (nhdsNE_le_cofinite q hfin.compl_mem_cofinite),
    HomologicalOrientation.intersectionForm_mapFundamentalClass_eq_sum_intersectionIndex I _ hE
      _ _ Complex.finrank_real_complex Complex.finrank_real_complex f g hfin⟩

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
  obtain ⟨m, hm, -, hsum⟩ := exists_intersectionForm_eq_sum hE f hf hJf g hg hJg hfin
  rw [hsum, ncard_eq_toFinset_card _ hfin, Finset.cast_card]
  exact Finset.sum_le_sum fun q hq ↦ Int.add_one_le_of_lt (hm q hq)

/-- **Closed curves of intersection number one meet once, at a regular point.** Let `X` be a closed
connected oriented four-manifold with an almost complex structure `J`, and let `f : S₁ → X` and
`g : S₂ → X` be `J`-holomorphic maps from compact Riemann surfaces, possibly singular, with finitely
many coincidences and `|f_*[S₁] · g_*[S₂]| ≤ 1`. If `f a = g b`, then `g` is immersed at `b`, and
`(a, b)` is the only coincidence. No compatibility of the orientation of `X` with `J` is needed. -/
theorem mfderiv_ne_zero_and_eq_of_abs_intersectionForm_mapFundamentalClass_le_one
    (hE : finrank ℝ E = 4) (o : HomologicalOrientation X E 4) (f : C(S₁, X))
    (hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f) (hJf : IsPseudoholomorphic (ofComplexManifold ℂ S₁) J f)
    (g : C(S₂, X)) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S₂) J g)
    (hfin : {q : S₁ × S₂ | f q.1 = g q.2}.Finite)
    (h : |o.intersectionForm hE rfl
      ((complexHomologicalOrientation S₁).mapFundamentalClass Complex.finrank_real_complex f)
      ((complexHomologicalOrientation S₂).mapFundamentalClass Complex.finrank_real_complex g)| ≤ 1)
    {a : S₁} {b : S₂} (hab : f a = g b) :
    mfderiv 𝓘(ℝ, ℂ) I g b ≠ 0 ∧ ∀ a' b', f a' = g b' → a' = a ∧ b' = b := by
  obtain ⟨m, hm, hm', hsum⟩ := exists_intersectionForm_eq_sum hE f hf hJf g hg hJg hfin
  rw [← HomologicalOrientation.abs_intersectionForm_eq o hE rfl
    ((J.orientation hE).toHomologicalOrientation hE), hsum] at h
  replace h := (le_abs_self _).trans h
  have hq : (a, b) ∈ hfin.toFinset := hfin.mem_toFinset.2 hab
  refine ⟨fun hcrit ↦ (hm' _ hq hcrit).not_ge
    ((Finset.single_le_sum (fun q hq ↦ (hm q hq).le) hq).trans h), fun a' b' hab' ↦ ?_⟩
  have hcard : hfin.toFinset.card ≤ 1 := by
    have := Finset.card_nsmul_le_sum hfin.toFinset m 1 fun q hq ↦ Int.add_one_le_of_lt (hm q hq)
    simp only [nsmul_eq_mul, mul_one] at this
    lia
  exact Prod.mk.inj (Finset.card_le_one.1 hcard (a', b') (hfin.mem_toFinset.2 hab') _ hq)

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
