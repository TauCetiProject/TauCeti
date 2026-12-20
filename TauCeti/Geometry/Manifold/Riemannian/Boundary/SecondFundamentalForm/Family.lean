/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Riemannian
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.SecondFundamentalForm.Smooth
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Family
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Family
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Geometry.Manifold.Boundary.Derivative
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# The boundary second fundamental form in a smooth metric family

A positive native smooth family of nondegenerate metrics determines a family of Riemannian
metrics with the same coefficients. The second fundamental form uses the native boundary
carrier and the Hessian of a fixed normal-coordinate function on each chart neighbourhood.

Joint continuity requires the parameter space to be a C¹ manifold. Strict-convexity openness
and compact stability are supplied by `Boundary.Convexity.Family`.

## Main results

* `ContMDiffNondegenerateMetricFamily.boundarySecondFundamentalForm`: the canonical slice form.
* `ContMDiffNondegenerateMetricFamily.continuous_boundarySecondFundamentalForm`: joint continuity
  in the metric parameter and boundary point.

The generic positive Riemannian slices and their coefficient equations are supplied by
`VectorBundle.NondegenerateMetric.Riemannian`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*.
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  (g : ContMDiffNondegenerateMetricFamily (𝓡∂ (n + 1)) M IP P)
  (hpos : ∀ q : P × M, ∀ v : TangentSpace (𝓡∂ (n + 1)) q.2,
    v ≠ 0 → 0 < g q v v)

/-- The boundary carries its native smooth manifold structure. -/
local instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
    ((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M

/-- The canonical second fundamental form of the boundary for a slice of the family.
It is a bilinear form on the native tangent space of the boundary manifold. -/
def boundarySecondFundamentalForm (p : P) (q : (𝓡∂ (n + 1)).boundary M) :
    LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :=
  let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
    ⟨(g.riemannianMetric hpos p).toRiemannianMetric⟩
  TauCeti.boundarySecondFundamentalForm q

/-- The family form is the existing boundary form with precisely the slice metric installed. -/
theorem boundarySecondFundamentalForm_def (p : P) (q : (𝓡∂ (n + 1)).boundary M) :
    g.boundarySecondFundamentalForm hpos p q =
      (let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
        ⟨(g.riemannianMetric hpos p).toRiemannianMetric⟩
       TauCeti.boundarySecondFundamentalForm q) := by
  rfl

private def gradientNorm (p : P) (f : M → ℝ) (x : M) : ℝ :=
  let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
    ⟨(g.riemannianMetric hpos p).toRiemannianMetric⟩
  ‖Manifold.mgradient (𝓡∂ (n + 1)) f x‖

private theorem gradientNorm_def (p : P) (f : M → ℝ) (x : M) :
    g.gradientNorm hpos p f x =
      (let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
        ⟨(g.riemannianMetric hpos p).toRiemannianMetric⟩
       ‖Manifold.mgradient (𝓡∂ (n + 1)) f x‖) := by
  rfl

private theorem continuousAt_inv_gradientNorm_normal
    (p₀ : P) {α : M} {q₀ : (𝓡∂ (n + 1)).boundary M}
    (hq : (q₀ : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source) :
    ContinuousAt (fun z : P × (𝓡∂ (n + 1)).boundary M ↦
      (g.gradientNorm hpos z.1
        (fun x ↦ -(chartAt (EuclideanHalfSpace (n + 1)) α x).val 0) z.2)⁻¹) (p₀, q₀) := by
  let c := chartAt (EuclideanHalfSpace (n + 1)) α
  let f : M → ℝ := fun x ↦ -(c x).val 0
  have hf : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 1 f c.source :=
    fun x hx ↦ (contMDiffAt_neg_chartAt_normal (k := ∞) hx).of_le
      (by simp) |>.contMDiffWithinAt
  have hsq := continuousOn_norm_sq_mgradient_family (s := Set.univ)
    (fun p ↦ (g.riemannianMetric hpos p).toContinuousRiemannianMetric)
    (g.contMDiff_riemannianMetric_inner hpos).continuous.continuousOn c.open_source hf
  have hΓ : Continuous (fun z : P × (𝓡∂ (n + 1)).boundary M ↦ (z.1, (z.2 : M))) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hn : ContinuousAt (fun z : P × (𝓡∂ (n + 1)).boundary M ↦
      g.gradientNorm hpos z.1 f z.2) (p₀, q₀) := by
    have hs := (hsq.continuousAt (x := (p₀, (q₀ : M))) ((isOpen_univ.prod c.open_source).mem_nhds
      ⟨mem_univ _, hq⟩)).comp_of_eq (hΓ.continuousAt (x := (p₀, q₀))) rfl
    refine (Real.continuous_sqrt.continuousAt.comp_of_eq hs rfl).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ ?_)
    let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
      ⟨(g.riemannianMetric hpos z.1).toRiemannianMetric⟩
    simp only [Function.comp_apply, gradientNorm_def]
    exact (Real.sqrt_sq (norm_nonneg (Manifold.mgradient (𝓡∂ (n + 1)) f (z.2 : M)))).symm
  apply hn.inv₀
  let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
    ⟨(g.riemannianMetric hpos p₀).toRiemannianMetric⟩
  exact norm_ne_zero_iff.mpr (TauCeti.mgradient_neg_chartAt_normal_ne_zero q₀.property hq)

variable [IsManifold IP 1 P]

private theorem continuousAt_boundarySecondFundamentalForm_apply
    {U W : (q : (𝓡∂ (n + 1)).boundary M) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q}
    (p₀ : P) {q₀ : (𝓡∂ (n + 1)).boundary M}
    (hU : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent 0 (T% U) q₀)
    (hW : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent 0 (T% W) q₀) :
    ContinuousAt (fun z : P × (𝓡∂ (n + 1)).boundary M ↦
      g.boundarySecondFundamentalForm hpos z.1 z.2 (U z.2) (W z.2)) (p₀, q₀) := by
  let c := chartAt (EuclideanHalfSpace (n + 1)) (q₀ : M)
  let f : M → ℝ := fun x ↦ -(c x).val 0
  have hf : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 2 f c.source :=
    fun x hx ↦ (contMDiffAt_neg_chartAt_normal (k := ∞) hx).of_le
      (by simp) |>.contMDiffWithinAt
  have hι := (isSmoothEmbedding_subtypeVal_boundary (n := n) (k := ∞) M).contMDiff
  have hΓ : ContMDiff (IP.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (IP.prod (𝓡∂ (n + 1))) 0
      (fun z : P × (𝓡∂ (n + 1)).boundary M ↦ (z.1, (z.2 : M))) :=
    contMDiff_fst.prodMk ((hι.of_le (by simp)).comp contMDiff_snd)
  have hH := (contMDiffOn_hessianForm_family (g.riemannianMetric hpos) c.open_source
    ((g.contMDiff_riemannianMetric_inner hpos).of_le (by simp)).contMDiffOn hf).contMDiffAt
    (x := (p₀, (q₀ : M)))
    ((isOpen_univ.prod c.open_source).mem_nhds ⟨mem_univ _, mem_chart_source _ _⟩)
  have hSnd : ContMDiffAt (IP.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 0 Prod.snd (p₀, q₀) := contMDiff_snd.contMDiffAt
  have hDU := ((hι q₀).mfderiv_apply_sectionAlong hU (by simp)).comp (p₀, q₀) hSnd
  have hDW := ((hι q₀).mfderiv_apply_sectionAlong hW (by simp)).comp (p₀, q₀) hSnd
  have hHWithin := (hH.comp (p₀, q₀) hΓ.contMDiffAt).contMDiffWithinAt (s := univ)
  have hpair := hHWithin.clm_bundle_apply₂_trivial
    hDU.contMDiffWithinAt hDW.contMDiffWithinAt
  have hpairAt := (contMDiffWithinAt_univ.mp hpair).continuousAt
  have hN := g.continuousAt_inv_gradientNorm_normal hpos p₀
    (mem_chart_source _ (q₀ : M))
  refine (hN.mul hpairAt).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_subtypeVal.comp continuous_snd).continuousAt.preimage_mem_nhds
    (c.open_source.mem_nhds (mem_chart_source _ (q₀ : M)))] with z hz
  let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
    ⟨(g.riemannianMetric hpos z.1).toRiemannianMetric⟩
  simpa only [boundarySecondFundamentalForm_def, gradientNorm_def,
    ModelWithCorners.hessianForm_apply, Pi.mul_apply, f]
    using (TauCeti.boundarySecondFundamentalForm_apply_of_mem_chart_source hz (U z.2) (W z.2))

/-- The canonical boundary second fundamental form is jointly continuous in the parameter
and boundary point, in the native bundle of continuous bilinear forms on `T∂M`. -/
theorem continuous_boundarySecondFundamentalForm :
    Continuous (fun z : P × (𝓡∂ (n + 1)).boundary M ↦ TotalSpace.mk'
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (E := fun q : (𝓡∂ (n + 1)).boundary M ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q →L[ℝ] ℝ) z.2
      (g.boundarySecondFundamentalForm hpos z.1 z.2).toContinuousBilinearMap) := by
  apply continuous_iff_continuousAt.2
  intro z₀
  let e := trivializationAt (EuclideanSpace ℝ (Fin n))
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) z₀.2
  let b := Module.Basis.ofVectorSpace ℝ (EuclideanSpace ℝ (Fin n))
  have hframe (i) {q} (hq : q ∈ e.baseSet) :
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent 0 (T% (e.localFrame b i)) q :=
    (e.contMDiffOn_localFrame_baseSet 0 b i).contMDiffAt (e.open_baseSet.mem_nhds hq)
  have hpair (i j) : ContinuousOn (fun z : P × (𝓡∂ (n + 1)).boundary M ↦
      g.boundarySecondFundamentalForm hpos z.1 z.2
        (e.localFrame b i z.2) (e.localFrame b j z.2)) (univ ×ˢ e.baseSet) :=
    fun z hz ↦ (g.continuousAt_boundarySecondFundamentalForm_apply hpos z.1
      (hframe i hz.2) (hframe j hz.2)).continuousWithinAt
  have hsection := contMDiffOn_bilinear_of_localFrame (e := e) b
    (J := IP.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
    (f := Prod.snd) (u := univ ×ˢ e.baseSet) contMDiffOn_snd (fun _ hz ↦ hz.2)
    (A := fun z ↦ (g.boundarySecondFundamentalForm hpos z.1 z.2).toContinuousBilinearMap)
    (fun i j ↦ by simpa only [LinearMap.toContinuousBilinearMap_apply] using
      contMDiffOn_zero_iff.2 (hpair i j))
  exact (hsection.contMDiffAt ((isOpen_univ.prod e.open_baseSet).mem_nhds
    ⟨mem_univ _, FiberBundle.mem_baseSet_trivializationAt' z₀.2⟩)).continuousAt

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
