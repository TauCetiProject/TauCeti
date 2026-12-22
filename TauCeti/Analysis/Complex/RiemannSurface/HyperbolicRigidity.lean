/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.LimitSet
public import TauCeti.Analysis.Complex.RiemannSurface.Marking
public import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Topology.MetricSpace.IsometricSMul
public import TauCeti.Topology.MetricSpace.Orbit.Quotient
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Complex.Fuchsian.Rigidity
import TauCeti.Geometry.Diffeomorphism.Composition
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.RiemannianConformality
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.CurvatureEquation
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry
import TauCeti.Geometry.Manifold.SmoothAmbientIsotopic.Composition

/-!
# Homotopy rigidity of biholomorphisms of closed hyperbolic surfaces

A biholomorphism of a closed Riemann surface preserves its compatible hyperbolic metric by
uniqueness of the curvature `-1` metric in its conformal class. The relative volume density
of the pulled-back metric is the conformal factor in real dimension two. An isometric
presentation by a Fuchsian quotient then transfers homotopy rigidity to the surface. In
particular a marked equivalence has at most one biholomorphic witness.

## Main declarations

* `Diffeomorph.toHyperbolicRiemannianIsometry` bundles the isometry induced by a biholomorphism.
* `Diffeomorph.eq_refl_of_homotopic_id_of_hyperbolicQuotient` gives the automorphism kernel.
* `TauCeti.MarkedRiemannSurface.eq_of_equivalent_witnesses_of_hyperbolicQuotient` gives uniqueness
  of the biholomorphic witness.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*,
  Chapter 1, §§1.3 and 1.5, and Chapter 2, §§2.1–2.4.
* The historical covering-homotopy ingredient for quotient rigidity is in
  [LowDimensionalTopology.Geometry.Auxiliary.Topology.Covering.HomotopicIdentityLift](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Auxiliary/Topology/Covering/HomotopicIdentityLift.lean).
-/

public section

open Bundle TauCeti UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup
open scoped ContDiff Manifold MatrixGroups TauCeti.ComplexManifold

noncomputable section

section Biholomorphism

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T3Space X] [PreconnectedSpace X] [CompactSpace X]

local instance : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
  IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero
    (inferInstance : IsManifold 𝓘(ℂ) 1 X)

variable (f : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)
  (G : HyperbolicMetric (I := 𝓘(ℝ, ℂ)) (M := X))
  (hG : ∀ x (v w : ℂ),
    G.metric.inner x (Complex.I • v) (Complex.I • w) = G.metric.inner x v w)

include hG in
private theorem hyperbolicMetric_inner_mfderiv_eq :
    let fR := f.restrictScalarsSelf ℝ
    ∀ x (v w : TangentSpace 𝓘(ℝ, ℂ) x),
      G.metric.inner (fR x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fR x v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fR x w) = G.metric.inner x v w := by
  intro fR
  have hReal : (⇑fR : X → X) = f.toHomeomorph :=
    (f.coe_restrictScalarsSelf ℝ).trans f.coe_toHomeomorph.symm
  let g := G.metric
  have hSmooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (∞ + 1) fR := by
    simpa only [ENat.coe_top_add_one] using fR.contMDiff
  have hInj (x : X) : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fR x) :=
    (fR.isInvertible_mfderiv (by simp)).injective
  let g' := g.pullback fR hSmooth hInj
  have hOrient x :
      (complexManifoldOrientation ℂ X).IsOrientationPreservingAt
        (complexManifoldOrientation ℂ X) f.toHomeomorph x := by
    rw [Diffeomorph.coe_toHomeomorph]
    exact f.isOrientationPreservingAt_complexManifoldOrientation ∞ x
  have hg : ∀ x (v w : ℂ), g.toRiemannianMetric.inner x (Complex.I • v) (Complex.I • w) =
      g.toRiemannianMetric.inner x v w := by
    simpa only [ContMDiffRiemannianMetric.toRiemannianMetric_inner] using hG
  have hScale :=
    (f.toHomeomorph.biholomorphic_iff_exists_pos_inner_mfderiv_eq_mul
      g.toRiemannianMetric g.toRiemannianMetric hg hg hOrient).1
      ⟨by simpa only [Diffeomorph.coe_toHomeomorph] using f.mdifferentiable (by simp),
        by simpa only [Diffeomorph.coe_toHomeomorph_symm] using f.symm.mdifferentiable (by simp)⟩
  let c := g.relativeVolumeDensity g'
  have hcSmooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ c :=
    g.contMDiff_relativeVolumeDensity g' le_rfl le_rfl
  have hcPos : ∀ x, 0 < c x := g.relativeVolumeDensity_pos g'
  have hRescale : g' = g.rescale c hcSmooth hcPos := by
    ext x v w
    obtain ⟨a, ha, h⟩ := hScale x
    have hInner (v w : TangentSpace 𝓘(ℝ, ℂ) x) : g'.inner x v w = a * g.inner x v w := by
      rw [show g'.inner x v w = _ from g.pullback_inner fR hSmooth hInj x v w, hReal]
      simpa only [ContMDiffRiemannianMetric.toRiemannianMetric_inner] using h v w
    have hSq : g'.inner x = Real.sqrt a ^ 2 • g.inner x := by
      ext v w
      simpa only [smul_apply, smul_eq_mul, Real.sq_sqrt ha.le]
        using hInner v w
    have hc := g.relativeVolumeDensity_eq_pow_of_inner_eq_sq_smul g' (Real.sqrt_pos.2 ha) hSq
    rw [Complex.finrank_real_complex, Real.sq_sqrt ha.le] at hc
    rw [ContMDiffRiemannianMetric.rescale_inner, show c x = a from hc]
    exact hInner v w
  have hCurvature (x : X) : g.scalarCurvature x = -2 :=
    G.scalarCurvature_metric_of_finrank_eq_two Complex.finrank_real_complex x
  have hPullbackCurvature (x : X) : g'.scalarCurvature x = -2 :=
    (g.scalarCurvature_pullback fR hSmooth hInj x).trans (hCurvature (fR x))
  have hcOne : c = fun _ ↦ 1 :=
    g.eq_of_scalarCurvature_rescale_eq Complex.finrank_real_complex hcSmooth hcPos
      contMDiff_const (fun _ ↦ one_pos) (show (-2 : ℝ) < 0 by norm_num)
      (fun x ↦ hRescale ▸ hPullbackCurvature x)
      (fun x ↦ by
        rw [g.rescale_one]
        exact hCurvature x)
  intro x v w
  have h := congrArg (fun k : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    (TangentSpace 𝓘(ℝ, ℂ) : X → Type _) ↦ k.inner x v w) hRescale
  simpa only [g', ContMDiffRiemannianMetric.pullback_inner, ContMDiffRiemannianMetric.rescale_inner,
    congrFun hcOne x, one_mul] using h

include hG in
/-- A biholomorphic automorphism of a closed Riemann surface is a Riemannian isometry for
its hyperbolic metric when the metric is compatible with the complex structure. -/
def _root_.Diffeomorph.toHyperbolicRiemannianIsometry :
    RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (WithMetric G.metric) (WithMetric G.metric) :=
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, ℂ) : X → Type _) :=
    ⟨G.metric.toRiemannianMetric⟩
  let fR : RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X X :=
    { toDiffeomorph := f.restrictScalarsSelf ℝ
      inner_mfderiv' := fun x v w ↦ by
        simp only [G.metric.inner_riemannianBundle]
        exact hyperbolicMetric_inner_mfderiv_eq f G hG x v w }
  let e := WithMetric.riemannianIsometry G.metric
  (e.trans fR).trans e.symm

/-- The Riemannian isometry acts by the original biholomorphism on the carrier. -/
@[simp]
theorem _root_.Diffeomorph.toHyperbolicRiemannianIsometry_apply (x : WithMetric G.metric) :
    f.toHyperbolicRiemannianIsometry G hG x =
      WithMetric.toWithMetric G.metric (f x.ofWithMetric) := by
  simp only [Diffeomorph.toHyperbolicRiemannianIsometry, RiemannianIsometry.trans_apply,
    WithMetric.coe_riemannianIsometry, WithMetric.coe_riemannianIsometry_symm]
  exact congrArg (WithMetric.toWithMetric G.metric)
    (congr_fun (f.coe_restrictScalarsSelf ℝ) x.ofWithMetric)

include hG in
/-- A biholomorphic automorphism homotopic to the identity is the identity when the compatible
hyperbolic metric presents the surface as a discrete torsion-free Fuchsian quotient with at least
three limit points. -/
theorem _root_.Diffeomorph.eq_refl_of_homotopic_id_of_hyperbolicQuotient
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    (e : letI : MetricSpace (WithMetric G.metric) :=
          TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) _
      WithMetric G.metric ≃ᵢ MulAction.orbitRel.Quotient (Γ.map toPGL) ℍ)
    (hΓ : 3 ≤ Γ.limitSet.encard)
    (hf : (ContinuousMap.ofClass f).Homotopic (ContinuousMap.id X)) :
    f = Diffeomorph.refl 𝓘(ℂ) X ∞ := by
  let : MetricSpace (WithMetric G.metric) := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) _
  let i : WithMetric G.metric ≃ᵢ WithMetric G.metric := f.toHyperbolicRiemannianIsometry G hG
  let q := (e.symm.trans i).trans e
  let a := e.symm.toHomeomorph.trans (WithMetric.homeomorph G.metric)
  have hApply (z : MulAction.orbitRel.Quotient (Γ.map toPGL) ℍ) :
      q z = a.symm (f (a z)) := by
    simp only [q, a, i, IsometryEquiv.trans_apply, Homeomorph.trans_apply,
      Homeomorph.symm_trans_apply,
      IsometryEquiv.coe_toHomeomorph, IsometryEquiv.coe_toHomeomorph_symm, IsometryEquiv.symm_symm,
      WithMetric.coe_homeomorph,
      WithMetric.coe_homeomorph_symm, IsometryClass.coe_coe,
      Diffeomorph.toHyperbolicRiemannianIsometry_apply]
  have hConj :
      a.symm.toContinuousMap.comp ((ContinuousMap.ofClass f).comp a.toContinuousMap) =
        ContinuousMap.ofClass q :=
    ContinuousMap.ext fun z ↦ (hApply z).symm
  have hHom := (ContinuousMap.Homotopic.refl a.symm.toContinuousMap).comp
    (hf.comp (ContinuousMap.Homotopic.refl a.toContinuousMap))
  rw [hConj, ContinuousMap.id_comp, Homeomorph.symm_comp_toContinuousMap] at hHom
  have hq := q.eq_refl_of_homotopic_id_of_three_le_encard_limitSet hHom hΓ
  apply Diffeomorph.ext
  intro x
  apply a.symm.injective
  simpa only [hApply, a.apply_symm_apply, IsometryEquiv.coe_eq_toEquiv, IsometryEquiv.refl,
    Equiv.refl_apply, Diffeomorph.coe_refl, id_eq] using
    DFunLike.congr_fun hq (a.symm x)

end Biholomorphism

namespace TauCeti.MarkedRiemannSurface

variable {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {o : Manifold.Orientation I S (Fin 2)} {X Y : MarkedRiemannSurface o}
  [T3Space X.carrier] [PreconnectedSpace X.carrier] [CompactSpace X.carrier]

/-- Two biholomorphic witnesses of the same marked equivalence agree if the source has a
compatible hyperbolic metric presented by a discrete torsion-free Fuchsian quotient with at least
three limit points. -/
theorem eq_of_equivalent_witnesses_of_hyperbolicQuotient
    (G : HyperbolicMetric (I := 𝓘(ℝ, ℂ)) (M := X.carrier))
    (hG : ∀ x (v w : ℂ),
      G.metric.inner x (Complex.I • v) (Complex.I • w) = G.metric.inner x v w)
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    (e : letI : MetricSpace (WithMetric G.metric) :=
          TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) _
      WithMetric G.metric ≃ᵢ MulAction.orbitRel.Quotient (Γ.map toPGL) ℍ)
    (hΓ : 3 ≤ Γ.limitSet.encard)
    {f g : X.carrier ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y.carrier}
    (hf : SmoothAmbientIsotopic (X.marking.trans (f.restrictScalars ℝ)).toContMDiffMap
      Y.marking.toContMDiffMap)
    (hg : SmoothAmbientIsotopic (X.marking.trans (g.restrictScalars ℝ)).toContMDiffMap
      Y.marking.toContMDiffMap) : f = g := by
  have hMarked := hf.trans hg.symm
  simp only [Diffeomorph.toContMDiffMap_trans] at hMarked
  have hfg := (SmoothAmbientIsotopic.precomp_iff_of_surjective
    X.marking.toContMDiffMap X.marking.surjective).mp hMarked
  let k := f.trans g.symm
  have hIsotopy : SmoothAmbientIsotopic (k.restrictScalars ℝ).toContMDiffMap
      (Diffeomorph.refl (𝓘(ℂ).restrictScalars ℝ) X.carrier ∞).toContMDiffMap := by
    simpa only [k, ← Diffeomorph.toContMDiffMap_trans, ← Diffeomorph.restrictScalars_trans,
      Diffeomorph.self_trans_symm, Diffeomorph.restrictScalars_refl] using
      hfg.postcomp (g.symm.restrictScalars ℝ)
  have hHomotopic :=
    (hIsotopy.ambientIsotopic.isotopic (k.restrictScalars ℝ).toHomeomorph.isEmbedding).homotopic
  have hDelta : (ContinuousMap.ofClass k).Homotopic
      (ContinuousMap.id X.carrier) := by
    convert hHomotopic using 1
    · exact ContinuousMap.ext fun x ↦ (congr_fun (k.coe_restrictScalars ℝ) x).symm
    · ext x
      simp only [ContinuousMap.id_apply, ContinuousMap.coe_ofClass, Diffeomorph.coe_coe,
        Diffeomorph.coe_refl, id_eq]
  have h := k.eq_refl_of_homotopic_id_of_hyperbolicQuotient G hG e hΓ hDelta
  simpa only [Diffeomorph.trans_assoc, Diffeomorph.symm_trans_self, Diffeomorph.trans_refl,
    Diffeomorph.refl_trans, k] using congrArg (fun a ↦ a.trans g) h

end TauCeti.MarkedRiemannSurface
