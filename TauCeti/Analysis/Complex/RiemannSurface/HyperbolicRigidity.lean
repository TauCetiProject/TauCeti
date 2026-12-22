/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

A biholomorphism from a closed Riemann surface is an isometry for compatible hyperbolic
metrics by uniqueness of the curvature `-1` metric in the source's conformal class. The relative
volume density of the pulled-back metric is the conformal factor in real dimension two. A compact
Fuchsian quotient has full limit set, so an isometric quotient presentation transfers homotopy
rigidity to the surface. In particular a marked equivalence has at most one biholomorphic witness.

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

private theorem eq_rescale_relativeVolumeDensity_of_finrank_eq_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ E K}
    {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
    (g g' : ContMDiffRiemannianMetric J ∞ E (fun x : M ↦ TangentSpace J x))
    (hE : Module.finrank ℝ E = 2)
    (h : ∀ x, ∃ a : ℝ, 0 < a ∧ g'.inner x = a • g.inner x) :
    g' = g.rescale (g.relativeVolumeDensity g')
      (g.contMDiff_relativeVolumeDensity g' le_rfl le_rfl) (g.relativeVolumeDensity_pos g') := by
  ext x v w
  obtain ⟨a, ha, hInner⟩ := h x
  have hc := g.relativeVolumeDensity_eq_pow_of_inner_eq_sq_smul g' (Real.sqrt_pos.2 ha)
    (by simpa only [Real.sq_sqrt ha.le] using hInner)
  rw [hE, Real.sq_sqrt ha.le] at hc
  simp only [hInner, ContMDiffRiemannianMetric.rescale_inner, hc, smul_apply, smul_eq_mul]

private theorem three_le_encard_limitSet_of_compactSpace (Γ : Subgroup PSL(2, ℝ))
    [CompactSpace (MulAction.orbitRel.Quotient (Γ.map toPGL) ℍ)] : 3 ≤ Γ.limitSet.encard := by
  let base : MulAction.orbitRel.Quotient (Γ.map toPGL) ℍ := ⟦UpperHalfPlane.I⟧
  obtain ⟨r, hr⟩ := isCompact_univ.isBounded.subset_ball base
  have h : Set.univ ⊆ Γ.limitSet := by
    rw [Γ.limitSet_eq_idealBoundary_orbit UpperHalfPlane.I,
      ← TauCeti.UpperHalfPlane.idealBoundary_univ]
    refine TauCeti.UpperHalfPlane.idealBoundary_subset_of_forall_exists_dist_le (C := r) ?_
    intro z _
    have hz := Metric.mem_ball.mp (hr (Set.mem_univ (⟦z⟧ : _)))
    dsimp only [base] at hz
    rw [MulAction.orbitRel.Quotient.dist_mk_mk_eq_infDist] at hz
    obtain ⟨_, ⟨g, rfl⟩, hdist⟩ :=
      (Metric.infDist_lt_iff (MulAction.nonempty_orbit _)).mp hz
    obtain ⟨γ, hγ, hmap⟩ := Subgroup.mem_map.mp g.property
    refine ⟨(⟨γ, hγ⟩ : Γ) • UpperHalfPlane.I, MulAction.mem_orbit _ _, ?_⟩
    simpa only [Subgroup.smul_def, ← hmap, UpperHalfPlane.toPGL_smul] using hdist.le
  rw [Set.eq_univ_of_univ_subset h, Set.encard_univ, ENat.card_eq_top_of_infinite]
  exact le_top

local instance {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M] :
    IsManifold 𝓘(ℝ, ℂ) ∞ M :=
  IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero
    (inferInstance : IsManifold 𝓘(ℂ) 1 M)

section Biholomorphism

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T3Space X] [PreconnectedSpace X] [CompactSpace X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  [T3Space Y] [PreconnectedSpace Y]
  (f : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y)
  (G : HyperbolicMetric (I := 𝓘(ℝ, ℂ)) (M := X))
  (H : HyperbolicMetric (I := 𝓘(ℝ, ℂ)) (M := Y))
  (hG : ∀ x (v w : ℂ),
    G.metric.inner x (Complex.I • v) (Complex.I • w) = G.metric.inner x v w)
  (hH : ∀ y (v w : ℂ),
    H.metric.inner y (Complex.I • v) (Complex.I • w) = H.metric.inner y v w)

include hG hH in
private theorem hyperbolicMetric_inner_mfderiv_eq :
    let fR := f.restrictScalarsSelf ℝ
    ∀ x (v w : TangentSpace 𝓘(ℝ, ℂ) x),
      H.metric.inner (fR x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fR x v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fR x w) = G.metric.inner x v w := by
  intro fR
  have hReal : (⇑fR : X → Y) = f.toHomeomorph :=
    (f.coe_restrictScalarsSelf ℝ).trans f.coe_toHomeomorph.symm
  let g := G.metric
  let h := H.metric
  have hSmooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (∞ + 1) fR := by
    simpa only [ENat.coe_top_add_one] using fR.contMDiff
  have hInj (x : X) : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fR x) :=
    (fR.isInvertible_mfderiv (by simp)).injective
  let g' := h.pullback fR hSmooth hInj
  have hScale :=
    (f.toHomeomorph.biholomorphic_iff_exists_pos_inner_mfderiv_eq_mul
      g.toRiemannianMetric h.toRiemannianMetric
      (by simpa only [ContMDiffRiemannianMetric.toRiemannianMetric_inner] using hG)
      (by simpa only [ContMDiffRiemannianMetric.toRiemannianMetric_inner] using hH)
      (by simpa only [Diffeomorph.coe_toHomeomorph] using
        f.isOrientationPreservingAt_complexManifoldOrientation ∞)).1
      ⟨by simpa only [Diffeomorph.coe_toHomeomorph] using f.mdifferentiable (by simp),
        by simpa only [Diffeomorph.coe_toHomeomorph_symm] using f.symm.mdifferentiable (by simp)⟩
  let c := g.relativeVolumeDensity g'
  have hcSmooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ c :=
    g.contMDiff_relativeVolumeDensity g' le_rfl le_rfl
  have hcPos : ∀ x, 0 < c x := g.relativeVolumeDensity_pos g'
  have hRescale : g' = g.rescale c hcSmooth hcPos := by
    apply eq_rescale_relativeVolumeDensity_of_finrank_eq_two g g' Complex.finrank_real_complex
    intro x
    obtain ⟨a, ha, hInner⟩ := hScale x
    refine ⟨a, ha, ?_⟩
    ext v w
    change (h.pullback fR hSmooth hInj).inner x v w = _
    rw [h.pullback_inner, hReal]
    simpa only [ContMDiffRiemannianMetric.toRiemannianMetric_inner, smul_apply, smul_eq_mul]
      using hInner v w
  have hCurvature (x : X) : g.scalarCurvature x = -2 :=
    G.scalarCurvature_metric_of_finrank_eq_two Complex.finrank_real_complex x
  have hPullbackCurvature (x : X) : g'.scalarCurvature x = -2 :=
    (h.scalarCurvature_pullback fR hSmooth hInj x).trans
      (H.scalarCurvature_metric_of_finrank_eq_two Complex.finrank_real_complex (fR x))
  have hcOne : c = fun _ ↦ 1 :=
    g.eq_of_scalarCurvature_rescale_eq Complex.finrank_real_complex hcSmooth hcPos
      contMDiff_const (fun _ ↦ one_pos) (show (-2 : ℝ) < 0 by norm_num)
      (fun x ↦ hRescale ▸ hPullbackCurvature x)
      (fun x ↦ by
        rw [g.rescale_one]
        exact hCurvature x)
  intro x v w
  rw [← H.metric.pullback_inner fR hSmooth hInj x v w]
  change g'.inner x v w = g.inner x v w
  rw [hRescale, ContMDiffRiemannianMetric.rescale_inner, congrFun hcOne x, one_mul]

include hG hH in
/-- A biholomorphism from a closed Riemann surface is a Riemannian isometry for hyperbolic
metrics compatible with the respective complex structures. -/
def _root_.Diffeomorph.toHyperbolicRiemannianIsometry :
    RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (WithMetric G.metric) (WithMetric H.metric) :=
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, ℂ) : X → Type _) :=
    ⟨G.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, ℂ) : Y → Type _) :=
    ⟨H.metric.toRiemannianMetric⟩
  let fR : RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X Y :=
    { toDiffeomorph := f.restrictScalarsSelf ℝ
      inner_mfderiv' := fun x v w ↦ by
        simp only [G.metric.inner_riemannianBundle, H.metric.inner_riemannianBundle]
        exact hyperbolicMetric_inner_mfderiv_eq f G H hG hH x v w }
  ((WithMetric.riemannianIsometry G.metric).trans fR).trans
    (WithMetric.riemannianIsometry H.metric).symm

/-- The Riemannian isometry acts by the original biholomorphism on the carrier. -/
@[simp]
theorem _root_.Diffeomorph.toHyperbolicRiemannianIsometry_apply (x : WithMetric G.metric) :
    f.toHyperbolicRiemannianIsometry G H hG hH x =
      WithMetric.toWithMetric H.metric (f x.ofWithMetric) := by
  simp only [Diffeomorph.toHyperbolicRiemannianIsometry, RiemannianIsometry.trans_apply,
    WithMetric.coe_riemannianIsometry, WithMetric.coe_riemannianIsometry_symm]
  exact congrArg (WithMetric.toWithMetric H.metric)
    (congr_fun (f.coe_restrictScalarsSelf ℝ) x.ofWithMetric)

end Biholomorphism

section Automorphism

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T3Space X] [PreconnectedSpace X] [CompactSpace X]
  (f : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)
  (G : HyperbolicMetric (I := 𝓘(ℝ, ℂ)) (M := X))
  (hG : ∀ x (v w : ℂ),
    G.metric.inner x (Complex.I • v) (Complex.I • w) = G.metric.inner x v w)

include hG in
/-- A biholomorphic automorphism homotopic to the identity is the identity when the compatible
hyperbolic metric presents the closed surface as a discrete torsion-free Fuchsian quotient. -/
theorem _root_.Diffeomorph.eq_refl_of_homotopic_id_of_hyperbolicQuotient
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    (e : letI : MetricSpace (WithMetric G.metric) :=
          TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) _
      WithMetric G.metric ≃ᵢ MulAction.orbitRel.Quotient (Γ.map toPGL) ℍ)
    (hf : (ContinuousMap.ofClass f).Homotopic (ContinuousMap.id X)) :
    f = Diffeomorph.refl 𝓘(ℂ) X ∞ := by
  let : MetricSpace (WithMetric G.metric) := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) _
  let i : WithMetric G.metric ≃ᵢ WithMetric G.metric :=
    f.toHyperbolicRiemannianIsometry G G hG hG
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
  let : CompactSpace (MulAction.orbitRel.Quotient (Γ.map toPGL) ℍ) := a.symm.compactSpace
  have hq := q.eq_refl_of_homotopic_id_of_three_le_encard_limitSet hHom
    (three_le_encard_limitSet_of_compactSpace Γ)
  apply Diffeomorph.ext
  intro x
  apply a.symm.injective
  simpa only [hApply, a.apply_symm_apply, IsometryEquiv.coe_eq_toEquiv, IsometryEquiv.refl,
    Equiv.refl_apply, Diffeomorph.coe_refl, id_eq] using
    DFunLike.congr_fun hq (a.symm x)

end Automorphism

namespace TauCeti.MarkedRiemannSurface

variable {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {o : Manifold.Orientation I S (Fin 2)} {X Y : MarkedRiemannSurface o}
  [T3Space X.carrier] [PreconnectedSpace X.carrier] [CompactSpace X.carrier]

/-- Two biholomorphic witnesses of the same marked equivalence agree if the closed source has a
compatible hyperbolic metric presented by a discrete torsion-free Fuchsian quotient. -/
theorem eq_of_equivalent_witnesses_of_hyperbolicQuotient
    (G : HyperbolicMetric (I := 𝓘(ℝ, ℂ)) (M := X.carrier))
    (hG : ∀ x (v w : ℂ),
      G.metric.inner x (Complex.I • v) (Complex.I • w) = G.metric.inner x v w)
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    (e : letI : MetricSpace (WithMetric G.metric) :=
          TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) _
      WithMetric G.metric ≃ᵢ MulAction.orbitRel.Quotient (Γ.map toPGL) ℍ)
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
  have h := k.eq_refl_of_homotopic_id_of_hyperbolicQuotient G hG e hDelta
  simpa only [Diffeomorph.trans_assoc, Diffeomorph.symm_trans_self, Diffeomorph.trans_refl,
    Diffeomorph.refl_trans, k] using congrArg (fun a ↦ a.trans g) h

end TauCeti.MarkedRiemannSurface
