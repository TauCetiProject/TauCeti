/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder
public import TauCeti.Geometry.Manifold.Quasiregular.InnerDistortion
public import TauCeti.Geometry.Manifold.SmoothTriangulation.SimplicialMap.Orientation
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Manifold
import TauCeti.Analysis.InnerProductSpace.LinearDistortion.Comparison
import TauCeti.Geometry.Manifold.MFDeriv.Norm.Bounds
import TauCeti.Geometry.Manifold.Quasiregular.Lipschitz
import TauCeti.Geometry.Manifold.Riemannian.Orientation.Preserving
import TauCeti.Geometry.Manifold.SmoothTriangulation.ClosedSimplex
import TauCeti.Geometry.Manifold.SmoothTriangulation.Null
import TauCeti.Geometry.Manifold.SmoothTriangulation.Piecewise

/-!
# Simplicial maps are quasiregular

Let `κ₁ : |K₁| ≃ₜ M` and `κ₂ : |K₂| ≃ₜ N` be `C¹` triangulations of oriented Riemannian manifolds of
dimension `n ≥ 1`, and let `p = κ₂ ∘ |s| ∘ κ₁⁻¹` be the map given by a simplicial map `s`
(`TauCeti.simplicialManifoldMap`). It is `C¹` on every closed simplex with `n + 1` vertices, so it
is locally Lipschitz, and its differential exists at every point of the open ones, which contain
almost every point. So its outer distortion is

    K_O(p) = max(1, K_p),   K_p = sup q_O(dp_y),

the supremum `K_p` (`TauCeti.Manifold.Orientation.simplicialOuterDistortion`) being over the points
`y` of the open simplices with `n + 1` vertices, and `p` is `max(1, K_p)`-quasiregular if `K_p` is
finite. The inner distortion of a quasiregular `p` is given in the same way by the pointwise inner
distortions.

Suppose that `p` preserves orientations on the open simplices. Then `s` is non-degenerate, and the
derivative of `p` within a closed simplex is invertible up to the boundary. As the closed simplex is
compact, `q_O(dp)` is bounded on it. So `K_p` is finite, and `p` is quasiregular, if `K₁` has
finitely many simplices with `n + 1` vertices, in particular if `M` is compact. For infinitely many
simplices `K_p` can be infinite.

The points of the open simplices with `n + 1` vertices are written as the points `y` such that
`κ₁⁻¹ y` has `n + 1` nonzero barycentric coordinates, where `n = dim E` for the model space `E`.

## Main definitions

* `TauCeti.Manifold.Orientation.simplicialOuterDistortion`: the supremum `K_p` of the pointwise
  outer distortions of a simplicial map over the points of the open top simplices.

## Main results

* `TauCeti.IsSmoothTriangulation.outerDistortion_simplicialManifoldMap`,
  `TauCeti.IsSmoothTriangulation.innerDistortion_simplicialManifoldMap`: the distortions of a
  simplicial map as suprema of pointwise distortions.
* `TauCeti.IsSmoothTriangulation.isKQuasiregularMap_simplicialManifoldMap`: a simplicial map with
  `K_p < ∞` is `max(1, K_p)`-quasiregular.
* `TauCeti.Manifold.Orientation.simplicialOuterDistortion_id`: `K_p = 1` for the identity of a
  nonempty manifold.
* `TauCeti.IsOrientationPreservingSimplicialMap.simplicialOuterDistortion_lt_top`: `K_p < ∞`
  for finitely many top simplices.
* `TauCeti.IsOrientationPreservingSimplicialMap.simplicialOuterDistortion_lt_top_of_compactSpace`:
  `K_p < ∞` for a compact manifold.
* `TauCeti.IsOrientationPreservingSimplicialMap.isQuasiregularMap`: an orientation-preserving
  simplicial map of a compact manifold is quasiregular.

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, Appendix B, Proposition B.1.
-/

public section

open Set Module Filter Bundle MeasureTheory TopologicalSpace AbstractSimplicialComplex
open TauCeti.SetLike TauCeti.Manifold.Orientation
open _root_.PreAbstractSimplicialComplex (SimplicialMap)
open scoped ENNReal Manifold

namespace TauCeti

variable {α β : Type*} [DecidableEq β]
  {K₁ : AbstractSimplicialComplex α} {K₂ : AbstractSimplicialComplex β}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
  {n : ℕ} [NeZero n] {oM : Manifold.Orientation I M (Fin n)}
  {oN : Manifold.Orientation J N (Fin n)}
  {κ₁ : Realization K₁ ≃ₜ M} {κ₂ : Realization K₂ ≃ₜ N}
  {s : SimplicialMap K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex}

/-! ### The supremum of the pointwise outer distortions -/

namespace Manifold.Orientation

section

omit [NeZero n] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]

variable (oM oN κ₁ κ₂ s) in
/-- The supremum `K_p` of the pointwise outer distortions `q_O(dp_y)` of the map `p` of triangulated
oriented Riemannian manifolds given by a simplicial map, over the points `y` of the open simplices
with `dim M + 1` vertices. If both triangulations are `C¹`, the outer distortion of `p` is
`max(1, K_p)`, by `TauCeti.IsSmoothTriangulation.outerDistortion_simplicialManifoldMap`. -/
noncomputable def simplicialOuterDistortion : ℝ≥0∞ :=
  ⨆ (y : M) (_ : (κ₁.symm y).val.support.card = finrank ℝ E + 1),
    letI := oM.fact_finrank_tangentSpace y
    letI := oN.fact_finrank_tangentSpace (simplicialManifoldMap κ₁ κ₂ s y)
    (oM.orientationAt y).outerDistortion (oN.orientationAt (simplicialManifoldMap κ₁ κ₂ s y))
      (mfderiv I J (simplicialManifoldMap κ₁ κ₂ s) y).toLinearMap

/-- `K_p` is the supremum of the pointwise outer distortions of `p` over the points of the open
simplices with `dim M + 1` vertices. -/
theorem simplicialOuterDistortion_def :
    oM.simplicialOuterDistortion oN κ₁ κ₂ s =
      ⨆ (y : M) (_ : (κ₁.symm y).val.support.card = finrank ℝ E + 1),
        letI := oM.fact_finrank_tangentSpace y
        letI := oN.fact_finrank_tangentSpace (simplicialManifoldMap κ₁ κ₂ s y)
        (oM.orientationAt y).outerDistortion
          (oN.orientationAt (simplicialManifoldMap κ₁ κ₂ s y))
          (mfderiv I J (simplicialManifoldMap κ₁ κ₂ s) y).toLinearMap :=
  (rfl)

/-- `K_p ≤ C` exactly when `q_O(dp_y) ≤ C` at every point `y` of an open simplex with `dim M + 1`
vertices. -/
theorem simplicialOuterDistortion_le_iff {C : ℝ≥0∞} :
    oM.simplicialOuterDistortion oN κ₁ κ₂ s ≤ C ↔
      ∀ y : M, (κ₁.symm y).val.support.card = finrank ℝ E + 1 →
        letI := oM.fact_finrank_tangentSpace y
        letI := oN.fact_finrank_tangentSpace (simplicialManifoldMap κ₁ κ₂ s y)
        (oM.orientationAt y).outerDistortion
          (oN.orientationAt (simplicialManifoldMap κ₁ κ₂ s y))
          (mfderiv I J (simplicialManifoldMap κ₁ κ₂ s) y).toLinearMap ≤ C := by
  rw [simplicialOuterDistortion_def, iSup₂_le_iff]

/-- `q_O(dp_y) ≤ K_p` at every point `y` of an open simplex with `dim M + 1` vertices. -/
theorem outerDistortion_mfderiv_le_simplicialOuterDistortion {y : M}
    (hy : (κ₁.symm y).val.support.card = finrank ℝ E + 1) :
    letI := oM.fact_finrank_tangentSpace y
    letI := oN.fact_finrank_tangentSpace (simplicialManifoldMap κ₁ κ₂ s y)
    (oM.orientationAt y).outerDistortion (oN.orientationAt (simplicialManifoldMap κ₁ κ₂ s y))
      (mfderiv I J (simplicialManifoldMap κ₁ κ₂ s) y).toLinearMap ≤
        oM.simplicialOuterDistortion oN κ₁ κ₂ s :=
  simplicialOuterDistortion_le_iff.1 le_rfl y hy

end

end Manifold.Orientation

/-! ### The distortions of a simplicial map -/

namespace IsSmoothTriangulation

omit [FiniteDimensional ℝ F] [IsManifold J 1 N] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)] in
/-- A simplicial map of `C¹`-triangulated manifolds is locally Lipschitz in charts, whether or not
it is non-degenerate. -/
theorem contMDiffHolder_simplicialManifoldMap (h₁ : IsSmoothTriangulation I 1 κ₁)
    (h₂ : IsSmoothTriangulation J 1 κ₂) :
    ContMDiffHolder I J 0 1 (simplicialManifoldMap κ₁ κ₂ s) :=
  h₁.contMDiffHolder_zero_one fun σ hσ ↦ h₁.contMDiffOn_simplicialManifoldMap (n := 1) h₂ σ hσ

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

omit [FiniteDimensional ℝ F] [IsManifold J 1 N] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- The points of the open simplices with `dim M + 1` vertices form an open set which contains
almost every point and on which a simplicial map is `C¹`. -/
private theorem exists_opens_contMDiffOn_simplicialManifoldMap (h₁ : IsSmoothTriangulation I 1 κ₁)
    (h₂ : IsSmoothTriangulation J 1 κ₂) :
    ∃ U : Opens M, (∀ y, y ∈ U ↔ (κ₁.symm y).val.support.card = finrank ℝ E + 1) ∧
      (U : Set M) ∈ Manifold.ae I M ∧
      ContMDiffOn I J 1 (simplicialManifoldMap κ₁ κ₂ s) (U : Set M) := by
  refine ⟨⟨_, isOpen_setOf_card_support_symm_eq I κ₁⟩, fun y ↦ ?_, ?_, ?_⟩
  · rw [Opens.mem_mk, mem_ofPred_eq]
  · rw [Opens.coe_mk]
    exact h₁.ae_card_support_eq
  · rw [Opens.coe_mk]
    exact contMDiffOn_setOf_card_support_symm_eq κ₁ fun σ hσ ↦
      h₁.contMDiffOn_simplicialManifoldMap (n := 1) h₂ σ hσ

/-- The outer distortion of a simplicial map `p` of `C¹`-triangulated oriented Riemannian manifolds
is at most `C` exactly when `1 ≤ C` and `q_O(dp_y) ≤ C` at every point `y` of an open simplex with
`dim M + 1` vertices. -/
theorem outerDistortion_simplicialManifoldMap_le_iff (h₁ : IsSmoothTriangulation I 1 κ₁)
    (h₂ : IsSmoothTriangulation J 1 κ₂) {C : ℝ≥0∞} :
    oM.outerDistortion oN (simplicialManifoldMap κ₁ κ₂ s) ≤ C ↔
      1 ≤ C ∧ ∀ y : M, (κ₁.symm y).val.support.card = finrank ℝ E + 1 →
        letI := oM.fact_finrank_tangentSpace y
        letI := oN.fact_finrank_tangentSpace (simplicialManifoldMap κ₁ κ₂ s y)
        (oM.orientationAt y).outerDistortion
          (oN.orientationAt (simplicialManifoldMap κ₁ κ₂ s y))
          (mfderiv I J (simplicialManifoldMap κ₁ κ₂ s) y).toLinearMap ≤ C := by
  obtain ⟨U, hmem, hU, hpU⟩ :=
    h₁.exists_opens_contMDiffOn_simplicialManifoldMap h₂ (s := s)
  simpa only [hmem] using
    (h₁.contMDiffHolder_simplicialManifoldMap h₂).outerDistortion_le_iff hU hpU

/-- **The outer distortion of a simplicial map.** For a simplicial map `p` of `C¹`-triangulated
oriented Riemannian manifolds, `K_O(p) = max(1, K_p)`, where `K_p` is the supremum of `q_O(dp_y)`
over the points `y` of the open simplices with `dim M + 1` vertices. -/
theorem outerDistortion_simplicialManifoldMap (h₁ : IsSmoothTriangulation I 1 κ₁)
    (h₂ : IsSmoothTriangulation J 1 κ₂) :
    oM.outerDistortion oN (simplicialManifoldMap κ₁ κ₂ s) =
      max 1 (oM.simplicialOuterDistortion oN κ₁ κ₂ s) :=
  eq_of_forall_ge_iff fun C ↦ by
    rw [h₁.outerDistortion_simplicialManifoldMap_le_iff h₂, max_le_iff,
      Manifold.Orientation.simplicialOuterDistortion_le_iff]

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)] in
/-- **Simplicial maps of bounded pointwise distortion are quasiregular.** Let `p` be a simplicial
map of `C¹`-triangulated oriented Riemannian manifolds. If the supremum `K_p` of the pointwise outer
distortions of `p` over the points of the open simplices with `dim M + 1` vertices is finite, then
`p` is `max(1, K_p)`-quasiregular. -/
theorem isKQuasiregularMap_simplicialManifoldMap (h₁ : IsSmoothTriangulation I 1 κ₁)
    (h₂ : IsSmoothTriangulation J 1 κ₂)
    (hK : oM.simplicialOuterDistortion oN κ₁ κ₂ s < ⊤) :
    IsKQuasiregularMap oM oN (max 1 (oM.simplicialOuterDistortion oN κ₁ κ₂ s).toReal)
      (simplicialManifoldMap κ₁ κ₂ s) := by
  have hp := h₁.contMDiffHolder_simplicialManifoldMap (s := s) h₂
  refine (isKQuasiregularMap_iff_ae_outerDistortion_le hp.hasWeakMFDerivMap_mfderiv).mpr
    ⟨le_max_left _ _, hp.isSobolevMap, ?_⟩
  rw [ENNReal.ofReal_max, ENNReal.ofReal_one, ENNReal.ofReal_toReal hK.ne]
  filter_upwards [h₁.ae_card_support_eq] with y hy using le_max_of_le_right
    (Manifold.Orientation.outerDistortion_mfderiv_le_simplicialOuterDistortion hy)

/-- **The inner distortion of a simplicial map.** For a quasiregular simplicial map `p` of
`C¹`-triangulated oriented Riemannian manifolds, `K_I(p) = max(1, sup q_I(dp_y))`, the supremum
being over the points `y` of the open simplices with `dim M + 1` vertices. -/
theorem innerDistortion_simplicialManifoldMap (h₁ : IsSmoothTriangulation I 1 κ₁)
    (h₂ : IsSmoothTriangulation J 1 κ₂)
    (hp : IsQuasiregularMap oM oN (simplicialManifoldMap κ₁ κ₂ s)) :
    oM.innerDistortion oN (simplicialManifoldMap κ₁ κ₂ s) =
      max 1 (⨆ (y : M) (_ : (κ₁.symm y).val.support.card = finrank ℝ E + 1),
        letI := oM.fact_finrank_tangentSpace y
        letI := oN.fact_finrank_tangentSpace (simplicialManifoldMap κ₁ κ₂ s y)
        ENNReal.ofReal ((oM.orientationAt y).innerDistortion
          (oN.orientationAt (simplicialManifoldMap κ₁ κ₂ s y))
          (mfderiv I J (simplicialManifoldMap κ₁ κ₂ s) y).toLinearMap)) := by
  obtain ⟨U, hmem, hU, hpU⟩ :=
    h₁.exists_opens_contMDiffOn_simplicialManifoldMap h₂ (s := s)
  simpa only [hmem] using
    (h₁.contMDiffHolder_simplicialManifoldMap h₂).innerDistortion_eq_max_one_iSup hU hpU hp

end IsSmoothTriangulation

namespace IsOrientationPreservingSimplicialMap

/-- On an open simplex with `dim M + 1` vertices, the pointwise outer distortion of an
orientation-preserving simplicial map of `C¹`-triangulated manifolds is bounded. -/
private theorem exists_outerDistortion_le (h : IsOrientationPreservingSimplicialMap oM oN κ₁ κ₂ s)
    (h₁ : IsSmoothTriangulation I 1 κ₁) (h₂ : IsSmoothTriangulation J 1 κ₂) (σ : Face K₁)
    (hcard : σ.val.card = finrank ℝ E + 1) :
    ∃ C : ℝ, ∀ y : M, (κ₁.symm y).val.support = σ.val →
      letI := oM.fact_finrank_tangentSpace y
      letI := oN.fact_finrank_tangentSpace (simplicialManifoldMap κ₁ κ₂ s y)
      (oM.orientationAt y).outerDistortion
        (oN.orientationAt (simplicialManifoldMap κ₁ κ₂ s y))
        (mfderiv I J (simplicialManifoldMap κ₁ κ₂ s) y).toLinearMap ≤ ENNReal.ofReal C := by
  -- The derivative within the compact set `κ₁(σ)` is injective up to the boundary.
  obtain ⟨a, ha, b, hab⟩ :=
    (h₁.contMDiffOn_simplicialManifoldMap (n := 1) h₂ (s := s) σ hcard
      ).exists_mul_norm_le_norm_mfderivWithin_le
      (h₁.uniqueMDiffOn_image_range_faceInclusion σ hcard)
      ((isCompact_range (continuous_faceInclusion K₁ σ)).image κ₁.continuous) fun y hy ↦
        ((h₁.isInvertible_mfderivWithin_simplicialManifoldMap_iff h₂
          (oM.card_eq.symm.trans oN.card_eq) σ hcard hy).2 (h.injOn h₁ h₂ σ hcard)).injective
  refine ⟨(|b| / a) ^ (n - 1), fun y hy ↦ ?_⟩
  let := oM.fact_finrank_tangentSpace y
  let := oN.fact_finrank_tangentSpace (simplicialManifoldMap κ₁ κ₂ s y)
  have hyσ : y ∈ κ₁ '' {x : Realization K₁ | x.val.support = σ.val} :=
    ⟨κ₁.symm y, hy, κ₁.apply_symm_apply y⟩
  have hnhds := image_range_faceInclusion_mem_nhds I κ₁ σ hcard hyσ
  have hJ := h.orientedJacobian_mfderivWithin_pos h₁ h₂ σ hcard (mem_of_mem_nhds hnhds)
  have hbd := hab y (mem_of_mem_nhds hnhds)
  rw [mfderivWithin_of_mem_nhds hnhds] at hJ hbd
  have : Nontrivial (TangentSpace I y) := Module.nontrivial_of_finrank_pos (R := ℝ)
    ((Fact.out : finrank ℝ (TangentSpace I y) = n) ▸ NeZero.pos n)
  refine (_root_.Orientation.outerDistortion_le_ofReal_norm_div_minimalStretch_pow _ _ hJ).trans
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (div_nonneg (norm_nonneg _)
      (LinearMap.minimalStretch_nonneg _)) (div_le_div₀ (abs_nonneg b) ?_ ha ?_) _))
  · exact ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg b) fun v ↦
      (hbd v).2.trans (mul_le_mul_of_nonneg_right (le_abs_self b) (norm_nonneg v))
  · exact (LinearMap.le_minimalStretch_iff _).2 fun v ↦ (hbd v).1

/-- **Orientation-preserving simplicial maps with finitely many top simplices have bounded pointwise
distortion.** Let `p` be an orientation-preserving simplicial map of `C¹`-triangulated oriented
Riemannian manifolds. If `K₁` has finitely many faces with `dim M + 1` vertices, then the supremum
`K_p` of `q_O(dp_y)` over the points `y` of their open simplices is finite. -/
theorem simplicialOuterDistortion_lt_top (h : IsOrientationPreservingSimplicialMap oM oN κ₁ κ₂ s)
    (h₁ : IsSmoothTriangulation I 1 κ₁) (h₂ : IsSmoothTriangulation J 1 κ₂)
    (hfin : {σ : Finset α | σ ∈ K₁ ∧ σ.card = finrank ℝ E + 1}.Finite) :
    oM.simplicialOuterDistortion oN κ₁ κ₂ s < ⊤ := by
  let := hfin.fintype
  choose C hC using fun σ : {σ : Finset α | σ ∈ K₁ ∧ σ.card = finrank ℝ E + 1} ↦
    h.exists_outerDistortion_le h₁ h₂ ⟨σ.val, σ.property.1⟩ σ.property.2
  refine (Manifold.Orientation.simplicialOuterDistortion_le_iff.2 fun y hy ↦ ?_).trans_lt
    (ENNReal.sum_lt_top.2 fun σ (_ : σ ∈ Finset.univ) ↦ ENNReal.ofReal_lt_top (r := C σ))
  exact (hC ⟨_, support_mem K₁ (κ₁.symm y), hy⟩ y rfl).trans
    (Finset.single_le_sum (f := fun σ ↦ ENNReal.ofReal (C σ)) (fun _ _ ↦ zero_le)
      (Finset.mem_univ _))

/-- **Orientation-preserving simplicial maps of compact manifolds have bounded pointwise
distortion.** The supremum `K_p` of the pointwise outer distortions of an orientation-preserving
simplicial map of `C¹`-triangulated oriented Riemannian manifolds is finite if the source is
compact. -/
theorem simplicialOuterDistortion_lt_top_of_compactSpace [CompactSpace M]
    (h : IsOrientationPreservingSimplicialMap oM oN κ₁ κ₂ s) (h₁ : IsSmoothTriangulation I 1 κ₁)
    (h₂ : IsSmoothTriangulation J 1 κ₂) :
    oM.simplicialOuterDistortion oN κ₁ κ₂ s < ⊤ :=
  have : CompactSpace (Realization K₁) := κ₁.symm.compactSpace
  have : Finite α := K₁.compactSpace_realization_iff_finite.1 inferInstance
  h.simplicialOuterDistortion_lt_top h₁ h₂ (Set.toFinite _)

omit [NeZero n] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)] in
/-- The supremum `K_p` of the pointwise outer distortions of an orientation-preserving simplicial
map of a nonempty manifold is at least one. -/
theorem one_le_simplicialOuterDistortion [Nonempty M]
    (h : IsOrientationPreservingSimplicialMap oM oN κ₁ κ₂ s) :
    1 ≤ oM.simplicialOuterDistortion oN κ₁ κ₂ s := by
  obtain ⟨σ, hcard, -⟩ :=
    exists_card_eq_and_mem_image_range_faceInclusion I κ₁ (Classical.arbitrary M)
  obtain ⟨x, hx⟩ := exists_support_eq σ.property
  let := oM.fact_finrank_tangentSpace (κ₁ x)
  let := oN.fact_finrank_tangentSpace (simplicialManifoldMap κ₁ κ₂ s (κ₁ x))
  exact (_root_.Orientation.one_le_outerDistortion _ _
    (isOrientationPreservingAt_iff_orientedJacobian_pos.1
      (isOrientationPreservingSimplicialMap_iff.1 h σ hcard _ ⟨x, hx, rfl⟩))).trans
    (Manifold.Orientation.outerDistortion_mfderiv_le_simplicialOuterDistortion
      (by rw [κ₁.symm_apply_apply, hx, hcard]))

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Orientation-preserving simplicial maps with finitely many top simplices are quasiregular.**
An orientation-preserving simplicial map of `C¹`-triangulated oriented Riemannian manifolds is
quasiregular if `K₁` has finitely many faces with `dim M + 1` vertices. The constant can be taken
to be `max(1, K_p)`, by `TauCeti.IsSmoothTriangulation.isKQuasiregularMap_simplicialManifoldMap`. -/
theorem isQuasiregularMap_of_finite (h : IsOrientationPreservingSimplicialMap oM oN κ₁ κ₂ s)
    (h₁ : IsSmoothTriangulation I 1 κ₁) (h₂ : IsSmoothTriangulation J 1 κ₂)
    (hfin : {σ : Finset α | σ ∈ K₁ ∧ σ.card = finrank ℝ E + 1}.Finite) :
    IsQuasiregularMap oM oN (simplicialManifoldMap κ₁ κ₂ s) :=
  (h₁.isKQuasiregularMap_simplicialManifoldMap h₂
    (h.simplicialOuterDistortion_lt_top h₁ h₂ hfin)).isQuasiregularMap

/-- **Orientation-preserving simplicial maps of compact manifolds are quasiregular.** An
orientation-preserving simplicial map of `C¹`-triangulated oriented Riemannian manifolds is
quasiregular if the source is compact. The constant can be taken to be `max(1, K_p)`, by
`TauCeti.IsSmoothTriangulation.isKQuasiregularMap_simplicialManifoldMap` and
`TauCeti.IsOrientationPreservingSimplicialMap.simplicialOuterDistortion_lt_top_of_compactSpace`. -/
theorem isQuasiregularMap [CompactSpace M]
    (h : IsOrientationPreservingSimplicialMap oM oN κ₁ κ₂ s) (h₁ : IsSmoothTriangulation I 1 κ₁)
    (h₂ : IsSmoothTriangulation J 1 κ₂) :
    IsQuasiregularMap oM oN (simplicialManifoldMap κ₁ κ₂ s) :=
  (h₁.isKQuasiregularMap_simplicialManifoldMap h₂
    (h.simplicialOuterDistortion_lt_top_of_compactSpace h₁ h₂)).isQuasiregularMap

end IsOrientationPreservingSimplicialMap

/-! ### The identity -/

omit [NeZero n] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- For the identity simplicial map of a nonempty triangulated manifold, the supremum `K_p` of the
pointwise outer distortions is one. -/
@[simp]
theorem Manifold.Orientation.simplicialOuterDistortion_id [DecidableEq α] [Nonempty M]
    (oM : Manifold.Orientation I M (Fin n)) (κ₁ : Realization K₁ ≃ₜ M) :
    oM.simplicialOuterDistortion oM κ₁ κ₁ (.id K₁.toPreAbstractSimplicialComplex) = 1 := by
  refine le_antisymm ?_
    (isOrientationPreservingSimplicialMap_id oM κ₁).one_le_simplicialOuterDistortion
  rw [simplicialOuterDistortion_le_iff, simplicialManifoldMap_id, ContinuousMap.coe_id]
  intro y _
  simp only [id_eq, mfderiv_id, ContinuousLinearMap.coe_id, _root_.Orientation.outerDistortion_id,
    le_refl]

end TauCeti
