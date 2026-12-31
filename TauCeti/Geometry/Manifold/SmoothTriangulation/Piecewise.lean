/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Basic
public import TauCeti.Geometry.Manifold.Lipschitz.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Manifold
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization
import TauCeti.Analysis.Convex.Lipschitz
import TauCeti.Analysis.Convex.StdSimplex.Faces
import TauCeti.Geometry.Manifold.SmoothTriangulation.BiLipschitz
import TauCeti.Geometry.Manifold.SmoothTriangulation.ClosedSimplex
import TauCeti.Geometry.Manifold.SmoothTriangulation.LocallyFinite
import TauCeti.Geometry.Manifold.SmoothTriangulation.Null
import TauCeti.Geometry.Manifold.Sobolev.Map.Lipschitz

/-!
# Piecewise `C¹` maps on a triangulated manifold are locally Lipschitz

Let `κ : |K| ≃ₜ M` be a `C¹` triangulation of a manifold of dimension `n`, possibly with boundary
or corners, and let `p : M → N` be a map which is `C¹` on the image `κ(σ)` of every closed simplex
`σ` with `n + 1` vertices. Equivalently, `p ∘ κ` is `C¹` within each of these simplices in
barycentric coordinates
(`TauCeti.IsSmoothTriangulation.contMDiffOn_image_range_faceInclusion_iff`). Then `p` is continuous
and locally Lipschitz in charts. Continuity is not assumed: `p` is a single function, so its
restrictions agree on common faces.

Near a point of `κ(σ)`, the map `p ∘ κ` read in a chart of `N` is Lipschitz in barycentric
coordinates, by the mean value inequality, and the barycentric coordinates of `κ⁻¹` are Lipschitz
in a chart of `M`, because `κ` is locally bi-Lipschitz on `σ`. So `p` read in charts is Lipschitz
near the point on `κ(σ)`. Only finitely many simplices meet a small neighbourhood of a given point,
and a common Lipschitz bound on finitely many closed sets covering a convex set holds on the whole
set.

By `TauCeti.ContMDiffHolder.isSobolevMap`, the map `p` is therefore a Sobolev map of every exponent.
Almost every point of `M` lies in the open simplex `κ(σ°)` of one of the simplices `σ` with `n + 1`
vertices. These open simplices are open in `M`, so `p` is `C¹` near such a point, and any weak
differential of `p` is almost everywhere the classical one.

## Main results

* `TauCeti.IsSmoothTriangulation.contMDiffOn_image_range_faceInclusion_iff`: a map is `Cⁿ` on `κ(σ)`
  exactly when its composite with `κ` is `Cⁿ` within `σ` in barycentric coordinates.
* `TauCeti.IsSmoothTriangulation.contMDiffHolder_zero_one`: a map which is `C¹` on every closed top
  simplex is locally Lipschitz in charts.
* `TauCeti.IsSmoothTriangulation.ae_card_support_eq`: almost every point lies in an open top
  simplex.
* `TauCeti.IsSmoothTriangulation.ae_eq_mfderiv`: a weak differential of a map which is `C¹` on every
  closed top simplex is almost everywhere its classical differential.

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, Appendix B, Lemma B.2.
-/

public section

open Set Filter Function Module MeasureTheory AbstractSimplicialComplex TauCeti.SetLike
open scoped Manifold ContDiff Topology NNReal

namespace TauCeti.IsSmoothTriangulation

variable {ι : Type*} {K : AbstractSimplicialComplex ι}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {κ : Realization K ≃ₜ M} {p : M → N}

/-- **Regularity on a closed top simplex in barycentric coordinates.** Let `κ` be a `Cⁿ`
triangulation, `n ≤ ∞`, of a manifold modelled on a finite-dimensional space `E`, and `σ` a face
with `dim E + 1` vertices. A map `p` is `Cⁿ` on `κ(σ)`, boundary points included, exactly when
`p ∘ κ` is, in barycentric coordinates on `σ`, the restriction of a map which is `Cⁿ` within the
standard simplex. -/
theorem contMDiffOn_image_range_faceInclusion_iff {n : ℕ∞} [IsManifold I n M]
    (h : IsSmoothTriangulation I n κ) (σ : Face K) (hcard : σ.val.card = finrank ℝ E + 1) :
    ContMDiffOn I J n p (κ '' range (faceInclusion K σ)) ↔
      ∃ P : (σ.val → ℝ) → N,
        (∀ x : StandardSimplex σ.val, P (fun a ↦ x.val a) = p (κ (faceInclusion K σ x))) ∧
          ContMDiffOn 𝓘(ℝ, σ.val → ℝ) J n P
            (range fun t : Convexity.StdSimplex ℝ σ.val ↦ ⇑t.weights) := by
  constructor
  · intro hp
    obtain ⟨Φ, hΦg, hΦ, -⟩ := isSimplexImmersion_iff.mp (isSmoothTriangulation_iff.mp h σ)
    refine ⟨p ∘ Φ, fun x ↦ congrArg p (hΦg x), hp.comp hΦ ?_⟩
    rw [← Finset.range_standardSimplex_coordinates]
    rintro _ ⟨x, rfl⟩
    exact ⟨_, mem_range_self x, (hΦg x).symm⟩
  · rintro ⟨P, hPg, hP⟩
    have hco (x : StandardSimplex σ.val) :
        (fun a : σ.val ↦ (κ.symm (κ (faceInclusion K σ x))).val a) = fun a : σ.val ↦ x.val a := by
      simp only [Homeomorph.symm_apply_apply, faceInclusion_val]
    refine (hP.comp (h.contMDiffOn_coordinates_symm_image_range_faceInclusion σ hcard)
      ?_).congr ?_
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      rw [mem_preimage, hco]
      exact Finset.standardSimplex_coordinates_mem_range_weights x
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      rw [comp_apply, hco, hPg]

/-- A map which is `Cⁿ` on every closed simplex with `dim E + 1` vertices is `Cⁿ` on the union of
the open ones. -/
theorem _root_.AbstractSimplicialComplex.contMDiffOn_setOf_card_support_symm_eq
    (κ : Realization K ≃ₜ M) {n : ℕ∞ω}
    (hp : ∀ σ : Face K, σ.val.card = finrank ℝ E + 1 →
      ContMDiffOn I J n p (κ '' range (faceInclusion K σ))) :
    ContMDiffOn I J n p {y : M | (κ.symm y).val.support.card = finrank ℝ E + 1} := fun y hy ↦
  ((hp ⟨_, support_mem K (κ.symm y)⟩ hy).contMDiffAt (image_range_faceInclusion_mem_nhds I κ _ hy
    ⟨κ.symm y, rfl, κ.apply_symm_apply y⟩)).contMDiffWithinAt

/-- Near any point `x`, a map which is `C¹` on a closed top simplex `κ(σ)` is Lipschitz on `κ(σ)`
when read in the preferred charts at `x` and at its image. -/
private theorem exists_mem_nhds_norm_sub_le [IsManifold I 1 M] (h : IsSmoothTriangulation I 1 κ)
    (σ : Face K) (hcard : σ.val.card = finrank ℝ E + 1)
    (hp : ContMDiffOn I J 1 p (κ '' range (faceInclusion K σ))) (x : M) :
    ∃ L : ℝ≥0, ∃ V ∈ 𝓝 x, ∀ y ∈ V ∩ κ '' range (faceInclusion K σ),
      ∀ z ∈ V ∩ κ '' range (faceInclusion K σ),
        ‖extChartAt J (p x) (p y) - extChartAt J (p x) (p z)‖ ≤
          L * ‖extChartAt I x y - extChartAt I x z‖ := by
  have hemb := κ.isClosedEmbedding.comp (isClosedEmbedding_faceInclusion K σ)
  rw [← range_comp] at hp ⊢
  by_cases hx : x ∈ range (κ ∘ faceInclusion K σ)
  swap
  · exact ⟨0, _, hemb.isClosed_range.isOpen_compl.mem_nhds hx, fun y hy ↦ (hy.1 hy.2).elim⟩
  obtain ⟨t, rfl⟩ := hx
  rw [range_comp] at hp
  obtain ⟨P, hPg, hP⟩ := (h.contMDiffOn_image_range_faceInclusion_iff (n := 1) σ hcard).1 hp
  obtain ⟨s, hs, c, C, hc, -, -, hsc⟩ :=
    h.exists_mem_nhds_mul_norm_sub_le_norm_sub_le_mul_extChartAt le_rfl σ t
  -- In barycentric coordinates, `p ∘ κ` is Lipschitz near `t` in the simplex.
  obtain ⟨L, u, hu, hL⟩ := (contMDiffWithinAt_iff_target.1 (hP _
    (Finset.standardSimplex_coordinates_mem_range_weights t))).2.contDiffWithinAt
      |>.exists_lipschitzOnWith (Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ σ.val)
  have hu' : ∀ᶠ y in 𝓝 t, (fun a : σ.val ↦ y.val a) ∈ u :=
    (tendsto_nhdsWithin_iff.2 ⟨(Finset.continuous_standardSimplex_coordinates σ.val).tendsto t,
      Eventually.of_forall Finset.standardSimplex_coordinates_mem_range_weights⟩).eventually hu
  obtain ⟨V, hV, hVsub⟩ := (hemb.isInducing.nhds_eq_comap t ▸ inter_mem hs hu' :
    s ∩ {y | (fun a : σ.val ↦ y.val a) ∈ u} ∈ comap (κ ∘ faceInclusion K σ) _)
  refine ⟨L / c.toNNReal, V, hV, ?_⟩
  rintro _ ⟨hyV, y, rfl⟩ _ ⟨hzV, z, rfl⟩
  obtain ⟨hys, hyu⟩ := hVsub hyV
  obtain ⟨hzs, hzu⟩ := hVsub hzV
  have h₁ := hL.dist_le_mul _ hyu _ hzu
  simp only [comp_apply, hPg, dist_eq_norm] at h₁
  refine h₁.trans ?_
  rw [NNReal.coe_div, Real.coe_toNNReal _ hc.le, div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc,
    mul_comm _ c]
  exact mul_le_mul_of_nonneg_left (hsc y hys z hzs).1 L.coe_nonneg

/-- **Piecewise `C¹` maps are locally Lipschitz.** Let `κ` be a `C¹` triangulation of a manifold
modelled on a finite-dimensional space `E`, possibly with boundary or corners. A map `p` which is
`C¹` on the image of every closed simplex with `dim E + 1` vertices is continuous and locally
Lipschitz in charts. -/
theorem contMDiffHolder_zero_one [IsManifold I 1 M] (h : IsSmoothTriangulation I 1 κ)
    (hp : ∀ σ : Face K, σ.val.card = finrank ℝ E + 1 →
      ContMDiffOn I J 1 p (κ '' range (faceInclusion K σ))) :
    ContMDiffHolder I J 0 1 p := by
  refine contMDiffHolder_zero_one_iff.2 ⟨continuous_of_continuousOn_image_range_faceInclusion I κ
    fun σ hσ ↦ (hp σ hσ).continuousOn, fun x ↦ ?_⟩
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨C, hC, hCx⟩ := exists_compact_mem_nhds x
  -- Only finitely many closed top simplices meet the compact neighbourhood `C` of `x`.
  let T : Set (Face K) := {σ | (κ '' range (faceInclusion K σ) ∩ C).Nonempty} ∩
    {σ | σ.val.card = finrank ℝ E + 1}
  have : Finite T :=
    ((finite_setOf_image_range_faceInclusion_inter_nonempty_of_manifold I κ hC).inter_of_left
      _).to_subtype
  let := Fintype.ofFinite T
  choose L V hV hL using fun σ : T ↦
    h.exists_mem_nhds_norm_sub_le σ.val σ.property.2 (hp σ.val σ.property.2) x
  -- A convex neighbourhood in the chart whose points correspond to points of `C ∩ ⋂ V σ`.
  have hnhds : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (C ∩ ⋂ σ, V σ) ∈
      𝓝[range I] (extChartAt I x x) :=
    inter_mem (extChartAt_target_mem_nhdsWithin x)
      ((continuousAt_extChartAt_symm x).continuousWithinAt
        (by rw [extChartAt_to_inv]; exact inter_mem hCx (iInter_mem.2 hV)))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
  let s := Metric.closedBall (extChartAt I x x) (r / 2) ∩ range I
  have hsub : s ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (C ∩ ⋂ σ, V σ) :=
    (inter_subset_inter_left _ (Metric.closedBall_subset_ball (half_lt_self hr))).trans hrsub
  refine ⟨∑ σ, L σ, s, inter_mem (nhdsWithin_le_nhds
    (Metric.closedBall_mem_nhds _ (half_pos hr))) self_mem_nhdsWithin, ?_⟩
  refine ((convex_closedBall _ _).inter I.convex_range).lipschitzOnWith_of_finite_closed_cover
    (fun σ : T ↦ s ∩ (extChartAt I x).symm ⁻¹' (κ '' range (faceInclusion K σ.val)))
    (fun σ ↦ ((continuousOn_extChartAt_symm x).mono fun e he ↦ (hsub he).1)
      |>.preimage_isClosed_of_isClosed (Metric.isClosed_closedBall.inter I.isClosed_range)
        (κ.isClosedMap _ (isClosedEmbedding_faceInclusion K σ.val).isClosed_range))
    (fun e he ↦ ?_) fun σ ↦ LipschitzOnWith.of_dist_le_mul fun e he e' he' ↦ ?_
  · obtain ⟨σ, hcard, hσ⟩ :=
      exists_card_eq_and_mem_image_range_faceInclusion I κ ((extChartAt I x).symm e)
    exact mem_iUnion.2 ⟨⟨σ, ⟨_, hσ, (hsub he).2.1⟩, hcard⟩, he, hσ⟩
  · have hle := hL σ _ ⟨mem_iInter.1 (hsub he.1).2.2 σ, he.2.2⟩ _
      ⟨mem_iInter.1 (hsub he'.1).2.2 σ, he'.2.2⟩
    rw [(extChartAt I x).right_inv (hsub he.1).1, (extChartAt I x).right_inv (hsub he'.1).1] at hle
    rw [dist_eq_norm, dist_eq_norm]
    refine hle.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact_mod_cast Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ σ)

section Measure

variable [IsManifold I 1 M]

/-- In a smooth triangulation of a manifold modelled on a finite-dimensional space `E`, almost every
point lies in the open simplex of a face with `dim E + 1` vertices. -/
theorem ae_card_support_eq [MeasurableSpace E] [BorelSpace E] {n : ℕ∞ω}
    (h : IsSmoothTriangulation I n κ) :
    ∀ᶠ y in Manifold.ae I M, (κ.symm y).val.support.card = finrank ℝ E + 1 := by
  refine Manifold.ae_iff.2 (h.isNullSet_biUnion_image_range_faceInclusion.mono fun y hy ↦ ?_)
  let := κ.symm.chartedSpace (H := H)
  have hle := card_le_finrank_add_one I (support_mem K (κ.symm y))
  refine mem_iUnion₂.2 ⟨carrier K (κ.symm y), ?_, κ.symm y, mem_range_faceInclusion_carrier K _,
    κ.apply_symm_apply y⟩
  rw [mem_ofPred_eq, carrier_val]
  rw [mem_ofPred_eq] at hy
  omega

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [FiniteDimensional ℝ F] [IsManifold J 1 N]

/-- **The weak differential of a piecewise `C¹` map.** Let `κ` be a `C¹` triangulation of a manifold
modelled on a finite-dimensional space `E`, and let `p` be `C¹` on the image of every closed simplex
with `dim E + 1` vertices. At almost every point `y`, the map `p` is `C¹` near `y` and any given
weak differential `Dp` of `p` is the differential of `p`. Changing `Dp` at one point gives another
weak differential, so the equality does not hold at every point of the open simplices. -/
theorem ae_eq_mfderiv (h : IsSmoothTriangulation I 1 κ)
    (hp : ∀ σ : Face K, σ.val.card = finrank ℝ E + 1 →
      ContMDiffOn I J 1 p (κ '' range (faceInclusion K σ)))
    {Dp : (y : M) → TangentSpace I y →L[ℝ] TangentSpace J (p y)}
    (hDp : HasWeakMFDerivMap I J p Dp) :
    ∀ᶠ y in Manifold.ae I M, ContMDiffAt I J 1 p y ∧ Dp y = mfderiv I J p y := by
  filter_upwards [h.ae_card_support_eq, (h.contMDiffHolder_zero_one hp).ae_eq_mfderiv hDp]
    with y hy hDy
  exact ⟨(contMDiffOn_setOf_card_support_symm_eq κ hp).contMDiffAt
    ((isOpen_setOf_card_support_symm_eq I κ).mem_nhds hy), hDy⟩

end Measure

end TauCeti.IsSmoothTriangulation
