/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Geometry.Manifold.Opens
public import TauCeti.Geometry.Manifold.Translation.Groupoid
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Complex.OffCountable
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Translation surfaces

A *translation surface* is a compact connected Hausdorff space `X` with a finite set of *cone
points*, a translation atlas on the complement of the cone points, and at each cone point `p` a
*multiplicity* `k ≥ 1` and a *cone chart*: a chart `φ` of `X` onto a disc centred at `0 = φ p` such
that the function `φ ^ k / k` is, locally away from `p`, a chart of the maximal translation atlas.
Around `p` the flat metric of the translation charts is that of a cone of angle `2 * π * k`. For
`k = 1` the cone point is a *marked point*, at which the flat structure is not singular.

The translation charts and the cone charts form a complex-analytic atlas on all of `X`. Away from
the cone points the transition maps are holomorphic, because `z ↦ z ^ k / k` is a local
biholomorphism off `0`, and a homeomorphism that is holomorphic off a finite set is holomorphic.

## Main definitions

* `TauCeti.IsConeChart S k p φ`: `φ` is a cone chart of multiplicity `k` at `p`, for a translation
  atlas on the complement of `S`.
* `TauCeti.TranslationSurface X`: the translation surface structures on `X`.
* `TauCeti.TranslationSurface.coneAngle`: the cone angle `2 * π * k` at a cone point.
* `TauCeti.TranslationSurface.chartedSpace`: the atlas of translation charts and cone charts.
* `TauCeti.TranslationSurface.ofMarkedPoints`: a space with a translation atlas and a finite set of
  marked points, as a translation surface. Its translation charts are the restrictions of the
  charts of the space (`TauCeti.TranslationSurface.chartAt_ofMarkedPoints`).

## Main results

* `TauCeti.IsConeChart.mem_maximalAtlas`: where it is injective, `φ ^ k / k` is a chart of the
  maximal translation atlas.
* `TauCeti.mem_maximalAtlas_translationGroupoid_of_countable_of_eventuallyEq_add_chartAt`:
  a chart that is a translation chart off a countable set is a translation chart.
* `TauCeti.TranslationSurface.ext`: a translation surface is determined by its cone points, their
  multiplicities and its translation atlas.
* `TauCeti.TranslationSurface.atlas_ofMarkedPoints_subset_maximalAtlas`: marked points do not change
  the surface.
* `TauCeti.TranslationSurface.isManifold`: a translation surface is a complex-analytic manifold.

## References

* H. Masur, S. Tabachnikov, *Rational billiards and flat structures*, Section 1 (flat structures
  with cone points).
* J. Chaika, G. Forni, *Weakly mixing polygonal billiards*, Section 2 (translation charts of an
  Abelian differential).
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-! ### Cone charts -/

/-- Let `X` have a translation atlas on the complement of `S`. A *cone chart* of multiplicity `k` at
a point `p` is a chart `φ` of `X` at `p` onto a disc centred at `0`, with `φ p = 0`, whose source
contains no point of `S` other than `p`, such that each point `q ∉ S` of the source has a
neighbourhood on which `φ ^ k / k` is a chart of the maximal translation atlas. -/
structure IsConeChart (S : Set X) [ChartedSpace ℂ ↥Sᶜ] (k : ℕ) (p : X)
    (φ : OpenPartialHomeomorph X ℂ) : Prop where
  /-- The centre lies in the source of a cone chart. -/
  mem_source : p ∈ φ.source
  /-- A cone chart sends its centre to `0`. -/
  map_center : φ p = 0
  /-- The target of a cone chart is a disc centred at `0`. -/
  exists_target_eq_ball : ∃ r > 0, φ.target = Metric.ball 0 r
  /-- The source of a cone chart contains no point of `S` other than the centre. -/
  eq_center_of_mem : ∀ q ∈ φ.source, q ∈ S → q = p
  /-- Near each point of its source outside `S`, the function `φ ^ k / k` is a chart of the maximal
  translation atlas. -/
  exists_mem_maximalAtlas : ∀ q : ↥Sᶜ, ↑q ∈ φ.source →
    ∃ e ∈ (translationGroupoid ℂ).maximalAtlas ↥Sᶜ, q ∈ e.source ∧
      ∀ y ∈ e.source, ↑y ∈ φ.source ∧ e y = φ y ^ k / k

section IsConeChart

variable {S : Set X} [ChartedSpace ℂ ↥Sᶜ] [HasGroupoid ↥Sᶜ (translationGroupoid ℂ)] {k : ℕ} {p : X}
  {φ : OpenPartialHomeomorph X ℂ}

/-- Near each point `q ∉ S` of its source, a cone chart `φ` satisfies `φ ^ k / k = c + chartAt q`
for a constant `c`. -/
theorem IsConeChart.exists_eventuallyEq (hφ : IsConeChart S k p φ) {q : ↥Sᶜ}
    (hq : ↑q ∈ φ.source) :
    ∃ c : ℂ, (fun y : ↥Sᶜ ↦ φ y ^ k / k) =ᶠ[𝓝 q] fun y ↦ c + chartAt ℂ q y := by
  obtain ⟨e, he, hqe, hey⟩ := hφ.exists_mem_maximalAtlas q hq
  obtain ⟨c, hc⟩ := mem_maximalAtlas_translationGroupoid_iff.1 he q hqe
  refine ⟨c, ?_⟩
  filter_upwards [hc, e.open_source.mem_nhds hqe] with y hy hye
  rw [← (hey y hye).2, hy]

/-- Where it is injective, `φ ^ k / k` is a chart of the maximal translation atlas: this holds for
every open partial homeomorphism that agrees with it on a subset of the source of `φ`. -/
theorem IsConeChart.mem_maximalAtlas (hφ : IsConeChart S k p φ) {e : OpenPartialHomeomorph ↥Sᶜ ℂ}
    (he : ∀ y ∈ e.source, ↑y ∈ φ.source ∧ e y = φ y ^ k / k) :
    e ∈ (translationGroupoid ℂ).maximalAtlas ↥Sᶜ :=
  mem_maximalAtlas_translationGroupoid_iff.2 fun y hy ↦ by
    obtain ⟨c, hc⟩ := hφ.exists_eventuallyEq (he y hy).1
    refine ⟨c, ?_⟩
    filter_upwards [hc, e.open_source.mem_nhds hy] with z hz hze
    rw [(he z hze).2, hz]

omit [HasGroupoid ↥Sᶜ (translationGroupoid ℂ)] in
/-- A cone chart vanishes at its centre only. -/
theorem IsConeChart.apply_eq_zero_iff (hφ : IsConeChart S k p φ) {x : X} (hx : x ∈ φ.source) :
    φ x = 0 ↔ x = p :=
  ⟨fun h ↦ φ.injOn hx hφ.mem_source (h.trans hφ.map_center.symm), fun h ↦ h ▸ hφ.map_center⟩

omit [HasGroupoid ↥Sᶜ (translationGroupoid ℂ)] in
/-- The multiplicity of a cone chart is not zero: `φ ^ 0 / 0` is constant, so it is not a chart. -/
theorem IsConeChart.multiplicity_ne_zero (hφ : IsConeChart S k p φ) : k ≠ 0 := by
  rintro rfl
  obtain ⟨r, hr, hball⟩ := hφ.exists_target_eq_ball
  obtain ⟨w, hw, hw₀⟩ :=
    (infinite_of_mem_nhds (0 : ℂ) (Metric.ball_mem_nhds 0 hr)).nontrivial.exists_ne 0
  rw [← hball] at hw
  have hq : φ.symm w ∉ S := fun h ↦ hw₀ <| by
    rw [← φ.right_inv hw, hφ.eq_center_of_mem _ (φ.map_target hw) h, hφ.map_center]
  obtain ⟨e, -, hqe, hey⟩ := hφ.exists_mem_maximalAtlas ⟨_, hq⟩ (φ.map_target hw)
  have htarget : e.target ⊆ {0} := by
    rw [← e.image_source_eq_target]
    rintro _ ⟨y, hy, rfl⟩
    simp [(hey y hy).2]
  exact infinite_of_mem_nhds _ (e.open_target.mem_nhds (e.map_source hqe))
    ((finite_singleton 0).subset htarget)

end IsConeChart

/-! ### Charts that are conformal off a countable set -/

section Conformal

variable {S : Set X} [ChartedSpace ℂ ↥Sᶜ]

/-- The expression of a chart `e` of `X` in the translation chart at a point `q ∉ S`. -/
private noncomputable def inChartAt (hS : IsOpen Sᶜ) (q : ↥Sᶜ) (e : OpenPartialHomeomorph X ℂ) :
    OpenPartialHomeomorph ℂ ℂ :=
  ((chartAt ℂ q).liftOpenEmbedding hS.isOpenEmbedding_subtypeVal).symm ≫ₕ e

/-- A chart of `X` is conformal off `S` if at each point `q ∉ S` of its source it has a nonzero
complex derivative in the translation chart at `q`. -/
private def IsConformalOff (hS : IsOpen Sᶜ) (e : OpenPartialHomeomorph X ℂ) : Prop :=
  ∀ q : ↥Sᶜ, ↑q ∈ e.source → ∃ d ≠ 0, HasDerivAt (inChartAt hS q e) d (chartAt ℂ q q)

private theorem inChartAt_apply (hS : IsOpen Sᶜ) (q : ↥Sᶜ) (e : OpenPartialHomeomorph X ℂ) (z : ℂ) :
    inChartAt hS q e z = e ((chartAt ℂ q).symm z) := by
  simp [inChartAt]

private theorem mem_source_inChartAt (hS : IsOpen Sᶜ) {q : ↥Sᶜ} {e : OpenPartialHomeomorph X ℂ}
    (hq : ↑q ∈ e.source) : chartAt ℂ q q ∈ (inChartAt hS q e).source := by
  simp [inChartAt, hq]

/-- The transition map between two charts that are conformal off `S` is differentiable at the
points outside `S`. -/
private theorem IsConformalOff.differentiableAt {hS : IsOpen Sᶜ} {e e' : OpenPartialHomeomorph X ℂ}
    (he : IsConformalOff hS e) (he' : IsConformalOff hS e') {q : ↥Sᶜ} (hq : ↑q ∈ e.source)
    (hq' : ↑q ∈ e'.source) : DifferentiableAt ℂ (e.symm ≫ₕ e') (e q) := by
  obtain ⟨d, hd, h⟩ := he q hq
  obtain ⟨d', -, h'⟩ := he' q hq'
  have hs := mem_source_inChartAt hS hq
  have heq : inChartAt hS q e (chartAt ℂ q q) = e q := by simp [inChartAt_apply]
  have hinv := (inChartAt hS q e).hasDerivAt_symm (a := e q)
    (heq ▸ (inChartAt hS q e).map_source hs) hd (by rwa [← heq, (inChartAt hS q e).left_inv hs])
  have hcomp : HasDerivAt (inChartAt hS q e' ∘ (inChartAt hS q e).symm) (d' * d⁻¹) (e q) :=
    .comp (e q) (by rwa [← heq, (inChartAt hS q e).left_inv hs]) hinv
  refine (hcomp.congr_of_eventuallyEq ?_).differentiableAt
  -- Near `e q`, the inverse of `e` takes its values in the source of the translation chart at `q`.
  filter_upwards [(inChartAt hS q e).open_target.mem_nhds
    (heq ▸ (inChartAt hS q e).map_source hs)] with w hw
  rw [inChartAt, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
    OpenPartialHomeomorph.liftOpenEmbedding_source] at hw
  obtain ⟨y, hy, hyw⟩ := hw.2
  simp [inChartAt, ← hyw, (chartAt ℂ q).left_inv hy]

/-- The transition map between two charts that are conformal off a countable set is analytic. -/
private theorem IsConformalOff.contDiffOn (hS' : S.Countable) {hS : IsOpen Sᶜ}
    {e e' : OpenPartialHomeomorph X ℂ} (he : IsConformalOff hS e) (he' : IsConformalOff hS e') :
    ContDiffOn ℂ ω (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
  -- The points of `S` are removable singularities.
  refine fun z hz ↦ AnalyticAt.contDiffAt (Complex.analyticOnNhd_of_differentiable_off_countable
    (e.symm ≫ₕ e').open_source (hS'.image e) (e.symm ≫ₕ e').continuousOn (fun w hw ↦ ?_) z hz)
      |>.contDiffWithinAt
  obtain ⟨hwe, hwS⟩ := hw
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hwe
  have heq : e (e.symm w) = w := e.right_inv hwe.1
  have := he.differentiableAt he' (q := ⟨e.symm w, fun h ↦ hwS ⟨_, h, heq⟩⟩)
    (e.map_target hwe.1) hwe.2
  rwa [heq] at this

variable [HasGroupoid ↥Sᶜ (translationGroupoid ℂ)]

/-- Translation charts are conformal off `S`. -/
private theorem isConformalOff_liftOpenEmbedding (hS : IsOpen Sᶜ) {e : OpenPartialHomeomorph ↥Sᶜ ℂ}
    (he : e ∈ atlas ℂ ↥Sᶜ) :
    IsConformalOff hS (e.liftOpenEmbedding hS.isOpenEmbedding_subtypeVal) := by
  intro q hq
  have hqe : q ∈ e.source := by
    rwa [OpenPartialHomeomorph.liftOpenEmbedding_source, Subtype.val_injective.mem_set_image] at hq
  refine ⟨1, one_ne_zero, ?_⟩
  have h := mem_translationGroupoid_iff_hasDerivAt.1
    (HasGroupoid.compatible (G := translationGroupoid ℂ) (chart_mem_atlas ℂ q) he) (chartAt ℂ q q)
    (by simp [hqe])
  exact h.congr_of_eventuallyEq <| .of_eq <| funext fun z ↦ by simp [inChartAt_apply]

/-- Cone charts are conformal off `S`. -/
private theorem IsConeChart.isConformalOff (hS : IsOpen Sᶜ) {k : ℕ} (hk : k ≠ 0) {p : X}
    (hp : p ∈ S) {φ : OpenPartialHomeomorph X ℂ} (hφ : IsConeChart S k p φ) :
    IsConformalOff hS φ := by
  intro q hq
  obtain ⟨c, hc⟩ := hφ.exists_eventuallyEq hq
  have hφq : φ q ≠ 0 := fun h ↦ q.property ((hφ.apply_eq_zero_iff hq).1 h ▸ hp)
  have hs := mem_source_inChartAt hS hq
  set T := inChartAt hS q φ with hT
  have hTq : T (chartAt ℂ q q) = φ q := by simp [hT, inChartAt_apply]
  have hd : (φ q) ^ (k - 1) ≠ 0 := pow_ne_zero _ hφq
  -- In the translation chart at `q`, the inverse of `φ` is `w ↦ w ^ k / k - c` near `φ q`.
  have hsymm : HasDerivAt T.symm ((φ q) ^ (k - 1)) (φ q) := by
    have hpow : HasDerivAt (fun w : ℂ ↦ w ^ k / k - c) ((φ q) ^ (k - 1)) (φ q) := by
      have := ((hasDerivAt_pow k (φ q)).div_const (k : ℂ)).sub_const c
      rwa [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hk)] at this
    refine hpow.congr_of_eventuallyEq ?_
    have hmem : φ q ∈ T.target := hTq ▸ T.map_source hs
    have hlim : Tendsto (fun w ↦ (chartAt ℂ q).symm (T.symm w)) (𝓝 (φ q)) (𝓝 q) := by
      have h₁ := T.symm.continuousAt hmem
      rw [ContinuousAt, ← hTq, T.left_inv hs] at h₁
      have h₂ := (chartAt ℂ q).continuousAt_symm (mem_chart_target ℂ q)
      rw [ContinuousAt, (chartAt ℂ q).left_inv (mem_chart_source ℂ q)] at h₂
      exact hTq ▸ h₂.comp h₁
    filter_upwards [T.open_target.mem_nhds hmem, hlim.eventually hc] with w hw hwc
    have hw₁ : T.symm w ∈ (chartAt ℂ q).target := by
      have hwT := T.map_target hw
      rw [hT, inChartAt, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.liftOpenEmbedding_target] at hwT
      exact hwT.1
    have hw₂ : φ ((chartAt ℂ q).symm (T.symm w)) = w := by
      rw [← inChartAt_apply hS, ← hT, T.right_inv hw]
    rw [hw₂, (chartAt ℂ q).right_inv hw₁] at hwc
    rw [hwc, add_sub_cancel_left]
  refine ⟨_, inv_ne_zero hd, T.symm.hasDerivAt_symm (a := chartAt ℂ q q) hs hd ?_⟩
  rwa [T.symm_symm, hTq]

end Conformal

/-! ### Marked points -/

section Marked

variable [T1Space X] [ChartedSpace ℂ X] [HasGroupoid X (translationGroupoid ℂ)] {S : Set X}

/-- In a space with a translation atlas, each point `p` of a finite set `S` has a cone chart of
multiplicity `1`, for the translation atlas induced on the complement of `S`: the translation chart
at `p`, normalised to vanish at `p` and restricted to a disc. -/
theorem exists_isConeChart_one (hS : S.Finite) (p : X) :
    letI := hS.isClosed.isOpen_compl.chartedSpace ℂ
    ∃ φ, IsConeChart S 1 p φ := by
  let := hS.isClosed.isOpen_compl.chartedSpace ℂ
  have := hS.isClosed.isOpen_compl.hasGroupoid_chartedSpace (translationGroupoid ℂ)
  set χ := (chartAt ℂ p).transHomeomorph (Homeomorph.vadd (-chartAt ℂ p p)) with hχ
  have hχa (x : X) : χ x = -chartAt ℂ p p + chartAt ℂ p x := by simp [hχ]
  have hp : p ∈ χ.source := mem_chart_source ℂ p
  have hp0 : χ p = 0 := by rw [hχa, neg_add_cancel]
  have h0 : (0 : ℂ) ∈ χ.target := hp0 ▸ χ.map_source hp
  -- A disc on which the inverse chart avoids the other points of `S`.
  have hT : χ.target ∩ χ.symm ⁻¹' (S \ {p})ᶜ ∈ 𝓝 (0 : ℂ) := by
    refine inter_mem (χ.open_target.mem_nhds h0) ((χ.symm.continuousAt h0).preimage_mem_nhds ?_)
    refine (hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 ?_
    rw [← hp0, χ.left_inv hp]
    exact mem_singleton p
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hT
  set φ := χ ≫ₕ OpenPartialHomeomorph.ofSet (Metric.ball 0 r) Metric.isOpen_ball with hφ
  have hφa (x : X) : φ x = χ x := by simp [hφ]
  have hφs {x : X} : x ∈ φ.source ↔ x ∈ χ.source ∧ χ x ∈ Metric.ball (0 : ℂ) r := by simp [hφ]
  refine ⟨φ, hφs.2 ⟨hp, by simp [hp0, hr]⟩, hp0, ⟨r, hr, ?_⟩, fun q hq hqS ↦ ?_, fun q hq ↦ ?_⟩
  · ext z
    simpa [hφ] using fun hz ↦ (hball (by simpa using hz)).1
  · have := (hball (hφs.1 hq).2).2
    rw [mem_preimage, χ.left_inv (hφs.1 hq).1] at this
    by_contra hqp
    exact this ⟨hqS, hqp⟩
  · obtain ⟨c, hc⟩ := exists_add_eventuallyEq_chartAt (chart_mem_atlas ℂ p) (y := (q : X))
      (hφs.1 hq).1
    refine exists_mem_maximalAtlas_of_eventuallyEq_add_chartAt
      (f := fun y : ↥Sᶜ ↦ φ y ^ 1 / ((1 : ℕ) : ℂ)) (c := -chartAt ℂ p p + c) ?_
      (continuous_subtypeVal.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hq))
    filter_upwards [continuous_subtypeVal.continuousAt.eventually hc] with y hy
    rw [pow_one, Nat.cast_one, div_one, hφa, hχa, hy, add_assoc,
      IsOpen.chartedSpace_chartAt_apply]

omit [T1Space X] in
/-- A chart that is a translation chart off a countable set is a translation chart: the points of
the countable set are removable singularities of its transition maps. -/
theorem mem_maximalAtlas_translationGroupoid_of_countable_of_eventuallyEq_add_chartAt
    (hS : S.Countable) {φ : OpenPartialHomeomorph X ℂ}
    (h : ∀ q ∈ φ.source, q ∉ S → ∃ c : ℂ, φ =ᶠ[𝓝 q] fun y ↦ c + chartAt ℂ q y) :
    φ ∈ (translationGroupoid ℂ).maximalAtlas X := by
  refine mem_maximalAtlas_smulGroupoid_iff.2 fun p hp ↦ ?_
  set χ := chartAt ℂ p
  set T := χ.symm ≫ₕ φ
  have hoff (v : ℂ) (hv : v ∈ T.source) (hvS : v ∉ χ '' S) : HasDerivAt T 1 v := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hv
    obtain ⟨c, hc⟩ := exists_symm_trans_eventuallyEq_add (chart_mem_atlas ℂ p) hv.1
      (h (χ.symm v) hv.2 fun h ↦ hvS ⟨_, h, χ.right_inv hv.1⟩)
    exact ((hasDerivAt_id' v).const_add c).congr_of_eventuallyEq hc
  have hTG : T ∈ translationGroupoid ℂ := mem_translationGroupoid_iff_hasDerivAt.2 fun w hw ↦ by
    have hc := hS.image χ
    have hA := Complex.analyticOnNhd_of_differentiable_off_countable T.open_source hc T.continuousOn
      (fun v hv ↦ (hoff v hv.1 hv.2).differentiableAt) w hw
    -- The derivative of `T` is continuous, and is `1` on a dense set.
    have : (𝓝[(χ '' S)ᶜ] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hc.dense_compl ℂ w)
    have hd : deriv T w = 1 := by
      refine tendsto_nhds_unique (l := 𝓝[(χ '' S)ᶜ] w)
        (hA.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [nhdsWithin_le_nhds (T.open_source.mem_nhds hw), self_mem_nhdsWithin]
        with v hv hvS using (hoff v hv hvS).deriv.symm
    exact hd ▸ hA.differentiableAt.hasDerivAt
  exact exists_smul_eventuallyEq_of_symm_trans_mem hTG (mem_chart_source ℂ p) hp

end Marked

/-! ### Translation surfaces -/

/-- A *translation surface* structure on a compact connected Hausdorff space `X`: a finite set of
cone points, a translation atlas on their complement, and at each cone point `p` a multiplicity
`k ≥ 1` for which there is a cone chart at `p`. -/
structure TranslationSurface (X : Type*) [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    [T2Space X] where
  /-- The set of cone points, including the marked points, which have multiplicity `1`. -/
  conePoints : Set X
  /-- There are finitely many cone points. -/
  finite_conePoints : conePoints.Finite
  /-- The translation atlas on the complement of the cone points. -/
  translationAtlas : ChartedSpace ℂ ↥conePointsᶜ
  /-- The transition maps of the translation atlas are locally translations. -/
  hasGroupoid : HasGroupoid ↥conePointsᶜ (translationGroupoid ℂ)
  /-- The multiplicity of a cone point. -/
  multiplicity : conePoints → ℕ
  /-- The multiplicity of a cone point is at least `1`. -/
  multiplicity_pos : ∀ p, 0 < multiplicity p
  /-- There is a cone chart at each cone point, of the given multiplicity. -/
  exists_isConeChart : ∀ p, ∃ φ, IsConeChart conePoints (multiplicity p) p φ

namespace TranslationSurface

variable [CompactSpace X] [ConnectedSpace X] [T2Space X] (T : TranslationSurface X)

attribute [instance] translationAtlas hasGroupoid

/-- Two translation surfaces are equal if they have the same cone points, with the same
multiplicities, and the same translation atlas. The atlases are compared by `HEq` because they are
atlases on the complements of two sets that are only propositionally equal. -/
@[ext]
protected theorem ext {T T' : TranslationSurface X} (conePoints : T.conePoints = T'.conePoints)
    (translationAtlas : T.translationAtlas ≍ T'.translationAtlas)
    (multiplicity : ∀ p (hp : p ∈ T.conePoints) (hp' : p ∈ T'.conePoints),
      T.multiplicity ⟨p, hp⟩ = T'.multiplicity ⟨p, hp'⟩) : T = T' := by
  cases T
  cases T'
  cases conePoints
  cases translationAtlas
  congr
  exact funext fun p ↦ multiplicity p p.property p.property

/-- The cone angle `2 * π * k` at a cone point of multiplicity `k`. -/
noncomputable def coneAngle (p : T.conePoints) : ℝ :=
  2 * Real.pi * T.multiplicity p

/-- The cone angle in terms of the multiplicity. -/
theorem coneAngle_def (p : T.conePoints) : T.coneAngle p = 2 * Real.pi * T.multiplicity p := by
  rfl

/-- The complement of the cone points is open. -/
theorem isOpen_compl_conePoints : IsOpen T.conePointsᶜ :=
  T.finite_conePoints.isClosed.isOpen_compl

open Classical in
/-- The atlas of a translation surface: its translation charts, on the complement of the cone
points, and its cone charts. -/
@[instance_reducible]
noncomputable def chartedSpace : ChartedSpace ℂ X where
  atlas :=
    (fun e ↦ e.liftOpenEmbedding T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal) ''
      atlas ℂ ↥T.conePointsᶜ ∪
    {φ | ∃ p : T.conePoints, IsConeChart T.conePoints (T.multiplicity p) p φ}
  chartAt x :=
    if hx : x ∈ T.conePoints then (T.exists_isConeChart ⟨x, hx⟩).choose
    else (chartAt ℂ (⟨x, hx⟩ : ↥T.conePointsᶜ)).liftOpenEmbedding
      T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal
  mem_chart_source x := by
    split_ifs with hx
    · exact (T.exists_isConeChart ⟨x, hx⟩).choose_spec.mem_source
    · rw [OpenPartialHomeomorph.liftOpenEmbedding_source]
      exact ⟨⟨x, hx⟩, mem_chart_source ℂ _, rfl⟩
  chart_mem_atlas x := by
    split_ifs with hx
    · exact .inr ⟨⟨x, hx⟩, (T.exists_isConeChart ⟨x, hx⟩).choose_spec⟩
    · exact .inl ⟨_, chart_mem_atlas ℂ _, rfl⟩

/-- The charts of a translation surface are its translation charts and its cone charts. -/
theorem mem_atlas_iff {e : OpenPartialHomeomorph X ℂ} :
    letI := T.chartedSpace
    e ∈ atlas ℂ X ↔
      (∃ e₀ ∈ atlas ℂ ↥T.conePointsᶜ,
        e₀.liftOpenEmbedding T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal = e) ∨
      ∃ p : T.conePoints, IsConeChart T.conePoints (T.multiplicity p) p e :=
  Iff.rfl

/-- The preferred chart at a cone point is a cone chart. -/
theorem isConeChart_chartAt {x : X} (hx : x ∈ T.conePoints) :
    letI := T.chartedSpace
    IsConeChart T.conePoints (T.multiplicity ⟨x, hx⟩) x (chartAt ℂ x) := by
  let := T.chartedSpace
  have h : chartAt ℂ x = (T.exists_isConeChart ⟨x, hx⟩).choose := dite_eq_left hx
  exact h ▸ (T.exists_isConeChart ⟨x, hx⟩).choose_spec

/-- The preferred chart at a point that is not a cone point is the translation chart there. -/
theorem chartAt_of_notMem {x : X} (hx : x ∉ T.conePoints) :
    letI := T.chartedSpace
    chartAt ℂ x = (chartAt ℂ (⟨x, hx⟩ : ↥T.conePointsᶜ)).liftOpenEmbedding
      T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal :=
  dite_eq_right hx

include T in
/-- A translation surface is second countable. -/
theorem secondCountableTopology : SecondCountableTopology X :=
  let := T.chartedSpace
  ChartedSpace.secondCountable_of_sigmaCompact ℂ X

/-- The complement of the cone points is second countable. -/
instance instSecondCountableTopologyComplConePoints :
    SecondCountableTopology ↥T.conePointsᶜ :=
  have := T.secondCountableTopology
  inferInstance

/-- The complement of the cone points is dense. -/
theorem dense_compl_conePoints : Dense T.conePointsᶜ :=
  let := T.chartedSpace
  ChartedSpace.dense_compl_of_countable (H := ℂ) (fun _ ht ↦ ht.dense_compl ℝ)
    T.finite_conePoints.countable

/-- **A translation surface is a Riemann surface.** The translation charts and the cone charts have
complex-analytic transition maps. -/
theorem isManifold :
    letI := T.chartedSpace
    IsManifold 𝓘(ℂ) ω X := by
  let := T.chartedSpace
  have h (e : OpenPartialHomeomorph X ℂ) (he : e ∈ atlas ℂ X) :
      IsConformalOff T.isOpen_compl_conePoints e := by
    rcases T.mem_atlas_iff.1 he with ⟨e₀, he₀, rfl⟩ | ⟨p, hp⟩
    · exact isConformalOff_liftOpenEmbedding _ he₀
    · exact hp.isConformalOff _ (T.multiplicity_pos p).ne' p.property
  exact isManifold_of_contDiffOn _ _ _ fun e e' he he' ↦ by
    simpa using (h e he).contDiffOn T.finite_conePoints.countable (h e' he')

/-! ### Marked points -/

section Marked

variable [ChartedSpace ℂ X] [HasGroupoid X (translationGroupoid ℂ)]

/-- A space with a translation atlas and a finite set `S` of marked points, as a translation surface
whose cone points are the points of `S`, all of multiplicity `1`. For `S = ∅` this is a translation
surface without cone points. -/
noncomputable def ofMarkedPoints (S : Set X) (hS : S.Finite) : TranslationSurface X where
  conePoints := S
  finite_conePoints := hS
  translationAtlas := hS.isClosed.isOpen_compl.chartedSpace ℂ
  hasGroupoid := hS.isClosed.isOpen_compl.hasGroupoid_chartedSpace (translationGroupoid ℂ)
  multiplicity _ := 1
  multiplicity_pos _ := one_pos
  exists_isConeChart p := exists_isConeChart_one hS p

/-- The cone points of `ofMarkedPoints S hS` are the points of `S`. -/
@[simp]
theorem conePoints_ofMarkedPoints (S : Set X) (hS : S.Finite) :
    (ofMarkedPoints S hS).conePoints = S := by
  rfl

/-- The preferred translation chart of `ofMarkedPoints S hS` at a point outside `S` is the
inclusion followed by the preferred chart of `X` there. -/
theorem chartAt_ofMarkedPoints (S : Set X) (hS : S.Finite)
    (q : ↥(ofMarkedPoints S hS).conePointsᶜ) :
    haveI : Nonempty ↥(ofMarkedPoints S hS).conePointsᶜ := ⟨q⟩
    chartAt ℂ q = ((ofMarkedPoints S hS).isOpen_compl_conePoints.isOpenEmbedding_subtypeVal
      |>.toOpenPartialHomeomorph _).trans (chartAt ℂ (q : X)) :=
  -- By definition the cone points of `ofMarkedPoints S hS` are the points of `S`, and its
  -- translation atlas is the atlas of the open subset `Sᶜ` of `X`.
  hS.isClosed.isOpen_compl.chartedSpace_chartAt q

/-- The preferred translation charts of `ofMarkedPoints S hS` have the same values as those
of `X`. -/
@[simp]
theorem chartAt_ofMarkedPoints_apply (S : Set X) (hS : S.Finite)
    (q y : ↥(ofMarkedPoints S hS).conePointsᶜ) : chartAt ℂ q y = chartAt ℂ (q : X) y := by
  simp [chartAt_ofMarkedPoints]

/-- A marked point has multiplicity `1`. -/
@[simp]
theorem multiplicity_ofMarkedPoints (S : Set X) (hS : S.Finite)
    (p : (ofMarkedPoints S hS).conePoints) : (ofMarkedPoints S hS).multiplicity p = 1 := by
  rfl

/-- A marked point has cone angle `2 * π`. -/
@[simp]
theorem coneAngle_ofMarkedPoints (S : Set X) (hS : S.Finite)
    (p : (ofMarkedPoints S hS).conePoints) : (ofMarkedPoints S hS).coneAngle p = 2 * Real.pi := by
  simp [coneAngle_def]

/-- Marked points do not change the surface: every chart of `ofMarkedPoints S hS`, including the
cone charts at the marked points, belongs to the maximal translation atlas of `X`. -/
theorem atlas_ofMarkedPoints_subset_maximalAtlas (S : Set X) (hS : S.Finite) :
    (ofMarkedPoints S hS).chartedSpace.atlas ⊆ (translationGroupoid ℂ).maximalAtlas X := by
  intro e he
  refine mem_maximalAtlas_translationGroupoid_of_countable_of_eventuallyEq_add_chartAt
    hS.countable fun q hq hqS ↦ ?_
  have hqS' : q ∈ (ofMarkedPoints S hS).conePointsᶜ := by simpa using hqS
  have hemb := (ofMarkedPoints S hS).isOpen_compl_conePoints.isOpenEmbedding_subtypeVal
  -- It is enough to compare `e` with the translation chart on the complement of the cone points.
  suffices h : ∃ c : ℂ, (fun y : ↥(ofMarkedPoints S hS).conePointsᶜ ↦ e y) =ᶠ[𝓝 ⟨q, hqS'⟩]
      fun y ↦ c + chartAt ℂ (⟨q, hqS'⟩ : ↥(ofMarkedPoints S hS).conePointsᶜ) y by
    obtain ⟨c, hc⟩ := h
    refine ⟨c, ?_⟩
    rw [EventuallyEq, ← hemb.map_nhds_eq ⟨q, hqS'⟩, eventually_map]
    filter_upwards [hc] with y hy
    rw [hy, chartAt_ofMarkedPoints_apply]
  rcases (ofMarkedPoints S hS).mem_atlas_iff.1 he with ⟨e₀, he₀, rfl⟩ | ⟨p, hp⟩
  · rw [OpenPartialHomeomorph.liftOpenEmbedding_source] at hq
    obtain ⟨y, hy, rfl⟩ := hq
    obtain ⟨c, hc⟩ := exists_add_eventuallyEq_chartAt he₀ hy
    exact ⟨c, hc.mono fun z hz ↦ (e₀.liftOpenEmbedding_apply hemb).trans hz⟩
  · obtain ⟨c, hc⟩ := hp.exists_eventuallyEq (q := ⟨q, hqS'⟩) hq
    simp only [multiplicity_ofMarkedPoints, pow_one, Nat.cast_one, div_one] at hc
    exact ⟨c, hc⟩

end Marked

end TranslationSurface

end TauCeti
