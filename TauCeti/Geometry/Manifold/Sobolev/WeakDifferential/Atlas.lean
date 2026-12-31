/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.FirstOrder
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.TangentHom
public import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Geometry.Manifold.ExtChartAt.ExtendCoordChange
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Weak differentials in every chart, and their existence

Let `M` be a boundaryless `C¹` manifold modelled on a finite-dimensional real normed space `E`,
and `F` a Banach space. A weak differential `Du` of `u : M → F`
(`TauCeti.HasWeakMFDerivFun I u Du`) is defined by testing the preferred charts only. This file
shows that the defining property holds in every chart `e` of the `C¹` maximal atlas, and proves
that every member of `W^{1,p}_loc(M; F)` (`TauCeti.MemW1pLocM I p u`) has a weak differential.

* `TauCeti.chartWeakMFDeriv_comp_fderiv_transition`: the transition law for chart expressions.
* `TauCeti.chartWeakMFDeriv_mvfderiv`: the chart expression of the differential of a function is the
  derivative of its representative.
* `TauCeti.chartWeakMFDeriv_smul_add_smulRight`: the product rule for chart expressions.
* `TauCeti.HasWeakMFDerivFun.hasWeakFDerivOn_extend`: in every chart `e` of the maximal atlas, the
  chart expression `y ↦ Du (e⁻¹ y) ∘ de⁻¹_y` is a weak derivative of `u ∘ e⁻¹` on the chart target.
  Chart changes are `C¹` maps with invertible derivative, along which weak derivatives transform by
  the chain rule (`TauCeti.HasWeakFDerivOn.comp_contDiffOn_diffeo`), and weak derivatives are local
  (`TauCeti.hasWeakFDerivOn_iff_locally`).
* `TauCeti.hasWeakMFDerivFun_iff_of_iUnion_source_eq_univ`: it suffices to test the charts of any
  atlas.
* `TauCeti.MemW1pLocM.memLpLoc_chartWeakMFDeriv`: for a member of `W^{1,p}_loc(M; F)`, the chart
  expressions of a weak differential are locally `Lᵖ`.
* `TauCeti.MemW1pLocM.exists_hasWeakMFDerivFun`: on a second-countable manifold, a member of
  `W^{1,p}_loc(M; F)` has a weak differential. The weak derivatives of the chart representatives
  over a countable atlas are read back on `M` through the chart derivatives, one chart at each
  point; in any chart the result agrees almost everywhere with the weak derivative of the
  representative, because over each of the countably many charts it does so by uniqueness.
* `TauCeti.memW1pLocM_iff_exists_hasWeakMFDerivFun`: on such a manifold, `u ∈ W^{1,p}_loc(M; F)`
  exactly when `u` is locally `Lᵖ` and has a weak differential with locally `Lᵖ` chart
  expressions. For `p = 1` the weak differential suffices
  (`TauCeti.memW1pLocM_one_iff_exists_hasWeakMFDerivFun`), since local integrability of the function
  and of its derivative is part of the definition of a weak derivative.

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), §1.1 (weak derivatives of
  functions on a manifold, defined in charts).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {u : M → F}
  {Du : (x : M) → TangentSpace I x →L[ℝ] F}

/-- A function with a weak differential is in `W^{1,1}_loc(M; F)`. -/
theorem HasWeakMFDerivFun.memW1pLocM_one [FiniteDimensional ℝ E] (hu : HasWeakMFDerivFun I u Du) :
    MemW1pLocM I 1 u :=
  memW1pLocM_iff.2 fun x ↦ (hasWeakMFDerivFun_iff.1 hu x).memW1pLoc_one

variable [I.Boundaryless] {e e' : OpenPartialHomeomorph M H}

omit [MeasureSpace E] in
/-- On a manifold without boundary, the chart expression of `Du` in `e` is its coordinate
expression `TauCeti.chartTangentHom` in the chart `e` and the identity chart of `F`, along any
`u : M → F`. -/
theorem chartWeakMFDeriv_eq_chartTangentHom (u : M → F) (e : OpenPartialHomeomorph M H) (y : E) :
    chartWeakMFDeriv I e Du y =
      chartTangentHom I 𝓘(ℝ, F) e (OpenPartialHomeomorph.refl F) u Du y := by
  have hexF : ⇑((OpenPartialHomeomorph.refl F).extend 𝓘(ℝ, F)) = fun z : F ↦ z := by ext; simp
  refine (chartWeakMFDeriv_apply e y).trans (Eq.trans ?_ (chartTangentHom_apply (J := I)
    (I := 𝓘(ℝ, F)) e (OpenPartialHomeomorph.refl F) u Du y).symm)
  rw [hexF, I.range_eq_univ, mfderivWithin_univ, mvfderiv_eq_fderiv, fderiv_fun_id]
  -- What remains are the identity and the `NormedSpace.fromTangentSpace` casts, which are the
  -- identity by definition. `chartTangentHom` expects `Du` to land in the tangent space
  -- `TangentSpace 𝓘(ℝ, F) (u x)`, which is `F` only after unfolding, so `simp` cannot rewrite
  -- inside it and `rfl` closes the goal.
  rfl

omit [MeasureSpace E] in
/-- In the chart `e` of the `C¹` maximal atlas, the family `x ↦ D (e x) ∘ de_x` has the chart
expression `D` on the chart target. -/
theorem chartWeakMFDeriv_comp_mvfderiv_extend (he : e ∈ IsManifold.maximalAtlas I 1 M)
    (D : E → E →L[ℝ] F) {y : E} (hy : y ∈ (e.extend I).target) :
    chartWeakMFDeriv I e (fun x ↦ (D (e.extend I x)).comp
      (mvfderiv I (e.extend I) x)) y = D y := by
  -- Read `D` back along any map into `F`, with the identity chart of `F` as target chart, whose
  -- chart derivative is the identity.
  have hid (w v : F) : mfderivWithin 𝓘(ℝ, F) 𝓘(ℝ, F)
      ((OpenPartialHomeomorph.refl F).extend 𝓘(ℝ, F)).symm (range 𝓘(ℝ, F)) w v = v := by
    have hsymm : ⇑((OpenPartialHomeomorph.refl F).extend 𝓘(ℝ, F)).symm = id := by ext; simp
    rw [hsymm, ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ, mfderiv_id]
    exact ContinuousLinearMap.id_apply (R₁ := ℝ) (M₁ := F) v
  rw [chartWeakMFDeriv_eq_chartTangentHom (fun _ ↦ (0 : F))]
  refine Eq.trans (chartTangentHom_congr (ContinuousLinearMap.ext fun v ↦ ?_))
    (chartTangentHom_mfderivWithin_extend_symm_comp he (StructureGroupoid.id_mem_maximalAtlas _) D
      hy (mem_univ _))
  exact (hid _ _).symm

omit [MeasureSpace E] in
/-- **Transition law for chart expressions.** On the overlap of two charts, the chart expression in
`e'` is that in `e` read through the chart change `Φ = e ∘ e'⁻¹` and composed with its
derivative. -/
theorem chartWeakMFDeriv_comp_fderiv_transition (he : e ∈ IsManifold.maximalAtlas I 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas I 1 M) {y : E}
    (hy : y ∈ (e'.extend I).target ∩ (e'.extend I).symm ⁻¹' e.source) :
    (chartWeakMFDeriv I e Du ((e.extend I ∘ (e'.extend I).symm) y)).comp
      (fderiv ℝ (e.extend I ∘ (e'.extend I).symm) y) = chartWeakMFDeriv I e' Du y := by
  have hΩ := e'.isOpen_extend_target_inter_preimage (I := I) e.open_source
  rw [chartWeakMFDeriv_eq_chartTangentHom fun _ ↦ (0 : F),
    chartWeakMFDeriv_eq_chartTangentHom fun _ ↦ (0 : F)]
  exact chartTangentHom_comp_fderiv_transition he he' _ Du (hΩ.interior_eq.symm ▸ hy)

omit [MeasureSpace E] in
/-- The chart expression of the differential of a function is the derivative of its representative
in the chart. -/
theorem chartWeakMFDeriv_mvfderiv (he : e ∈ IsManifold.maximalAtlas I 1 M) {y : E}
    (hy : y ∈ (e.extend I).target)
    (hu : MDifferentiableAt I 𝓘(ℝ, F) u ((e.extend I).symm y)) :
    chartWeakMFDeriv I e (fun x ↦ mvfderiv I u x) y = fderiv ℝ (u ∘ (e.extend I).symm) y := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (e.extend I).symm y :=
    e.mdifferentiableAt_extend_symm_of_mem_interior one_ne_zero he
      ((e.isOpen_extend_target (I := I)).interior_eq.symm ▸ hy)
  ext v
  rw [chartWeakMFDeriv_apply]
  exact (mvfderiv_comp_apply y hu hsymm v).symm.trans (mvfderiv_eq_fderiv_apply _ y v)

omit [MeasureSpace E] in
/-- **Product rule for chart expressions.** The chart expression of `ρ • Du + dρ ⊗ u` is
`ρ • Du + D(ρ) ⊗ u`, with `ρ`, `u` and `Du` read in the chart. -/
theorem chartWeakMFDeriv_smul_add_smulRight (he : e ∈ IsManifold.maximalAtlas I 1 M) {ρ : M → ℝ}
    {y : E} (hy : y ∈ (e.extend I).target)
    (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ ((e.extend I).symm y)) :
    chartWeakMFDeriv I e (fun x ↦ ρ x • Du x + (mvfderiv I ρ x).smulRight (u x)) y =
      (ρ ∘ (e.extend I).symm) y • chartWeakMFDeriv I e Du y +
        (fderiv ℝ (ρ ∘ (e.extend I).symm) y).smulRight ((u ∘ (e.extend I).symm) y) := by
  rw [← chartWeakMFDeriv_mvfderiv he hy hρ]
  simp only [chartWeakMFDeriv_apply]
  exact ContinuousLinearMap.add_comp ..

/-- On a manifold without boundary, `Du` is a weak differential of `u` exactly when, in each
preferred chart, its chart expression is a weak derivative of the chart representative on the
chart target. -/
theorem hasWeakMFDerivFun_iff_of_boundaryless :
    HasWeakMFDerivFun I u Du ↔ ∀ x : M, HasWeakFDerivOn volume
      ⟨((chartAt H x).extend I).target, (chartAt H x).isOpen_extend_target⟩
      (u ∘ ((chartAt H x).extend I).symm) (chartWeakMFDeriv I (chartAt H x) Du) := by
  refine hasWeakMFDerivFun_iff.trans <| forall_congr' fun x ↦ ?_
  have h : (⟨interior (extChartAt I x).target, isOpen_interior⟩ : Opens E) =
      ⟨((chartAt H x).extend I).target, (chartAt H x).isOpen_extend_target⟩ :=
    Opens.ext (isOpen_extChartAt_target x).interior_eq
  rw [h]
  exact Iff.rfl

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Change of charts.** If the chart expression of `Du` in a chart `e` of the `C¹` maximal atlas
is a weak derivative of the representative `u ∘ e⁻¹`, then so is its chart expression in any other
chart `e'` of the maximal atlas, on the part of the target of `e'` that corresponds to the source
of `e`. -/
theorem hasWeakFDerivOn_extend_target_inter_of_mem_maximalAtlas
    (he : e ∈ IsManifold.maximalAtlas I 1 M) (he' : e' ∈ IsManifold.maximalAtlas I 1 M)
    (hu : HasWeakFDerivOn volume ⟨(e.extend I).target, e.isOpen_extend_target⟩
      (u ∘ (e.extend I).symm) (chartWeakMFDeriv I e Du)) :
    HasWeakFDerivOn volume ⟨(e'.extend I).target ∩ (e'.extend I).symm ⁻¹' e.source,
      e'.isOpen_extend_target_inter_preimage e.open_source⟩ (u ∘ (e'.extend I).symm)
      (chartWeakMFDeriv I e' Du) := by
  have hΩ := e'.isOpen_extend_target_inter_preimage (I := I) e.open_source
  -- The chart change `Φ = e ∘ e'⁻¹` is `C¹` with invertible derivative on this open set.
  have hΦ := I.contDiffOn_extend_comp_extend_symm he' he
  have hmaps : MapsTo (e.extend I ∘ (e'.extend I).symm)
      ((e'.extend I).target ∩ (e'.extend I).symm ⁻¹' e.source) (e.extend I).target :=
    fun y hy ↦ (e.extend I).map_source (e.extend_source (I := I) ▸ hy.2)
  have hleft : ∀ y ∈ (e'.extend I).target ∩ (e'.extend I).symm ⁻¹' e.source,
      (e.extend I).symm ((e.extend I ∘ (e'.extend I).symm) y) = (e'.extend I).symm y :=
    fun y hy ↦ e.extend_left_inv hy.2
  have hcomp := hu.comp_contDiffOn_diffeo (U := ⟨_, hΩ⟩) hΦ
    (fun y hy ↦ I.det_fderiv_extendCoordChange_ne_zero one_ne_zero he' he
      (hΩ.interior_eq.symm ▸ hy)) hmaps
  refine (hcomp.congr_ae ((ae_restrict_iff' hΩ.measurableSet).2 (.of_forall fun y hy ↦ ?_))
    ).congr_ae_deriv ((ae_restrict_iff' hΩ.measurableSet).2 (.of_forall fun y hy ↦ ?_))
  · exact congrArg u (hleft y hy)
  exact chartWeakMFDeriv_comp_fderiv_transition he he' hy

/-- **Locality in charts.** If every point of the source of a chart `e'` of the `C¹` maximal atlas
lies in the source of a chart `e` of the maximal atlas in which the chart expression of `Du` is a
weak derivative of the representative of `u`, then the same holds in `e'`. -/
theorem hasWeakFDerivOn_extend_of_forall_exists [CompleteSpace F]
    (he' : e' ∈ IsManifold.maximalAtlas I 1 M)
    (h : ∀ x ∈ e'.source, ∃ e ∈ IsManifold.maximalAtlas I 1 M, x ∈ e.source ∧
      HasWeakFDerivOn volume ⟨(e.extend I).target, e.isOpen_extend_target⟩
        (u ∘ (e.extend I).symm) (chartWeakMFDeriv I e Du)) :
    HasWeakFDerivOn volume ⟨(e'.extend I).target, e'.isOpen_extend_target⟩
      (u ∘ (e'.extend I).symm) (chartWeakMFDeriv I e' Du) := by
  refine hasWeakFDerivOn_iff_locally.2 fun y hy ↦ ?_
  obtain ⟨e, he, hxe, hu⟩ := h _ (e'.extend_source (I := I) ▸ (e'.extend I).map_target hy)
  exact ⟨⟨(e'.extend I).target ∩ (e'.extend I).symm ⁻¹' e.source,
    e'.isOpen_extend_target_inter_preimage e.open_source⟩, ⟨hy, hxe⟩,
    hasWeakFDerivOn_extend_target_inter_of_mem_maximalAtlas he he' hu⟩

variable [IsManifold I 1 M] [CompleteSpace F]

/-- A weak differential is a weak derivative in every chart of the `C¹` maximal atlas, not only in
the preferred charts: the chart expression `y ↦ Du (e⁻¹ y) ∘ de⁻¹_y` is a weak derivative of the
representative `u ∘ e⁻¹` on the chart target. -/
theorem HasWeakMFDerivFun.hasWeakFDerivOn_extend (hu : HasWeakMFDerivFun I u Du)
    (he : e ∈ IsManifold.maximalAtlas I 1 M) :
    HasWeakFDerivOn volume ⟨(e.extend I).target, e.isOpen_extend_target⟩
      (u ∘ (e.extend I).symm) (chartWeakMFDeriv I e Du) :=
  hasWeakFDerivOn_extend_of_forall_exists he fun x _ ↦
    ⟨chartAt H x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source H x,
      hasWeakMFDerivFun_iff_of_boundaryless.1 hu x⟩

/-- A weak differential is a family whose chart expression in every chart of the `C¹` maximal
atlas is a weak derivative of the corresponding representative. -/
theorem hasWeakMFDerivFun_iff_forall_mem_maximalAtlas :
    HasWeakMFDerivFun I u Du ↔ ∀ e ∈ IsManifold.maximalAtlas I 1 M,
      HasWeakFDerivOn volume ⟨(e.extend I).target, e.isOpen_extend_target⟩
        (u ∘ (e.extend I).symm) (chartWeakMFDeriv I e Du) :=
  ⟨fun hu _ he ↦ hu.hasWeakFDerivOn_extend he, fun h ↦ hasWeakMFDerivFun_iff_of_boundaryless.2
    fun x ↦ h _ (IsManifold.chart_mem_maximalAtlas x)⟩

/-- **Independence of the atlas.** If the sources of a family of charts of the `C¹` maximal atlas
cover `M`, then `Du` is a weak differential of `u` exactly when its chart expression in each of
these charts is a weak derivative of the corresponding representative. -/
theorem hasWeakMFDerivFun_iff_of_iUnion_source_eq_univ {ι : Sort*}
    {e : ι → OpenPartialHomeomorph M H} (he : ∀ i, e i ∈ IsManifold.maximalAtlas I 1 M)
    (hcover : ⋃ i, (e i).source = univ) :
    HasWeakMFDerivFun I u Du ↔ ∀ i, HasWeakFDerivOn volume
      ⟨((e i).extend I).target, (e i).isOpen_extend_target⟩ (u ∘ ((e i).extend I).symm)
      (chartWeakMFDeriv I (e i) Du) := by
  refine ⟨fun hu i ↦ hu.hasWeakFDerivOn_extend (he i), fun h ↦
    hasWeakMFDerivFun_iff_of_boundaryless.2 fun x ↦ ?_⟩
  refine hasWeakFDerivOn_extend_of_forall_exists (IsManifold.chart_mem_maximalAtlas x)
    fun y _ ↦ ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover ▸ mem_univ y)
  exact ⟨e i, he i, hi, h i⟩

/-- For a member of `W^{1,p}_loc(M; F)`, the chart expression of a weak differential in every chart
of the `C¹` maximal atlas is locally `Lᵖ` on the chart target. -/
theorem MemW1pLocM.memLpLoc_chartWeakMFDeriv (hu : MemW1pLocM I p u)
    (hDu : HasWeakMFDerivFun I u Du) (he : e ∈ IsManifold.maximalAtlas I 1 M) :
    MemLpLoc p (e.extend I).target (chartWeakMFDeriv I e Du) volume := by
  obtain ⟨-, g, hg, hgLp⟩ := (memW1pLoc_iff (μ := volume)).1 (hu.memW1pLoc_extend he)
  exact hgLp.congr_ae (hg.ae_eq (hDu.hasWeakFDerivOn_extend he))

/-- **Existence of the weak differential.** On a second-countable boundaryless `C¹` manifold, a
member of `W^{1,p}_loc(M; F)` has a weak differential. -/
theorem MemW1pLocM.exists_hasWeakMFDerivFun [SecondCountableTopology M] (hu : MemW1pLocM I p u) :
    ∃ Du : (x : M) → TangentSpace I x →L[ℝ] F, HasWeakMFDerivFun I u Du := by
  -- Over a countable family of preferred charts covering `M`, the weak derivative `g c` of each
  -- chart representative is read back on `M` as `x ↦ g c (φ_c x) ∘ dφ_c x`, using at each point
  -- one chart of the family. In a preferred chart `φ_x`, the chart expression of the result
  -- agrees, over the part corresponding to the source of `φ_c`, with that of the reading of `g c`,
  -- which is a weak derivative of the representative there (change of charts) and so agrees
  -- almost everywhere with the weak derivative of the representative on the chart target
  -- (uniqueness). There are countably many `c`.
  -- A weak derivative of the representative in each preferred chart.
  have hW (c : M) := ((memW1pLoc_iff (μ := volume)).1
    (hu.memW1pLoc_extend (IsManifold.chart_mem_maximalAtlas (I := I) c))).2
  choose g hg _ using hW
  -- A countable family of preferred charts covering `M`, and a choice of one of them at each point.
  obtain ⟨s, hs, hcover⟩ :=
    TopologicalSpace.countable_cover_nhds fun x : M ↦ chart_source_mem_nhds H x
  have hc (z : M) : ∃ c ∈ s, z ∈ (chartAt H c).source := by
    obtain ⟨c, hc, hz⟩ := mem_iUnion₂.1 (hcover.ge (mem_univ z))
    exact ⟨c, hc, hz⟩
  choose c hcs hzc using hc
  -- The weak derivative of the chart representative at `a`, read back on `M`.
  let D (a : M) (x : M) : TangentSpace I x →L[ℝ] F :=
    (g a ((chartAt H a).extend I x)).comp
      (mvfderiv I ((chartAt H a).extend I) x)
  refine ⟨fun x ↦ D (c x) x, hasWeakMFDerivFun_iff_of_boundaryless.2 fun x ↦ ?_⟩
  have hx := IsManifold.chart_mem_maximalAtlas (I := I) (n := 1) (M := M) x
  -- Over the source of each chart `a`, the reading of `g a` is a weak derivative in the chart `x`.
  have hD (a : M) := hasWeakFDerivOn_extend_target_inter_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas a) hx ((hg a).congr_ae_deriv
      ((ae_restrict_iff' (chartAt H a).isOpen_extend_target.measurableSet).2 (.of_forall
        fun y hy ↦ (chartWeakMFDeriv_comp_mvfderiv_extend
          (IsManifold.chart_mem_maximalAtlas a) (g a) hy).symm)) : HasWeakFDerivOn volume _ _
            (chartWeakMFDeriv I (chartAt H a) (D a)))
  have hae : ∀ᵐ y ∂volume, ∀ a ∈ s,
      y ∈ ((chartAt H x).extend I).target ∩ ((chartAt H x).extend I).symm ⁻¹' (chartAt H a).source
        → chartWeakMFDeriv I (chartAt H x) (D a) y = g x y := by
    refine (ae_ball_iff hs).2 fun a _ ↦ ?_
    refine (ae_restrict_iff' ((chartAt H x).isOpen_extend_target_inter_preimage
      (chartAt H a).open_source).measurableSet).1 ?_
    exact (hD a).ae_eq ((hg x).mono inter_subset_left)
  refine (hg x).congr_ae_deriv ((ae_restrict_iff' (chartAt H x).isOpen_extend_target.measurableSet
    ).2 ?_)
  filter_upwards [hae] with y hy hyt
  set z := ((chartAt H x).extend I).symm y
  rw [chartWeakMFDeriv_apply]
  exact (hy (c z) (hcs z) ⟨hyt, hzc z⟩).symm.trans (chartWeakMFDeriv_apply _ _)

/-- On a second-countable boundaryless `C¹` manifold, `u` is in `W^{1,p}_loc(M; F)` exactly when it
is locally `Lᵖ` and has a weak differential whose chart expressions are locally `Lᵖ`. -/
theorem memW1pLocM_iff_exists_hasWeakMFDerivFun [SecondCountableTopology M] :
    MemW1pLocM I p u ↔ MemLpLocM I p u ∧ ∃ Du : (x : M) → TangentSpace I x →L[ℝ] F,
      HasWeakMFDerivFun I u Du ∧ ∀ x : M,
        MemLpLoc p ((chartAt H x).extend I).target
          (chartWeakMFDeriv I (chartAt H x) Du) volume := by
  refine ⟨fun hu ↦ ?_, fun ⟨hLp, Du, hDu, hDuLp⟩ ↦ memW1pLocM_iff_of_boundaryless.2 fun x ↦
    (memW1pLoc_iff (μ := volume)).2 ⟨memLpLocM_iff.1 hLp x, _,
      hasWeakMFDerivFun_iff_of_boundaryless.1 hDu x, hDuLp x⟩⟩
  obtain ⟨Du, hDu⟩ := hu.exists_hasWeakMFDerivFun
  exact ⟨hu.memLpLocM, Du, hDu, fun x ↦ hu.memLpLoc_chartWeakMFDeriv hDu
    (IsManifold.chart_mem_maximalAtlas x)⟩

/-- On a second countable `C¹` manifold without boundary, `W^{1,1}_loc(M; F)` consists of the
functions that have a weak differential. -/
theorem memW1pLocM_one_iff_exists_hasWeakMFDerivFun [SecondCountableTopology M] :
    MemW1pLocM I 1 u ↔ ∃ Du : (x : M) → TangentSpace I x →L[ℝ] F, HasWeakMFDerivFun I u Du :=
  ⟨fun hu ↦ hu.exists_hasWeakMFDerivFun, fun ⟨_, h⟩ ↦ h.memW1pLocM_one⟩

end TauCeti
