/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.Chart.MeasurableMFDeriv
public import TauCeti.Geometry.Manifold.Sobolev.Colocal.Basic
public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Geometry.Manifold.ContMDiff.ChartProbe
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Sobolev.Map.ChainRule
import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential.Atlas
import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential.Calculus

/-!
# The colocal weak differential of a map between manifolds

Let `u : M → N` be a colocally weakly differentiable map
(`TauCeti.IsColocallyWeaklyDifferentiable`) between boundaryless `C¹` manifolds, with `M`
finite-dimensional and `N` finite-dimensional, Hausdorff and second countable. A chart measurable
family `Du x : T_xM →L[ℝ] T_{u x}N` is a *colocal weak differential* of `u`,
`TauCeti.HasColocalWeakMFDeriv I J u Du`, when for every compactly supported `C¹` function
`φ : N → ℝ` the function `φ ∘ u`, which need not be continuous, has the weak differential
`x ↦ dφ_{u x} ∘ Du x`.

## Main results

* **Locality and uniqueness.** The colocal weak differentials of two maps agree almost everywhere
  on the set where the maps agree, tangent spaces of `N` being identified along the equality
  (`TauCeti.HasColocalWeakMFDeriv.ae_eq_on_eq`). In particular a map has at most one colocal weak
  differential up to null sets (`TauCeti.HasColocalWeakMFDeriv.ae_eq`).
* **Existence.** When `M` is second countable, every colocally weakly differentiable map has a
  colocal weak differential
  (`TauCeti.IsColocallyWeaklyDifferentiable.exists_hasColocalWeakMFDeriv`).
* Chart measurability follows from the condition on test functions
  (`TauCeti.hasColocalWeakMFDeriv_iff_forall_hasWeakMFDerivFun`). The coefficients of `Du` in
  charts are integrable over `K ∩ u⁻¹(L)` for compact `K` in a source chart and compact `L` in a
  target chart (`TauCeti.HasColocalWeakMFDeriv.integrableOn_chartTangentHom`); they need not be
  locally integrable over the source chart.
* **Agreement.** The weak differential of a continuous map, defined in charts of both manifolds
  (`TauCeti.HasWeakMFDerivMap`), is a colocal weak differential
  (`TauCeti.HasWeakMFDerivMap.hasColocalWeakMFDeriv`), so the two agree almost everywhere
  (`TauCeti.HasColocalWeakMFDeriv.ae_eq_of_hasWeakMFDerivMap`). The same holds for the weak
  differential of a function into a finite-dimensional space
  (`TauCeti.HasWeakMFDerivFun.hasColocalWeakMFDeriv`), continuous or not. For `C¹` maps the
  differential is `mfderiv`.
* **Chain rule.** `D(g ∘ u) = dg_u ∘ Du` for a `C¹` map `g : N → P` when both `u` and `g ∘ u` are
  colocally weakly differentiable (`TauCeti.HasColocalWeakMFDeriv.contMDiff_comp`), in particular
  when `g` is proper (`TauCeti.HasColocalWeakMFDeriv.contMDiff_comp_of_isProperMap`).

## Method

Every point of `N` has a compact neighbourhood `L` in a chart `ψ` on which `ψ` agrees with a
compactly supported `C¹` map `Φ : N → E'`, and on which every `C¹` function `φ` is a compactly
supported `C¹` function `g` of `ψ`; countably many of these `L` cover `N`. The map `Φ ∘ u` has a
weak differential, which determines `Du` on `u⁻¹(L)` through the invertible map `dψ`. The set
`u⁻¹(L)` is measurable but not open, so the relation between `φ ∘ u` and `g ∘ Φ ∘ u` there is
differentiated with the locality of weak derivatives on equality sets
(`TauCeti.HasWeakMFDerivFun.ae_eq_on_eq`) and not in a chart of `M`.

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), Definition 1.2 and
  Propositions 1.2, 1.5 and 1.8.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

variable {E H M E' H' N E'' H'' P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasureSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [MeasurableSpace N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace P] [ChartedSpace H'' P] [MeasurableSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : M → N}
  {Du Du' : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (u x)}
  {Dv : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (v x)}

variable (I J) in
/-- `Du` is a *colocal weak differential* of `u : M → N`: the map `u` is colocally weakly
differentiable, `Du` is chart measurable, and for every compactly supported `C¹` function
`φ : N → ℝ` the function `φ ∘ u` has the weak differential `x ↦ dφ_{u x} ∘ Du x`. The notion is
meant for a finite-dimensional target. -/
def HasColocalWeakMFDeriv (u : M → N)
    (Du : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (u x)) : Prop :=
  IsColocallyWeaklyDifferentiable I J u ∧ IsChartMeasurableMFDeriv I J u Du ∧
    ∀ φ : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) 1 φ → HasCompactSupport φ →
      HasWeakMFDerivFun I (φ ∘ u) fun x ↦ (mvfderiv J φ (u x)).comp (Du x)

/-- Unfolding characterization of `HasColocalWeakMFDeriv`. -/
theorem hasColocalWeakMFDeriv_iff :
    HasColocalWeakMFDeriv I J u Du ↔
      IsColocallyWeaklyDifferentiable I J u ∧ IsChartMeasurableMFDeriv I J u Du ∧
        ∀ φ : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) 1 φ → HasCompactSupport φ →
          HasWeakMFDerivFun I (φ ∘ u) fun x ↦ (mvfderiv J φ (u x)).comp (Du x) :=
  Iff.rfl

/-- A map with a colocal weak differential is colocally weakly differentiable. -/
theorem HasColocalWeakMFDeriv.isColocallyWeaklyDifferentiable
    (h : HasColocalWeakMFDeriv I J u Du) : IsColocallyWeaklyDifferentiable I J u := h.1

/-- A colocal weak differential is chart measurable. -/
theorem HasColocalWeakMFDeriv.isChartMeasurableMFDeriv (h : HasColocalWeakMFDeriv I J u Du) :
    IsChartMeasurableMFDeriv I J u Du := h.2.1

/-! ### Test maps with values in a finite-dimensional space -/

omit [MeasurableSpace N] in
/-- The condition on real test functions passes to test maps with values in a finite-dimensional
space. -/
private theorem hasWeakMFDerivFun_comp_of_forall [OpensMeasurableSpace E] [FiniteDimensional ℝ F]
    (h : ∀ φ : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) 1 φ → HasCompactSupport φ →
      HasWeakMFDerivFun I (φ ∘ u) fun x ↦ (mvfderiv J φ (u x)).comp (Du x))
    {Φ : N → F} (hΦ : ContMDiff J 𝓘(ℝ, F) 1 Φ) (hΦc : HasCompactSupport Φ) :
    HasWeakMFDerivFun I (Φ ∘ u) fun x ↦ (mvfderiv J Φ (u x)).comp (Du x) := by
  refine (hasWeakMFDerivFun_iff_coordinates (Module.finBasis ℝ F)).2 fun i ↦ ?_
  let L : F →L[ℝ] ℝ := ((Module.finBasis ℝ F).coord i).toContinuousLinearMap
  have hL := h (L ∘ Φ) (L.contMDiff.comp hΦ) (hΦc.comp_left (map_zero L))
  have hd : (fun x ↦ (mvfderiv J (L ∘ Φ) (u x)).comp (Du x)) =
      fun x ↦ L.comp ((mvfderiv J Φ (u x)).comp (Du x)) := funext fun x ↦ by
    rw [L.mvfderiv_comp (hΦ.mdifferentiableAt one_ne_zero)]
    exact ContinuousLinearMap.comp_assoc _ _ _
  rw [hd] at hL
  exact hL

/-- For a compactly supported `C¹` map `Φ` from `N` to a finite-dimensional space, `Φ ∘ u` has the
weak differential `x ↦ dΦ_{u x} ∘ Du x`. -/
theorem HasColocalWeakMFDeriv.hasWeakMFDerivFun_comp [OpensMeasurableSpace E]
    [FiniteDimensional ℝ F] (h : HasColocalWeakMFDeriv I J u Du) {Φ : N → F}
    (hΦ : ContMDiff J 𝓘(ℝ, F) 1 Φ) (hΦc : HasCompactSupport Φ) :
    HasWeakMFDerivFun I (Φ ∘ u) fun x ↦ (mvfderiv J Φ (u x)).comp (Du x) :=
  hasWeakMFDerivFun_comp_of_forall h.2.2 hΦ hΦc

omit [MeasurableSpace N] in
/-- The derivative of the extended chart at `c` is injective at the points of the chart source. -/
private theorem injective_mvfderiv_extChartAt [IsManifold J 1 N] {c y : N}
    (hy : y ∈ (extChartAt J c).source) : Function.Injective (mvfderiv J (extChartAt J c) y) := by
  rw [extChartAt_source] at hy
  obtain ⟨e, he⟩ := isInvertible_mvfderiv_extend (I := J) (IsManifold.chart_mem_maximalAtlas c) hy
  have he' : (e : TangentSpace J y →L[ℝ] E') = mvfderiv J (extChartAt J c) y := he
  rw [← he']
  exact e.injective

omit [MeasurableSpace N] in
/-- Countably many compact sets, each contained in the source of a chart, cover `N`. -/
private theorem exists_countable_cover_isCompact [FiniteDimensional ℝ E']
    [SecondCountableTopology N] :
    ∃ (L : N → Set N) (s : Set N), s.Countable ∧ (∀ c, IsCompact (L c)) ∧
      (∀ c, L c ⊆ (extChartAt J c).source) ∧ ∀ y, ∃ c ∈ s, y ∈ L c := by
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  have hL (c : N) : ∃ L ∈ 𝓝 c, L ⊆ (extChartAt J c).source ∧ IsCompact L :=
    local_compact_nhds (extChartAt_source_mem_nhds (I := J) c)
  choose L hLn hLs hLc using hL
  obtain ⟨s, hs, hsU⟩ := TopologicalSpace.countable_cover_nhds hLn
  exact ⟨L, s, hs, hLc, hLs, fun y ↦ by
    simpa only [mem_iUnion, exists_prop] using (hsU ▸ mem_univ y : y ∈ ⋃ c ∈ s, L c)⟩

section Haar

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [I.Boundaryless] [IsManifold I 1 M] [FiniteDimensional ℝ E'] [J.Boundaryless]
  [IsManifold J 1 N] [T2Space N]

/-! ### Locality and uniqueness -/

/-- **Locality on equality sets.** Colocal weak differentials of two maps agree almost everywhere on
the set where the maps agree. The tangent spaces `T_{u x}N` and `T_{v x}N`, equal at such points,
are identified by `tangentSpaceCast`. -/
theorem HasColocalWeakMFDeriv.ae_eq_on_eq [SecondCountableTopology N]
    (hu : HasColocalWeakMFDeriv I J u Du) (hv : HasColocalWeakMFDeriv I J v Dv) :
    ∀ᶠ x in Manifold.ae I M, u x = v x →
      (tangentSpaceCast J (u x) (v x)).toContinuousLinearMap.comp (Du x) = Dv x := by
  obtain ⟨L, s, hs, hLc, hLs, hsL⟩ := exists_countable_cover_isCompact (J := J) (N := N)
  have hae : ∀ c ∈ s, ∀ᶠ x in Manifold.ae I M, u x ∈ L c → u x = v x →
      (tangentSpaceCast J (u x) (v x)).toContinuousLinearMap.comp (Du x) = Dv x := by
    intro c _
    obtain ⟨Φ, hΦ, hΦc, -, hΦe⟩ := Manifold.exists_contMDiff_eventuallyEq_comp_extChartAt
      (n := 1) (by simp) (hLc c) (hLs c) contDiff_id
    filter_upwards [(hu.hasWeakMFDerivFun_comp hΦ hΦc).ae_eq_on_eq
      (hv.hasWeakMFDerivFun_comp hΦ hΦc)] with x hx hxL huv
    have h := hx (congrArg Φ huv)
    ext w
    have hw := congrArg (fun A : TangentSpace I x →L[ℝ] E' ↦ A w) h
    simp only [ContinuousLinearMap.comp_apply] at hw ⊢
    -- Move to general points `u x = a` and `v x = b`, so that `a = b` can be substituted.
    generalize Du x w = ξ at hw ⊢
    generalize Dv x w = η at hw ⊢
    revert ξ η
    revert hxL
    generalize u x = a at huv ⊢
    generalize v x = b at huv ⊢
    subst huv
    intro hxL ξ η hw
    have hΦa : mvfderiv J Φ a = mvfderiv J (extChartAt J c) a := (hΦe a hxL).mvfderiv_eq
    rw [hΦa] at hw
    exact (tangentSpaceCast_self ξ).trans (injective_mvfderiv_extChartAt (hLs c hxL) hw)
  filter_upwards [(eventually_countable_ball hs).2 hae] with x hx
  obtain ⟨c, hc, hxc⟩ := hsL (u x)
  exact hx c hc hxc

/-- **Uniqueness.** Two colocal weak differentials of a map agree almost everywhere. -/
theorem HasColocalWeakMFDeriv.ae_eq [SecondCountableTopology N]
    (h : HasColocalWeakMFDeriv I J u Du) (h' : HasColocalWeakMFDeriv I J u Du') :
    ∀ᶠ x in Manifold.ae I M, Du x = Du' x :=
  (h.ae_eq_on_eq h').mono fun _ hx ↦ ContinuousLinearMap.ext fun w ↦ congr($(hx rfl) w)

/-! ### Chart measurability and local integrability -/

omit [MeasurableSpace N] [(volume : Measure E).IsAddHaarMeasure] [IsManifold I 1 M] in
/-- Let `L` be a compact subset of the source of the target chart at `y₀`. On the part of the source
chart at `x₀` that `u` maps into `L`, the chart coefficients of `Du` agree with a function that is
locally integrable on the whole target of the source chart. -/
private theorem exists_locallyIntegrableOn_eq_chartTangentHom
    (h : ∀ φ : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) 1 φ → HasCompactSupport φ →
      HasWeakMFDerivFun I (φ ∘ u) fun x ↦ (mvfderiv J φ (u x)).comp (Du x))
    (x₀ : M) {y₀ : N} {L : Set N} (hL : IsCompact L) (hLs : L ⊆ (extChartAt J y₀).source) :
    ∃ G : E → E →L[ℝ] E', LocallyIntegrableOn G (extChartAt I x₀).target volume ∧
      ∀ y, u ((extChartAt I x₀).symm y) ∈ L →
        chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) u Du y = G y := by
  obtain ⟨Φ, hΦ, hΦc, -, hΦe⟩ := Manifold.exists_contMDiff_eventuallyEq_comp_extChartAt
    (n := 1) (by simp) hL hLs contDiff_id
  refine ⟨_, (hasWeakMFDerivFun_iff_of_boundaryless.1
    (hasWeakMFDerivFun_comp_of_forall h hΦ hΦc) x₀).locallyIntegrableOn_deriv, fun y hy ↦ ?_⟩
  have hd : mvfderiv J Φ (u ((extChartAt I x₀).symm y)) =
      mvfderiv J ((chartAt H' y₀).extend J) (u ((extChartAt I x₀).symm y)) :=
    (hΦe _ hy).mvfderiv_eq
  rw [chartTangentHom_apply, chartWeakMFDeriv_apply, I.range_eq_univ, mfderivWithin_univ]
  -- The two sides differ by the cast `NormedSpace.fromTangentSpace`, which is the identity.
  refine ContinuousLinearMap.ext fun w ↦ ?_
  exact congrArg (fun A : TangentSpace J (u ((extChartAt I x₀).symm y)) →L[ℝ] E' ↦
    A (Du ((extChartAt I x₀).symm y) (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y w))) hd.symm

variable [BorelSpace N]

omit [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] [I.Boundaryless]
  [IsManifold I 1 M] [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J 1 N] in
/-- The part of a chart target that a chart almost-everywhere measurable map sends into a compact
set is measurable up to a null set. -/
private theorem nullMeasurableSet_target_inter_preimage
    (hu : IsChartAEMeasurableMap I u) (x₀ : M) {L : Set N} (hL : IsCompact L) :
    NullMeasurableSet ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (u ⁻¹' L)) volume := by
  rw [inter_comm]
  exact (nullMeasurableSet_restrict (measurableSet_extChartAt_target x₀).nullMeasurableSet).1
    ((isChartAEMeasurableMap_iff.1 hu x₀).nullMeasurableSet_preimage hL.measurableSet)

omit [(volume : Measure E).IsAddHaarMeasure] [IsManifold I 1 M] in
/-- **Local integrability on compact chart regions.** For a compact subset `A` of the target of the
source chart at `x₀` and a compact subset `L` of the source of the target chart at `y₀`, the chart
coefficients of a colocal weak differential are integrable on the part of `A` that `u` maps into
`L`. -/
theorem HasColocalWeakMFDeriv.integrableOn_chartTangentHom (h : HasColocalWeakMFDeriv I J u Du)
    {x₀ : M} {y₀ : N} {A : Set E} (hA : IsCompact A) (hAt : A ⊆ (extChartAt I x₀).target)
    {L : Set N} (hL : IsCompact L) (hLs : L ⊆ (extChartAt J y₀).source) :
    IntegrableOn (chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) u Du)
      (A ∩ (extChartAt I x₀).symm ⁻¹' (u ⁻¹' L)) volume := by
  obtain ⟨G, hG, hGe⟩ := exists_locallyIntegrableOn_eq_chartTangentHom h.2.2 x₀ hL hLs
  have hS : NullMeasurableSet (A ∩ (extChartAt I x₀).symm ⁻¹' (u ⁻¹' L)) volume := by
    have := hA.measurableSet.nullMeasurableSet.inter
      (nullMeasurableSet_target_inter_preimage h.1.isChartAEMeasurableMap x₀ hL)
    rwa [← inter_assoc, inter_eq_left.2 hAt] at this
  refine ((hG.integrableOn_compact_subset hAt hA).mono_set inter_subset_left).congr ?_
  exact (ae_restrict_iff'₀ hS).2 (.of_forall fun y hy ↦ (hGe y hy.2).symm)

omit [(volume : Measure E).IsAddHaarMeasure] [IsManifold I 1 M] in
/-- **Chart measurability is automatic.** For a chart almost-everywhere measurable map, the
condition on test functions alone characterizes colocal weak differentials. -/
theorem hasColocalWeakMFDeriv_iff_forall_hasWeakMFDerivFun [SecondCountableTopology N] :
    HasColocalWeakMFDeriv I J u Du ↔ IsChartAEMeasurableMap I u ∧
      ∀ φ : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) 1 φ → HasCompactSupport φ →
        HasWeakMFDerivFun I (φ ∘ u) fun x ↦ (mvfderiv J φ (u x)).comp (Du x) := by
  refine ⟨fun h ↦ ⟨h.1.isChartAEMeasurableMap, h.2.2⟩, fun ⟨hu, h⟩ ↦
    ⟨isColocallyWeaklyDifferentiable_iff.2 ⟨hu, fun φ hφ hφc ↦ (h φ hφ hφc).memW1pLocM_one⟩,
      isChartMeasurableMFDeriv_iff.2 fun x₀ y₀ ↦ ?_, h⟩⟩
  -- Cover the source of the target chart by countably many compact sets.
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  have hL (y : N) : ∃ L : Set N, y ∈ (extChartAt J y₀).source →
      IsCompact L ∧ L ⊆ (extChartAt J y₀).source ∧ L ∈ 𝓝 y := by
    by_cases hy : y ∈ (extChartAt J y₀).source
    · obtain ⟨L, hL, hLs, hLc⟩ := local_compact_nhds
        ((isOpen_extChartAt_source (I := J) y₀).mem_nhds hy)
      exact ⟨L, fun _ ↦ ⟨hLc, hLs, hL⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hy⟩
  choose L hL using hL
  obtain ⟨t, hts, ht, htU⟩ := countable_cover_nhdsWithin (f := L)
    fun y hy ↦ mem_nhdsWithin_of_mem_nhds (hL y hy).2.2
  have : Countable t := ht.to_subtype
  -- On the part of the source chart mapped into each of them, use the locally integrable function.
  have hpiece (y : t) : AEStronglyMeasurable
      (chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) u Du) (volume.restrict
        ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (u ⁻¹' L y))) := by
    obtain ⟨hLc, hLs, -⟩ := hL y (hts y.property)
    obtain ⟨G, hG, hGe⟩ := exists_locallyIntegrableOn_eq_chartTangentHom h x₀ hLc hLs
    refine (hG.aestronglyMeasurable.mono_set inter_subset_left).congr ?_
    exact (ae_restrict_iff'₀ (nullMeasurableSet_target_inter_preimage hu x₀ hLc)).2
      (.of_forall fun z hz ↦ (hGe z hz.2).symm)
  refine (aestronglyMeasurable_iUnion_iff.2 hpiece).mono_set fun z hz ↦ ?_
  rw [mem_chartPreimageDomain] at hz
  obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.1 (htU hz.2)
  exact mem_iUnion.2 ⟨⟨y, hyt⟩, hz.1, hy⟩

/-! ### Changes on null sets -/

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J 1 N] [T2Space N] [BorelSpace N]
  [I.Boundaryless] in
/-- Changing a colocal weak differential on a null set of `M` gives a colocal weak differential. -/
theorem HasColocalWeakMFDeriv.congr_ae_deriv (h : HasColocalWeakMFDeriv I J u Du)
    (hae : ∀ᶠ x in Manifold.ae I M, Du x = Du' x) : HasColocalWeakMFDeriv I J u Du' :=
  ⟨h.1, h.2.1.congr_ae hae, fun φ hφ hφc ↦ (h.2.2 φ hφ hφc).congr_ae_deriv
    (hae.mono fun x hx ↦ congrArg (mvfderiv J φ (u x)).comp hx)⟩

/-- Changing a map on a null set of `M` keeps its colocal weak differentials, the tangent spaces
being identified by `tangentSpaceCast` where the two maps agree. -/
theorem HasColocalWeakMFDeriv.congr_ae [SecondCountableTopology N]
    (h : HasColocalWeakMFDeriv I J u Du) (hae : u =ᶠ[Manifold.ae I M] v) :
    HasColocalWeakMFDeriv I J v fun x ↦
      (tangentSpaceCast J (u x) (v x)).toContinuousLinearMap.comp (Du x) := by
  refine hasColocalWeakMFDeriv_iff_forall_hasWeakMFDerivFun.2
    ⟨h.1.isChartAEMeasurableMap.congr_ae hae, fun φ hφ hφc ↦
      ((h.2.2 φ hφ hφc).congr_ae (hae.fun_comp φ)).congr_ae_deriv
      (hae.mono fun x hx ↦ ContinuousLinearMap.ext fun w ↦ ?_)⟩
  simp only [ContinuousLinearMap.comp_apply]
  generalize Du x w = ξ
  revert ξ
  rw [hx]
  exact fun ξ ↦ (congrArg _ (tangentSpaceCast_self ξ)).symm

/-! ### Existence -/

/-- **Existence.** On a second countable source, every colocally weakly differentiable map has a
colocal weak differential. -/
theorem IsColocallyWeaklyDifferentiable.exists_hasColocalWeakMFDeriv [SecondCountableTopology M]
    [SecondCountableTopology N] (hu : IsColocallyWeaklyDifferentiable I J u) :
    ∃ Du : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (u x),
      HasColocalWeakMFDeriv I J u Du := by
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  -- Compact sets `L c`, countably many of which cover `N`, and compactly supported maps `Φ c`
  -- that agree with the chart at `c` near `L c`.
  obtain ⟨L, s, hs, hLc, hLs, hsL⟩ := exists_countable_cover_isCompact (J := J) (N := N)
  choose Φ hΦ hΦc _ hΦe using fun c ↦ Manifold.exists_contMDiff_eventuallyEq_comp_extChartAt
    (n := 1) (by simp) (hLc c) (hLs c) contDiff_id
  choose j hjs hjL using hsL
  choose Dw hDw using fun c ↦ (hu.memW1pLocM_comp (hΦ c) (hΦc c)).exists_hasWeakMFDerivFun
  refine ⟨fun x ↦ (mvfderiv J (extChartAt J (j (u x))) (u x)).inverse.comp (Dw (j (u x)) x),
    hasColocalWeakMFDeriv_iff_forall_hasWeakMFDerivFun.2
      ⟨hu.isChartAEMeasurableMap, fun φ hφ hφc ↦ ?_⟩⟩
  obtain ⟨D, hD⟩ := (hu.memW1pLocM_comp hφ hφc).exists_hasWeakMFDerivFun
  refine hD.congr_ae_deriv ?_
  -- On `u⁻¹(L c)`, the function `φ ∘ u` is a `C¹` function of `Φ c ∘ u`.
  have hae : ∀ c ∈ s, ∀ᶠ x in Manifold.ae I M, u x ∈ L c → D x = (mvfderiv J φ (u x)).comp
      ((mvfderiv J (extChartAt J c) (u x)).inverse.comp (Dw c x)) := by
    intro c _
    obtain ⟨g, hg, hgc, hge⟩ := Manifold.exists_contDiff_eventuallyEq_comp_extChartAt
      (n := 1) (by simp) (hLc c) (hLs c) hφ
    obtain ⟨C, hC⟩ := hg.lipschitzWith_of_hasCompactSupport hgc one_ne_zero
    filter_upwards [hD.ae_eq_on_eq ((hDw c).contDiff_comp_of_lipschitzWith hg hC)] with x hx hxL
    have hΦx : Φ c (u x) = extChartAt J c (u x) := (hΦe c _ hxL).eq_of_nhds
    have hφg : φ (u x) = g (extChartAt J c (u x)) := (hge _ hxL).eq_of_nhds
    have hxs : u x ∈ (chartAt H' c).source := by simpa only [extChartAt_source] using hLs c hxL
    obtain ⟨e, he⟩ := isInvertible_mvfderiv_extend (I := J)
      (IsManifold.chart_mem_maximalAtlas c) hxs
    have he' : (e : TangentSpace J (u x) →L[ℝ] E') = mvfderiv J (extChartAt J c) (u x) := he
    rw [hx (hφg.trans (congrArg g hΦx.symm)), Function.comp_apply, hΦx, ← he',
      ContinuousLinearMap.inverse_equiv]
    ext w
    have hdφ : mvfderiv J φ (u x) (e.symm (Dw c x w)) =
        fderiv ℝ g (extChartAt J c (u x)) (e (e.symm (Dw c x w))) := by
      rw [(hge _ hxL).mvfderiv_eq, mvfderiv_comp_apply_of_differentiableAt
        (hg.differentiable one_ne_zero _) (mdifferentiableAt_extChartAt hxs), ← he']
      rfl
    rw [e.apply_symm_apply] at hdφ
    exact hdφ.symm
  filter_upwards [(eventually_countable_ball hs).2 hae] with x hx
  exact hx _ (hjs _) (hjL _)

/-! ### Agreement with the weak differential of a continuous map -/

/-- **The weak differential of a continuous map is a colocal weak differential.** -/
theorem HasWeakMFDerivMap.hasColocalWeakMFDeriv [SecondCountableTopology N]
    (h : HasWeakMFDerivMap I J u Du) (hu : Continuous u) : HasColocalWeakMFDeriv I J u Du :=
  hasColocalWeakMFDeriv_iff_forall_hasWeakMFDerivFun.2 ⟨hu.isChartAEMeasurableMap, fun _ hφ _ ↦
    (hasWeakMFDerivMap_modelWithCornersSelf_iff.1
      (h.contMDiff_comp hu hφ le_rfl)).congr_ae_deriv (.of_forall fun _ ↦ rfl)⟩

/-- For a continuous map, a colocal weak differential agrees almost everywhere with every weak
differential defined in charts. -/
theorem HasColocalWeakMFDeriv.ae_eq_of_hasWeakMFDerivMap [SecondCountableTopology N]
    (h : HasColocalWeakMFDeriv I J u Du) (h' : HasWeakMFDerivMap I J u Du') (hu : Continuous u) :
    ∀ᶠ x in Manifold.ae I M, Du x = Du' x :=
  h.ae_eq (h'.hasColocalWeakMFDeriv hu)

/-- For a continuous Sobolev map, the colocal weak differentials are the weak differentials defined
in charts. -/
theorem IsSobolevMap.hasColocalWeakMFDeriv_iff_hasWeakMFDerivMap [SecondCountableTopology M]
    [SecondCountableTopology N] {p : ℝ≥0∞} (hu : IsSobolevMap I J p u) :
    HasColocalWeakMFDeriv I J u Du ↔ HasWeakMFDerivMap I J u Du := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.hasColocalWeakMFDeriv hu.continuous⟩
  obtain ⟨Df, hDf⟩ := hu.exists_hasWeakMFDerivMap
  exact hDf.congr_ae_deriv
    ((h.ae_eq_of_hasWeakMFDerivMap hDf hu.continuous).mono fun _ hx ↦ hx.symm)

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J 1 N] [T2Space N] [BorelSpace N] in
/-- **Functions with values in a finite-dimensional space.** The weak differential of a function
`w : M → F`, continuous or not, is a colocal weak differential of `w` as a map into the manifold
`F`. -/
theorem HasWeakMFDerivFun.hasColocalWeakMFDeriv [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] {w : M → F} {Dw : (x : M) → TangentSpace I x →L[ℝ] F}
    (h : HasWeakMFDerivFun I w Dw) :
    HasColocalWeakMFDeriv I 𝓘(ℝ, F) w fun x ↦
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (w x)).symm.toContinuousLinearMap.comp (Dw x) := by
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  refine hasColocalWeakMFDeriv_iff_forall_hasWeakMFDerivFun.2
    ⟨h.memW1pLocM_one.isColocallyWeaklyDifferentiable.isChartAEMeasurableMap, fun φ hφ hφc ↦ ?_⟩
  obtain ⟨C, hC⟩ := hφ.contDiff.lipschitzWith_of_hasCompactSupport hφc one_ne_zero
  refine (h.contDiff_comp_of_lipschitzWith hφ.contDiff hC).congr_ae_deriv (.of_forall fun x ↦ ?_)
  ext ξ
  simp [mvfderiv_eq_fderiv]

/-- A `C¹` map has the colocal weak differential `mfderiv`. -/
theorem _root_.ContMDiff.hasColocalWeakMFDeriv_mfderiv [SecondCountableTopology N]
    (hu : ContMDiff I J 1 u) : HasColocalWeakMFDeriv I J u fun x ↦ mfderiv I J u x := by
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  exact hu.hasWeakMFDerivMap_mfderiv.hasColocalWeakMFDeriv hu.continuous

/-- A constant map has the colocal weak differential `0`. -/
theorem hasColocalWeakMFDeriv_const [SecondCountableTopology N] (c : N) :
    HasColocalWeakMFDeriv I J (fun _ : M ↦ c) fun _ ↦ 0 := by
  simpa only [mfderiv_const] using (contMDiff_const (c := c)).hasColocalWeakMFDeriv_mfderiv
    (I := I) (J := J) (M := M)

/-! ### The chain rule -/

variable [BorelSpace P] [FiniteDimensional ℝ E''] [K.Boundaryless] [IsManifold K 1 P] [T2Space P]
  [SecondCountableTopology M] [SecondCountableTopology N] [SecondCountableTopology P]

omit [BorelSpace N] in
/-- **Chain rule.** Let `u` have the colocal weak differential `Du` and let `g : N → P` be `C¹`. If
`g ∘ u` is colocally weakly differentiable, then its colocal weak differential is
`x ↦ dg_{u x} ∘ Du x`. The hypothesis on `g ∘ u` cannot be omitted. -/
theorem HasColocalWeakMFDeriv.contMDiff_comp (h : HasColocalWeakMFDeriv I J u Du) {g : N → P}
    (hg : ContMDiff J K 1 g) (hgu : IsColocallyWeaklyDifferentiable I K (g ∘ u)) :
    HasColocalWeakMFDeriv I K (g ∘ u) fun x ↦ (mfderiv J K g (u x)).comp (Du x) := by
  refine hasColocalWeakMFDeriv_iff_forall_hasWeakMFDerivFun.2
    ⟨hgu.isChartAEMeasurableMap, fun φ hφ hφc ↦ ?_⟩
  obtain ⟨D, hD⟩ := (hgu.memW1pLocM_comp hφ hφc).exists_hasWeakMFDerivFun
  refine hD.congr_ae_deriv ?_
  have hφg : ContMDiff J 𝓘(ℝ, ℝ) 1 (φ ∘ g) := hφ.comp hg
  obtain ⟨L, s, hs, hLc, hLs, hsL⟩ := exists_countable_cover_isCompact (J := J) (N := N)
  -- Near `L c`, the function `φ ∘ g` agrees with a compactly supported function `χ · (φ ∘ g)`.
  have hae : ∀ c ∈ s, ∀ᶠ x in Manifold.ae I M, u x ∈ L c →
      D x = (mvfderiv J (φ ∘ g) (u x)).comp (Du x) := by
    intro c _
    obtain ⟨χ, hχ, hχc, -, hχe⟩ := Manifold.exists_contMDiff_eventuallyEq_comp_extChartAt
      (n := 1) (by simp) (hLc c) (hLs c) (contDiff_const (c := (1 : ℝ)))
    have hχg : ∀ y ∈ L c, (χ • (φ ∘ g)) =ᶠ[𝓝 y] φ ∘ g := fun y hy ↦
      (hχe y hy).mono fun z hz ↦ by simp [hz]
    filter_upwards [hD.ae_eq_on_eq (h.2.2 _ (hχ.smul hφg) hχc.smul_right)] with x hx hxL
    rw [hx (hχg _ hxL).eq_of_nhds.symm, (hχg _ hxL).mvfderiv_eq]
  filter_upwards [(eventually_countable_ball hs).2 hae] with x hx
  obtain ⟨c, hc, hxc⟩ := hsL (u x)
  rw [hx c hc hxc, mvfderiv_comp (u x) (hφ.mdifferentiableAt one_ne_zero)
    (hg.mdifferentiableAt one_ne_zero)]
  exact ContinuousLinearMap.comp_assoc _ _ _

/-- **Chain rule for proper maps.** If `u` has the colocal weak differential `Du` and `g : N → P` is
`C¹` and proper, then `g ∘ u` has the colocal weak differential `x ↦ dg_{u x} ∘ Du x`. -/
theorem HasColocalWeakMFDeriv.contMDiff_comp_of_isProperMap (h : HasColocalWeakMFDeriv I J u Du)
    {g : N → P} (hg : ContMDiff J K 1 g) (hgp : IsProperMap g) :
    HasColocalWeakMFDeriv I K (g ∘ u) fun x ↦ (mfderiv J K g (u x)).comp (Du x) :=
  h.contMDiff_comp hg (h.1.contMDiff_comp_of_isProperMap hg hgp)

end Haar

end TauCeti
