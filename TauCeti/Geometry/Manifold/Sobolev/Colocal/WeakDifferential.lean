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
import TauCeti.Analysis.Sobolev.WeakDeriv.Truncation
import TauCeti.Geometry.Manifold.ContMDiff.Chart.Probe
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.ExtChartAt.LocallyCompact
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Sobolev.Map.Atlas
import TauCeti.Geometry.Manifold.Sobolev.Map.ChainRule
import TauCeti.Geometry.Manifold.Sobolev.Map.Opens
import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential.Atlas
import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential.Calculus
import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential.Opens
import TauCeti.Topology.Algebra.Support

/-!
# The colocal weak differential of a map between manifolds

Let `u : M → N` be a colocally weakly differentiable map
(`TauCeti.IsColocallyWeaklyDifferentiable`) between boundaryless `C¹` manifolds, with `M`
finite-dimensional and `N` finite-dimensional and Hausdorff. A chart measurable family
`Du x : T_xM →L[ℝ] T_{u x}N` is a *colocal weak differential* of `u`,
`TauCeti.HasColocalWeakMFDeriv I J u Du`, when for every compactly supported `C¹` function
`φ : N → ℝ` the function `φ ∘ u`, which need not be continuous, has the weak differential
`x ↦ dφ_{u x} ∘ Du x`. Uniqueness, existence and the chain rule for a map `g` that need not be
proper assume in addition that `N` is second countable, so that countably many compact chart regions
cover it. Existence also assumes that `M` is second countable.

## Main results

* **Locality and uniqueness.** When `N` is second countable, the colocal weak differentials of two
  maps agree almost everywhere on the set where the maps agree, tangent spaces of `N` being
  identified along the equality (`TauCeti.HasColocalWeakMFDeriv.ae_eq_on_eq`). In particular a map
  has at most one colocal weak differential up to null sets
  (`TauCeti.HasColocalWeakMFDeriv.ae_eq`).
* **Existence.** When `M` and `N` are second countable, every colocally weakly differentiable map
  has a colocal weak differential
  (`TauCeti.IsColocallyWeaklyDifferentiable.exists_hasColocalWeakMFDeriv`), and only such maps have
  one (`TauCeti.isColocallyWeaklyDifferentiable_iff_exists_hasColocalWeakMFDeriv`).
* **Open subsets of the source.** Colocal weak differentials restrict to open subsets of `M`
  (`TauCeti.HasColocalWeakMFDeriv.comp_subtypeVal`), and being one can be tested on the sets of an
  open cover (`TauCeti.hasColocalWeakMFDeriv_iff_of_iSup_eq_top`).
* Chart measurability follows from the condition on test functions
  (`TauCeti.hasColocalWeakMFDeriv_iff_forall_hasWeakMFDerivFun`). The coefficients of `Du` in
  charts are integrable over `K ∩ u⁻¹(L)` for compact `K` in a source chart and compact `L` in a
  target chart (`TauCeti.HasColocalWeakMFDeriv.integrableOn_chartTangentHom`); they need not be
  locally integrable over the source chart.
* **Agreement.** A continuous map is colocally weakly differentiable exactly when it is in
  `W^{1,1}_loc(M, N)` (`TauCeti.isColocallyWeaklyDifferentiable_iff_isSobolevMap_one`), and its
  colocal weak differentials are its weak differentials defined in charts of both manifolds
  (`TauCeti.hasColocalWeakMFDeriv_iff_hasWeakMFDerivMap`). It is in `W^{1,p}_loc(M, N)` exactly when
  it has a colocal weak differential whose chart expressions are locally `Lᵖ`
  (`TauCeti.isSobolevMap_iff_exists_hasColocalWeakMFDeriv`). The weak differential of a function
  into a normed space, continuous or not, is a colocal weak differential
  (`TauCeti.HasWeakMFDerivFun.hasColocalWeakMFDeriv`). Conversely, a colocal weak differential of a
  function `w` into a finite-dimensional normed space is a weak differential of `w` when `w` and the
  differential are locally integrable (`TauCeti.HasColocalWeakMFDeriv.hasWeakMFDerivFun`). Without
  local integrability this fails: for `x ↦ x⁻¹` on the line, neither the function nor its colocal
  weak differential (`TauCeti.Examples.hasColocalWeakMFDeriv_inv`) is locally integrable, and the
  function is not in `W^{1,1}_loc(ℝ)`. For `C¹` maps the differential is `mfderiv`.
* **Chain rule.** `D(g ∘ u) = dg_u ∘ Du` for a `C¹` map `g : N → P` when both `u` and `g ∘ u` are
  colocally weakly differentiable and `N` is second countable
  (`TauCeti.HasColocalWeakMFDeriv.contMDiff_comp`), and when `g` is proper, for every `N`
  (`TauCeti.HasColocalWeakMFDeriv.contMDiff_comp_of_isProperMap`).

## Method

Every point of `N` has a compact neighbourhood `L` in a chart `ψ` on which `ψ` agrees with a
compactly supported `C¹` map `Φ : N → E'`, and on which every `C¹` function `φ` is a compactly
supported `C¹` function `g` of `ψ`; countably many of these `L` cover `N` when it is second
countable. The map `Φ ∘ u` has a weak differential, which determines `Du` on `u⁻¹(L)` through the
invertible map `dψ`. The set `u⁻¹(L)` is measurable in charts of `M` up to null sets, but it need
not be open. So the relation between `φ ∘ u` and `g ∘ Φ ∘ u` there is differentiated with the
locality of weak derivatives on equality sets (`TauCeti.HasWeakMFDerivFun.ae_eq_on_eq`) and not in a
chart of `M`.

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

/-- A colocal weak differential `Du` of `u` restricts to an open subset `U` of `M`: at `x : U` it is
`Du x` composed with the differential of the inclusion, which is the identity of the model space. -/
theorem HasColocalWeakMFDeriv.comp_subtypeVal [OpensMeasurableSpace E] [IsManifold I 1 M]
    (h : HasColocalWeakMFDeriv I J u Du) (U : Opens M) :
    HasColocalWeakMFDeriv I J (u ∘ ((↑) : U → M))
      fun x : U ↦ (Du x).comp (mfderiv I I ((↑) : U → M) x) :=
  ⟨h.1.comp_subtypeVal U, h.2.1.comp_subtypeVal U, fun φ hφ hφc ↦
    ((h.2.2 φ hφ hφc).comp_subtypeVal U).congr_deriv fun _ ↦
      ContinuousLinearMap.comp_assoc _ _ _⟩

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

section Haar

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [I.Boundaryless] [IsManifold I 1 M] [FiniteDimensional ℝ E'] [J.Boundaryless]
  [IsManifold J 1 N] [T2Space N]

/-! ### Locality and uniqueness -/

omit [I.Boundaryless] in
/-- Locality on equality sets, on the part of `M` that `u` maps into a compact subset `L` of the
source of a chart of `N`. -/
private theorem ae_eq_on_eq_of_isCompact
    (hu : HasColocalWeakMFDeriv I J u Du) (hv : HasColocalWeakMFDeriv I J v Dv) {c : N} {L : Set N}
    (hL : IsCompact L) (hLs : L ⊆ (extChartAt J c).source) :
    ∀ᶠ x in Manifold.ae I M, u x ∈ L → u x = v x →
      (tangentSpaceCast J (u x) (v x)).toContinuousLinearMap.comp (Du x) = Dv x := by
  obtain ⟨Φ, hΦ, hΦc, -, hΦe⟩ := Manifold.exists_contMDiff_eventuallyEq_extChartAt
    (n := 1) (by simp) hL hLs
  filter_upwards [(hu.hasWeakMFDerivFun_comp hΦ hΦc).ae_eq_on_eq
    (hv.hasWeakMFDerivFun_comp hΦ hΦc)] with x hx hxL huv
  have h := hx (congrArg Φ huv)
  ext w
  have hw := congrArg (fun A : TangentSpace I x →L[ℝ] E' ↦ A w) h
  simp only [ContinuousLinearMap.comp_apply] at hw ⊢
  -- Move the equation to the base point `v x`, where `Φ` agrees with the chart at `c`.
  have hvL : v x ∈ L := huv ▸ hxL
  have hΦv : mvfderiv J Φ (v x) = mvfderiv J (extChartAt J c) (v x) := (hΦe _ hvL).mvfderiv_eq
  rw [apply_eq_of_tangentSpaceCast (fun y ↦ mvfderiv J Φ y) huv rfl, hΦv] at hw
  exact (isInvertible_mvfderiv_extChartAt (hLs hvL)).injective hw

omit [I.Boundaryless] in
/-- **Locality on equality sets.** Colocal weak differentials of two maps agree almost everywhere on
the set where the maps agree, if the target is second countable. The tangent spaces `T_{u x}N` and
`T_{v x}N`, equal at such points, are identified by `tangentSpaceCast`. -/
theorem HasColocalWeakMFDeriv.ae_eq_on_eq [SecondCountableTopology N]
    (hu : HasColocalWeakMFDeriv I J u Du) (hv : HasColocalWeakMFDeriv I J v Dv) :
    ∀ᶠ x in Manifold.ae I M, u x = v x →
      (tangentSpaceCast J (u x) (v x)).toContinuousLinearMap.comp (Du x) = Dv x := by
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  obtain ⟨L, s, hs, hLc, hLs, hsL⟩ :=
    J.exists_countable_cover_isCompact_subset_extChartAt_source (M := N)
  filter_upwards [(eventually_countable_ball hs).2 fun c _ ↦
    ae_eq_on_eq_of_isCompact hu hv (hLc c) (hLs c)] with x hx
  obtain ⟨c, hc, hxc⟩ := hsL (u x)
  exact hx c hc hxc

omit [I.Boundaryless] in
/-- **Uniqueness.** Two colocal weak differentials of a map into a second countable manifold agree
almost everywhere. -/
theorem HasColocalWeakMFDeriv.ae_eq [SecondCountableTopology N]
    (h : HasColocalWeakMFDeriv I J u Du) (h' : HasColocalWeakMFDeriv I J u Du') :
    ∀ᶠ x in Manifold.ae I M, Du x = Du' x :=
  (h.ae_eq_on_eq h').mono fun x hx ↦ ContinuousLinearMap.ext fun w ↦
    (tangentSpaceCast_self (Du x w)).symm.trans (DFunLike.congr_fun (hx rfl) w)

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
  obtain ⟨Φ, hΦ, hΦc, -, hΦe⟩ := Manifold.exists_contMDiff_eventuallyEq_extChartAt
    (n := 1) (by simp) hL hLs
  refine ⟨_, (hasWeakMFDerivFun_iff_of_boundaryless.1
    (hasWeakMFDerivFun_comp_of_forall h hΦ hΦc) x₀).locallyIntegrableOn_deriv, fun y hy ↦ ?_⟩
  have hd : mvfderiv J Φ (u ((extChartAt I x₀).symm y)) =
      mvfderiv J (extChartAt J y₀) (u ((extChartAt I x₀).symm y)) := (hΦe _ hy).mvfderiv_eq
  rw [extChartAt] at hd
  rw [chartTangentHom_apply, chartWeakMFDeriv_apply, I.range_eq_univ, mfderivWithin_univ]
  ext w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    NormedSpace.fromTangentSpace_symm_apply]
  exact (DFunLike.congr_fun hd _).symm

variable [OpensMeasurableSpace N]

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
      (h.1.isChartAEMeasurableMap.nullMeasurableSet_extChartAt_target_inter_preimage x₀
        hL.measurableSet)
    rwa [← inter_assoc, inter_eq_left.2 hAt] at this
  refine ((hG.integrableOn_compact_subset hAt hA).mono_set inter_subset_left).congr ?_
  exact (ae_restrict_iff'₀ hS).2 (.of_forall fun y hy ↦ (hGe y hy.2).symm)

omit [(volume : Measure E).IsAddHaarMeasure] [IsManifold I 1 M] in
/-- **Chart measurability is automatic.** For a chart almost-everywhere measurable map, the
condition on test functions alone characterizes colocal weak differentials. -/
theorem hasColocalWeakMFDeriv_iff_forall_hasWeakMFDerivFun :
    HasColocalWeakMFDeriv I J u Du ↔ IsChartAEMeasurableMap I u ∧
      ∀ φ : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) 1 φ → HasCompactSupport φ →
        HasWeakMFDerivFun I (φ ∘ u) fun x ↦ (mvfderiv J φ (u x)).comp (Du x) := by
  refine ⟨fun h ↦ ⟨h.1.isChartAEMeasurableMap, h.2.2⟩, fun ⟨hu, h⟩ ↦
    ⟨isColocallyWeaklyDifferentiable_iff.2 ⟨hu, fun φ hφ hφc ↦ (h φ hφ hφc).memW1pLocM_one⟩,
      isChartMeasurableMFDeriv_iff.2 fun x₀ y₀ ↦ ?_, h⟩⟩
  -- The source of the target chart is second countable; cover it by countably many compact sets.
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  have := J.secondCountableTopology
  have := (chartAt H' y₀).secondCountableTopology_source
  have hlin : IsLindelof (extChartAt J y₀).source := by
    rw [extChartAt_source]
    exact .of_coe
  choose! L hL hLs hLc using fun y (hy : y ∈ (extChartAt J y₀).source) ↦
    local_compact_nhds ((isOpen_extChartAt_source (I := J) y₀).mem_nhds hy)
  obtain ⟨t, ht, hts, htU⟩ := hlin.elim_nhds_subcover L hL
  have : Countable t := ht.to_subtype
  -- On the part of the source chart mapped into each of them, use the locally integrable function.
  have hpiece (y : t) : AEStronglyMeasurable
      (chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) u Du) (volume.restrict
        ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (u ⁻¹' L y))) := by
    have hys := hts y y.property
    obtain ⟨G, hG, hGe⟩ :=
      exists_locallyIntegrableOn_eq_chartTangentHom h x₀ (hLc y hys) (hLs y hys)
    refine (hG.aestronglyMeasurable.mono_set inter_subset_left).congr ?_
    exact (ae_restrict_iff'₀ (hu.nullMeasurableSet_extChartAt_target_inter_preimage x₀
      (hLc y hys).measurableSet)).2 (.of_forall fun z hz ↦ (hGe z hz.2).symm)
  refine (aestronglyMeasurable_iUnion_iff.2 hpiece).mono_set fun z hz ↦ ?_
  rw [mem_chartPreimageDomain] at hz
  obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.1 (htU hz.2)
  exact mem_iUnion.2 ⟨⟨y, hyt⟩, hz.1, hy⟩

/-- **Sheaf property.** For open sets `U i` covering `M`, the family `Du` is a colocal weak
differential of `u` exactly when its restriction to each `U i` is a colocal weak differential of the
restriction of `u`. -/
theorem hasColocalWeakMFDeriv_iff_of_iSup_eq_top {ι : Sort*} {U : ι → Opens M}
    (hU : iSup U = ⊤) :
    HasColocalWeakMFDeriv I J u Du ↔ ∀ i, HasColocalWeakMFDeriv I J (u ∘ ((↑) : U i → M))
      fun x : U i ↦ (Du x).comp (mfderiv I I ((↑) : U i → M) x) := by
  refine ⟨fun h i ↦ h.comp_subtypeVal (U i), fun h ↦
    hasColocalWeakMFDeriv_iff_forall_hasWeakMFDerivFun.2
      ⟨((isColocallyWeaklyDifferentiable_iff_of_iSup_eq_top hU).2
          fun i ↦ (h i).1).isChartAEMeasurableMap,
        fun φ hφ hφc ↦ (hasWeakMFDerivFun_iff_of_iSup_eq_top hU).2 fun i ↦
          ((h i).2.2 φ hφ hφc).congr_deriv fun _ ↦ (ContinuousLinearMap.comp_assoc _ _ _).symm⟩⟩

/-! ### Changes on null sets -/

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J 1 N] [T2Space N]
  [OpensMeasurableSpace N] [I.Boundaryless] in
/-- Changing a colocal weak differential on a null set of `M` gives a colocal weak differential. -/
theorem HasColocalWeakMFDeriv.congr_ae_deriv (h : HasColocalWeakMFDeriv I J u Du)
    (hae : ∀ᶠ x in Manifold.ae I M, Du x = Du' x) : HasColocalWeakMFDeriv I J u Du' :=
  ⟨h.1, h.2.1.congr_ae hae, fun φ hφ hφc ↦ (h.2.2 φ hφ hφc).congr_ae_deriv
    (hae.mono fun x hx ↦ congrArg (mvfderiv J φ (u x)).comp hx)⟩

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J 1 N] [T2Space N]
  [OpensMeasurableSpace N] [I.Boundaryless] in
/-- Changing a map on a null set of `M` keeps its colocal weak differentials, the tangent spaces
being identified by `tangentSpaceCast` where the two maps agree. -/
theorem HasColocalWeakMFDeriv.congr_ae (h : HasColocalWeakMFDeriv I J u Du)
    (hae : u =ᶠ[Manifold.ae I M] v) : HasColocalWeakMFDeriv I J v fun x ↦
      (tangentSpaceCast J (u x) (v x)).toContinuousLinearMap.comp (Du x) := by
  refine ⟨h.1.congr_ae hae, h.2.1.congr_ae_map hae, fun φ hφ hφc ↦
    ((h.2.2 φ hφ hφc).congr_ae (hae.fun_comp φ)).congr_ae_deriv
      (hae.mono fun x hx ↦ ContinuousLinearMap.ext fun w ↦ ?_)⟩
  simp only [ContinuousLinearMap.comp_apply]
  exact apply_eq_of_tangentSpaceCast (fun y ↦ mvfderiv J φ y) hx rfl

/-! ### Existence -/

/-- **Existence.** If `M` and `N` are second countable, every colocally weakly differentiable map
`M → N` has a colocal weak differential. -/
theorem IsColocallyWeaklyDifferentiable.exists_hasColocalWeakMFDeriv [SecondCountableTopology M]
    [SecondCountableTopology N] (hu : IsColocallyWeaklyDifferentiable I J u) :
    ∃ Du : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (u x),
      HasColocalWeakMFDeriv I J u Du := by
  -- Compact sets `L c`, countably many of which cover `N`, and compactly supported maps `Φ c`
  -- that agree with the chart at `c` near `L c`.
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  obtain ⟨L, s, hs, hLc, hLs, hsL⟩ :=
    J.exists_countable_cover_isCompact_subset_extChartAt_source (M := N)
  choose Φ hΦ hΦc _ hΦe using fun c ↦ Manifold.exists_contMDiff_eventuallyEq_extChartAt
    (n := 1) (by simp) (hLc c) (hLs c)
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
    obtain ⟨e, he⟩ := isInvertible_mvfderiv_extChartAt (I := J) (hLs c hxL)
    rw [hx (hφg.trans (congrArg g hΦx.symm)), Function.comp_apply, hΦx, ← he,
      ContinuousLinearMap.inverse_equiv]
    ext w
    have hdφ : mvfderiv J φ (u x) (e.symm (Dw c x w)) =
        fderiv ℝ g (extChartAt J c (u x)) (e (e.symm (Dw c x w))) := by
      rw [(hge _ hxL).mvfderiv_eq, mvfderiv_comp_apply_of_differentiableAt
        (hg.differentiable one_ne_zero _) (mdifferentiableAt_extChartAt hxs), ← he,
        ContinuousLinearEquiv.coe_coe]
    rw [e.apply_symm_apply] at hdφ
    exact hdφ.symm
  filter_upwards [(eventually_countable_ball hs).2 hae] with x hx
  exact hx _ (hjs _) (hjL _)

/-- If `M` and `N` are second countable, the colocally weakly differentiable maps `M → N` are the
maps that have a colocal weak differential. -/
theorem isColocallyWeaklyDifferentiable_iff_exists_hasColocalWeakMFDeriv
    [SecondCountableTopology M] [SecondCountableTopology N] :
    IsColocallyWeaklyDifferentiable I J u ↔
      ∃ Du : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (u x),
        HasColocalWeakMFDeriv I J u Du :=
  ⟨fun hu ↦ hu.exists_hasColocalWeakMFDeriv, fun ⟨_, h⟩ ↦ h.isColocallyWeaklyDifferentiable⟩

/-! ### Agreement with the weak differential of a continuous map -/

omit [FiniteDimensional ℝ E'] [T2Space N] [OpensMeasurableSpace N] in
/-- **The weak differential of a continuous map is a colocal weak differential.** -/
theorem HasWeakMFDerivMap.hasColocalWeakMFDeriv [BorelSpace N]
    (h : HasWeakMFDerivMap I J u Du) (hu : Continuous u) : HasColocalWeakMFDeriv I J u Du := by
  have hφu (φ : N → ℝ) (hφ : ContMDiff J 𝓘(ℝ, ℝ) 1 φ) :
      HasWeakMFDerivFun I (φ ∘ u) fun x ↦ (mvfderiv J φ (u x)).comp (Du x) :=
    (hasWeakMFDerivMap_modelWithCornersSelf_iff.1
      (h.contMDiff_comp hu hφ le_rfl)).congr_deriv fun x ↦ mfderiv_comp_eq_mvfderiv_comp φ (Du x)
  exact ⟨isColocallyWeaklyDifferentiable_iff.2
      ⟨hu.isChartAEMeasurableMap, fun φ hφ _ ↦ (hφu φ hφ).memW1pLocM_one⟩,
    h.isChartMeasurableMFDeriv hu, fun φ hφ _ ↦ hφu φ hφ⟩

omit [OpensMeasurableSpace N] in
/-- For a continuous map, a colocal weak differential agrees almost everywhere with every weak
differential defined in charts. -/
theorem HasColocalWeakMFDeriv.ae_eq_of_hasWeakMFDerivMap [BorelSpace N]
    (h : HasColocalWeakMFDeriv I J u Du) (h' : HasWeakMFDerivMap I J u Du') (hu : Continuous u) :
    ∀ᶠ x in Manifold.ae I M, Du x = Du' x := by
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  -- Nullity is local, and `u` maps a neighbourhood of each point into a compact chart region.
  refine Manifold.ae_iff.2 (isNullSet_iff_forall_exists_nhds.2 fun x _ ↦ ?_)
  obtain ⟨L, hL, hLs, hLc⟩ := local_compact_nhds (extChartAt_source_mem_nhds (I := J) (u x))
  refine ⟨u ⁻¹' L, hu.continuousAt hL, (Manifold.ae_iff.1
    (ae_eq_on_eq_of_isCompact h (h'.hasColocalWeakMFDeriv hu) hLc hLs)).mono fun y hy hyL ↦ ?_⟩
  exact hy.1 (ContinuousLinearMap.ext fun w ↦
    (tangentSpaceCast_self (Du y w)).symm.trans (DFunLike.congr_fun (hyL hy.2 rfl) w))

omit [OpensMeasurableSpace N] in
/-- **Continuous colocally weakly differentiable maps are Sobolev maps.** A continuous map is
colocally weakly differentiable exactly when it is in `W^{1,1}_loc(M, N)`. -/
theorem isColocallyWeaklyDifferentiable_iff_isSobolevMap_one [BorelSpace N]
    (hu : Continuous u) : IsColocallyWeaklyDifferentiable I J u ↔ IsSobolevMap I J 1 u := by
  refine ⟨fun h ↦ isSobolevMap_iff_forall_mem_maximalAtlas.2 ⟨hu, fun e he e' he' ↦
    memW1pLoc_extend_comp_extend_symm_of_forall_exists hu he he' fun x _ ↦ ?_⟩,
    fun h ↦ h.isColocallyWeaklyDifferentiable⟩
  -- Near `u x`, the chart at `u x` agrees with a compactly supported map `Φ`.
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  obtain ⟨L, hL, hLs, hLc⟩ := local_compact_nhds (extChartAt_source_mem_nhds (I := J) (u x))
  obtain ⟨Φ, hΦ, hΦc, -, hΦe⟩ := Manifold.exists_contMDiff_eventuallyEq_extChartAt
    (n := 1) (by simp) hLc hLs
  refine ⟨chartAt H x, IsManifold.chart_mem_maximalAtlas x, (chartAt H' (u x)).restr (interior L),
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas (u x)) isOpen_interior,
    mem_chart_source H x, ?_, ?_⟩
  · simpa using mem_interior_iff_mem_nhds.2 hL
  refine ((memW1pLocM_iff_of_boundaryless.1 (h.memW1pLocM_comp hΦ hΦc) x).mono
    (interior_subset.trans inter_subset_left)).congr fun y hy ↦ ?_
  have hyL : u ((extChartAt I x).symm y) ∈ L := by
    have h := (interior_subset hy).2
    rw [mem_preimage, mem_preimage, OpenPartialHomeomorph.restr_source, interior_interior] at h
    exact interior_subset h.2
  exact (hΦe _ hyL).eq_of_nhds.symm

omit [OpensMeasurableSpace N] in
/-- **Agreement for continuous maps.** The colocal weak differentials of a continuous map are its
weak differentials defined in charts. -/
theorem hasColocalWeakMFDeriv_iff_hasWeakMFDerivMap [BorelSpace N] (hu : Continuous u) :
    HasColocalWeakMFDeriv I J u Du ↔ HasWeakMFDerivMap I J u Du := by
  refine ⟨fun h ↦ hasWeakMFDerivMap_of_forall_exists_opens hu fun x ↦
    ⟨chartSource (H := H) x, mem_chart_source H x, ?_⟩, fun h ↦ h.hasColocalWeakMFDeriv hu⟩
  -- The source of the chart at `x` is second countable, so the weak differential exists there.
  have := I.secondCountableTopology
  have : SecondCountableTopology (chartSource (H := H) x) :=
    (chartAt H x).secondCountableTopology_source
  have hux := ((isColocallyWeaklyDifferentiable_iff_isSobolevMap_one hu).1 h.1).comp_subtypeVal
    (chartSource (H := H) x)
  obtain ⟨Df, hDf⟩ := hux.exists_hasWeakMFDerivMap
  exact hDf.congr_ae_deriv (((h.comp_subtypeVal (chartSource (H := H) x)).ae_eq_of_hasWeakMFDerivMap
    hDf hux.continuous).mono fun _ hx ↦ hx.symm)

omit [OpensMeasurableSpace N] in
/-- On a second countable `M`, a continuous map `u` is in `W^{1,p}_loc(M, N)` exactly when it has a
colocal weak differential whose expression in the preferred charts at `x` and `u x` is locally `Lᵖ`,
for every `x`. -/
theorem isSobolevMap_iff_exists_hasColocalWeakMFDeriv [BorelSpace N] [SecondCountableTopology M]
    {p : ℝ≥0∞} (hu : Continuous u) :
    IsSobolevMap I J p u ↔ ∃ Du : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (u x),
      HasColocalWeakMFDeriv I J u Du ∧ ∀ x : M, MemLpLoc p (chartDomain I J u x)
        (chartTangentHom I J (chartAt H x) (chartAt H' (u x)) u Du) := by
  refine ⟨fun h ↦ ?_, fun ⟨Du, hDu, hL⟩ ↦ isSobolevMap_iff.2 ⟨hu, fun x ↦ ?_⟩⟩
  · obtain ⟨Du, hDu⟩ := h.exists_hasWeakMFDerivMap
    refine ⟨Du, hDu.hasColocalWeakMFDeriv hu, fun x ↦ ?_⟩
    rw [coe_chartDomain, extChartAt_source]
    exact h.memLpLoc_chartTangentHom hDu
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas (u x))
  · have hrep : ContinuousOn (writtenInExtChartAt I J x u) (chartDomain I J u x) :=
      ((contMDiff_iff.1 (contMDiff_zero_iff.2 hu)).2 x (u x)).continuousOn.mono chartDomain_subset
    exact hrep.memW1pLoc_iff.2
      ⟨_, hasWeakMFDerivMap_iff.1 ((hasColocalWeakMFDeriv_iff_hasWeakMFDerivMap hu).1 hDu) x, hL x⟩

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J 1 N] [T2Space N]
  [OpensMeasurableSpace N] in
/-- **Functions with values in a normed space.** The weak differential of a function
`w : M → F`, continuous or not, is a colocal weak differential of `w` as a map into the manifold
`F`. -/
theorem HasWeakMFDerivFun.hasColocalWeakMFDeriv [MeasurableSpace F] [BorelSpace F]
    {w : M → F} {Dw : (x : M) → TangentSpace I x →L[ℝ] F}
    (h : HasWeakMFDerivFun I w Dw) :
    HasColocalWeakMFDeriv I 𝓘(ℝ, F) w fun x ↦
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (w x)).symm.toContinuousLinearMap.comp (Dw x) := by
  refine ⟨h.memW1pLocM_one.isColocallyWeaklyDifferentiable,
    isChartMeasurableMFDeriv_iff.2 fun x₀ y₀ ↦ ?_, fun φ hφ hφc ↦ ?_⟩
  · -- The coefficients are the chart expression of `Dw`, which is locally integrable.
    have hcoeff := (hasWeakMFDerivFun_iff_of_boundaryless.1 h x₀).locallyIntegrableOn_deriv
    refine (hcoeff.aestronglyMeasurable.mono_set fun y hy ↦
      (mem_chartPreimageDomain.1 hy).1).congr (.of_forall fun y ↦ ?_)
    exact (congrFun (chartTangentHom_chartAt_eq_chartWeakMFDeriv w (chartAt H x₀) Dw y₀) y).symm
  obtain ⟨C, hC⟩ := hφ.contDiff.lipschitzWith_of_hasCompactSupport hφc one_ne_zero
  refine (h.contDiff_comp_of_lipschitzWith hφ.contDiff hC).congr_ae_deriv (.of_forall fun x ↦ ?_)
  ext ξ
  simp [mvfderiv_eq_fderiv]

omit [(volume : Measure E).IsAddHaarMeasure] [IsManifold I 1 M] in
/-- **Reconstruction of the weak differential.** Let `Dw` be a colocal weak differential of
`w : M → F`, where `F` is a finite-dimensional normed space. If `w` is locally integrable, and so is
the expression of `Dw` in every preferred chart, then `Dw` is a weak differential of `w`. -/
theorem HasColocalWeakMFDeriv.hasWeakMFDerivFun [FiniteDimensional ℝ F] [MeasurableSpace F]
    {w : M → F} {Dw : (x : M) → TangentSpace I x →L[ℝ] F}
    (h : HasColocalWeakMFDeriv I 𝓘(ℝ, F) w Dw) (hw : MemLpLocM I 1 w)
    (hD : ∀ x : M, MemLpLoc 1 (extChartAt I x).target (chartWeakMFDeriv I (chartAt H x) Dw)) :
    HasWeakMFDerivFun I w Dw := by
  refine hasWeakMFDerivFun_iff_of_boundaryless.2 fun x ↦ ?_
  have hlc := (isOpen_extChartAt_target (I := I) x).isLocallyClosed
  refine hasWeakFDerivOn_of_forall_hasCompactSupport
    ((memLpLoc_one_iff_locallyIntegrableOn hlc).1 (memLpLocM_iff.1 hw x))
    ((memLpLoc_one_iff_locallyIntegrableOn hlc).1 (hD x)) fun φ hφ hφc _ ↦ ?_
  have hφw := hasWeakMFDerivFun_iff_of_boundaryless.1 (h.2.2 φ hφ.contMDiff hφc) x
  refine hφw.congr_ae_deriv (.of_forall fun y ↦ ContinuousLinearMap.ext fun ξ ↦ ?_)
  have hl := chartWeakMFDeriv_apply (I := I) (Du := fun x ↦ (mvfderiv 𝓘(ℝ, F) φ (w x)).comp (Dw x))
    (chartAt H x) y
  have hr := chartWeakMFDeriv_apply (Du := Dw) (chartAt H x) y
  -- `Dw x` has values in `TangentSpace 𝓘(ℝ, F) (w x)`, which is `F` only after unfolding, so
  -- `hl` and `hr` do not rewrite the goal syntactically; they are composed as terms.
  exact (congrArg (fun L : E →L[ℝ] ℝ ↦ L ξ) hl).trans ((mvfderiv_eq_fderiv_apply φ _ _).trans
    (congrArg (fun L : E →L[ℝ] F ↦ fderiv ℝ φ (w (((chartAt H x).extend I).symm y)) (L ξ))
      hr.symm))

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space N] [OpensMeasurableSpace N] in
/-- A `C¹` map has the colocal weak differential `mfderiv`. -/
theorem _root_.ContMDiff.hasColocalWeakMFDeriv_mfderiv [BorelSpace N] (hu : ContMDiff I J 1 u) :
    HasColocalWeakMFDeriv I J u fun x ↦ mfderiv I J u x :=
  ⟨hu.isColocallyWeaklyDifferentiable, hu.isChartMeasurableMFDeriv_mfderiv, fun φ hφ _ ↦
    (hφ.comp hu).hasWeakMFDerivFun_mfderiv.congr_deriv fun x ↦ by
      rw [mfderiv_comp x (hφ.mdifferentiableAt one_ne_zero) (hu.mdifferentiableAt one_ne_zero)]
      exact mfderiv_comp_eq_mvfderiv_comp φ (mfderiv I J u x)⟩

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J 1 N] [T2Space N]
  [OpensMeasurableSpace N] [I.Boundaryless] [IsManifold I 1 M] in
/-- A constant map has the colocal weak differential `0`. -/
@[simp]
theorem hasColocalWeakMFDeriv_const (c : N) :
    HasColocalWeakMFDeriv I J (fun _ : M ↦ c) fun _ ↦ 0 :=
  ⟨isColocallyWeaklyDifferentiable_const c, isChartMeasurableMFDeriv_zero, fun φ _ _ ↦
    (hasWeakMFDerivFun_const (φ c)).congr_deriv fun _ ↦ (ContinuousLinearMap.comp_zero _).symm⟩

/-! ### The chain rule -/

variable [OpensMeasurableSpace P] [FiniteDimensional ℝ E''] [K.Boundaryless] [IsManifold K 1 P]
  [T2Space P]

omit [OpensMeasurableSpace N] in
/-- The chain rule for second countable `M` and `N`, where the weak differentials of the functions
`φ ∘ g ∘ u` exist. -/
private theorem HasColocalWeakMFDeriv.contMDiff_comp_of_secondCountable
    [SecondCountableTopology M] [SecondCountableTopology N] (h : HasColocalWeakMFDeriv I J u Du)
    {g : N → P} (hg : ContMDiff J K 1 g) (hgu : IsColocallyWeaklyDifferentiable I K (g ∘ u)) :
    HasColocalWeakMFDeriv I K (g ∘ u) fun x ↦ (mfderiv J K g (u x)).comp (Du x) := by
  refine hasColocalWeakMFDeriv_iff_forall_hasWeakMFDerivFun.2
    ⟨hgu.isChartAEMeasurableMap, fun φ hφ hφc ↦ ?_⟩
  obtain ⟨D, hD⟩ := (hgu.memW1pLocM_comp hφ hφc).exists_hasWeakMFDerivFun
  refine hD.congr_ae_deriv ?_
  have hφg : ContMDiff J 𝓘(ℝ, ℝ) 1 (φ ∘ g) := hφ.comp hg
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  obtain ⟨L, s, hs, hLc, hLs, hsL⟩ :=
    J.exists_countable_cover_isCompact_subset_extChartAt_source (M := N)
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

omit [OpensMeasurableSpace N] in
/-- **Chain rule.** Let `u` have the colocal weak differential `Du`, let `N` be second countable and
let `g : N → P` be `C¹`. If `g ∘ u` is colocally weakly differentiable, then its colocal weak
differential is `x ↦ dg_{u x} ∘ Du x`. The hypothesis on `g ∘ u` cannot be omitted. -/
theorem HasColocalWeakMFDeriv.contMDiff_comp [SecondCountableTopology N]
    (h : HasColocalWeakMFDeriv I J u Du) {g : N → P} (hg : ContMDiff J K 1 g)
    (hgu : IsColocallyWeaklyDifferentiable I K (g ∘ u)) :
    HasColocalWeakMFDeriv I K (g ∘ u) fun x ↦ (mfderiv J K g (u x)).comp (Du x) := by
  -- Test on the sources of the charts of `M`, which are second countable.
  have hU : ⨆ x : M, chartSource (H := H) x = ⊤ :=
    eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2 ⟨x, mem_chart_source H x⟩
  refine (hasColocalWeakMFDeriv_iff_of_iSup_eq_top hU).2 fun x ↦ ?_
  have := I.secondCountableTopology
  have : SecondCountableTopology (chartSource (H := H) x) :=
    (chartAt H x).secondCountableTopology_source
  exact (h.comp_subtypeVal _).contMDiff_comp_of_secondCountable hg (hgu.comp_subtypeVal _)

omit [(volume : Measure E).IsAddHaarMeasure] [IsManifold I 1 M] [FiniteDimensional ℝ E']
  [J.Boundaryless] [IsManifold J 1 N] [T2Space N] [OpensMeasurableSpace P] in
/-- **Chain rule for proper maps.** If `u` has the colocal weak differential `Du` and `g : N → P` is
`C¹` and proper, then `g ∘ u` has the colocal weak differential `x ↦ dg_{u x} ∘ Du x`. -/
theorem HasColocalWeakMFDeriv.contMDiff_comp_of_isProperMap [BorelSpace P]
    (h : HasColocalWeakMFDeriv I J u Du) {g : N → P} (hg : ContMDiff J K 1 g)
    (hgp : IsProperMap g) :
    HasColocalWeakMFDeriv I K (g ∘ u) fun x ↦ (mfderiv J K g (u x)).comp (Du x) :=
  -- For every test function `φ` on `P`, the function `φ ∘ g` is a test function on `N`.
  hasColocalWeakMFDeriv_iff_forall_hasWeakMFDerivFun.2
    ⟨(h.1.contMDiff_comp_of_isProperMap hg hgp).isChartAEMeasurableMap, fun φ hφ hφc ↦
      (h.2.2 (φ ∘ g) (hφ.comp hg) (hφc.comp_isProperMap hgp)).congr_deriv fun x ↦ by
        rw [mvfderiv_comp (u x) (hφ.mdifferentiableAt one_ne_zero)
          (hg.mdifferentiableAt one_ne_zero)]
        exact ContinuousLinearMap.comp_assoc _ _ _⟩

end Haar

end TauCeti
