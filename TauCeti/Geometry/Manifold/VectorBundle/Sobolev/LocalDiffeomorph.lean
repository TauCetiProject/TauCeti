/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Map
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Atlas.Transfer
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-!
# Pulling Sobolev sections back along a surjective local diffeomorphism

Let `M` and `N` be smooth Hausdorff manifolds without boundary modelled on a finite-dimensional
real inner product space `E`, carrying finite bundle atlases (so they are compact), and let
`f : M → N` be a smooth surjective local diffeomorphism: a diffeomorphism, or a finite covering map
such as the projection `ℂ ⧸ Λ' → ℂ ⧸ Λ` of a finite cover of a torus
(`AddSubgroup.isLocalDiffeomorph_quotientMapOfLE`). For a finite-dimensional real normed space
`F`, precomposition with `f` is a continuous linear map

`W^{k,p}(N × F) → W^{k,p}(M × F)`,  `[s] ↦ [s ∘ f]`,

for every order `k` and every `1 ≤ p ≤ ∞`, and for any finite bundle atlases on either side
(`TauCeti.SobolevSection.compLocalDiffeomorphL`). It is functorial
(`TauCeti.SobolevSection.compLocalDiffeomorphL_comp`). For a diffeomorphism it is
`TauCeti.SobolevSection.compDiffeomorphL`; for a covering map, the pulled-back sections are
invariant under its deck transformations
(`TauCeti.SobolevSection.compDiffeomorphL_comp_compLocalDiffeomorphL_of_comp_eq`).

Sobolev regularity also descends along `f`: if `s ∘ f` represents an element of `W^{k,p}(M × F)`,
then `s` represents an element of `W^{k,p}(N × F)`
(`TauCeti.SobolevSection.exists_represents_of_represents_comp`), and the pullback is injective
(`TauCeti.SobolevSection.compLocalDiffeomorphL_injective`). For a covering map, the pullbacks are
therefore exactly the sections invariant under the deck transformations
(`TauCeti.SobolevSection.mem_range_compLocalDiffeomorphL_iff`).

## Construction

Sobolev sections are built from a finite bundle atlas, whose charts must be the preferred charts
at their centres. A finite bundle atlas `A` of `M × F` on the closures of whose chart domains `f`
is injective, and whose chart domains `dom i` satisfy
`closure (f '' dom i) ⊆ (chartAt E (f (center i))).source`, exists on every compact Hausdorff `M`
(`TauCeti.FiniteBundleAtlas.exists_closure_image_dom_subset_source_and_injOn`). The charts of `N`
centred at `f (center i)` with domains `f '' dom i` then form the image atlas `A.map f`
(`TauCeti.FiniteBundleAtlas.map`), in which distinct charts of `A` over the same part of `N` give
charts with the same domain. The reading of `s ∘ f` in chart `i` of `A` is the reading of `s` in
chart `i` of `A.map f`, precomposed with the coordinate expression of `f`. Since `f` is injective
near the closure of `dom i`, it restricts there to a partial diffeomorphism, which followed by the
chart of `N` at `f (center i)` is a chart `e` of the maximal atlas of `M`
(`PartialDiffeomorph.trans_mem_maximalAtlas`). So the coordinate expression of `f` is the
transition `(chartAt E (center i)).symm ≫ₕ e`, a change of variables of every order on the
relatively compact chart image (`TauCeti.FiniteBundleAtlas.exists_isChangeOfVariables_map`), along
which Sobolev functions pull back continuously (`TauCeti.Wkp.compL`). Together with the changes of
atlas `TauCeti.SobolevSection.changeAtlas` on both sides, this gives the pullback for arbitrary
atlases. In the other direction, `e.symm ≫ₕ chartAt E (center i)` is a change of variables from
the image of chart `i` of `A.map f` onto that of chart `i` of `A`
(`TauCeti.FiniteBundleAtlas.exists_isChangeOfVariables_map_symm`), and precomposing the chart
data of a Sobolev section on `M` with it gives chart data on `N`. When the section is represented
by `s ∘ f`, these are the readings of `s`, which proves the descent; applied to the zero section,
it proves injectivity.

## Main definitions

* `TauCeti.SobolevSection.compLocalDiffeomorphL`: precomposition with a surjective local
  diffeomorphism on Sobolev sections of trivial bundles.

## Main results

* `TauCeti.SobolevSection.Represents.compLocalDiffeomorphL`: if `s` represents `w`, then `s ∘ f`
  represents the pullback of `w`.
* `TauCeti.SobolevSection.compLocalDiffeomorphL_comp`: functoriality.
* `TauCeti.SobolevSection.changeAtlas_comp_compLocalDiffeomorphL`,
  `TauCeti.SobolevSection.compLocalDiffeomorphL_comp_changeAtlas`: compatibility with changes of
  atlas.
* `TauCeti.SobolevSection.exists_represents_of_represents_comp`: if `s ∘ f` represents a Sobolev
  section of `M × F`, then `s` represents a Sobolev section of `N × F`.
* `TauCeti.SobolevSection.compLocalDiffeomorphL_injective`: the pullback is injective.
* `TauCeti.FiniteBundleAtlas.exists_isChangeOfVariables_map`,
  `TauCeti.FiniteBundleAtlas.exists_isChangeOfVariables_map_symm`: the coordinate expressions of a
  local diffeomorphism between the charts of an atlas and of its image atlas, and their inverses,
  are changes of variables.

## References

* R. S. Palais, *Foundations of Global Non-linear Analysis*, Benjamin (1968), §9.
* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer (1998), §2.2.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold ContDiff ENNReal

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
  {F : Type*} [NormedAddCommGroup F]

namespace FiniteBundleAtlas

/-! ### The coordinate expressions of a local diffeomorphism -/

section ChangeOfVariables

variable [InnerProductSpace ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  (A : FiniteBundleAtlas E M F (Trivial M F)) {f : M → N}
  (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hfs : Function.Surjective f)
  (hA : ∀ i, closure (f '' A.dom i) ⊆ (chartAt E (f (A.center i))).source)
  (hAi : ∀ i, InjOn f (closure (A.dom i)))

include hAi in
/-- Near the closure of the domain of chart `i` of `A`, `f` followed by the chart of `N` at the
image of the centre of chart `i` is a chart `e` of the maximal atlas of `M`: it is defined at every
point `x` of that closure and sends it to the reading of `f x` in chart `i` of the image atlas. -/
private theorem exists_mem_maximalAtlas_eq_chart_map (i : Fin A.n) :
    ∃ e : OpenPartialHomeomorph M E, e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      ∀ x ∈ closure (A.dom i), x ∈ e.source ∧
        e x = (A.mapLocalDiffeomorph hf hfs hA).chart i (f x) := by
  have : Nonempty M := ⟨A.center i⟩
  -- Near the closure of the chart domain, `f` is an injective local diffeomorphism.
  obtain ⟨U, hUo, hKU, hUinj, hUloc⟩ := (hAi i).exists_isOpen_superset_isLocalDiffeomorphOn
    (A.isCompact_closure_dom i) fun x _ ↦ hf x
  refine ⟨(hUloc.partialDiffeomorphOfInjOn hUo hUinj).toOpenPartialHomeomorph.trans
      (chartAt E (f (A.center i))),
    (hUloc.partialDiffeomorphOfInjOn hUo hUinj).trans_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas _), fun x hx ↦ ⟨?_, ?_⟩⟩
  · simp only [OpenPartialHomeomorph.trans_source,
      PartialDiffeomorph.toOpenPartialHomeomorph_source,
      IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source,
      PartialDiffeomorph.toFun'_toOpenPartialHomeomorph,
      IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn]
    exact ⟨hKU hx, hA i (image_closure_subset_closure_image hf.contMDiff.continuous
      (mem_image_of_mem f hx))⟩
  · simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      PartialDiffeomorph.toFun'_toOpenPartialHomeomorph,
      IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn, chart, map_center]

include hAi in
/-- **The coordinate expressions of a local diffeomorphism are changes of variables.** If `f` is
injective on the closure of the domain of chart `i` of `A`, there is an open partial homeomorphism
`e` of `M` such that `(chartAt E (center i)).symm ≫ₕ e` is a coordinate expression of `f`: it
sends the reading of each point `x` of that domain in chart `i` of `A` to the reading of `f x` in
chart `i` of the image atlas `A.map f`. It is a change of variables of every order from the image
of chart `i` of `A` onto that of the image atlas. -/
theorem exists_isChangeOfVariables_map (k : ℕ) (i : Fin A.n) :
    ∃ e : OpenPartialHomeomorph M E,
      (∀ x ∈ A.dom i, ((A.chart i).symm ≫ₕ e) (A.chart i x) =
        (A.mapLocalDiffeomorph hf hfs hA).chart i (f x)) ∧
      ∃ L c, Wkp.IsChangeOfVariables k (A.image i)
        ((A.mapLocalDiffeomorph hf hfs hA).image i)
        ((A.chart i).symm ≫ₕ e) L c := by
  obtain ⟨e, he, hcl⟩ := A.exists_mem_maximalAtlas_eq_chart_map hf hfs hA hAi i
  have hΦ {x : M} (hx : x ∈ A.dom i) : ((A.chart i).symm ≫ₕ e) (A.chart i x) =
      (A.mapLocalDiffeomorph hf hfs hA).chart i (f x) := by
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      (A.chart i).left_inv (A.dom_subset_chart_source i hx)]
    exact (hcl x (subset_closure hx)).2
  refine ⟨e, fun x hx ↦ hΦ hx, ?_⟩
  refine Wkp.IsChangeOfVariables.exists_symm_trans_of_mem_maximalAtlas (n := ∞)
    (by exact_mod_cast le_top) (by exact_mod_cast le_top)
    (IsManifold.chart_mem_maximalAtlas (A.center i)) he (A.isCompact_closure_image i)
    (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · obtain ⟨x, hx, rfl⟩ := A.closure_image_subset_chart_image_closure_dom i hy
    have hxs : x ∈ (A.chart i).source := A.closure_dom_subset_source i hx
    exact ⟨(A.chart i).map_source hxs, by simpa [(A.chart i).left_inv hxs] using (hcl x hx).1⟩
  · obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
    exact (A.mapLocalDiffeomorph hf hfs hA).mem_image.2 ⟨f x, mem_image_of_mem f hx, (hΦ hx).symm⟩

include hAi in
/-- **The inverse coordinate expressions of a local diffeomorphism are changes of variables.** If
`f` is injective on the closure of the domain of chart `i` of `A`, there is an open partial
homeomorphism `e` of `M` such that `e.symm ≫ₕ chartAt E (center i)` sends the reading of `f x` in
chart `i` of the image atlas `A.map f` back to the reading of `x` in chart `i` of `A`, for every
point `x` of that domain. It is a change of variables of every order from the image of chart `i`
of the image atlas onto that of `A`. -/
theorem exists_isChangeOfVariables_map_symm (k : ℕ) (i : Fin A.n) :
    ∃ e : OpenPartialHomeomorph M E,
      (∀ x ∈ A.dom i, (e.symm ≫ₕ A.chart i) ((A.mapLocalDiffeomorph hf hfs hA).chart i (f x)) =
        A.chart i x) ∧
      ∃ L c, Wkp.IsChangeOfVariables k ((A.mapLocalDiffeomorph hf hfs hA).image i) (A.image i)
        (e.symm ≫ₕ A.chart i) L c := by
  obtain ⟨e, he, hcl⟩ := A.exists_mem_maximalAtlas_eq_chart_map hf hfs hA hAi i
  have hΨ {x : M} (hx : x ∈ closure (A.dom i)) :
      (e.symm ≫ₕ A.chart i) ((A.mapLocalDiffeomorph hf hfs hA).chart i (f x)) = A.chart i x := by
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← (hcl x hx).2,
      e.left_inv (hcl x hx).1]
  refine ⟨e, fun x hx ↦ hΨ (subset_closure hx), ?_⟩
  refine Wkp.IsChangeOfVariables.exists_symm_trans_of_mem_maximalAtlas (n := ∞)
    (by exact_mod_cast le_top) (by exact_mod_cast le_top) he
    (IsManifold.chart_mem_maximalAtlas (A.center i))
    ((A.mapLocalDiffeomorph hf hfs hA).isCompact_closure_image i) (fun y hy ↦ ?_)
    (fun y hy ↦ ?_)
  · obtain ⟨n, hn, rfl⟩ :=
      (A.mapLocalDiffeomorph hf hfs hA).closure_image_subset_chart_image_closure_dom i hy
    -- The closure of the image of a chart domain is the image of its closure.
    obtain ⟨x, hx, rfl⟩ : n ∈ f '' closure (A.dom i) := by
      rwa [image_closure_of_isCompact (A.isCompact_closure_dom i)
        hf.contMDiff.continuous.continuousOn]
    rw [← (hcl x hx).2]
    exact ⟨e.map_source (hcl x hx).1,
      by simpa [e.left_inv (hcl x hx).1] using A.closure_dom_subset_source i hx⟩
  · obtain ⟨n, ⟨x, hx, rfl⟩, rfl⟩ := (A.mapLocalDiffeomorph hf hfs hA).mem_image.1 hy
    rw [hΨ (subset_closure hx)]
    exact A.mem_image.2 ⟨x, hx, rfl⟩

include hAi in
/-- The coordinate expression of `f` chosen in chart `i` by
`TauCeti.FiniteBundleAtlas.exists_isChangeOfVariables_map` is a change of variables. -/
private theorem isChangeOfVariables_choose (k : ℕ) (i : Fin A.n) :
    ∃ L c, Wkp.IsChangeOfVariables k (A.image i)
      ((A.mapLocalDiffeomorph hf hfs hA).image i)
      ((A.chart i).symm ≫ₕ (A.exists_isChangeOfVariables_map hf hfs hA hAi k i).choose)
      L c :=
  (A.exists_isChangeOfVariables_map hf hfs hA hAi k i).choose_spec.2

include hAi in
/-- The inverse coordinate expression of `f` chosen in chart `i` by
`TauCeti.FiniteBundleAtlas.exists_isChangeOfVariables_map_symm` is a change of variables. -/
private theorem isChangeOfVariables_symm_choose (k : ℕ) (i : Fin A.n) :
    ∃ L c, Wkp.IsChangeOfVariables k ((A.mapLocalDiffeomorph hf hfs hA).image i) (A.image i)
      ((A.exists_isChangeOfVariables_map_symm hf hfs hA hAi k i).choose.symm ≫ₕ A.chart i)
      L c :=
  (A.exists_isChangeOfVariables_map_symm hf hfs hA hAi k i).choose_spec.2

end ChangeOfVariables

/-! ### Precomposition from the image atlas -/

section Sobolev

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N]
  (A : FiniteBundleAtlas E M F (Trivial M F)) {f : M → N}
  (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hfs : Function.Surjective f)
  (hA : ∀ i, closure (f '' A.dom i) ⊆ (chartAt E (f (A.center i))).source)
  (hAi : ∀ i, InjOn f (closure (A.dom i)))
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- Chartwise precomposition with the coordinate expressions of `f`, from tuples of Sobolev
functions on the chart images of the image atlas to tuples on the chart images of `A`. -/
private def compLocalMapData :
    (A.mapLocalDiffeomorph hf hfs hA).sectionChartData.SobolevData μ p k →L[ℝ]
      A.sectionChartData.SobolevData μ p k :=
  ContinuousLinearMap.pi fun i ↦
    (ContinuousLinearMap.piMap fun _ : Fin (finrank ℝ F) ↦
      Wkp.compL (isChangeOfVariables_choose A hf hfs hA hAi k i).choose_spec.choose_spec).comp
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i : Fin (A.mapLocalDiffeomorph hf hfs hA).sectionChartData.n ↦
        ∀ _ : Fin (finrank ℝ F),
          Wkp μ ((A.mapLocalDiffeomorph hf hfs hA).sectionChartData.image i) p k)
      i)

omit [FiniteDimensional ℝ F] in
private theorem compLocalMapData_apply
    (w : (A.mapLocalDiffeomorph hf hfs hA).sectionChartData.SobolevData μ p k)
    (i : Fin A.n) (j : Fin (finrank ℝ F)) :
    compLocalMapData A hf hfs hA hAi μ p k w i j =
      Wkp.compL (isChangeOfVariables_choose A hf hfs hA hAi k i).choose_spec.choose_spec (w i j) :=
  (rfl)

/-- If the chart data of `w` for the image atlas are the readings of `s`, the chart data of its
chartwise precomposition are the readings of `s ∘ f` in the charts of `A`. -/
private theorem chartValueL_compLocalMapData_ae
    {w : (A.mapLocalDiffeomorph hf hfs hA).sectionChartData.SobolevData μ p k} {s : N → F}
    (hs : ∀ i, (A.mapLocalDiffeomorph hf hfs hA).sectionChartData.chartValueL μ p k i w
      =ᵐ[μ.restrict ((A.mapLocalDiffeomorph hf hfs hA).image i)]
        (A.mapLocalDiffeomorph hf hfs hA).coord i s)
    (i : Fin A.n) :
    A.sectionChartData.chartValueL μ p k i (compLocalMapData A hf hfs hA hAi μ p k w)
      =ᵐ[μ.restrict (A.image i)] A.coord i (s ∘ f) := by
  have hspec := (A.exists_isChangeOfVariables_map hf hfs hA hAi k i).choose_spec
  have h := (isChangeOfVariables_choose A hf hfs hA hAi k i).choose_spec.choose_spec
  set e := (A.exists_isChangeOfVariables_map hf hfs hA hAi k i).choose
  filter_upwards [A.sectionChartData.chartValueL_apply_ae μ p k i
      (compLocalMapData A hf hfs hA hAi μ p k w),
    ae_all_iff.2 fun j ↦ Wkp.value_compL_ae h (w i j),
    h.ae_comp ((A.mapLocalDiffeomorph hf hfs hA).sectionChartData.chartValueL_apply_ae μ p k i w),
    h.ae_comp (hs i), ae_restrict_mem (A.image i).isOpen.measurableSet] with y h₁ h₂ h₃ h₄ hy
  obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
  -- The coordinate expression of `f` sends the reading of `x` in chart `i` of `A` to the reading
  -- of `f x` in chart `i` of the image atlas.
  have hsum : A.sectionChartData.chartValueL μ p k i (compLocalMapData A hf hfs hA hAi μ p k w)
      (A.chart i x) =
      (A.mapLocalDiffeomorph hf hfs hA).sectionChartData.chartValueL μ p k i w
        (((A.chart i).symm ≫ₕ e) (A.chart i x)) := by
    rw [h₁, h₃]
    simp only [compLocalMapData_apply]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (· • finBasis ℝ F j) (h₂ j)
  rw [hsum, h₄, hspec.1 x hx]
  exact coord_map_chart A f _ _ hfs hA s hx

/-- Precomposition with `f`, from Sobolev sections for the image atlas of `A` to Sobolev sections
for `A`. -/
private def compLocalMapL :
    SobolevSection (A.mapLocalDiffeomorph hf hfs hA) μ p k →L[ℝ] SobolevSection A μ p k :=
  ((compLocalMapData A hf hfs hA hAi μ p k).comp (Submodule.subtypeL _)).codRestrict _
    fun w ↦ by
      obtain ⟨s, hs⟩ := SobolevSection.exists_ae_eq_coord w
      exact (A.sectionChartData.mem_sobolevSections_iff μ p k).2 ⟨fun x ↦ s (f x),
        fun i ↦ (chartValueL_compLocalMapData_ae A hf hfs hA hAi μ p k hs i).trans
          (A.sectionChartData_coord_ae_eq μ i _).symm⟩

private theorem represents_compLocalMapL
    {w : SobolevSection (A.mapLocalDiffeomorph hf hfs hA) μ p k}
    {s : N → F} (hs : w.Represents s) :
    (compLocalMapL A hf hfs hA hAi μ p k w).Represents (s ∘ f) := by
  intro i
  rw [compLocalMapL, ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  exact chartValueL_compLocalMapData_ae A hf hfs hA hAi μ p k hs i

/-- Chartwise precomposition with the inverse coordinate expressions of `f`, from tuples of Sobolev
functions on the chart images of `A` to tuples on the chart images of the image atlas. -/
private def descendData :
    A.sectionChartData.SobolevData μ p k →L[ℝ]
      (A.mapLocalDiffeomorph hf hfs hA).sectionChartData.SobolevData μ p k :=
  ContinuousLinearMap.pi fun i ↦
    (ContinuousLinearMap.piMap fun _ : Fin (finrank ℝ F) ↦
      Wkp.compL (isChangeOfVariables_symm_choose A hf hfs hA hAi k i).choose_spec.choose_spec).comp
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i : Fin A.sectionChartData.n ↦
        ∀ _ : Fin (finrank ℝ F), Wkp μ (A.sectionChartData.image i) p k)
      i)

omit [FiniteDimensional ℝ F] in
private theorem descendData_apply (w : A.sectionChartData.SobolevData μ p k) (i : Fin A.n)
    (j : Fin (finrank ℝ F)) :
    descendData A hf hfs hA hAi μ p k w i j =
      Wkp.compL (isChangeOfVariables_symm_choose A hf hfs hA hAi k i).choose_spec.choose_spec
        (w i j) :=
  (rfl)

/-- If the chart data of `w` for `A` are the readings of `s ∘ f`, the chart data of its chartwise
precomposition with the inverse coordinate expressions of `f` are the readings of `s` in the
charts of the image atlas. -/
private theorem chartValueL_descendData_ae {w : A.sectionChartData.SobolevData μ p k} {s : N → F}
    (hs : ∀ i, A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.image i)]
      A.coord i (s ∘ f))
    (i : Fin A.n) :
    (A.mapLocalDiffeomorph hf hfs hA).sectionChartData.chartValueL μ p k i
        (descendData A hf hfs hA hAi μ p k w)
      =ᵐ[μ.restrict ((A.mapLocalDiffeomorph hf hfs hA).image i)]
        (A.mapLocalDiffeomorph hf hfs hA).coord i s := by
  have hspec := (A.exists_isChangeOfVariables_map_symm hf hfs hA hAi k i).choose_spec
  have h := (isChangeOfVariables_symm_choose A hf hfs hA hAi k i).choose_spec.choose_spec
  set e := (A.exists_isChangeOfVariables_map_symm hf hfs hA hAi k i).choose
  filter_upwards [(A.mapLocalDiffeomorph hf hfs hA).sectionChartData.chartValueL_apply_ae μ p k i
      (descendData A hf hfs hA hAi μ p k w),
    ae_all_iff.2 fun j ↦ Wkp.value_compL_ae h (w i j),
    h.ae_comp (A.sectionChartData.chartValueL_apply_ae μ p k i w), h.ae_comp (hs i),
    ae_restrict_mem ((A.mapLocalDiffeomorph hf hfs hA).image i).isOpen.measurableSet]
    with y h₁ h₂ h₃ h₄ hy
  obtain ⟨n, ⟨x, hx, rfl⟩, rfl⟩ := (A.mapLocalDiffeomorph hf hfs hA).mem_image.1 hy
  -- The inverse coordinate expression of `f` sends the reading of `f x` in chart `i` of the image
  -- atlas to the reading of `x` in chart `i` of `A`.
  have hsum : (A.mapLocalDiffeomorph hf hfs hA).sectionChartData.chartValueL μ p k i
      (descendData A hf hfs hA hAi μ p k w) ((A.mapLocalDiffeomorph hf hfs hA).chart i (f x)) =
      A.sectionChartData.chartValueL μ p k i w
        ((e.symm ≫ₕ A.chart i) ((A.mapLocalDiffeomorph hf hfs hA).chart i (f x))) := by
    rw [h₁, h₃]
    simp only [descendData_apply]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (· • finBasis ℝ F j) (h₂ j)
  rw [hsum, h₄, hspec.1 x hx]
  exact (coord_map_chart A f _ _ hfs hA s hx).symm

end Sobolev

end FiniteBundleAtlas

/-! ### Precomposition with a surjective local diffeomorphism -/

namespace SobolevSection

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space M] [T2Space N]
  (A : FiniteBundleAtlas E M F (Trivial M F)) (B : FiniteBundleAtlas E N F (Trivial N F))
  (f : M → N) (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hfs : Function.Surjective f)
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- **Precomposition with a surjective local diffeomorphism on Sobolev sections.** For a smooth
surjective local diffeomorphism `f : M → N` of compact Hausdorff manifolds, such as a finite
covering map, the continuous linear map `W^{k,p}(N × F) → W^{k,p}(M × F)` sending the class of
`s : N → F` to the class of `s ∘ f` (`TauCeti.SobolevSection.Represents.compLocalDiffeomorphL`), for
the Sobolev spaces built from any finite bundle atlases `B` of `N × F` and `A` of `M × F`. -/
def compLocalDiffeomorphL : SobolevSection B μ p k →L[ℝ] SobolevSection A μ p k :=
  have := A.compactSpace
  have hA := FiniteBundleAtlas.exists_closure_image_dom_subset_source_and_injOn (E := E)
    (F := F) hf.contMDiff.continuous hf.isLocalHomeomorph.isLocallyInjective
  (changeAtlas transfersTo_of_contMDiffVectorBundle).comp
    ((FiniteBundleAtlas.compLocalMapL hA.choose hf hfs (fun i ↦ (hA.choose_spec i).1)
      (fun i ↦ (hA.choose_spec i).2) μ p k).comp
      (changeAtlas transfersTo_of_contMDiffVectorBundle))

variable {A B f hf hfs μ p k}

/-- **The pullback of a Sobolev section is represented by the pulled-back section**: if `s`
represents `w`, then `s ∘ f` represents `compLocalDiffeomorphL A B f hf hfs μ p k w`. -/
theorem Represents.compLocalDiffeomorphL {w : SobolevSection B μ p k} {s : N → F}
    (hs : w.Represents s) : (compLocalDiffeomorphL A B f hf hfs μ p k w).Represents (s ∘ f) := by
  have := A.compactSpace
  exact chartValueL_changeAtlas_ae _ (FiniteBundleAtlas.represents_compLocalMapL _ hf hfs _ _ μ p k
    (chartValueL_changeAtlas_ae _ hs))

/-- The pullback of `w` is the Sobolev section represented by the pullback of any section
representing `w`. -/
theorem compLocalDiffeomorphL_apply_eq_iff {w : SobolevSection B μ p k} {s : N → F}
    (hs : w.Represents s) {w' : SobolevSection A μ p k} :
    compLocalDiffeomorphL A B f hf hfs μ p k w = w' ↔ w'.Represents (s ∘ f) :=
  ⟨fun h ↦ h ▸ Represents.compLocalDiffeomorphL hs,
    fun h ↦ eq_of_ae_eq_coord (Represents.compLocalDiffeomorphL hs) h⟩

/-- Changing the atlas of `M` after precomposition with `f` is precomposition with `f` into the
Sobolev space for the new atlas. -/
@[simp]
theorem changeAtlas_comp_compLocalDiffeomorphL {A' : FiniteBundleAtlas E M F (Trivial M F)}
    (h : TransfersTo A A' μ p k) :
    (changeAtlas h).comp (compLocalDiffeomorphL A B f hf hfs μ p k) =
      compLocalDiffeomorphL A' B f hf hfs μ p k := by
  ext1 w
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  rw [ContinuousLinearMap.comp_apply, eq_comm, compLocalDiffeomorphL_apply_eq_iff hs]
  exact chartValueL_changeAtlas_ae h (Represents.compLocalDiffeomorphL hs)

/-- Precomposition with `f` after changing the atlas of `N` is precomposition with `f` from the
Sobolev space for the old atlas. -/
@[simp]
theorem compLocalDiffeomorphL_comp_changeAtlas {B' : FiniteBundleAtlas E N F (Trivial N F)}
    (h : TransfersTo B' B μ p k) :
    (compLocalDiffeomorphL A B f hf hfs μ p k).comp (changeAtlas h) =
      compLocalDiffeomorphL A B' f hf hfs μ p k := by
  ext1 w
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  rw [ContinuousLinearMap.comp_apply,
    compLocalDiffeomorphL_apply_eq_iff (chartValueL_changeAtlas_ae h hs)]
  exact Represents.compLocalDiffeomorphL hs

/-- **Functoriality.** Precomposition with `ψ ∘ f` is precomposition with `ψ` followed by
precomposition with `f`. -/
theorem compLocalDiffeomorphL_comp {P : Type*} [TopologicalSpace P] [ChartedSpace E P]
    [IsManifold 𝓘(ℝ, E) ∞ P] [T2Space P] (C : FiniteBundleAtlas E P F (Trivial P F))
    {ψ : N → P} (hψ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ) (hψs : Function.Surjective ψ) :
    (compLocalDiffeomorphL A B f hf hfs μ p k).comp (compLocalDiffeomorphL B C ψ hψ hψs μ p k) =
      compLocalDiffeomorphL A C (ψ ∘ f)
        (fun x ↦ IsLocalDiffeomorphAt.comp (hf := hf x) (hg := hψ (f x))) (hψs.comp hfs) μ p k := by
  ext1 w
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  exact ((compLocalDiffeomorphL_apply_eq_iff hs).2
    (Represents.compLocalDiffeomorphL (A := A) (f := f) (hf := hf) (hfs := hfs)
      (Represents.compLocalDiffeomorphL (A := B) (f := ψ) (hf := hψ) (hfs := hψs) hs))).symm

variable (B hf hfs) in
include hf hfs in
/-- **Descent of Sobolev regularity along a surjective local diffeomorphism.** If `s ∘ f`
represents an element of `W^{k,p}(M × F)`, then `s` represents an element of `W^{k,p}(N × F)`, for
any finite bundle atlases `A` of `M × F` and `B` of `N × F`. In the charts of the image of a
suitable atlas of `M`, the readings of `s` are those of `s ∘ f` precomposed with the inverse
coordinate expressions of `f` (`TauCeti.FiniteBundleAtlas.exists_isChangeOfVariables_map_symm`). -/
theorem exists_represents_of_represents_comp {w : SobolevSection A μ p k} {s : N → F}
    (hw : w.Represents (s ∘ f)) : ∃ v : SobolevSection B μ p k, v.Represents s := by
  have := A.compactSpace
  obtain ⟨A', hA'⟩ := FiniteBundleAtlas.exists_closure_image_dom_subset_source_and_injOn (E := E)
    (F := F) hf.contMDiff.continuous hf.isLocalHomeomorph.isLocallyInjective
  set B' := A'.mapLocalDiffeomorph hf hfs fun i ↦ (hA' i).1
  have hw' := chartValueL_changeAtlas_ae (A' := A') transfersTo_of_contMDiffVectorBundle hw
  -- The chartwise precomposition of the chart data of `w` with the inverse coordinate
  -- expressions of `f` consists of the readings of `s` in the charts of the image atlas `B'`.
  have hv := FiniteBundleAtlas.chartValueL_descendData_ae A' hf hfs (fun i ↦ (hA' i).1)
    (fun i ↦ (hA' i).2) μ p k hw'
  exact ⟨changeAtlas transfersTo_of_contMDiffVectorBundle ⟨_,
    (B'.sectionChartData.mem_sobolevSections_iff μ p k).2
      ⟨s, fun i ↦ (hv i).trans (B'.sectionChartData_coord_ae_eq μ i s).symm⟩⟩,
    chartValueL_changeAtlas_ae _ hv⟩

/-- **The pullback along a surjective local diffeomorphism is injective**: a section of `N × F`
whose pullback to `M` vanishes almost everywhere vanishes almost everywhere. -/
theorem compLocalDiffeomorphL_injective :
    Function.Injective (compLocalDiffeomorphL A B f hf hfs μ p k) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  obtain ⟨s, hs⟩ := exists_ae_eq_coord v
  have h0 := Represents.compLocalDiffeomorphL (A := A) (f := f) (hf := hf) (hfs := hfs) hs
  rw [hv] at h0
  have := A.compactSpace
  obtain ⟨A', hA'⟩ := FiniteBundleAtlas.exists_closure_image_dom_subset_source_and_injOn (E := E)
    (F := F) hf.contMDiff.continuous hf.isLocalHomeomorph.isLocallyInjective
  -- The zero section of `M` represents `s ∘ f`, so the zero section of `N` represents `s`.
  have h0' := chartValueL_changeAtlas_ae (A' := A') transfersTo_of_contMDiffVectorBundle h0
  rw [map_zero] at h0'
  set B' := A'.mapLocalDiffeomorph hf hfs fun i ↦ (hA' i).1
  have hD : FiniteBundleAtlas.descendData A' hf hfs (fun i ↦ (hA' i).1) (fun i ↦ (hA' i).2) μ p k
      ((0 : SobolevSection A' μ p k) : A'.sectionChartData.SobolevData μ p k) =
        ((0 : SobolevSection B' μ p k) : B'.sectionChartData.SobolevData μ p k) := by
    rw [ZeroMemClass.coe_zero, map_zero, ZeroMemClass.coe_zero]
  have hB : (0 : SobolevSection B' μ p k).Represents s := fun i ↦ by
    rw [← hD]
    exact FiniteBundleAtlas.chartValueL_descendData_ae A' hf hfs (fun i ↦ (hA' i).1)
      (fun i ↦ (hA' i).2) μ p k h0' i
  have hB' := chartValueL_changeAtlas_ae (A' := B) transfersTo_of_contMDiffVectorBundle hB
  rw [map_zero] at hB'
  exact eq_of_ae_eq_coord hs hB'

end SobolevSection

end TauCeti
