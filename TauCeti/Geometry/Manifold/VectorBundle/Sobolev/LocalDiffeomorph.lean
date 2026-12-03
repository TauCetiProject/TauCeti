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
atlases.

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
* `TauCeti.FiniteBundleAtlas.exists_isChangeOfVariables_map`: the coordinate expressions of a local
  diffeomorphism between the charts of an atlas and of its image atlas are changes of variables.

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
/-- **The coordinate expressions of a local diffeomorphism are changes of variables.** If `f` is
injective on the closure of the domain of chart `i` of `A`, there is an open partial homeomorphism
`e` of `M` such that `(chartAt E (center i)).symm ≫ₕ e` is a coordinate expression of `f`: it
sends the reading of each point `x` of that domain in chart `i` of `A` to the reading of `f x` in
chart `i` of the image atlas `A.map f`. It is a change of variables of every order from the image
of chart `i` of `A` onto that of the image atlas. -/
theorem exists_isChangeOfVariables_map (k : ℕ) (i : Fin A.n) :
    ∃ e : OpenPartialHomeomorph M E,
      (∀ x ∈ A.dom i, ((A.chart i).symm ≫ₕ e) (A.chart i x) =
        (A.map f hf.contMDiff.continuous hf.isOpenMap hfs hA).chart i (f x)) ∧
      ∃ L c, Wkp.IsChangeOfVariables k (A.image i)
        ((A.map f hf.contMDiff.continuous hf.isOpenMap hfs hA).image i)
        ((A.chart i).symm ≫ₕ e) L c := by
  have : Nonempty M := ⟨A.center i⟩
  -- Near the closure of the chart domain, `f` is an injective local diffeomorphism.
  obtain ⟨U, hUo, hKU, hUinj, hUloc⟩ := (hAi i).exists_isOpen_superset_isLocalDiffeomorphOn
    (A.isCompact_closure_dom i) fun x _ ↦ hf x
  set e := (hUloc.partialDiffeomorphOfInjOn hUo hUinj).toOpenPartialHomeomorph.trans
    (chartAt E (f (A.center i)))
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M :=
    (hUloc.partialDiffeomorphOfInjOn hUo hUinj).trans_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas _)
  have hΦ {x : M} (hx : x ∈ A.dom i) : ((A.chart i).symm ≫ₕ e) (A.chart i x) =
      (A.map f hf.contMDiff.continuous hf.isOpenMap hfs hA).chart i (f x) := by
    simp only [e, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      (A.chart i).left_inv (A.dom_subset_chart_source i hx),
      PartialDiffeomorph.toFun'_toOpenPartialHomeomorph,
      IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn, chart, map_center]
  have hesrc {x : M} (hx : x ∈ closure (A.dom i)) : x ∈ e.source := by
    simp only [e, OpenPartialHomeomorph.trans_source,
      PartialDiffeomorph.toOpenPartialHomeomorph_source,
      IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source,
      PartialDiffeomorph.toFun'_toOpenPartialHomeomorph,
      IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn]
    exact ⟨hKU hx, hA i (image_closure_subset_closure_image hf.contMDiff.continuous
      (mem_image_of_mem f hx))⟩
  refine ⟨e, fun x hx ↦ hΦ hx, ?_⟩
  refine Wkp.IsChangeOfVariables.exists_symm_trans_of_mem_maximalAtlas (n := ∞)
    (by exact_mod_cast le_top) (by exact_mod_cast le_top)
    (IsManifold.chart_mem_maximalAtlas (A.center i)) he (A.isCompact_closure_image i)
    (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · obtain ⟨x, hx, rfl⟩ := A.closure_image_subset_chart_image_closure_dom i hy
    have hxs : x ∈ (A.chart i).source := A.closure_dom_subset_source i hx
    exact ⟨(A.chart i).map_source hxs, by simpa [(A.chart i).left_inv hxs] using hesrc hx⟩
  · obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
    exact (A.map f _ _ hfs hA).mem_image.2 ⟨f x, mem_image_of_mem f hx, (hΦ hx).symm⟩

include hAi in
/-- The coordinate expression of `f` chosen in chart `i` by
`TauCeti.FiniteBundleAtlas.exists_isChangeOfVariables_map` is a change of variables. -/
private theorem isChangeOfVariables_choose (k : ℕ) (i : Fin A.n) :
    ∃ L c, Wkp.IsChangeOfVariables k (A.image i)
      ((A.map f hf.contMDiff.continuous hf.isOpenMap hfs hA).image i)
      ((A.chart i).symm ≫ₕ (A.exists_isChangeOfVariables_map hf hfs hA hAi k i).choose)
      L c :=
  (A.exists_isChangeOfVariables_map hf hfs hA hAi k i).choose_spec.2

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
    (A.map f hf.contMDiff.continuous hf.isOpenMap hfs hA).sectionChartData.SobolevData
      μ p k →L[ℝ] A.sectionChartData.SobolevData μ p k :=
  ContinuousLinearMap.pi fun i ↦
    (ContinuousLinearMap.piMap fun _ : Fin (finrank ℝ F) ↦
      Wkp.compL (isChangeOfVariables_choose A hf hfs hA hAi k i).choose_spec.choose_spec).comp
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i : Fin (A.map f hf.contMDiff.continuous hf.isOpenMap hfs
          hA).sectionChartData.n ↦
        ∀ _ : Fin (finrank ℝ F), Wkp μ ((A.map f hf.contMDiff.continuous
          hf.isOpenMap hfs hA).sectionChartData.image i) p k)
      i)

omit [FiniteDimensional ℝ F] in
private theorem compLocalMapData_apply
    (w : (A.map f hf.contMDiff.continuous hf.isOpenMap hfs
      hA).sectionChartData.SobolevData μ p k)
    (i : Fin A.n) (j : Fin (finrank ℝ F)) :
    compLocalMapData A hf hfs hA hAi μ p k w i j =
      Wkp.compL (isChangeOfVariables_choose A hf hfs hA hAi k i).choose_spec.choose_spec (w i j) :=
  (rfl)

/-- If the chart data of `w` for the image atlas are the readings of `s`, the chart data of its
chartwise precomposition are the readings of `s ∘ f` in the charts of `A`. -/
private theorem chartValueL_compLocalMapData_ae
    {w : (A.map f hf.contMDiff.continuous hf.isOpenMap hfs
      hA).sectionChartData.SobolevData μ p k} {s : N → F}
    (hs : ∀ i, (A.map f hf.contMDiff.continuous hf.isOpenMap hfs
        hA).sectionChartData.chartValueL μ p k i w
      =ᵐ[μ.restrict ((A.map f hf.contMDiff.continuous hf.isOpenMap hfs hA).image i)]
        (A.map f hf.contMDiff.continuous hf.isOpenMap hfs hA).coord i s)
    (i : Fin A.n) :
    A.sectionChartData.chartValueL μ p k i (compLocalMapData A hf hfs hA hAi μ p k w)
      =ᵐ[μ.restrict (A.image i)] A.coord i (s ∘ f) := by
  have hspec := (A.exists_isChangeOfVariables_map hf hfs hA hAi k i).choose_spec
  have h := (isChangeOfVariables_choose A hf hfs hA hAi k i).choose_spec.choose_spec
  set e := (A.exists_isChangeOfVariables_map hf hfs hA hAi k i).choose
  filter_upwards [A.sectionChartData.chartValueL_apply_ae μ p k i
      (compLocalMapData A hf hfs hA hAi μ p k w),
    ae_all_iff.2 fun j ↦ Wkp.value_compL_ae h (w i j),
    h.ae_comp ((A.map f hf.contMDiff.continuous hf.isOpenMap hfs
      hA).sectionChartData.chartValueL_apply_ae μ p k i w),
    h.ae_comp (hs i), ae_restrict_mem (A.image i).isOpen.measurableSet] with y h₁ h₂ h₃ h₄ hy
  obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
  -- The coordinate expression of `f` sends the reading of `x` in chart `i` of `A` to the reading
  -- of `f x` in chart `i` of the image atlas.
  have hsum : A.sectionChartData.chartValueL μ p k i (compLocalMapData A hf hfs hA hAi μ p k w)
      (A.chart i x) =
      (A.map f hf.contMDiff.continuous hf.isOpenMap hfs hA).sectionChartData.chartValueL
        μ p k i w (((A.chart i).symm ≫ₕ e) (A.chart i x)) := by
    rw [h₁, h₃]
    simp only [compLocalMapData_apply]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (· • finBasis ℝ F j) (h₂ j)
  rw [hsum, h₄, hspec.1 x hx]
  exact coord_map_chart A f _ _ hfs hA s hx

/-- Precomposition with `f`, from Sobolev sections for the image atlas of `A` to Sobolev sections
for `A`. -/
private def compLocalMapL :
    SobolevSection (A.map f hf.contMDiff.continuous hf.isOpenMap hfs hA) μ p k →L[ℝ]
      SobolevSection A μ p k :=
  ((compLocalMapData A hf hfs hA hAi μ p k).comp (Submodule.subtypeL _)).codRestrict _
    fun w ↦ by
      obtain ⟨s, hs⟩ := SobolevSection.exists_ae_eq_coord w
      exact (A.sectionChartData.mem_sobolevSections_iff μ p k).2 ⟨fun x ↦ s (f x),
        fun i ↦ (chartValueL_compLocalMapData_ae A hf hfs hA hAi μ p k hs i).trans
          (A.sectionChartData_coord_ae_eq μ i _).symm⟩

private theorem represents_compLocalMapL
    {w : SobolevSection (A.map f hf.contMDiff.continuous hf.isOpenMap hfs hA) μ p k}
    {s : N → F} (hs : w.Represents s) :
    (compLocalMapL A hf hfs hA hAi μ p k w).Represents (s ∘ f) := by
  intro i
  rw [compLocalMapL, ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  exact chartValueL_compLocalMapData_ae A hf hfs hA hAi μ p k hs i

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
    (F := F) hf.contMDiff.continuous fun x ↦ (hf x).exists_mem_nhds_injOn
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

end SobolevSection

end TauCeti
