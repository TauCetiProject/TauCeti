/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Map
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Atlas.Transfer
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Complex
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Pulling Sobolev sections back along a diffeomorphism

Let `M` and `N` be smooth Hausdorff manifolds without boundary modelled on a finite-dimensional
real inner product space `E`, carrying finite bundle atlases (so they are compact), and let
`φ : M → N` be a smooth diffeomorphism. For a finite-dimensional real normed space `F`, a
function `s : N → F` is a section of the trivial bundle `N × F`, and `s ∘ φ` is a section of
`M × F`. This file shows that precomposition with `φ` is a continuous linear map

`W^{k,p}(N × F) → W^{k,p}(M × F)`,  `[s] ↦ [s ∘ φ]`,

for every order `k` and every `1 ≤ p ≤ ∞`, and for any finite bundle atlases on either side
(`TauCeti.SobolevSection.compDiffeomorphL`). It is functorial
(`TauCeti.SobolevSection.compDiffeomorphL_refl`, `TauCeti.SobolevSection.compDiffeomorphL_trans`),
hence an isomorphism of Banach spaces with inverse the pullback along `φ⁻¹`
(`TauCeti.SobolevSection.compDiffeomorphEquiv`). An involutive diffeomorphism, such as the deck
translation of a double cover of a torus `ℂ ⧸ Λ'`, gives a continuous involution of the Sobolev
space (`TauCeti.SobolevSection.compDiffeomorphL_comp_self`). In this way the deck group of a
covering surface acts on its Sobolev spaces of functions. For the trivial bundles with a complex
fibre `F` over manifolds modelled on `ℂ`, the pullback along any diffeomorphism is complex linear
(`TauCeti.SobolevSection.compDiffeomorphL_almostComplexStructure`).

## Construction

Sobolev sections are built from a finite bundle atlas, whose charts must be the preferred charts
at their centres. A finite bundle atlas `A` of `M × F` whose chart domains `dom i` satisfy
`closure (φ '' dom i) ⊆ (chartAt E (φ (center i))).source` has an image atlas `A.map φ` of
`N × F`, with centres `φ (center i)` and domains `φ '' dom i`
(`TauCeti.FiniteBundleAtlas.map`), and such atlases exist on every compact Hausdorff `M`
(`TauCeti.FiniteBundleAtlas.exists_closure_image_dom_subset_source`). The reading of `s ∘ φ` in
chart `i` of `A` is the reading of `s` in chart `i` of `A.map φ`, precomposed with the coordinate
expression `y ↦ chartAt E (φ (center i)) (φ ((chartAt E (center i)).symm y))` of `φ`. That is a
transition between two charts of the maximal atlas of `M`
(`Diffeomorph.transOpenPartialHomeomorph_mem_maximalAtlas`), hence a change of variables of every
order on the relatively compact chart images (`TauCeti.Wkp.IsChangeOfVariables`), along which
Sobolev functions pull back continuously (`TauCeti.Wkp.compL`). Together with the changes of atlas
`TauCeti.SobolevSection.changeAtlas` on both sides, this gives the pullback for arbitrary atlases.

## Main definitions

* `TauCeti.SobolevSection.compDiffeomorphL`: precomposition with a diffeomorphism on Sobolev
  sections of trivial bundles.
* `TauCeti.SobolevSection.compDiffeomorphEquiv`: the same, as an isomorphism.

## Main results

* `TauCeti.SobolevSection.Represents.compDiffeomorphL`: if `s` represents `w`, then `s ∘ φ`
  represents the pullback of `w`.
* `TauCeti.SobolevSection.compDiffeomorphL_refl`, `TauCeti.SobolevSection.compDiffeomorphL_trans`:
  functoriality.
* `TauCeti.SobolevSection.compDiffeomorphL_comp_self`: the pullback along an involution is an
  involution.
* `TauCeti.SobolevSection.compDiffeomorphL_almostComplexStructure`: the pullback commutes with
  multiplication by `i`.
* `TauCeti.SobolevSection.compDiffeomorphL_refl_eq_changeAtlas`,
  `TauCeti.SobolevSection.changeAtlas_comp_compDiffeomorphL`,
  `TauCeti.SobolevSection.compDiffeomorphL_comp_changeAtlas`: compatibility with changes of atlas.
* `TauCeti.FiniteBundleAtlas.exists_isChangeOfVariables_map`: the coordinate expressions of a
  diffeomorphism between the charts of an atlas and of its image atlas are changes of variables.

## References

* R. S. Palais, *Foundations of Global Non-linear Analysis*, Benjamin (1968), §9.
* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer (1998), §2.2.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
  {F : Type*} [NormedAddCommGroup F]

namespace FiniteBundleAtlas

/-! ### The coordinate expressions of a diffeomorphism -/

section ChangeOfVariables

variable [InnerProductSpace ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  (A : FiniteBundleAtlas E M F (Trivial M F)) (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)
  (hφ : ∀ i, closure (φ '' A.dom i) ⊆ (chartAt E (φ (A.center i))).source)

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- The closure of the image of chart `i` of `A` lies in the domain of the coordinate expression
of `φ` from chart `i` of `A` to chart `i` of its image atlas. -/
theorem closure_image_subset_source_map (i : Fin A.n) :
    closure (A.image i : Set E) ⊆ ((A.chart i).symm ≫ₕ φ.toHomeomorph.transOpenPartialHomeomorph
      ((A.map φ.toHomeomorph hφ).chart i)).source := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := A.closure_image_subset_chart_image_closure_dom i hy
  have hxs : x ∈ (A.chart i).source := A.closure_dom_subset_source i hx
  have hφx : φ x ∈ ((A.map φ.toHomeomorph hφ).chart i).source :=
    hφ i (image_closure_subset_closure_image φ.continuous (mem_image_of_mem φ hx))
  refine ⟨(A.chart i).map_source hxs, ?_⟩
  simpa [(A.chart i).left_inv hxs] using hφx

/-- The coordinate expression `y ↦ chartAt E (φ (center i)) (φ ((chartAt E (center i)).symm y))`
of `φ`, from chart `i` of `A` to chart `i` of its image atlas, is a change of variables of every
order from the image of chart `i` of `A` onto that of the image atlas: it is a transition between
two charts of the maximal atlas of `M`, defined on a neighbourhood of the compact closure of the
chart image. -/
theorem exists_isChangeOfVariables_map (k : ℕ) (i : Fin A.n) :
    ∃ L c, Wkp.IsChangeOfVariables k (A.image i) ((A.map φ.toHomeomorph hφ).image i)
      ((A.chart i).symm ≫ₕ φ.toHomeomorph.transOpenPartialHomeomorph
        ((A.map φ.toHomeomorph hφ).chart i)) L c := by
  refine Wkp.IsChangeOfVariables.exists_symm_trans_of_mem_maximalAtlas (n := ∞) (e := A.chart i)
    (e' := φ.toHomeomorph.transOpenPartialHomeomorph ((A.map φ.toHomeomorph hφ).chart i))
    (by exact_mod_cast le_top) (by exact_mod_cast le_top)
    (IsManifold.chart_mem_maximalAtlas (A.center i))
    (φ.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl
      (IsManifold.chart_mem_maximalAtlas (φ (A.center i))))
    (A.isCompact_closure_image i) (A.closure_image_subset_source_map φ hφ i) ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
  refine (A.map φ.toHomeomorph hφ).mem_image.2 ⟨φ x, mem_image_of_mem φ hx, ?_⟩
  simp [(A.chart i).left_inv (A.dom_subset_chart_source i hx)]

end ChangeOfVariables

/-! ### Precomposition from the image atlas -/

section Sobolev

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  (A : FiniteBundleAtlas E M F (Trivial M F)) (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)
  (hφ : ∀ i, closure (φ '' A.dom i) ⊆ (chartAt E (φ (A.center i))).source)
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- Chartwise precomposition with the coordinate expressions of `φ`, from tuples of Sobolev
functions on the chart images of the image atlas to tuples on the chart images of `A`. -/
private def compMapData : (A.map φ.toHomeomorph hφ).sectionChartData.SobolevData μ p k →L[ℝ]
    A.sectionChartData.SobolevData μ p k :=
  ContinuousLinearMap.pi fun i ↦
    (ContinuousLinearMap.piMap fun _ : Fin (finrank ℝ F) ↦
      Wkp.compL (A.exists_isChangeOfVariables_map φ hφ k i).choose_spec.choose_spec).comp
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i : Fin (A.map φ.toHomeomorph hφ).sectionChartData.n ↦
        ∀ _ : Fin (finrank ℝ F), Wkp μ ((A.map φ.toHomeomorph hφ).sectionChartData.image i) p k)
      i)

omit [FiniteDimensional ℝ F] in
private theorem compMapData_apply (w : (A.map φ.toHomeomorph hφ).sectionChartData.SobolevData μ p k)
    (i : Fin A.n) (j : Fin (finrank ℝ F)) :
    compMapData A φ hφ μ p k w i j =
      Wkp.compL (A.exists_isChangeOfVariables_map φ hφ k i).choose_spec.choose_spec (w i j) :=
  (rfl)

/-- If the chart data of `w` for the image atlas are the readings of `s`, the chart data of its
chartwise precomposition are the readings of `s ∘ φ` in the charts of `A`. -/
private theorem chartValueL_compMapData_ae
    {w : (A.map φ.toHomeomorph hφ).sectionChartData.SobolevData μ p k} {s : N → F}
    (hs : ∀ i, (A.map φ.toHomeomorph hφ).sectionChartData.chartValueL μ p k i w
      =ᵐ[μ.restrict ((A.map φ.toHomeomorph hφ).image i)] (A.map φ.toHomeomorph hφ).coord i s)
    (i : Fin A.n) :
    A.sectionChartData.chartValueL μ p k i (compMapData A φ hφ μ p k w)
      =ᵐ[μ.restrict (A.image i)] A.coord i (s ∘ φ) := by
  have h := (A.exists_isChangeOfVariables_map φ hφ k i).choose_spec.choose_spec
  set Φ := (A.chart i).symm ≫ₕ φ.toHomeomorph.transOpenPartialHomeomorph
    ((A.map φ.toHomeomorph hφ).chart i)
  filter_upwards [A.sectionChartData.chartValueL_apply_ae μ p k i (compMapData A φ hφ μ p k w),
    ae_all_iff.2 fun j ↦ Wkp.value_compL_ae h (w i j),
    h.ae_comp ((A.map φ.toHomeomorph hφ).sectionChartData.chartValueL_apply_ae μ p k i w),
    h.ae_comp (hs i), ae_restrict_mem (A.image i).isOpen.measurableSet] with y h₁ h₂ h₃ h₄ hy
  obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
  -- The coordinate expression of `φ` sends the reading of `x` in chart `i` of `A` to the reading
  -- of `φ x` in chart `i` of the image atlas.
  have hΦ : Φ (A.chart i x) = (A.map φ.toHomeomorph hφ).chart i (φ x) := by
    simp [Φ, (A.chart i).left_inv (A.dom_subset_chart_source i hx)]
  have hsum : A.sectionChartData.chartValueL μ p k i (compMapData A φ hφ μ p k w) (A.chart i x) =
      (A.map φ.toHomeomorph hφ).sectionChartData.chartValueL μ p k i w (Φ (A.chart i x)) := by
    rw [h₁, h₃]
    simp only [compMapData_apply]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (· • finBasis ℝ F j) (h₂ j)
  rw [hsum, h₄, hΦ]
  exact coord_map_chart A φ.toHomeomorph hφ s hx

/-- Precomposition with `φ`, from Sobolev sections for the image atlas of `A` to Sobolev sections
for `A`. -/
private def compMapL :
    SobolevSection (A.map φ.toHomeomorph hφ) μ p k →L[ℝ] SobolevSection A μ p k :=
  ((compMapData A φ hφ μ p k).comp (Submodule.subtypeL _)).codRestrict _ fun w ↦ by
    obtain ⟨s, hs⟩ := SobolevSection.exists_ae_eq_coord w
    exact (A.sectionChartData.mem_sobolevSections_iff μ p k).2 ⟨fun x ↦ s (φ x),
      fun i ↦ (chartValueL_compMapData_ae A φ hφ μ p k hs i).trans
        (A.sectionChartData_coord_ae_eq μ i _).symm⟩

private theorem coe_compMapL_apply (w : SobolevSection (A.map φ.toHomeomorph hφ) μ p k) :
    (compMapL A φ hφ μ p k w : A.sectionChartData.SobolevData μ p k) =
      compMapData A φ hφ μ p k w := by
  rw [compMapL, ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]

private theorem represents_compMapL {w : SobolevSection (A.map φ.toHomeomorph hφ) μ p k}
    {s : N → F} (hs : w.Represents s) : (compMapL A φ hφ μ p k w).Represents (s ∘ φ) := by
  intro i
  rw [coe_compMapL_apply]
  exact chartValueL_compMapData_ae A φ hφ μ p k hs i

end Sobolev

end FiniteBundleAtlas

/-! ### Precomposition with a diffeomorphism -/

namespace SobolevSection

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space M] [T2Space N]
  (A : FiniteBundleAtlas E M F (Trivial M F)) (B : FiniteBundleAtlas E N F (Trivial N F))
  (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- **Precomposition with a diffeomorphism on Sobolev sections.** For a smooth diffeomorphism
`φ : M → N` of compact Hausdorff manifolds, the continuous linear map
`W^{k,p}(N × F) → W^{k,p}(M × F)` sending the class of `s : N → F` to the class of `s ∘ φ`
(`TauCeti.SobolevSection.Represents.compDiffeomorphL`), for the Sobolev spaces built from any
finite bundle atlases `B` of `N × F` and `A` of `M × F`. -/
def compDiffeomorphL : SobolevSection B μ p k →L[ℝ] SobolevSection A μ p k :=
  have := A.compactSpace
  have hA := FiniteBundleAtlas.exists_closure_image_dom_subset_source (E := E) (F := F)
    φ.toHomeomorph
  (changeAtlas transfersTo_of_contMDiffVectorBundle).comp
    ((FiniteBundleAtlas.compMapL hA.choose φ hA.choose_spec μ p k).comp
      (changeAtlas transfersTo_of_contMDiffVectorBundle))

/-- The definition of `compDiffeomorphL`: change from `B` to the image atlas of the atlas chosen
by `TauCeti.FiniteBundleAtlas.exists_closure_image_dom_subset_source`, precompose chartwise, and
change from the chosen atlas to `A`. -/
private theorem compDiffeomorphL_apply (w : SobolevSection B μ p k) :
    haveI := A.compactSpace
    compDiffeomorphL A B φ μ p k w =
      changeAtlas transfersTo_of_contMDiffVectorBundle
        (FiniteBundleAtlas.compMapL
          (FiniteBundleAtlas.exists_closure_image_dom_subset_source (F := F) φ.toHomeomorph).choose
          φ (FiniteBundleAtlas.exists_closure_image_dom_subset_source φ.toHomeomorph).choose_spec
          μ p k (changeAtlas transfersTo_of_contMDiffVectorBundle w)) :=
  rfl

variable {A B φ μ p k}

/-- **The pullback of a Sobolev section is represented by the pulled-back section**: if `s`
represents `w`, then `s ∘ φ` represents `compDiffeomorphL A B φ μ p k w`. -/
theorem Represents.compDiffeomorphL {w : SobolevSection B μ p k} {s : N → F}
    (hs : w.Represents s) : (compDiffeomorphL A B φ μ p k w).Represents (s ∘ φ) := by
  rw [compDiffeomorphL_apply]
  exact chartValueL_changeAtlas_ae _ (FiniteBundleAtlas.represents_compMapL _ φ _ μ p k
    (chartValueL_changeAtlas_ae _ hs))

/-- The pullback of `w` is the Sobolev section represented by the pullback of any section
representing `w`. -/
theorem compDiffeomorphL_apply_eq_iff {w : SobolevSection B μ p k} {s : N → F}
    (hs : w.Represents s) {w' : SobolevSection A μ p k} :
    compDiffeomorphL A B φ μ p k w = w' ↔ w'.Represents (s ∘ φ) :=
  ⟨fun h ↦ h ▸ Represents.compDiffeomorphL hs,
    fun h ↦ eq_of_ae_eq_coord (Represents.compDiffeomorphL hs) h⟩

/-- Precomposition with the identity, from the Sobolev space for one atlas of `M` to that for
another, is the change of atlas. -/
theorem compDiffeomorphL_refl_eq_changeAtlas {A' : FiniteBundleAtlas E M F (Trivial M F)}
    (h : TransfersTo A' A μ p k) :
    compDiffeomorphL A A' (Diffeomorph.refl 𝓘(ℝ, E) M ∞) μ p k = changeAtlas h := by
  ext1 w
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  refine (compDiffeomorphL_apply_eq_iff hs).2 ?_
  rw [Diffeomorph.coe_refl, Function.comp_id]
  exact chartValueL_changeAtlas_ae h hs

/-- Changing the atlas of `M` after precomposition with `φ` is precomposition with `φ` into the
Sobolev space for the new atlas. -/
@[simp]
theorem changeAtlas_comp_compDiffeomorphL {A' : FiniteBundleAtlas E M F (Trivial M F)}
    (h : TransfersTo A A' μ p k) :
    (changeAtlas h).comp (compDiffeomorphL A B φ μ p k) = compDiffeomorphL A' B φ μ p k := by
  ext1 w
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  rw [ContinuousLinearMap.comp_apply, eq_comm, compDiffeomorphL_apply_eq_iff hs]
  exact chartValueL_changeAtlas_ae h (Represents.compDiffeomorphL hs)

/-- Precomposition with `φ` after changing the atlas of `N` is precomposition with `φ` from the
Sobolev space for the old atlas. -/
@[simp]
theorem compDiffeomorphL_comp_changeAtlas {B' : FiniteBundleAtlas E N F (Trivial N F)}
    (h : TransfersTo B' B μ p k) :
    (compDiffeomorphL A B φ μ p k).comp (changeAtlas h) = compDiffeomorphL A B' φ μ p k := by
  ext1 w
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  rw [ContinuousLinearMap.comp_apply,
    compDiffeomorphL_apply_eq_iff (chartValueL_changeAtlas_ae h hs)]
  exact Represents.compDiffeomorphL hs

/-- Precomposition with the identity is the identity. -/
@[simp]
theorem compDiffeomorphL_refl :
    compDiffeomorphL A A (Diffeomorph.refl 𝓘(ℝ, E) M ∞) μ p k = ContinuousLinearMap.id ℝ _ := by
  ext1 w
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  refine (compDiffeomorphL_apply_eq_iff hs).2 ?_
  rwa [Diffeomorph.coe_refl, Function.comp_id]

/-- **Functoriality.** Precomposition with `ψ ∘ φ` is precomposition with `ψ` followed by
precomposition with `φ`. -/
theorem compDiffeomorphL_trans {P : Type*} [TopologicalSpace P] [ChartedSpace E P]
    [IsManifold 𝓘(ℝ, E) ∞ P] [T2Space P]
    (C : FiniteBundleAtlas E P F (Trivial P F)) (ψ : N ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ P) :
    compDiffeomorphL A C (φ.trans ψ) μ p k =
      (compDiffeomorphL A B φ μ p k).comp (compDiffeomorphL B C ψ μ p k) := by
  ext1 w
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  refine (compDiffeomorphL_apply_eq_iff hs).2 ?_
  rw [Diffeomorph.coe_trans, ← Function.comp_assoc, ContinuousLinearMap.comp_apply]
  exact Represents.compDiffeomorphL (A := A) (φ := φ)
    (Represents.compDiffeomorphL (A := B) (φ := ψ) hs)

/-- **Involutions.** Precomposition with an involutive diffeomorphism, such as the deck
transformation of a double cover, is an involution of the Sobolev space. -/
theorem compDiffeomorphL_comp_self {φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} (hφ : ∀ x, φ (φ x) = x) :
    (compDiffeomorphL A A φ μ p k).comp (compDiffeomorphL A A φ μ p k) =
      ContinuousLinearMap.id ℝ _ := by
  ext1 w
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  have hs' := Represents.compDiffeomorphL (A := A) (φ := φ)
    (Represents.compDiffeomorphL (A := A) (φ := φ) hs)
  rw [show (s ∘ φ) ∘ φ = s from funext fun x ↦ congrArg s (hφ x)] at hs'
  exact eq_of_ae_eq_coord hs' hs

variable (A B φ μ p k) in
/-- **Precomposition with a diffeomorphism as an isomorphism** of the Sobolev spaces of sections
of the trivial bundles `N × F` and `M × F`, with inverse the precomposition with `φ⁻¹`. -/
def compDiffeomorphEquiv : SobolevSection B μ p k ≃L[ℝ] SobolevSection A μ p k :=
  .ofContinuousLinearMap (compDiffeomorphL A B φ μ p k) (compDiffeomorphL B A φ.symm μ p k)
    (by rw [← compDiffeomorphL_trans, φ.self_trans_symm, compDiffeomorphL_refl])
    (by rw [← compDiffeomorphL_trans, φ.symm_trans_self, compDiffeomorphL_refl])

@[simp]
theorem coe_compDiffeomorphEquiv :
    ⇑(compDiffeomorphEquiv A B φ μ p k) = compDiffeomorphL A B φ μ p k :=
  ContinuousLinearEquiv.coe_ofContinuousLinearMap _ _ _ _

@[simp]
theorem compDiffeomorphEquiv_symm :
    (compDiffeomorphEquiv A B φ μ p k).symm = compDiffeomorphEquiv B A φ.symm μ p k :=
  ContinuousLinearEquiv.symm_ofContinuousLinearMap _ _ _ _

end SobolevSection

/-! ### Complex structures -/

namespace SobolevSection

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
  [T2Space M] [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℝ, ℂ) ∞ N] [T2Space N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {A : FiniteBundleAtlas ℂ M F (Trivial M F)} {B : FiniteBundleAtlas ℂ N F (Trivial N F)}
  {φ : M ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ N} {μ : Measure ℂ} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {k : ℕ}

/-- **The pullback is complex linear.** For manifolds `M`, `N` modelled on `ℂ`, any diffeomorphism
`φ : M → N` (not necessarily holomorphic) and a complex vector space `F`, precomposition with `φ`
commutes with fibrewise multiplication by `i` on the Sobolev sections of the trivial bundles with
fibre `F` (`TauCeti.SobolevSection.almostComplexStructure`). -/
theorem compDiffeomorphL_almostComplexStructure (w : SobolevSection B μ p k) :
    compDiffeomorphL A B φ μ p k (almostComplexStructure B μ p k w) =
      almostComplexStructure A μ p k (compDiffeomorphL A B φ μ p k w) := by
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  rw [almostComplexStructure_apply, almostComplexStructure_apply,
    compDiffeomorphL_apply_eq_iff fun i ↦ chartValueL_complexStructureL_ae_coord (hs i)]
  exact fun i ↦ chartValueL_complexStructureL_ae_coord (Represents.compDiffeomorphL hs i)

end SobolevSection

end TauCeti
