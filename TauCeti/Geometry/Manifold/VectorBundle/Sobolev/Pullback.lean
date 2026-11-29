/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Basic
public import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.Analysis.Sobolev.Wkp.FiniteCover
import TauCeti.Analysis.Sobolev.Wkp.SmoothCoefficients
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Atlas.Transfer
import all TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap

/-!
# Sobolev sections under pullback by a base diffeomorphism

A smooth diffeomorphism of real manifolds identifies the Sobolev sections of
a finite-dimensional smooth bundle with those of its pullback. The finite
preferred bundle atlases on the two bases can be chosen independently. The
result holds at every finite order and for every exponent from one to infinity.

For each pullback chart, the inverse images of the original chart domains
give a finite cover. On each overlap, the operator is a smooth change of
variables followed by multiplication by the smooth bundle coordinate change.
The local bounded operators glue on the pullback chart. Applying the same
construction along the inverse diffeomorphism yields the inverse map.

## Main declarations

* `TauCeti.SobolevSection.pullbackL` is the bounded pullback on the native
  Sobolev spaces, with chart readings given by
  `TauCeti.SobolevSection.chartValueL_pullbackL_ae`.
* `TauCeti.SobolevSection.pullbackEquiv` is the resulting continuous linear
  equivalence. Its chart reading theorems apply to any representative.
-/

public section

open Bundle Filter MeasureTheory Module Set Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace TauCeti.SobolevSection

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : N → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)

variable (A : FiniteBundleAtlas E N F V)
  (B : FiniteBundleAtlas E M F ((φ : M → N) *ᵖ V))

local instance pullbackSmooth : ContMDiffVectorBundle ∞ F ((φ : M → N) *ᵖ V) 𝓘(ℝ, E) :=
  Bundle.Pullback.contMDiffVectorBundle (f := φ) φ.contMDiff

/-- The chart of the original section read on the base of the pulled-back bundle. -/
private def liftedChart (i : Fin A.n) : OpenPartialHomeomorph M E :=
  φ.toHomeomorph.toOpenPartialHomeomorph.trans (A.chart i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem liftedChart_mem_maximalAtlas (i : Fin A.n) :
    liftedChart φ A i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M :=
  φ.trans_mem_maximalAtlas le_rfl (IsManifold.chart_mem_maximalAtlas (A.center i))

private abbrev liftedTriv (i : Fin A.n) : Trivialization F (π F ((φ : M → N) *ᵖ V)) :=
  (A.triv i).pullback φ

local instance liftedTriv_mem_atlas (i : Fin A.n) :
    MemTrivializationAtlas ((A.triv i).pullback φ) :=
  ⟨A.triv i, inferInstance, rfl⟩

/-- The change of base coordinates from a chart of the pullback to a chart of the original. -/
private abbrev crossTransition (i : Fin A.n) (j : Fin B.n) : OpenPartialHomeomorph E E :=
  (B.chart j).symm.trans (liftedChart φ A i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E) ∞ N] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem crossTransition_apply (i : Fin A.n) (j : Fin B.n) (y : E) :
    crossTransition φ A B i j y = A.chart i (φ ((B.chart j).symm y)) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E) ∞ N] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem crossTransition_source_subset (i : Fin A.n) (j : Fin B.n) :
    (crossTransition φ A B i j).source ⊆ (B.chart j).target := by
  rw [crossTransition, OpenPartialHomeomorph.trans_source]
  exact inter_subset_left

private def coefficients (i : Fin A.n) (j : Fin B.n) (y : E) : F →L[ℝ] F :=
  (liftedTriv φ A i).coordChangeL ℝ (B.triv j) ((B.chart j).symm y)

private def transferDomain (i : Fin A.n) (j : Fin B.n) : Set E :=
  (crossTransition φ A B i j).source ∩
    (B.chart j).symm ⁻¹' ((liftedTriv φ A i).baseSet ∩ (B.triv j).baseSet)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E) ∞ N] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem transferDomain_open (i : Fin A.n) (j : Fin B.n) :
    IsOpen (transferDomain φ A B i j) := by
  have h := (B.chart j).continuousOn_symm.mono (crossTransition_source_subset φ A B i j)
  exact h.isOpen_inter_preimage (crossTransition φ A B i j).open_source
      ((liftedTriv φ A i).open_baseSet.inter (B.triv j).open_baseSet)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold 𝓘(ℝ, E) ∞ N] [FiniteDimensional ℝ F] in
private theorem coefficients_smooth (i : Fin A.n) (j : Fin B.n) :
    ContDiffOn ℝ ∞ (coefficients φ A B i j) (transferDomain φ A B i j) := by
  apply contMDiffOn_iff_contDiffOn.1
  have hcoeff : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℝ] F) ∞
      (fun x ↦ ((liftedTriv φ A i).coordChangeL ℝ (B.triv j) x : F →L[ℝ] F))
      ((liftedTriv φ A i).baseSet ∩ (B.triv j).baseSet) :=
    ContMDiffVectorBundle.contMDiffOn_coordChangeL (liftedTriv φ A i) (B.triv j)
  exact hcoeff.comp (contMDiffOn_chart_symm.mono
    (inter_subset_left.trans (crossTransition_source_subset φ A B i j))) fun _ hy ↦ hy.2

/-- Relative-compact chart pieces covering each target chart, with no relation assumed between the
two preferred atlases. -/
private def overlapPiece (i : Fin A.n) (j : Fin B.n) : Opens E :=
  ⟨B.chart j '' (B.dom j ∩ φ ⁻¹' A.dom i),
    (B.chart j).isOpen_image_of_subset_source
      ((B.isOpen_dom j).inter ((A.isOpen_dom i).preimage φ.continuous))
      (inter_subset_left.trans (B.dom_subset_chart_source j))⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E) ∞ N] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem overlapPiece_le (i : Fin A.n) (j : Fin B.n) :
    overlapPiece φ A B i j ≤ B.image j := by
  rintro _ ⟨x, hx, rfl⟩
  exact B.mem_image.2 ⟨x, hx.1, rfl⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E) ∞ N] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem overlapPiece_cover (j : Fin B.n) : B.image j ≤ ⨆ i, overlapPiece φ A B i j := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := B.mem_image.1 hy
  obtain ⟨i, hi⟩ := A.exists_mem_dom (φ x)
  change B.chart j x ∈ ((⨆ l, overlapPiece φ A B l j : Opens E) : Set E)
  rw [Opens.coe_iSup]
  exact mem_iUnion.2 ⟨i, x, ⟨hx, hi⟩, rfl⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E) ∞ N] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem overlapPiece_maps (i : Fin A.n) (j : Fin B.n) :
    MapsTo (crossTransition φ A B i j) (overlapPiece φ A B i j) (A.image i) := by
  rintro _ ⟨x, ⟨hx, hi⟩, rfl⟩
  rw [crossTransition_apply, (B.chart j).left_inv (B.dom_subset_chart_source j hx)]
  exact A.mem_image.2 ⟨φ x, hi, rfl⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E) ∞ N] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem overlapPiece_closure (i : Fin A.n) (j : Fin B.n) :
    IsCompact (closure (overlapPiece φ A B i j : Set E)) ∧
      closure (overlapPiece φ A B i j : Set E) ⊆ transferDomain φ A B i j := by
  let K := closure (B.dom j) ∩ φ ⁻¹' closure (A.dom i)
  have hK : IsCompact K :=
    (B.isCompact_closure_dom j).inter_right (isClosed_closure.preimage φ.continuous)
  have hj : K ⊆ (B.chart j).source := inter_subset_left.trans (B.closure_dom_subset_source j)
  have hImage := hK.image_of_continuousOn ((B.chart j).continuousOn.mono hj)
  have hcl : closure (overlapPiece φ A B i j : Set E) ⊆ B.chart j '' K :=
    closure_minimal (image_mono (inter_subset_inter subset_closure (preimage_mono subset_closure)))
      hImage.isClosed
  refine ⟨hImage.of_isClosed_subset isClosed_closure hcl, hcl.trans ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxj : x ∈ (B.chart j).source := hj hx
  refine ⟨?_, ?_⟩
  · rw [crossTransition, OpenPartialHomeomorph.trans_source]
    refine ⟨(B.chart j).map_source hxj, ?_⟩
    change (B.chart j).symm (B.chart j x) ∈ (liftedChart φ A i).source
    rw [(B.chart j).left_inv hxj]
    have h : φ x ∈ (A.chart i).source := A.closure_dom_subset_source i hx.2
    simpa [liftedChart, OpenPartialHomeomorph.trans_source] using h
  · change (B.chart j).symm (B.chart j x) ∈
      (liftedTriv φ A i).baseSet ∩ (B.triv j).baseSet
    rw [(B.chart j).left_inv hxj]
    exact ⟨A.closure_dom_subset_baseSet i hx.2, B.closure_dom_subset_baseSet j hx.1⟩

variable (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem exists_changeOfVariables (i : Fin A.n) (j : Fin B.n) :
    ∃ L c, Wkp.IsChangeOfVariables k (overlapPiece φ A B i j) (A.image i)
      (crossTransition φ A B i j) L c := by
  have hB := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (B.center j)
  have hP := overlapPiece_closure φ A B i j
  have hsource := hP.2.trans inter_subset_left
  exact Wkp.IsChangeOfVariables.exists_of_isCompact_closure
    (crossTransition φ A B i j).open_source
    (contDiffOn_symm_trans_of_mem_maximalAtlas hB (liftedChart_mem_maximalAtlas φ A i))
    (by simp) (by simp)
    ((crossTransition φ A B i j).injOn.mono (subset_closure.trans hsource))
    (fun y hy ↦ det_fderiv_symm_trans_ne_zero (by simp) hB
      (liftedChart_mem_maximalAtlas φ A i) (hsource hy))
    hP.1 hsource (overlapPiece_maps φ A B i j)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E) ∞ N] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem coordinates_across_base (i : Fin A.n) (j : Fin B.n)
    (s : ∀ x, V x) {y : E} (hy : y ∈ overlapPiece φ A B i j) :
    coefficients φ A B i j y (A.coord i s (crossTransition φ A B i j y)) =
      B.coord j (fun x ↦ s (φ x)) y := by
  obtain ⟨x, ⟨hx, hi⟩, rfl⟩ := hy
  have hxs := B.dom_subset_chart_source j hx
  have hleft := (B.chart j).left_inv hxs
  let t : ∀ x, ((φ : M → N) *ᵖ V) x := fun x ↦ s (φ x)
  change _ = B.coord j t (B.chart j x)
  rw [crossTransition_apply, hleft, A.coord_chart s hi, B.coord_chart t hx]
  unfold coefficients
  rw [hleft]
  have hAi : x ∈ (liftedTriv φ A i).baseSet := A.dom_subset_baseSet i hi
  have hBj := B.dom_subset_baseSet j hx
  let q : TotalSpace F ((φ : M → N) *ᵖ V) := ⟨x, t x⟩
  have heq : (A.triv i ⟨φ x, s (φ x)⟩).2 = (liftedTriv φ A i q).2 := rfl
  refine (congrArg ((liftedTriv φ A i).coordChangeL ℝ (B.triv j) x) heq).trans ?_
  refine (Trivialization.coordChangeL_apply' (R := ℝ) _ _ ⟨hAi, hBj⟩ _).trans ?_
  have hq : q ∈ (liftedTriv φ A i).source := (liftedTriv φ A i).mem_source.2 hAi
  have hpoint : (x, (liftedTriv φ A i q).2) = liftedTriv φ A i q :=
    (liftedTriv φ A i).mk_proj_snd' (x := q) hAi
  rw [hpoint]
  exact congrArg (fun v : TotalSpace F ((φ : M → N) *ᵖ V) ↦ (B.triv j v).2)
    ((liftedTriv φ A i).toOpenPartialHomeomorph.left_inv hq)

private theorem exists_piece_pullbackL (i : Fin A.n) (j : Fin B.n) (m : Fin (finrank ℝ F)) :
    ∃ T : SobolevSection A μ p k →L[ℝ] Wkp μ (overlapPiece φ A B i j) p k,
      ∀ (w : SobolevSection A μ p k) (s : ∀ x, V x),
        (A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.image i)] A.coord i s) →
        (Wkp.value k (T w) : E → ℝ) =ᵐ[μ.restrict (overlapPiece φ A B i j)]
          fun y ↦ (finBasis ℝ F).repr (B.coord j (fun x ↦ s (φ x)) y) m := by
  obtain ⟨L, c, h⟩ := exists_changeOfVariables φ A B k i j
  have hP := overlapPiece_closure φ A B i j
  let C := Wkp.contDiffOnCLMApplyL (p := p) (mu := μ) (transferDomain_open φ A B i j).uniqueDiffOn
    hP.1 hP.2 k (finBasis ℝ F) (finBasis ℝ F) (coefficients_smooth φ A B i j)
  let U : SobolevSection A μ p k →L[ℝ]
      (Fin (finrank ℝ F) → Wkp μ (overlapPiece φ A B i j) p k) :=
    (ContinuousLinearMap.piMap fun _ ↦ Wkp.compL h).comp (A.sectionChartData.componentsL μ p k i)
  refine ⟨(ContinuousLinearMap.proj m).comp (C.comp U), fun w s hs ↦ ?_⟩
  have hU : ∀ l, (Wkp.value k (U w l) : E → ℝ) =ᵐ[μ.restrict (overlapPiece φ A B i j)]
      fun y ↦ Wkp.value k ((w : A.sectionChartData.SobolevData μ p k) i l)
        (crossTransition φ A B i j y) := by
    intro l
    have hUw : U w l = Wkp.compL h ((w : A.sectionChartData.SobolevData μ p k) i l) := by
      change (ContinuousLinearMap.piMap
        (fun _ : Fin (finrank ℝ F) ↦ Wkp.compL h))
        (A.sectionChartData.componentsL μ p k i w) l = _
      rw [ContinuousLinearMap.coe_piMap']
      change Wkp.compL h (A.sectionChartData.componentsL μ p k i w l) = _
      exact congrArg (fun c ↦ Wkp.compL h (c l))
        (A.sectionChartData.componentsL_apply μ p k i w)
    rw [hUw]
    exact Wkp.value_compL_ae h ((w : A.sectionChartData.SobolevData μ p k) i l)
  have hsum : A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.image i)]
      fun y ↦ ∑ l, Wkp.value k ((w : A.sectionChartData.SobolevData μ p k) i l) y •
        finBasis ℝ F l :=
    A.sectionChartData.chartValueL_apply_ae μ p k i w
  have hS := hsum.symm.trans hs
  have hC := Wkp.value_contDiffOnCLMApplyL_ae (transferDomain_open φ A B i j).uniqueDiffOn
    hP.1 hP.2 k (finBasis ℝ F) (finBasis ℝ F) (coefficients_smooth φ A B i j) (U w) m
  filter_upwards [hC, ae_all_iff.2 hU, h.ae_comp hS,
    ae_restrict_mem (overlapPiece φ A B i j).isOpen.measurableSet] with y h₁ h₂ h₃ hy
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, C]
  rw [h₁]
  simp only [h₂, h₃, coordinates_across_base φ A B i j s hy]

private theorem exists_chart_pullbackL (j : Fin B.n) (m : Fin (finrank ℝ F)) :
    ∃ T : SobolevSection A μ p k →L[ℝ] Wkp μ (B.image j) p k,
      ∀ (w : SobolevSection A μ p k) (s : ∀ x, V x),
        (∀ i, A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.image i)] A.coord i s) →
        (Wkp.value k (T w) : E → ℝ) =ᵐ[μ.restrict (B.image j)]
          fun y ↦ (finBasis ℝ F).repr (B.coord j (fun x ↦ s (φ x)) y) m := by
  choose T hT using fun i ↦ exists_piece_pullbackL φ A B μ p k i j m
  choose sec hsec using fun w : SobolevSection A μ p k ↦ SobolevSection.exists_ae_eq_coord w
  obtain ⟨G, hG⟩ := Wkp.exists_continuousLinearMap_value_ae_eq
    (fun i ↦ overlapPiece_le φ A B i j) (overlapPiece_cover φ A B j) T
    (fun w y ↦ (finBasis ℝ F).repr (B.coord j (fun x ↦ sec w (φ x)) y) m)
    (fun i w ↦ hT i w (sec w) (hsec w i))
  refine ⟨G, fun w s hs ↦ ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.2 (overlapPiece_cover φ A B j)) ?_⟩
  rw [Opens.coe_iSup, ae_restrict_iUnion_iff]
  intro i
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.2 (overlapPiece_le φ A B i j)) (hG w),
    hT i w (sec w) (hsec w i), hT i w s (hs i)] with y h₁ h₂ h₃
  exact h₁.trans (h₂.symm.trans h₃)

private def pullbackDataL : SobolevSection A μ p k →L[ℝ] B.sectionChartData.SobolevData μ p k :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun m ↦
    (exists_chart_pullbackL φ A B μ p k j m).choose

private theorem chartValueL_pullbackDataL_ae {w : SobolevSection A μ p k} {s : ∀ x, V x}
    (hs : ∀ i, A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.image i)] A.coord i s)
    (j : Fin B.n) :
    B.sectionChartData.chartValueL μ p k j (pullbackDataL φ A B μ p k w)
      =ᵐ[μ.restrict (B.image j)] B.coord j (fun x ↦ s (φ x)) := by
  refine (B.sectionChartData.chartValueL_ae_eq_coord μ p k fun m ↦ ?_).trans
    (B.sectionChartData_coord_ae_eq μ j _)
  filter_upwards [(exists_chart_pullbackL φ A B μ p k j m).choose_spec w s hs,
    B.sectionChartData_coord_ae_eq μ j (fun x ↦ s (φ x))] with y h₁ h₂
  change (Wkp.value k ((exists_chart_pullbackL φ A B μ p k j m).choose w) : E → ℝ) y =
    (finBasis ℝ F).coord m (B.sectionChartData.coord j (fun x ↦ s (φ x)) y)
  simpa only [Basis.coord_apply, h₂] using h₁

/-- Pullback along a smooth base diffeomorphism is bounded between the native Sobolev norms of
arbitrary finite atlases of the original bundle and the actual pullback bundle. -/
def pullbackL : SobolevSection A μ p k →L[ℝ] SobolevSection B μ p k :=
  (pullbackDataL φ A B μ p k).codRestrict _ fun w ↦ by
    obtain ⟨s, hs⟩ := SobolevSection.exists_ae_eq_coord w
    exact (B.sectionChartData.mem_sobolevSections_iff μ p k).2
      ⟨fun x ↦ s (φ x), fun j ↦ (chartValueL_pullbackDataL_ae φ A B μ p k hs j).trans
        (B.sectionChartData_coord_ae_eq μ j _).symm⟩

/-- The chart readings of the pullback are those of the pullback of any section representative. -/
theorem chartValueL_pullbackL_ae {w : SobolevSection A μ p k} {s : ∀ x, V x}
    (hs : ∀ i, A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.image i)] A.coord i s)
    (j : Fin B.n) :
    B.sectionChartData.chartValueL μ p k j (pullbackL φ A B μ p k w)
      =ᵐ[μ.restrict (B.image j)] B.coord j (fun x ↦ s (φ x)) :=
  chartValueL_pullbackDataL_ae φ A B μ p k hs j

section Inverse

private def sectionEquiv : (∀ z, V z) ≃ (∀ x, ((φ : M → N) *ᵖ V) x) :=
  Equiv.piCongrLeft' V φ.toEquiv.symm

private abbrev doubleBundle := (φ.symm : N → M) *ᵖ ((φ : M → N) *ᵖ V)

private def doubleAtlas : FiniteBundleAtlas E N F (doubleBundle (V := V) φ) :=
  A.ofBaseSet fun i y hy ↦ by
    change φ (φ.symm y) ∈ (trivializationAt F V (φ (φ.symm (A.center i)))).baseSet
    simpa only [φ.apply_symm_apply] using A.closure_dom_subset_baseSet i hy

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E) ∞ N] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem doubleAtlas_coord (i : Fin A.n) (s : ∀ x, V x) {y : E}
    (hy : y ∈ A.image i) :
    (doubleAtlas φ A).coord i (fun x ↦ s (φ (φ.symm x))) y = A.coord i s y := by
  obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
  let t : ∀ x, doubleBundle (V := V) φ x := fun x ↦ s (φ (φ.symm x))
  change (doubleAtlas φ A).coord i t ((doubleAtlas φ A).chart i x) = A.coord i s (A.chart i x)
  have hC : x ∈ (doubleAtlas φ A).dom i := hx
  rw [(doubleAtlas φ A).coord_chart t hC, A.coord_chart s hx]
  change ((trivializationAt F V (φ (φ.symm (A.center i))))
    ⟨φ (φ.symm x), s (φ (φ.symm x))⟩).2 = _
  rw [φ.apply_symm_apply, φ.apply_symm_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [∀ x, Module ℝ (V x)]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem doubleAtlas_image (i : Fin A.n) : (doubleAtlas φ A).image i = A.image i :=
  A.image_ofBaseSet i

private def forgetDoubleSection (t : ∀ x, doubleBundle (V := V) φ x) : ∀ x, V x :=
  (sectionEquiv φ).symm ((sectionEquiv (V := ((φ : M → N) *ᵖ V)) φ.symm).symm t)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] in
private theorem doubleSection_apply_forget (t : ∀ x, doubleBundle (V := V) φ x) :
    (fun x ↦ forgetDoubleSection φ t (φ (φ.symm x))) = t := by
  change sectionEquiv (V := ((φ : M → N) *ᵖ V)) φ.symm
    (sectionEquiv φ (forgetDoubleSection φ t)) = t
  rw [forgetDoubleSection, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem isCoeffMap_forgetDouble :
    (doubleAtlas φ A).sectionChartData.IsCoeffMap A.sectionChartData (forgetDoubleSection φ) := by
  intro i
  change Fin A.n at i
  refine ⟨i, univ, fun _ ↦ 1, ?_, A.isCompact_closure_image i, isOpen_univ,
    subset_univ _, contDiffOn_const, fun t y hy ↦ ?_⟩
  · exact (doubleAtlas_image φ A i).ge
  change y ∈ A.image i at hy
  have hImage : ((doubleAtlas φ A).image i : Set E) = (A.image i : Set E) :=
    congrArg SetLike.coe (doubleAtlas_image φ A i)
  have hy' : y ∈ (doubleAtlas φ A).image i := hImage.symm.subset hy
  rw [A.sectionChartData_coord_of_mem _ hy, (doubleAtlas φ A).sectionChartData_coord_of_mem _ hy',
    one_apply_eq_self]
  have h := doubleAtlas_coord φ A i (forgetDoubleSection φ t) hy
  rw [doubleSection_apply_forget] at h
  exact h.symm

private def reverseL : SobolevSection B μ p k →L[ℝ] SobolevSection A μ p k :=
  ((isCoeffMap_forgetDouble φ A).mapL μ p k).comp
    (pullbackL φ.symm B (doubleAtlas φ A) μ p k)

private theorem chartValueL_reverseL_ae {w : SobolevSection B μ p k}
    {t : ∀ x, ((φ : M → N) *ᵖ V) x}
    (ht : ∀ i, B.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (B.image i)] B.coord i t)
    (i : Fin A.n) :
    A.sectionChartData.chartValueL μ p k i (reverseL φ A B μ p k w) =ᵐ[μ.restrict (A.image i)]
      A.coord i ((sectionEquiv φ).symm t) := by
  let u := pullbackL φ.symm B (doubleAtlas φ A) μ p k w
  let s : ∀ x, doubleBundle (V := V) φ x := sectionEquiv (V := ((φ : M → N) *ᵖ V)) φ.symm t
  have hs : ∀ j, (doubleAtlas φ A).sectionChartData.chartValueL μ p k j u =ᵐ[
      μ.restrict ((doubleAtlas φ A).image j)] (doubleAtlas φ A).sectionChartData.coord j s := by
    intro j
    exact (chartValueL_pullbackL_ae φ.symm B (doubleAtlas φ A) μ p k ht j).trans
      ((doubleAtlas φ A).sectionChartData_coord_ae_eq μ j s).symm
  have hsec : forgetDoubleSection φ s = (sectionEquiv φ).symm t := by
    dsimp only [s, forgetDoubleSection]
    rw [Equiv.symm_apply_apply]
  change A.sectionChartData.chartValueL μ p k i ((isCoeffMap_forgetDouble φ A).mapL μ p k u)
    =ᵐ[μ.restrict (A.image i)] A.coord i ((sectionEquiv φ).symm t)
  have h := (isCoeffMap_forgetDouble φ A).chartValueL_mapL_ae_coord hs i
  rw [hsec] at h
  exact h.trans (A.sectionChartData_coord_ae_eq μ i _)

/-- Native Sobolev norms of independent finite atlases are equivalent under smooth base pullback. -/
def pullbackEquiv : SobolevSection A μ p k ≃L[ℝ] SobolevSection B μ p k where
  toLinearEquiv := LinearEquiv.ofLinearMap (pullbackL φ A B μ p k).toLinearMap
    (reverseL φ A B μ p k).toLinearMap
    (by
      ext w : 1
      obtain ⟨t, ht⟩ := SobolevSection.exists_ae_eq_coord w
      have h := chartValueL_pullbackL_ae φ A B μ p k (chartValueL_reverseL_ae φ A B μ p k ht)
      have hsec : (fun x ↦ (sectionEquiv φ).symm t (φ x)) = t := (sectionEquiv φ).apply_symm_apply t
      rw [hsec] at h
      exact B.sectionChartData.eq_of_chartValueL_ae_eq fun i ↦ (h i).trans (ht i).symm)
    (by
      ext w : 1
      obtain ⟨s, hs⟩ := SobolevSection.exists_ae_eq_coord w
      have ht : ∀ i, B.sectionChartData.chartValueL μ p k i (pullbackL φ A B μ p k w)
          =ᵐ[μ.restrict (B.image i)] B.coord i (sectionEquiv φ s) :=
        chartValueL_pullbackL_ae φ A B μ p k hs
      have h := chartValueL_reverseL_ae φ A B μ p k ht
      simp only [Equiv.symm_apply_apply] at h
      exact A.sectionChartData.eq_of_chartValueL_ae_eq fun i ↦ (h i).trans (hs i).symm)
  continuous_toFun := (pullbackL φ A B μ p k).continuous
  continuous_invFun := (reverseL φ A B μ p k).continuous

/-- The equivalence pulls back an arbitrary representative, with exact chart readings. -/
theorem chartValueL_pullbackEquiv_ae {w : SobolevSection A μ p k} {s : ∀ x, V x}
    (hs : ∀ i, A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.image i)] A.coord i s)
    (j : Fin B.n) :
    B.sectionChartData.chartValueL μ p k j (pullbackEquiv φ A B μ p k w)
      =ᵐ[μ.restrict (B.image j)] B.coord j (fun x ↦ s (φ x)) :=
  chartValueL_pullbackL_ae φ A B μ p k hs j

/-- The inverse equivalence reads representatives by the inverse base diffeomorphism. -/
theorem chartValueL_pullbackEquiv_symm_ae {w : SobolevSection B μ p k} {s : ∀ x, V x}
    (hs : ∀ i, B.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (B.image i)]
      B.coord i (fun x ↦ s (φ x))) (j : Fin A.n) :
    A.sectionChartData.chartValueL μ p k j ((pullbackEquiv φ A B μ p k).symm w)
      =ᵐ[μ.restrict (A.image j)] A.coord j s := by
  have ht : ∀ i, B.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (B.image i)]
      B.coord i (sectionEquiv φ s) := hs
  change A.sectionChartData.chartValueL μ p k j (reverseL φ A B μ p k w)
    =ᵐ[μ.restrict (A.image j)] A.coord j s
  have h := chartValueL_reverseL_ae φ A B μ p k ht j
  rwa [Equiv.symm_apply_apply] at h

end Inverse

end TauCeti.SobolevSection
