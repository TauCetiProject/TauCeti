/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.RelativePL.ChartExtensions
public import TauCeti.Geometry.Manifold.SmoothTriangulation.RelativePL.ChartEstimates
public import TauCeti.Geometry.Manifold.SmoothTriangulation.RelativePL.ChartPolyhedra
public import TauCeti.Geometry.Manifold.SmoothTriangulation.RelativePL.ChartCover
public import TauCeti.Geometry.Manifold.SmoothTriangulation.RelativePL.CompactOnto
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Match
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Data.Set.Image
public import TauCeti.Geometry.Manifold.SmoothTriangulation.RelativePL.Matching
public import TauCeti.Geometry.Manifold.SmoothTriangulation.RelativePL.ChartPreparation
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.PL.Refinement
public import TauCeti.Geometry.Manifold.SmoothTriangulation.RelativePL.Coordinates
import TauCeti.Geometry.Manifold.SmoothTriangulation.Refinement

/-!
# One step of simultaneous relative rectification
-/

section

public section

noncomputable section

open Set Function Filter Metric AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.SetLike
open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {α ι κ E M V : Type*} [Finite α] [Fintype ι] [Fintype κ]
  [LinearOrder α] [LinearOrder ι] [LinearOrder κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {B : AbstractSimplicialComplex α} {K : AbstractSimplicialComplex ι}
    {L : AbstractSimplicialComplex κ}

omit [Fintype ι] in
private theorem BufferedChartCore.exists_extensions [Finite ι] {x₀ : M}
    (d : BufferedChartCore 𝓘(ℝ, E) x₀) {a : Realization K → M} (ha : Continuous a)
    {e : M → V} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) :
    Nonempty (AmbientChartData 𝓘(ℝ, E) ∞ a x₀
      (thickening (d.radius / 2) d.core) d.patch d.cutoff e) := by
  have hW := closure_thickening_subset_cthickening (d.radius / 2) d.core
  have hWc := (d.compact_core.cthickening (r := d.radius / 2)).of_isClosed_subset
    isClosed_closure hW
  have hWt := hW.trans ((cthickening_mono (half_le_self d.radius_pos.le) _).trans
    (d.buffer.trans d.patch_target))
  exact exists_extensions_for_chart_rectification ha hWc hWt d.compact_patch
    d.patch_target d.smooth_cutoff d.cutoff_unit d.cutoff_support he

/-- For a pair already fine around the chart patch, simultaneous rectification gives actual
homeomorphisms, a finite PL matching containing both the old matching and the new core, and
arbitrarily small ambient errors in the pre-step barycentric coordinates. If an earlier compact
set already lies in the interior of the matching, it stays covered along with the new inner core. -/
theorem exists_buffered_paired_chart_step {x₀ : M} (d : BufferedChartCore 𝓘(ℝ, E) x₀)
    {f : Realization K ≃ₜ M} {g : Realization L ≃ₜ M}
    (hf : IsStarMImmersion 𝓘(ℝ, E) ∞ f) (hg : IsStarMImmersion 𝓘(ℝ, E) ∞ g)
    {i : α ↪o ι} {j : α ↪o κ}
    (hi : B.toPreAbstractSimplicialComplex.map i ≤ K.toPreAbstractSimplicialComplex)
    (hj : B.toPreAbstractSimplicialComplex.map j ≤ L.toPreAbstractSimplicialComplex)
    (hm : ∀ z, f ((SimplicialMap.ofMapLE i hi).realizationMap z) =
      g ((SimplicialMap.ofMapLE j hj).realizationMap z))
    (hff : ∀ ρ : Face K, (∃ z, f (faceInclusion K ρ z) ∈
      (extChartAt 𝓘(ℝ, E) x₀).source ∩ extChartAt 𝓘(ℝ, E) x₀ ⁻¹' d.patch) →
      range (f ∘ faceInclusion K ρ) ⊆ (extChartAt 𝓘(ℝ, E) x₀).source)
    (hgf : ∀ ρ : Face L, (∃ z, g (faceInclusion L ρ z) ∈
      (extChartAt 𝓘(ℝ, E) x₀).source ∩ extChartAt 𝓘(ℝ, E) x₀ ⁻¹' d.patch) →
      range (g ∘ faceInclusion L ρ) ⊆ (extChartAt 𝓘(ℝ, E) x₀).source)
    {e : M → V} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) (hei : Injective e)
    {C : Set M} (hC : IsCompact C)
    (hcover : C ⊆ f '' interior (range (SimplicialMap.ofMapLE i hi).realizationMap))
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (k : ℕ) (hk : k ≠ 0) (F : Realization (K.edgewiseSubdivision k) ≃ₜ M)
      (G : Realization (L.edgewiseSubdivision k) ≃ₜ M)
      (P : Geometry.SimplicialComplex ℝ (K.EdgewiseVertex k → ℝ)),
      let q := edgewiseSubdivisionRealizationHomeomorph K hk
      let q' := edgewiseSubdivisionRealizationHomeomorph L hk
      let S :=
        range (SimplicialMap.ofMapLE _ (map_edgewiseSubdivision_le (k := k) hi)).realizationMap ∪
        F ⁻¹' d.coreRegion
      let u := fun y => e (F y) - e (f (q y))
      let v := fun y => e (G y) - e (g (q' y))
      IsStarMImmersion 𝓘(ℝ, E) ∞ F ∧ IsStarMImmersion 𝓘(ℝ, E) ∞ G ∧
      P.faces.Finite ∧ P.space = (fun y : Realization (K.edgewiseSubdivision k) =>
        (y.val : K.EdgewiseVertex k → ℝ)) '' S ∧
      TauCeti.AbstractSimplicialComplex.IsPLOnCoords (F.trans G.symm) S ∧
      C ∪ d.innerRegion ⊆ F '' interior S ∧
      (∀ z : Realization (B.edgewiseSubdivision k),
        F ((SimplicialMap.ofMapLE _ (map_edgewiseSubdivision_le (k := k) hi)).realizationMap z) =
          G ((SimplicialMap.ofMapLE _ (map_edgewiseSubdivision_le (k := k) hj)).realizationMap z)) ∧
      (∀ y, ‖u y‖ < ε) ∧ (∀ y z, ‖u y - u z‖ ≤ (ε : ℝ) * ‖((q y).val : ι → ℝ) - (q z).val‖) ∧
      (∀ y, ‖v y‖ < ε) ∧ (∀ y z, ‖v y - v z‖ ≤ (ε : ℝ) * ‖((q' y).val : κ → ℝ) - (q' z).val‖) := by
  obtain ⟨df⟩ := d.exists_extensions f.continuous he
  obtain ⟨dg⟩ := d.exists_extensions g.continuous he
  have hAc : d.core ⊆ d.patch := (self_subset_cthickening d.core).trans d.buffer
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  obtain ⟨a, ha, ha'⟩ := d.exists_pos_union_subset_image_interior he.continuous hei f hC hcover
  let b : ℝ≥0 := min ε a.toNNReal
  have haNN : (a.toNNReal : ℝ) = a := Real.coe_toNNReal a ha.le
  have hb : 0 < b := lt_min hε (by exact_mod_cast (show (0 : ℝ) < a.toNNReal by rwa [haNN]))
  obtain ⟨k, hk, F₀, G₀, hF, hFi, hG, hGi, hu, hul, hv, hvl, hFa, hGa, hmatch⟩ :=
    (show ∀ᶠ k in atTop, _ from (eventually_ne_atTop (0 : ℕ)).and
      (eventually_exists_synchronized_manifold_rectifications hi hj hm hf hg hn
        f.injective g.injective
        d.radius_pos d.buffer d.plateau_pos d.smooth_cutoff d.cutoff_unit
          d.cutoff_support d.cutoff_one
        hAc (inter_subset_left.trans d.patch_target) hff hgf df dg hb)).exists
  let q := edgewiseSubdivisionRealizationHomeomorph K hk
  let q' := edgewiseSubdivisionRealizationHomeomorph L hk
  let F := homeomorphOfContinuousInjectiveOfHomeomorph E (q.trans f) F₀ hF.continuous hFi
  let G := homeomorphOfContinuousInjectiveOfHomeomorph E (q'.trans g) G₀ hG.continuous hGi
  have hF₀ : ⇑F = F₀ :=
    funext (homeomorphOfContinuousInjectiveOfHomeomorph_apply E (q.trans f) F₀ _ _)
  have hG₀ : ⇑G = G₀ :=
    funext (homeomorphOfContinuousInjectiveOfHomeomorph_apply E (q'.trans g) G₀ _ _)
  have hq : ⇑q = edgewiseSubdivisionRealizationMap K k :=
    funext (edgewiseSubdivisionRealizationHomeomorph_apply hk)
  let i' := SimplicialMap.ofMapLE _ (map_edgewiseSubdivision_le (k := k) hi)
  have hmatch' : ∀ z : Realization (B.edgewiseSubdivision k),
      F ((SimplicialMap.ofMapLE _ (map_edgewiseSubdivision_le (k := k) hi)).realizationMap z) =
        G ((SimplicialMap.ofMapLE _ (map_edgewiseSubdivision_le (k := k) hj)).realizationMap z)
          := by
    simpa only [hF₀, hG₀] using hmatch
  obtain ⟨P, hPf, hP, hPL⟩ := exists_matched_union_chart_core
    (B := B.edgewiseSubdivision k) (K := K.edgewiseSubdivision k) (L := L.edgewiseSubdivision k)
    (i := EdgewiseVertex.map (k := k) (e := i) hi)
    (j := EdgewiseVertex.map (k := k) (e := j) hj)
    (map_edgewiseSubdivision_le (k := k) hi) (map_edgewiseSubdivision_le (k := k) hj)
    (F := F) (G := G) hmatch' (extChartAt 𝓘(ℝ, E) x₀) (A := d.core) d.polyhedral d.core_target
    (by rw [hF₀]; exact hFa) (by rw [hG₀]; exact hGa)
  have hS : q '' range i'.realizationMap = range (SimplicialMap.ofMapLE i hi).realizationMap := by
    rw [← range_comp]
    simpa only [hq, id_comp] using
      range_comp_edgewiseSubdivisionRealizationMap_ofMapLE hi hk
        (id : Realization K → Realization K)
  have hcov := ha' (q.symm.trans F) fun z => by
    rw [dist_eq_norm, Homeomorph.trans_apply, hF₀]
    have hn := hu (q.symm z)
    dsimp only at hn
    rw [← hq, q.apply_symm_apply] at hn
    have hbA : (b : ℝ) ≤ a.toNNReal := by exact_mod_cast min_le_right ε a.toNNReal
    exact hn.trans_le (hbA.trans_eq haNN)
  have hsets : range (SimplicialMap.ofMapLE i hi).realizationMap ∪
    (q.symm.trans F) ⁻¹' d.coreRegion =
      q '' (range i'.realizationMap ∪ F ⁻¹' d.coreRegion) := by
    change _ ∪ q.symm ⁻¹' (F ⁻¹' d.coreRegion) = _
    rw [image_union, hS, q.preimage_symm]
  rw [hsets, ← q.image_interior, image_image] at hcov
  have hcov' : C ∪ d.innerRegion ⊆
    F '' interior (range i'.realizationMap ∪ F ⁻¹' d.coreRegion) := by
    simpa only [comp_def, Homeomorph.trans_apply, Homeomorph.symm_apply_apply] using hcov
  have hbε : (b : ℝ) ≤ ε := by exact_mod_cast min_le_left ε a.toNNReal
  refine ⟨k, hk, F, G, P, by simpa only [hF₀, min_self] using hF,
    by simpa only [hG₀, min_self] using hG, hPf,
    by simpa only [BufferedChartCore.coreRegion] using hP,
    by simpa only [BufferedChartCore.coreRegion] using hPL, hcov', hmatch', ?_, ?_, ?_, ?_⟩
  · intro y
    simpa only [hF₀, edgewiseSubdivisionRealizationHomeomorph_apply] using (hu y).trans_le hbε
  · intro y z
    simpa only [hF₀, edgewiseSubdivisionRealizationHomeomorph_apply] using
      (hul y z).trans (mul_le_mul_of_nonneg_right hbε (norm_nonneg _))
  · intro y
    simpa only [hG₀, edgewiseSubdivisionRealizationHomeomorph_apply] using (hv y).trans_le hbε
  · intro y z
    simpa only [hG₀, edgewiseSubdivisionRealizationHomeomorph_apply] using
      (hvl y z).trans (mul_le_mul_of_nonneg_right hbε (norm_nonneg _))

end TauCeti

end

end

end

section

public section

open Set Function

namespace TauCeti

variable {B X Y X' Y' M : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace M]

/-- The old matching survives in original coordinates if the new parametrizations
still agree on its common refinement. The enlarged matching may contain new points. -/
theorem comparison_eq_on_transported_matching
    {f : X ≃ₜ M} {g : Y ≃ₜ M} {F : X' ≃ₜ M} {G : Y' ≃ₜ M}
    {q : X' ≃ₜ X} {r : Y' ≃ₜ Y} {i : B → X'} {j : B → Y'}
    {S : Set X} {T : Set X'}
    (hS : range (q ∘ i) = S) (hT : range i ⊆ T)
    (hold : ∀ z, f (q (i z)) = g (r (j z))) (hnew : ∀ z, F (i z) = G (j z)) :
    MapsTo q.symm S T ∧ EqOn (fun x => r (G.symm (F (q.symm x)))) (g.symm ∘ f) S := by
  constructor
  · intro x hx
    rw [← hS] at hx
    obtain ⟨z, rfl⟩ := hx
    simpa only [comp_apply, q.symm_apply_apply] using hT (mem_range_self z)
  · intro x hx
    rw [← hS] at hx
    obtain ⟨z, rfl⟩ := hx
    simp only [comp_apply, q.symm_apply_apply]
    rw [hnew z, G.symm_apply_apply, hold z, g.symm_apply_apply]

end TauCeti

end

end

section

public section

noncomputable section

open Set Function _root_.AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.SetLike
open scoped ContDiff Manifold NNReal

namespace TauCeti

open TauCeti.AbstractSimplicialComplex

attribute [local instance] Classical.decEq

universe u v

variable {ι : Type u} {κ : Type v} {E M V : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K : _root_.AbstractSimplicialComplex ι} {L : _root_.AbstractSimplicialComplex κ}

/-- One chart can be adjoined to a finite polyhedral matching. The original matching is
preserved pointwise when read through the returned reference homeomorphisms. Errors are
measured in the input barycentric coordinates, before either preparatory refinement. -/
theorem exists_relative_paired_chart_step {x₀ : M} (d : BufferedChartCore 𝓘(ℝ, E) x₀)
    {f : Realization K ≃ₜ M} {g : Realization L ≃ₜ M}
    (hf : IsStarMImmersion 𝓘(ℝ, E) ∞ f) (hg : IsStarMImmersion 𝓘(ℝ, E) ∞ g)
    {S : Set (Realization K)} {P : Geometry.SimplicialComplex ℝ (ι → ℝ)}
    (hPf : P.faces.Finite) (hP : P.space = (fun x : Realization K => (x.val : ι → ℝ)) '' S)
    (hm : IsPLOnCoords (f.trans g.symm) S)
    {e : M → V} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) (hei : Injective e)
    {C : Set M} (hC : IsCompact C) (hcover : C ⊆ f '' interior S) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (β : Type u) (γ : Type v) (FB : Fintype β) (FC : Fintype γ)
      (K' : _root_.AbstractSimplicialComplex β) (L' : _root_.AbstractSimplicialComplex γ)
      (q : Realization K' ≃ₜ Realization K) (r : Realization L' ≃ₜ Realization L)
      (F : Realization K' ≃ₜ M) (G : Realization L' ≃ₜ M)
      (T : Set (Realization K')) (P' : Geometry.SimplicialComplex ℝ (β → ℝ)),
      letI := FB
      letI := FC
      let u := fun y => e (F y) - e (f (q y))
      let v := fun y => e (G y) - e (g (r y))
      IsPLHomeomorph q ∧ IsPLHomeomorph r ∧
      HasInverseCoordinateBound q ∧ HasInverseCoordinateBound r ∧
      IsStarMImmersion 𝓘(ℝ, E) ∞ F ∧ IsStarMImmersion 𝓘(ℝ, E) ∞ G ∧
      P'.faces.Finite ∧ P'.space = (fun y : Realization K' => (y.val : β → ℝ)) '' T ∧
      IsPLOnCoords (F.trans G.symm) T ∧ C ∪ d.innerRegion ⊆ F '' interior T ∧
      MapsTo q.symm S T ∧
      EqOn (fun x => r (G.symm (F (q.symm x)))) (g.symm ∘ f) S ∧
      (∀ y, ‖u y‖ < ε) ∧ (∀ y z, ‖u y - u z‖ ≤ (ε : ℝ) * ‖((q y).val : ι → ℝ) - (q z).val‖) ∧
      (∀ y, ‖v y‖ < ε) ∧ (∀ y z, ‖v y - v z‖ ≤ (ε : ℝ) * ‖((r y).val : κ → ℝ) - (r z).val‖) := by
  obtain ⟨J, J', hJ, hJ', hJf, hJ'f, D, hDf, a, b, c, i, j, hi, hj, hS, hcmp⟩ :=
    hm.exists_ordered_matched_coordinate_refinements hPf hP
  let : LinearOrder D.vertices := a
  let : LinearOrder J.vertices := b
  let : LinearOrder J'.vertices := c
  let : LE D.vertices := a.toLE
  let : LE J.vertices := b.toLE
  let : LE J'.vertices := c.toLE
  let : DecidableEq J.vertices := b.toDecidableEq
  let : DecidableEq J'.vertices := c.toDecidableEq
  let : Fintype D.vertices := (Geometry.SimplicialComplex.finite_vertices hDf).fintype
  let : Fintype J.vertices := (Geometry.SimplicialComplex.finite_vertices hJf).fintype
  let : Fintype J'.vertices := (Geometry.SimplicialComplex.finite_vertices hJ'f).fintype
  let q₀ := hJ.coordinateRealizationHomeomorph hJf
  let r₀ := hJ'.coordinateRealizationHomeomorph hJ'f
  let f₀ := q₀.trans f
  let g₀ := r₀.trans g
  have hf₀ : IsStarMImmersion 𝓘(ℝ, E) ∞ f₀ := by
    have h : ⇑f₀ = f ∘ q₀ := funext (Homeomorph.trans_apply q₀ f)
    rw [h]
    exact hJ.isStarMImmersion_comp_coordinateRealizationHomeomorph hJf hf
  have hg₀ : IsStarMImmersion 𝓘(ℝ, E) ∞ g₀ := by
    have h : ⇑g₀ = g ∘ r₀ := funext (Homeomorph.trans_apply r₀ g)
    rw [h]
    exact hJ'.isStarMImmersion_comp_coordinateRealizationHomeomorph hJ'f hg
  have hm₀ : ∀ z, f₀ ((SimplicialMap.ofMapLE i hi).realizationMap z) =
      g₀ ((SimplicialMap.ofMapLE j hj).realizationMap z) := by
    intro z
    simp only [f₀, g₀, Homeomorph.trans_apply]
    rw [hcmp z, Homeomorph.trans_apply, g.apply_symm_apply]
  obtain ⟨k, hk, hf₁, hg₁, hql, hrl, hrange, hfine, hgine, hm₁⟩ :=
    exists_prepared_matched_edgewise_subdivision (B := D.vertexScheme)
      (K := J.vertexScheme) (L := J'.vertexScheme) (i := i) (j := j)
      hf₀ hg₀ hi hj hm₀ x₀ d.compact_patch d.patch_target
  let q₁ := edgewiseSubdivisionRealizationHomeomorph J.vertexScheme hk
  let r₁ := edgewiseSubdivisionRealizationHomeomorph J'.vertexScheme hk
  let f₁ := q₁.trans f₀
  let g₁ := r₁.trans g₀
  let Q := q₁.trans q₀
  let R := r₁.trans r₀
  let i₁ := EdgewiseVertex.map (k := k) hi
  let j₁ := EdgewiseVertex.map (k := k) hj
  let hi₁ := map_edgewiseSubdivision_le (k := k) hi
  let hj₁ := map_edgewiseSubdivision_le (k := k) hj
  let I₁ := SimplicialMap.ofMapLE i₁ hi₁
  let J₁ := SimplicialMap.ofMapLE j₁ hj₁
  let : Finite (D.vertexScheme.EdgewiseVertex k) := inferInstance
  let : Fintype (J.vertexScheme.EdgewiseVertex k) := Fintype.ofFinite _
  let : Fintype (J'.vertexScheme.EdgewiseVertex k) := Fintype.ofFinite _
  have hQR : range (Q ∘ I₁.realizationMap) = S := by
    have heq : ⇑Q = q₀ ∘ q₁ := funext (Homeomorph.trans_apply q₁ q₀)
    rw [heq, comp_assoc, range_comp, hrange, ← range_comp]
    exact hS
  have hcov₁ : C ⊆ f₁ '' interior (range I₁.realizationMap) := by
    have heq : Q '' range I₁.realizationMap = S := by rwa [← range_comp]
    rw [← heq, ← Q.image_interior, image_image] at hcover
    have he : (fun x => f (Q x)) = ⇑f₁ := by
      funext z
      simp only [f₁, Q, f₀, Homeomorph.trans_apply]
    rwa [he] at hcover
  have hQc := (hasInverseCoordinateBound_edgewiseSubdivision (K := J.vertexScheme) hk).trans
    (hasInverseCoordinateBound_coordinateSubdivision hJ hJf)
  have hRc := (hasInverseCoordinateBound_edgewiseSubdivision (K := J'.vertexScheme) hk).trans
    (hasInverseCoordinateBound_coordinateSubdivision hJ' hJ'f)
  have hQc' := hQc
  have hRc' := hRc
  obtain ⟨A, _, hQA⟩ := hQc'
  obtain ⟨B, _, hRB⟩ := hRc'
  obtain ⟨η, hη, hηε, hAu, hBv⟩ := exists_pos_scaled_coordinate_tolerance hε A B
  let dJ : DecidableEq (J.vertexScheme.EdgewiseVertex k) := inferInstance
  let dJ' : DecidableEq (J'.vertexScheme.EdgewiseVertex k) := inferInstance
  let rI := @SimplicialMap.realizationMap _ _ dJ _ _ I₁
  let rJ := @SimplicialMap.realizationMap _ _ dJ' _ _ J₁
  obtain ⟨a', b', c', i₁', j₁', hi₁', hj₁', hI, hJ₁⟩ :=
    exists_ordered_simplicial_match I₁ J₁
      (by simpa only [I₁, SimplicialMap.coe_ofMapLE] using i₁.injective)
      (by simpa only [J₁, SimplicialMap.coe_ofMapLE] using j₁.injective)
  let : LinearOrder (D.vertexScheme.EdgewiseVertex k) := a'
  let : LinearOrder (J.vertexScheme.EdgewiseVertex k) := b'
  let : LinearOrder (J'.vertexScheme.EdgewiseVertex k) := c'
  let : LE (D.vertexScheme.EdgewiseVertex k) := a'.toLE
  let : LE (J.vertexScheme.EdgewiseVertex k) := b'.toLE
  let : LE (J'.vertexScheme.EdgewiseVertex k) := c'.toLE
  let : DecidableEq (J.vertexScheme.EdgewiseVertex k) := b'.toDecidableEq
  let : DecidableEq (J'.vertexScheme.EdgewiseVertex k) := c'.toDecidableEq
  have hI' : ⇑(SimplicialMap.ofMapLE i₁' hi₁').realizationMap = ⇑rI := hI
  have hJ₁' : ⇑(SimplicialMap.ofMapLE j₁' hj₁').realizationMap = ⇑rJ := hJ₁
  have hm₁' (z : Realization (D.vertexScheme.edgewiseSubdivision k)) :
      f₁ ((SimplicialMap.ofMapLE i₁' hi₁').realizationMap z) =
        g₁ ((SimplicialMap.ofMapLE j₁' hj₁').realizationMap z) := by
    rw [hI', hJ₁']
    exact hm₁ z
  have hcov₁' : C ⊆ f₁ '' interior (range (SimplicialMap.ofMapLE i₁' hi₁').realizationMap) := by
    rw [hI']
    exact hcov₁
  obtain ⟨m, hm, F, G, P', hF, hG, hPf', hP', hPL, hcov, hmatch, hu, hul, hv, hvl⟩ :=
    exists_buffered_paired_chart_step d (B := D.vertexScheme.edgewiseSubdivision k)
      (K := J.vertexScheme.edgewiseSubdivision k) (L := J'.vertexScheme.edgewiseSubdivision k)
      (i := i₁') (j := j₁') (f := f₁) (g := g₁) hf₁ hg₁ hi₁' hj₁' hm₁' hfine hgine
      he hei hC hcov₁' hη
  let K' := (J.vertexScheme.edgewiseSubdivision k).edgewiseSubdivision m
  let L' := (J'.vertexScheme.edgewiseSubdivision k).edgewiseSubdivision m
  let q₂ := edgewiseSubdivisionRealizationHomeomorph (J.vertexScheme.edgewiseSubdivision k) hm
  let r₂ := edgewiseSubdivisionRealizationHomeomorph (J'.vertexScheme.edgewiseSubdivision k) hm
  let q := q₂.trans Q
  let r := r₂.trans R
  let i₂ := SimplicialMap.ofMapLE _ (map_edgewiseSubdivision_le (k := m) hi₁')
  let j₂ := SimplicialMap.ofMapLE _ (map_edgewiseSubdivision_le (k := m) hj₁')
  let T := range i₂.realizationMap ∪ F ⁻¹' d.coreRegion
  let FB : Fintype ((J.vertexScheme.edgewiseSubdivision k).EdgewiseVertex m) := Fintype.ofFinite _
  let FC : Fintype ((J'.vertexScheme.edgewiseSubdivision k).EdgewiseVertex m) := Fintype.ofFinite _
  have hqR : range (q ∘ i₂.realizationMap) = S := by
    have hq₂ : ⇑q₂ = edgewiseSubdivisionRealizationMap _ m := funext
      (edgewiseSubdivisionRealizationHomeomorph_apply hm)
    have ht : ⇑q = Q ∘ q₂ := funext (Homeomorph.trans_apply q₂ Q)
    rw [ht, comp_assoc, hq₂, range_comp_edgewiseSubdivisionRealizationMap_ofMapLE hi₁' hm Q, hI']
    exact hQR
  have hold : ∀ z, f (q (i₂.realizationMap z)) = g (r (j₂.realizationMap z)) := by
    intro z
    simpa only [q, r, Q, R, q₂, r₂, i₂, j₂, f₁, f₀, g₁, g₀, Homeomorph.trans_apply,
      edgewiseSubdivisionRealizationHomeomorph_apply,
        edgewiseSubdivisionRealizationMap_realizationMap_ofMapLE]
      using hm₁' (edgewiseSubdivisionRealizationMap _ m z)
  obtain ⟨hmap, heq⟩ := comparison_eq_on_transported_matching (q := q) (r := r) (F := F) (G := G)
    hqR (T := T) subset_union_left hold hmatch
  have hqL := (isPLHomeomorph_edgewiseSubdivisionRealizationHomeomorph hm).trans
    (hql.trans (hJ.isPLHomeomorph_coordinateRealizationHomeomorph hJf))
  have hrL := (isPLHomeomorph_edgewiseSubdivisionRealizationHomeomorph hm).trans
    (hrl.trans (hJ'.isPLHomeomorph_coordinateRealizationHomeomorph hJ'f))
  have hqC := (hasInverseCoordinateBound_edgewiseSubdivision hm).trans hQc
  have hrC := (hasInverseCoordinateBound_edgewiseSubdivision hm).trans hRc
  refine ⟨_, _, FB, FC, K', L', q, r, F, G, T, P', hqL, hrL, hqC, hrC, hF, hG, hPf', hP',
    hPL, hcov, hmap, heq, ?_, ?_, ?_, ?_⟩
  · intro y
    exact (hu y).trans_le hηε
  · intro y z
    exact le_mul_of_coordinate_error hAu (hul y z) (hQA (q₂ y) (q₂ z)) (norm_nonneg _)
  · intro y
    exact (hv y).trans_le hηε
  · intro y z
    exact le_mul_of_coordinate_error hBv (hvl y z) (hRB (r₂ y) (r₂ z)) (norm_nonneg _)

end TauCeti

end

end

end
