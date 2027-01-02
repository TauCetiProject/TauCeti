/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.RelativePL.ChartCover
public import TauCeti.Geometry.Manifold.SmoothTriangulation.RelativePL.Polyhedra
public import TauCeti.Geometry.Manifold.SmoothTriangulation.RelativePL.Coordinates
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Immersion
public import TauCeti.Geometry.Manifold.SmoothTriangulation.RelativePL.ChartStep

/-!
# Global relative matching by a finite chart cover
-/

section

public section

noncomputable section

open Set Function _root_.AbstractSimplicialComplex
open scoped ContDiff Manifold

namespace TauCeti

open TauCeti.AbstractSimplicialComplex

universe u v

variable {ι : Type u} {κ : Type v} {E H M V : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup V]
  {K₀ : _root_.AbstractSimplicialComplex ι} {L₀ : _root_.AbstractSimplicialComplex κ}

/-- Each state stores current star immersions, coordinate references to the original input,
and a finite PL matching extending the original relative comparison. -/
structure RelativeComparisonState (f₀ : Realization K₀ ≃ₜ M) (g₀ : Realization L₀ ≃ₜ M)
    (A : Set (Realization K₀)) where
  /-- The vertex type of the current source complex. -/
  source : Type u
  /-- The vertex type of the current target complex. -/
  target : Type v
  /-- The finiteness of the source vertex type. -/
  sourceFinite : Fintype source
  /-- The finiteness of the target vertex type. -/
  targetFinite : Fintype target
  /-- The current source complex. -/
  K : _root_.AbstractSimplicialComplex source
  /-- The current target complex. -/
  L : _root_.AbstractSimplicialComplex target
  /-- The coordinate reference from the current source realization to the original one. -/
  q : Realization K ≃ₜ Realization K₀
  /-- The coordinate reference from the current target realization to the original one. -/
  r : Realization L ≃ₜ Realization L₀
  qPL : letI := sourceFinite; IsPLHomeomorph q
  rPL : letI := targetFinite; IsPLHomeomorph r
  qBound : letI := sourceFinite; HasInverseCoordinateBound q
  rBound : letI := targetFinite; HasInverseCoordinateBound r
  /-- The current source star immersion, a homeomorphism onto `M`. -/
  f : Realization K ≃ₜ M
  /-- The current target star immersion, a homeomorphism onto `M`. -/
  g : Realization L ≃ₜ M
  fStar : IsStarMImmersion I ∞ f
  gStar : IsStarMImmersion I ∞ g
  /-- The region of the current source realization on which the comparison is PL. -/
  S : Set (Realization K)
  /-- A finite geometric complex whose space is the region `S` in coordinates. -/
  P : Geometry.SimplicialComplex ℝ (source → ℝ)
  finite_faces : P.faces.Finite
  space_eq : P.space = (fun x : Realization K => (x.val : source → ℝ)) '' S
  comparePL : letI := sourceFinite; letI := targetFinite; IsPLOnCoords (f.trans g.symm) S
  subset_matching : MapsTo q.symm A S
  compare_eq : EqOn (fun x => r (g.symm (f (q.symm x)))) (g₀.symm ∘ f₀) A

namespace RelativeComparisonState

variable {f₀ : Realization K₀ ≃ₜ M} {g₀ : Realization L₀ ≃ₜ M} {A : Set (Realization K₀)}

/-- The original data themselves are a state, with zero variation in both reference metrics. -/
@[expose] def initial (hf : IsStarMImmersion I ∞ f₀) (hg : IsStarMImmersion I ∞ g₀)
    (hpl : IsPLOnCoords (f₀.trans g₀.symm) A)
    (P : Geometry.SimplicialComplex ℝ (ι → ℝ)) (hP : P.faces.Finite)
    (hspace : P.space = (fun x : Realization K₀ => (x.val : ι → ℝ)) '' A) :
    RelativeComparisonState (I := I) f₀ g₀ A where
  source := ι
  target := κ
  sourceFinite := inferInstance
  targetFinite := inferInstance
  K := K₀
  L := L₀
  q := Homeomorph.refl _
  r := Homeomorph.refl _
  qPL := IsPLHomeomorph.refl
  rPL := IsPLHomeomorph.refl
  qBound := HasInverseCoordinateBound.refl K₀
  rBound := HasInverseCoordinateBound.refl L₀
  f := f₀
  g := g₀
  fStar := hf
  gStar := hg
  S := A
  P := P
  finite_faces := hP
  space_eq := hspace
  comparePL := hpl
  subset_matching := by intro x hx; simpa using hx
  compare_eq := by
    intro x _; simp only [Homeomorph.refl_symm, Homeomorph.refl_apply, comp_apply, id]

/-- The current source parametrization, still read in the original source coordinates. -/
@[expose] def sourceMap (p : RelativeComparisonState (I := I) f₀ g₀ A) :
    (range fun x : Realization K₀ => (x.val : ι → ℝ)) → M :=
  fun x => p.f (p.q.symm ((K₀.realizationHomeomorphRange (toFinite K₀.faces)).symm x))

/-- The current target parametrization, still read in the original target coordinates. -/
@[expose] def targetMap (p : RelativeComparisonState (I := I) f₀ g₀ A) :
    (range fun x : Realization L₀ => (x.val : κ → ℝ)) → M :=
  fun x => p.g (p.r.symm ((L₀.realizationHomeomorphRange (toFinite L₀.faces)).symm x))

/-- The compact union of the inner chart regions accumulated so far. -/
@[expose] def coveredRegion (d : ∀ x : M, BufferedChartCore I x) (s : Finset M) : Set M :=
  ⋃ x ∈ s, (d x).innerRegion

theorem isCompact_coveredRegion (d : ∀ x : M, BufferedChartCore I x) (s : Finset M) :
    IsCompact (coveredRegion d s) :=
  s.finite_toSet.isCompact_biUnion fun x _ => (d x).isCompact_innerRegion

theorem coveredRegion_insert [DecidableEq M] (d : ∀ x : M, BufferedChartCore I x)
    (s : Finset M) (x : M) :
    coveredRegion d (insert x s) = coveredRegion d s ∪ (d x).innerRegion := by
  simp only [coveredRegion, Finset.set_biUnion_insert, union_comm]

end RelativeComparisonState

end TauCeti

end

end

end

section

public section

noncomputable section

open Set Function _root_.AbstractSimplicialComplex
open scoped ContDiff Manifold NNReal

namespace TauCeti

open TauCeti.AbstractSimplicialComplex RelativeComparisonState

universe u v

variable {ι : Type u} {κ : Type v} {E M V : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K₀ : _root_.AbstractSimplicialComplex ι} {L₀ : _root_.AbstractSimplicialComplex κ}
  {f₀ : Realization K₀ ≃ₜ M} {g₀ : Realization L₀ ≃ₜ M} {A : Set (Realization K₀)}

/-- Adjoining one chart preserves the relative condition and meets any desired positive
bound in the two original metrics. -/
theorem RelativeComparisonState.advance [DecidableEq M] {e : M → V}
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) (hei : Injective e)
    (d : ∀ x : M, BufferedChartCore 𝓘(ℝ, E) x) (s : Finset M) (x : M)
    (p : RelativeComparisonState (I := 𝓘(ℝ, E)) f₀ g₀ A)
    (hc : coveredRegion d s ⊆ p.f '' interior p.S) {b : ℝ≥0} (hb : 0 < b) :
    ∃ p' : RelativeComparisonState (I := 𝓘(ℝ, E)) f₀ g₀ A,
      coveredRegion d (insert x s) ⊆ p'.f '' interior p'.S ∧
      BoundedPerturbation b (e ∘ p.sourceMap) (e ∘ p'.sourceMap) ∧
      BoundedPerturbation b (e ∘ p.targetMap) (e ∘ p'.targetMap) := by
  let := p.sourceFinite
  let := p.targetFinite
  obtain ⟨B, _, hqB⟩ := p.qBound
  obtain ⟨C, _, hrC⟩ := p.rBound
  obtain ⟨η, hη, hηb, hηB, hηC⟩ :=
    exists_pos_scaled_coordinate_tolerance hb B C
  obtain ⟨β, γ, FB, FC, K', L', q, r, F, G, T, P, hqPL, hrPL, hq, hr, hF, hG, hPf, hP,
      hPL, hcov, hmaps, heq, hu, hul, hv, hvl⟩ :=
    exists_relative_paired_chart_step (d x) p.fStar p.gStar p.finite_faces p.space_eq p.comparePL
      he hei (isCompact_coveredRegion d s) hc hη
  let := FB
  let := FC
  let p' : RelativeComparisonState (I := 𝓘(ℝ, E)) f₀ g₀ A :=
    { source := β
      target := γ
      sourceFinite := FB
      targetFinite := FC
      K := K'
      L := L'
      q := q.trans p.q
      r := r.trans p.r
      qPL := hqPL.trans p.qPL
      rPL := hrPL.trans p.rPL
      qBound := hq.trans p.qBound
      rBound := hr.trans p.rBound
      f := F
      g := G
      fStar := hF
      gStar := hG
      S := T
      P := P
      finite_faces := hPf
      space_eq := hP
      comparePL := hPL
      subset_matching := by
        intro z hz
        rw [Homeomorph.symm_trans_apply]
        exact hmaps (p.subset_matching hz)
      compare_eq := by
        intro z hz
        simp only [Homeomorph.trans_apply, Homeomorph.symm_trans_apply]
        exact (congrArg p.r (heq (p.subset_matching hz))).trans (p.compare_eq hz) }
  refine ⟨p', ?_, ?_, ?_⟩
  · rw [coveredRegion_insert]
    exact hcov
  · exact boundedPerturbation_realization_reference (s := p.q) (q := q)
      (f := e ∘ p.f) (g := e ∘ F)
      hηb hηB hqB (fun y => (hu y).le) hul
  · exact boundedPerturbation_realization_reference (s := p.r) (q := r)
      (f := e ∘ p.g) (g := e ∘ G)
      hηb hηC hrC (fun y => (hv y).le) hvl

/-- A compact boundaryless manifold has a global PL comparison for two smooth
parametrizations after arbitrarily small simultaneous changes in the original coordinate
metrics. The relative comparison on the supplied finite polyhedron is exact. -/
theorem exists_global_relative_comparison_state [CompactSpace M] {e : M → V}
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) (hei : Injective e)
    (hf : IsStarMImmersion 𝓘(ℝ, E) ∞ f₀) (hg : IsStarMImmersion 𝓘(ℝ, E) ∞ g₀)
    (hpl : IsPLOnCoords (f₀.trans g₀.symm) A)
    {P : Geometry.SimplicialComplex ℝ (ι → ℝ)} (hP : P.faces.Finite)
    (hspace : P.space = (fun x : Realization K₀ => (x.val : ι → ℝ)) '' A)
    {a : ℝ≥0} (ha : 0 < a) :
    ∃ p : RelativeComparisonState (I := 𝓘(ℝ, E)) f₀ g₀ A,
      p.S = univ ∧
      BoundedPerturbation a (e ∘ (initial hf hg hpl P hP hspace).sourceMap) (e ∘ p.sourceMap) ∧
      BoundedPerturbation a (e ∘ (initial hf hg hpl P hP hspace).targetMap) (e ∘ p.targetMap) := by
  classical
  let d (x : M) : BufferedChartCore 𝓘(ℝ, E) x := (exists_bufferedChartCore x).some
  obtain ⟨s, hs⟩ := exists_finite_bufferedChartCore_cover d
  let valid (t : Finset M) (p : RelativeComparisonState (I := 𝓘(ℝ, E)) f₀ g₀ A) : Prop :=
    coveredRegion d t ⊆ p.f '' interior p.S
  have hz : valid ∅ (initial hf hg hpl P hP hspace) := by
    simp [valid, coveredRegion]
  obtain ⟨p, hp, hF, hG⟩ := exists_finite_cover_perturbation s valid
    (fun p => e ∘ p.sourceMap) (fun p => e ∘ p.targetMap) hz
    (fun {t x} _ {p} hp {b} hb => p.advance he hei d t x hp hb) ha
  refine ⟨p, eq_univ_of_forall fun y => ?_, hF, hG⟩
  obtain ⟨x, hx, hy⟩ := hs (p.f y)
  have hinner := (d x).inner_preimage_subset_innerRegion hy
  have hcovered : p.f y ∈ coveredRegion d s := mem_iUnion₂.mpr ⟨x, hx, hinner⟩
  obtain ⟨z, hz, hz'⟩ := hp hcovered
  exact p.f.injective hz' ▸ interior_subset hz

end TauCeti

end

end

end
