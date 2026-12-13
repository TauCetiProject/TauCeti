/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.BasedLoop.Homology
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Coherence

/-!
# Coherence of the broken-geodesic approximation of the based loop space

Let `M` be a Riemannian manifold whose distance is the Riemannian distance, and let `r` be a radius
such that the tangent ball of radius `r` at every point is a normal domain. The closed broken
geodesics through the tuples of the based distance cuts `𝓛ⁿ_x M = {q ∈ 𝓛ⁿM | q₀ = x}` form a
cocone `geoⁿ : 𝓛ⁿ_x M → Ω_x M` with apex the Moore loops based at `x`
(`TauCeti.Manifold.basedCyclicDistanceCutCocone`). This file proves that it approximates the
based loop space coherently on compact sets
(`TauCeti.Manifold.isCoherentCompactApprox_basedCyclicDistanceCutCocone`), in the sense of
`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox`. This is the based form of
`TauCeti.Manifold.isCoherentCompactApprox_cyclicDistanceCutCocone`, and it controls base points
in the based loop space: it gives its homotopy groups
(`TauCeti.Geometry.Manifold.Riemannian.Geodesic.BasedLoop.HomotopyClass`).

The two homotopies of the approximation are those of the free loop space, which keep the base
point. At a late stage `𝓛ᵐ_x M`, the homotopy `G` straightens a compact family of loops based at
`x` into the broken geodesics through their samples, and the homotopy `H` slides the vertices of a
tuple `q` of `𝓛ᵐ_x M` along its broken geodesic `γ` to the samples of `γ`. Read as homotopies of
based loops (`TauCeti.MooreLoopSpace.codRestrictFreeLoopHomotopy`) and of based distance cuts
(`TauCeti.basedCyclicDistanceCutRestrictHomotopy`), their traces at `γ` agree up to homotopy
through loops based at `x`
(`TauCeti.Manifold.homotopic_of_toFreeLoop_eq_cyclicDistanceCutSampleBrokenGeodesicHomotopy`).
That they agree as paths of free loops would not suffice: a homotopy of free loops between two
paths of based loops moves the base point along a map of a square into `M`, and need not be
deformable into one that keeps it.

## Main results

* `TauCeti.Manifold.isCoherentCompactApprox_basedCyclicDistanceCutCocone`: the based broken
  geodesics approximate the based loop space coherently on compact sets.

## References

* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, §11.2, Proposition 11.2.4.
* J. Milnor, *Morse theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §16 (the approximation of the based path space by broken geodesics).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.3.
-/

public section

open Bundle CategoryTheory Limits Manifold Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

universe u

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {r : ℝ} (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))
  {δ : (n : ℕ) → Fin (n + 1) → ℝ}

include hr in
/-- The coherence of the approximation of the based loop space by broken geodesics, stated on the
Moore loops based at `x` and the based distance cuts rather than on the objects of the cocone, which
are the same spaces read through `TopCat`. -/
private theorem exists_homotopies_basedCyclicDistanceCutBrokenGeodesic (hpos : 0 < δ 0 0)
    (hlt : ∀ n i, δ n i < r) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j) {x : M} (j : ℕ)
    (K : Set (basedCyclicDistanceCut (X := M) (δ j) x)) (K' : Set (MooreLoopSpace M x))
    (hK' : IsCompact K')
    (hKK' : MapsTo (basedCyclicDistanceCutBrokenGeodesic hr (hlt j) x) K K') :
    ∃ (i : ℕ) (f : j ⟶ i) (e : C(K', basedCyclicDistanceCut (X := M) (δ i) x))
      (G : ((basedCyclicDistanceCutBrokenGeodesic hr (hlt i) x).comp e).Homotopy
        (ContinuousMap.subtypeVal K'))
      (H : (e.comp ⟨hKK'.restrict, (map_continuous _).restrict hKK'⟩).Homotopy
        (((basedCyclicDistanceCutFunctor M hpos.le hδ x).map f).hom.comp
          (ContinuousMap.subtypeVal K))),
      ∀ z : K, ((H.evalAt z).map
          (map_continuous (basedCyclicDistanceCutBrokenGeodesic hr (hlt i) x))).Homotopic
        ((G.evalAt ⟨_, hKK' z.property⟩).cast rfl
          (ConcreteCategory.congr_hom ((basedCyclicDistanceCutCocone hr hlt hpos.le hδ x).w f)
            z.val)) := by
  -- The proof chooses a late stage `m = j + N + 1` and the samples `e`; it reads the straightening
  -- `G` of the loops of `K'` and the slide `H` of the repeated tuples `ρ` of `K` as homotopies of
  -- based loops and of based distance cuts; it checks their four end points; and it gets their
  -- coherence from the based coherence of the slide and the straightening at a single tuple.
  have hr0 : 0 < r := hpos.trans (hlt 0 0)
  -- At a late enough stage `m`, the loops of `K'` have short arcs, and their samples `e` lie in the
  -- based distance cut `𝓛ᵐ_x M`.
  obtain ⟨N₁, hN₁⟩ := MooreFreeLoopSpace.exists_subset_arcsWithin_mapsTo_sample_cyclicDistanceCut
    (hK'.image MooreLoopSpace.continuous_toFreeLoop) hr0 hpos
  obtain ⟨N₂, hN₂⟩ := exists_basedCyclicDistanceCutBrokenGeodesic_comp_homotopic hr hK' hpos
  set N := max N₁ N₂
  have hKA := (hN₁ (j + (N + 1)) (by omega)).1
  obtain ⟨e, he, -⟩ := hN₂ (j + (N + 1)) (by omega) (δ (j + (N + 1)))
    (fun i ↦ cutoff_le_of_forall_le_succ_of_lt hδ (by omega) 0 i) (hlt _)
  let ι : C(K', MooreFreeLoopSpace.arcsWithin {p : M × M | dist p.1 p.2 < r} (j + (N + 1) + 1)) :=
    ⟨fun γ ↦ ⟨(γ : MooreLoopSpace M x).toFreeLoop, hKA ⟨γ.val, γ.property, rfl⟩⟩,
      (MooreLoopSpace.continuous_toFreeLoop.comp continuous_subtypeVal).subtype_mk _⟩
  have hι (γ : K') : (((ContinuousMap.subtypeVal _).comp ι) γ).basepoint = x :=
    MooreLoopSpace.basepoint_toFreeLoop _
  -- The tuples of `K` with their first vertex repeated lie in a based distance cut of stage `m`,
  -- whose broken geodesics are short enough to slide their vertices into `𝓛ᵐ_x M`.
  let δ'' := repeatFirstCutoff (N + 1) (δ j)
  have hδ'' := repeatFirstCutoff_lt (N + 1) (hlt j)
  have hδ''δ : ∀ i : Fin (j + (N + 1) + 0 + 1), δ'' ⟨i - 0, by omega⟩ ≤ δ (j + (N + 1)) i :=
    fun i ↦ (repeatFirstCutoff_apply _ _ _).trans_le
      (cutoff_sub_le_of_forall_le_succ hδ j (N + 1) i)
  have hm := sum_repeatFirstCutoff_le_mul_cutoff hδ (n := j) N.succ_pos
  let ρ : C(K, basedCyclicDistanceCut (X := M) δ'' x) :=
    (basedCyclicDistanceCutRepeatFirstIterate (N + 1) (le_repeatFirstCutoff (N + 1) (δ j)) x).comp
      (ContinuousMap.subtypeVal K)
  have hρ (z : K) : (ρ z : cyclicDistanceCut (X := M) δ'') =
      cyclicDistanceCutRepeatFirstIterate (N + 1) (le_repeatFirstCutoff (N + 1) (δ j))
        z.val.val := by
    rw [ContinuousMap.comp_apply, basedCyclicDistanceCutRepeatFirstIterate_eq_restrict,
      coe_basedCyclicDistanceCutRestrict_apply, ContinuousMap.subtypeVal_apply]
  have hgeo (z : K) : cyclicDistanceCutBrokenGeodesic hr hδ'' (ρ z) =
      (basedCyclicDistanceCutBrokenGeodesic hr (hlt j) x z).toFreeLoop := by
    rw [hρ, cyclicDistanceCutBrokenGeodesic_cyclicDistanceCutRepeatFirstIterate hr (hlt j) hδ''
      (le_repeatFirstCutoff (N + 1) (δ j)) z.val.val]
    exact (toFreeLoop_basedCyclicDistanceCutBrokenGeodesic_apply hr (hlt j) x z.val).symm
  -- The straightening of the loops of `K'`, read in the loops based at `x`.
  let G := MooreLoopSpace.codRestrictFreeLoopHomotopy (hf := hι)
    (hg := fun γ ↦ (basepoint_sampleBrokenGeodesicLoop hr _ (ι γ)).trans (hι γ))
    ((sampleBrokenGeodesicLoopHomotopy hr (j + (N + 1))).compContinuousMap ι)
    fun p ↦ (basepoint_sampleBrokenGeodesicLoopHomotopy hr _ _).trans (hι p.2)
  -- The slide of the vertices, read in the based distance cuts.
  let H := basedCyclicDistanceCutRestrictHomotopy
    (hf := coe_cyclicDistanceCutRepeatFirstIterate_apply_zero 0 hδ''δ)
    (hg := coe_cyclicDistanceCutSampleBrokenGeodesic_apply_zero hr hδ'' _ hm)
    (cyclicDistanceCutSampleBrokenGeodesicHomotopy hr (k := 0) hδ'' hδ''δ hm)
    (coe_cyclicDistanceCutSampleBrokenGeodesicHomotopy_apply_zero hr hδ'' hδ''δ hm) x
  refine ⟨j + (N + 1), homOfLE (Nat.le_add_right j (N + 1)), e,
    G.symm.cast (ContinuousMap.ext fun γ ↦ ?_) (ContinuousMap.ext fun γ ↦ ?_),
    (H.compContinuousMap ρ).symm.cast (ContinuousMap.ext fun z ↦ ?_) (ContinuousMap.ext fun z ↦ ?_),
    fun z ↦ ?_⟩
  · -- The broken geodesic through the samples of a loop is `geoᵐ` of its samples.
    refine MooreLoopSpace.toFreeLoop_injective ?_
    rw [ContinuousMap.comp_apply, MooreLoopSpace.toFreeLoop_codRestrictFreeLoop_apply,
      ContinuousMap.comp_apply, sampleBrokenGeodesicLoop_apply hr _ (ι γ)
        (MooreFreeLoopSpace.dist_sample_sub_one_lt_of_mem_arcsWithin (ι γ).property)]
    simp [ι, he]
  · refine MooreLoopSpace.toFreeLoop_injective ?_
    rw [MooreLoopSpace.toFreeLoop_codRestrictFreeLoop_apply]
    -- `ι γ` is `γ` read as a free loop, by its definition above
    rfl
  · -- Sampling the broken geodesic of a repeated tuple is sampling the broken geodesic of the
    -- tuple.
    refine Subtype.ext (Subtype.ext ?_)
    simp only [ContinuousMap.comp_apply, coe_basedCyclicDistanceCutRestrict_apply,
      coe_cyclicDistanceCutSampleBrokenGeodesic_apply, hgeo, MooreLoopSpace.toMoorePath_toFreeLoop]
    exact (he ⟨_, hKK' z.property⟩).symm
  · -- Repeating the first vertex `N + 1` times and then `0` times is the map of the sequence.
    refine Subtype.ext (Subtype.ext ?_)
    rw [basedCyclicDistanceCutFunctor_map_homOfLE M hpos.le hδ x j (N + 1)
      (cutoff_sub_le_of_forall_le_succ hδ j (N + 1))]
    funext i
    simp only [ContinuousMap.comp_apply, coe_basedCyclicDistanceCutRestrict_apply,
      coe_cyclicDistanceCutRepeatFirstIterate_apply, ρ, ContinuousMap.subtypeVal_apply,
      Nat.sub_zero]
    rw [coe_basedCyclicDistanceCutRepeatFirstIterate_apply,
      coe_basedCyclicDistanceCutRepeatFirstIterate_apply]
  · -- The coherence is that of the slide and the straightening at the stage `m`, through loops
    -- based at `x`, read on the reversed paths.
    have hγ : cyclicDistanceCutBrokenGeodesic hr hδ'' (ρ z) ∈
        MooreFreeLoopSpace.arcsWithin {p : M × M | dist p.1 p.2 < r} (j + (N + 1) + 1) :=
      hgeo z ▸ hKA ⟨_, hKK' z.property, rfl⟩
    have hsymm {a b : MooreLoopSpace M x} {X Y : Path a b} (h : X.symm.Homotopic Y.symm) :
        X.Homotopic Y := by
      simpa only [Path.symm_symm] using h.symm₂
    refine hsymm (homotopic_of_toFreeLoop_eq_cyclicDistanceCutSampleBrokenGeodesicHomotopy hr hδ''
      (ρ z) (hlt _) hδ''δ hm hγ (fun t ↦ ?_) (fun t ↦ ?_))
    · simp [H]
    · -- Pointwise, the reversed path is the straightening at `t`, at the loop `ι` of `geoʲ z`.
      exact (MooreLoopSpace.toFreeLoop_codRestrictFreeLoopHomotopy_apply (hf := hι)
        (hg := fun γ ↦ (basepoint_sampleBrokenGeodesicLoop hr _ (ι γ)).trans (hι γ))
        ((sampleBrokenGeodesicLoopHomotopy hr (j + (N + 1))).compContinuousMap ι) _
        (unitInterval.symm (unitInterval.symm t), ⟨_, hKK' z.property⟩)).trans
        (congrArg (sampleBrokenGeodesicLoopHomotopy hr (j + (N + 1)))
          (Prod.ext (unitInterval.symm_symm t) (Subtype.ext (hgeo z).symm)))

include hr in
/-- **The two homotopies of the approximation of the based loop space by broken geodesics are
coherent.** For a compact family `K` of tuples of the based distance cut `𝓛ʲ_x M` and a compact
family `K'` of Moore loops based at `x` containing their broken geodesics, at a late enough stage
`𝓛ᵐ_x M`: the samples `e` of the loops of `K'`, the homotopy `G` straightening the loops of `K'`
into the broken geodesics through their samples, and the homotopy `H` sliding the vertices of the
repeated tuples of `K` to the samples of their broken geodesics agree over the based loop space up
to homotopy with fixed end points. -/
theorem isCoherentCompactApprox_basedCyclicDistanceCutCocone (hpos : 0 < δ 0 0)
    (hlt : ∀ n i, δ n i < r) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j) (x : M) :
    (basedCyclicDistanceCutCocone hr hlt hpos.le hδ x).IsCoherentCompactApprox :=
  ⟨fun j K K' _ hK' hKK' ↦
    exists_homotopies_basedCyclicDistanceCutBrokenGeodesic hr hpos hlt hδ j K K' hK' hKK'⟩

end TauCeti.Manifold
