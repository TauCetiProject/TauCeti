/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.Basic
public import TauCeti.Topology.PathSpace.Moore.OverMap.Iterate

/-!
# Interleaving the regions of closed broken geodesics for two energy cut-offs

Let `M` be a Riemannian manifold, `r` a radius at which every tangent ball is a normal domain, `c` a
cut-off with `√(2c) < r`, and `S` a union of path components of the free loop space `𝓛M`. The
closed broken geodesics in `S` with `n + 1` vertices and energy less than `c`, for unit time steps,
form a region `Wₙ(c)` of `Mⁿ⁺¹` (`TauCeti.Manifold.freeLoopRegion`), with the broken geodesic map to
`𝓛M`. Repeating the base vertex maps `Wₙ(c)` into `Wₙ₊₁(c)`.

This file compares the sequences for two cut-offs `0 < c ≤ c'`. The regions are nested,
`Wₙ(c) ⊆ Wₙ(c')`, and the inclusions commute with the broken geodesic maps and with the maps
repeating the base vertex. The two cut-offs may belong to different radii `r` and `r'`, since the
broken geodesic through a tuple does not depend on the radius
(`TauCeti.Manifold.brokenGeodesicLoop_eq_brokenGeodesicLoop`).

An inclusion `Wₙ(c) ⊆ Wₙ(c')` is not a homotopy equivalence in general. In the other direction
there is a map to a later region: for `(n + 1) c' < (n + m + 1) c`, the `n + m + 1` equally spaced
samples of a broken geodesic in `Wₙ(c')` have energy less than `c`, which gives a map
`s : Wₙ(c') → Wₙ₊ₘ(c)`. Sliding the vertices along the broken geodesic to the samples does not raise
the energy, so it deforms the maps repeating the base vertex `m` times, both for `c` and for `c'`,
to the composites of `s` with the inclusions. All these maps and homotopies lie over `𝓛M` up to
paths, which are the broken geodesics of the slide. So the sequences for `c` and `c'` are
interleaved over `𝓛M` (`TauCeti.Manifold.exists_homotopic_iterate_freeLoopRegionInclusion`), and
every homotopy invariant of spaces over `𝓛M` has the same direct limit along both.

## Main definitions

* `TauCeti.Manifold.freeLoopRegionInclusion`: the inclusion of the region for the smaller cut-off
  in the region for the larger one, as a map over `𝓛M`.

## Main results

* `TauCeti.Manifold.freeLoopRegion_eq_inter`: the region for the smaller cut-off is cut out of the
  region for the larger one by the energy.
* `TauCeti.Manifold.freeLoopRegionMap_comp_inclusion`: the inclusions commute with the broken
  geodesic maps.
* `TauCeti.Manifold.freeLoopRegionInclusion_comp_repeatFirstVertex_homotopic`: the inclusions
  commute with the maps repeating the base vertex.
* `TauCeti.Manifold.exists_homotopic_iterate_freeLoopRegionInclusion`: the interleaving.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 13.
* J. Milnor, *Morse theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §16.
-/

public section

noncomputable section

open Bundle Metric Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

universe u

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {r : ℝ} (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))
  {c : ℝ} (hc : √(2 * c) < r)

/-! ### The inclusions of the regions -/

section Inclusion

variable {r' : ℝ} (hr' : ∀ q : M, IsNormalDomain I M q (ball 0 r')) {c' : ℝ}
  (hc' : √(2 * c') < r') (hcc' : c ≤ c') (n : ℕ) (S : Set (MooreFreeLoopSpace M))

include hcc' in
/-- **The regions for two cut-offs differ by the energy**: for `c ≤ c'`, the region for `c` consists
of the tuples in the region for `c'` with energy less than `c`. The normal radii may be
different. -/
theorem freeLoopRegion_eq_inter :
    freeLoopRegion hr hc n S = freeLoopRegion hr' hc' n S ∩
      (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 c := by
  ext q
  have hmono := cyclicDiscreteEnergyStrictSublevel_mono (X := M) (1 : Fin (n + 1) → ℝ) hcc'
  rw [mem_inter_iff, mem_freeLoopRegion, mem_freeLoopRegion]
  refine ⟨fun ⟨h, hq⟩ ↦ ⟨⟨hmono h, ?_⟩, h⟩, fun ⟨⟨h', hq⟩, h⟩ ↦ ⟨h, ?_⟩⟩
  · rwa [← cyclicDiscreteEnergyCocone_ι_app_hom_eq hr hc hr' hc' h]
  · rwa [cyclicDiscreteEnergyCocone_ι_app_hom_eq hr hc hr' hc' h h']

include hcc' in
/-- Raising the cut-off enlarges the region. The normal radii may be different. -/
theorem freeLoopRegion_subset_freeLoopRegion :
    freeLoopRegion hr hc n S ⊆ freeLoopRegion hr' hc' n S :=
  (freeLoopRegion_eq_inter hr hc hr' hc' hcc' n S).trans_subset inter_subset_left

variable {n S} in
/-- The broken geodesic maps of the regions for two cut-offs agree at the tuples which lie in both
regions. -/
theorem freeLoopRegionMap_eq_freeLoopRegionMap (q : freeLoopRegion hr hc n S)
    (q' : freeLoopRegion hr' hc' n S) (hq : q.val = q'.val) :
    freeLoopRegionMap hr hc n S q = freeLoopRegionMap hr' hc' n S q' := by
  obtain ⟨q, hqS⟩ := q
  obtain ⟨_, hqS'⟩ := q'
  obtain rfl := hq
  obtain ⟨h, -⟩ := (mem_freeLoopRegion hr hc).1 hqS
  obtain ⟨h', -⟩ := (mem_freeLoopRegion hr' hc').1 hqS'
  rw [freeLoopRegionMap_apply hr hc _ h, freeLoopRegionMap_apply hr' hc' _ h',
    cyclicDiscreteEnergyCocone_ι_app_hom_eq hr hc hr' hc' h h']

/-- The inclusion of the region for the smaller cut-off in the region for the larger one commutes
with the broken geodesic maps. -/
theorem freeLoopRegionMap_comp_inclusion :
    (freeLoopRegionMap hr' hc' n S).comp (ContinuousMap.inclusion
      (freeLoopRegion_subset_freeLoopRegion hr hc hr' hc' hcc' n S)) =
        freeLoopRegionMap hr hc n S :=
  ContinuousMap.ext fun q ↦ (freeLoopRegionMap_eq_freeLoopRegionMap hr hc hr' hc' q _ rfl).symm

/-- **The inclusion of the region for the smaller cut-off** in the region for the larger one, as a
map over the free loop space: it does not change the broken geodesic. -/
def freeLoopRegionInclusion :
    MooreOverMap (freeLoopRegionMap hr hc n S) (freeLoopRegionMap hr' hc' n S) :=
  .ofCompEq _ (freeLoopRegionMap_comp_inclusion hr hc hr' hc' hcc' n S)

/-- The inclusion of regions is the map over the free loop space with constant paths given by the
inclusion of sets. -/
theorem freeLoopRegionInclusion_eq_ofCompEq :
    freeLoopRegionInclusion hr hc hr' hc' hcc' n S =
      .ofCompEq _ (freeLoopRegionMap_comp_inclusion hr hc hr' hc' hcc' n S) :=
  (rfl)

@[simp]
theorem toMap_freeLoopRegionInclusion :
    (freeLoopRegionInclusion hr hc hr' hc' hcc' n S).toMap = ContinuousMap.inclusion
      (freeLoopRegion_subset_freeLoopRegion hr hc hr' hc' hcc' n S) :=
  MooreOverMap.toMap_ofCompEq _ _

@[simp]
theorem path_freeLoopRegionInclusion (q : freeLoopRegion hr hc n S) :
    (freeLoopRegionInclusion hr hc hr' hc' hcc' n S).path q =
      MoorePath.refl (freeLoopRegionMap hr hc n S q) :=
  MooreOverMap.path_ofCompEq _ _ q

/-- The inclusion of a region in itself is the identity. -/
@[simp]
theorem freeLoopRegionInclusion_self :
    freeLoopRegionInclusion hr hc hr hc le_rfl n S = .id _ :=
  MooreOverMap.ofCompEq_id

/-- The inclusions of the regions for three cut-offs compose. -/
theorem freeLoopRegionInclusion_comp_freeLoopRegionInclusion {r'' : ℝ}
    (hr'' : ∀ q : M, IsNormalDomain I M q (ball 0 r'')) {c'' : ℝ} (hc'' : √(2 * c'') < r'')
    (hcc'' : c' ≤ c'') :
    (freeLoopRegionInclusion hr' hc' hr'' hc'' hcc'' n S).comp
        (freeLoopRegionInclusion hr hc hr' hc' hcc' n S) =
      freeLoopRegionInclusion hr hc hr'' hc'' (hcc'.trans hcc'') n S :=
  MooreOverMap.ofCompEq_comp_ofCompEq _ _

/-- The map over the free loop space repeating the base vertex along the constant homotopy is
homotopic to the one with constant paths. -/
private theorem ofHomotopy_repeatFirstVertexHomotopy_homotopic :
    (MooreOverMap.ofHomotopy _ (repeatFirstVertexHomotopy hr hc n S)).Homotopic
      (.ofCompEq _ (freeLoopRegionMap_comp_repeatFirstVertex hr hc n S)) :=
  MooreOverMap.homotopic_ofHomotopy_ofCompEq (.refl ((repeatFirstVertex I M n).mapsToRestrict
    (mapsTo_repeatFirstVertex_freeLoopRegion hr hc n S))) _ _ fun x ↦
    (repeatFirstVertexHomotopy_apply hr hc n S x).trans
      (DFunLike.congr_fun (freeLoopRegionMap_comp_repeatFirstVertex hr hc n S) x.2).symm

/-- **The inclusions of the regions commute with the maps repeating the base vertex**, up to
homotopy over the free loop space. -/
theorem freeLoopRegionInclusion_comp_repeatFirstVertex_homotopic :
    ((freeLoopRegionInclusion hr hc hr' hc' hcc' (n + 1) S).comp
      (.ofHomotopy _ (repeatFirstVertexHomotopy hr hc n S))).Homotopic
        ((MooreOverMap.ofHomotopy _ (repeatFirstVertexHomotopy hr' hc' n S)).comp
          (freeLoopRegionInclusion hr hc hr' hc' hcc' n S)) := by
  refine ((ofHomotopy_repeatFirstVertexHomotopy_homotopic hr hc n S).comp_right
    (freeLoopRegionInclusion hr hc hr' hc' hcc' (n + 1) S)).trans (.trans ?_
      ((ofHomotopy_repeatFirstVertexHomotopy_homotopic hr' hc' n S).comp_left
        (freeLoopRegionInclusion hr hc hr' hc' hcc' n S)).symm)
  rw [freeLoopRegionInclusion, freeLoopRegionInclusion, MooreOverMap.ofCompEq_comp_ofCompEq,
    MooreOverMap.ofCompEq_comp_ofCompEq]
  have h : (ContinuousMap.inclusion
        (freeLoopRegion_subset_freeLoopRegion hr hc hr' hc' hcc' (n + 1) S)).comp
      ((repeatFirstVertex I M n).mapsToRestrict
        (mapsTo_repeatFirstVertex_freeLoopRegion hr hc n S)) =
      ((repeatFirstVertex I M n).mapsToRestrict
        (mapsTo_repeatFirstVertex_freeLoopRegion hr' hc' n S)).comp (ContinuousMap.inclusion
          (freeLoopRegion_subset_freeLoopRegion hr hc hr' hc' hcc' n S)) :=
    ContinuousMap.ext fun q ↦ Subtype.ext <| by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mapsToRestrict_apply,
        ContinuousMap.inclusion_apply_coe]
  simp only [h]
  exact MooreOverMap.Homotopic.refl _

end Inclusion

/-! ### Repeating the base vertex several times -/

section Repeat

variable (n : ℕ) (S : Set (MooreFreeLoopSpace M))

/-- The map of regions repeating the base vertex `k` more times. -/
private def repeatIterate : ∀ k : ℕ, C(freeLoopRegion hr hc n S, freeLoopRegion hr hc (n + k) S)
  | 0 => .id _
  | k + 1 => ((repeatFirstVertex I M (n + k)).mapsToRestrict
      (mapsTo_repeatFirstVertex_freeLoopRegion hr hc (n + k) S)).comp (repeatIterate k)

private theorem coe_repeatIterate_succ (k : ℕ) (q : freeLoopRegion hr hc n S) :
    (repeatIterate hr hc n S (k + 1) q).val =
      repeatFirstVertex I M (n + k) (repeatIterate hr hc n S k q).val :=
  ContinuousMap.coe_mapsToRestrict_apply ..

/-- Repeating the base vertex does not change the broken geodesic. -/
private theorem freeLoopRegionMap_comp_repeatIterate (k : ℕ) :
    (freeLoopRegionMap hr hc (n + k) S).comp (repeatIterate hr hc n S k) =
      freeLoopRegionMap hr hc n S := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repeatIterate, ← ContinuousMap.comp_assoc]
    -- `n + (k + 1)` is `(n + k) + 1` by definition, so the step at `n + k` is matched by
    -- unification rather than by `rw`.
    exact (congrArg (ContinuousMap.comp · _)
      (freeLoopRegionMap_comp_repeatFirstVertex hr hc (n + k) S)).trans ih

/-- Repeating the base vertex does not change the energy. -/
private theorem cyclicDiscreteEnergy_repeatIterate (k : ℕ) (q : freeLoopRegion hr hc n S) :
    cyclicDiscreteEnergy 1
        ((BoundarylessModel.homeomorph _ _).symm (repeatIterate hr hc n S k q).val) =
      cyclicDiscreteEnergy 1 ((BoundarylessModel.homeomorph _ _).symm q.val) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [coe_repeatIterate_succ]
    -- `n + (k + 1)` is `(n + k) + 1` by definition, so the lemmas at `n + k` apply by
    -- unification rather than by `rw`.
    exact (congrArg _ (homeomorph_symm_repeatFirstVertex I M _)).trans
      ((cyclicDiscreteEnergy_one_cons_self _).trans ih)

/-- The iterates of the maps over the free loop space repeating the base vertex are homotopic to the
maps with constant paths. -/
private theorem iterate_repeatFirstVertex_homotopic (k : ℕ) :
    (MooreOverMap.iterate
      (fun n ↦ .ofHomotopy _ (repeatFirstVertexHomotopy hr hc n S)) n k).Homotopic
        (.ofCompEq _ (freeLoopRegionMap_comp_repeatIterate hr hc n S k)) := by
  have h := MooreOverMap.iterate_ofCompEq (θ := fun n ↦ freeLoopRegionMap hr hc n S)
    (freeLoopRegionMap_comp_repeatFirstVertex hr hc · S) (g := repeatIterate hr hc n S) rfl
      (fun _ ↦ rfl) k (freeLoopRegionMap_comp_repeatIterate hr hc n S k)
  exact h ▸ MooreOverMap.Homotopic.iterate
    (ofHomotopy_repeatFirstVertexHomotopy_homotopic hr hc · S) n k

end Repeat

/-! ### The slide to the samples on a region -/

section Slide

variable {n : ℕ} {S : Set (MooreFreeLoopSpace M)}

/-- The tuples of a region have energy less than the cut-off. -/
private theorem cyclicDiscreteEnergy_lt (q : freeLoopRegion hr hc n S) :
    cyclicDiscreteEnergy 1 ((BoundarylessModel.homeomorph _ _).symm q.val) < c :=
  mem_cyclicDiscreteEnergyStrictSublevel.1 ((mem_freeLoopRegion hr hc).1 q.property).fst

/-- The tuples of a region as points of the distance cut with the constant cut-off `√(2c)`. -/
private def toCut : C(freeLoopRegion hr hc n S,
    cyclicDistanceCut (X := M) fun _ : Fin (n + 1) ↦ √(2 * c)) :=
  ⟨fun q ↦ ⟨(BoundarylessModel.homeomorph _ _).symm q.val,
    cyclicDiscreteEnergyStrictSublevel_one_subset_cyclicDistanceCut c
      (mem_cyclicDiscreteEnergyStrictSublevel.2 (cyclicDiscreteEnergy_lt hr hc q))⟩,
    ((BoundarylessModel.homeomorph _ _).symm.continuous.comp continuous_subtypeVal).subtype_mk _⟩

private theorem coe_toCut (q : freeLoopRegion hr hc n S) :
    (toCut hr hc q).val = (BoundarylessModel.homeomorph _ _).symm q.val :=
  rfl

/-- The edges of the tuples of a region are shorter than the normal radius. -/
private theorem dist_homeomorph_symm_lt (q : freeLoopRegion hr hc n S) (i : Fin (n + 1)) :
    dist ((BoundarylessModel.homeomorph _ _).symm q.val i)
      ((BoundarylessModel.homeomorph _ _).symm q.val (i - 1)) < r := by
  rw [← coe_toCut hr hc]
  exact (mem_cyclicDistanceCut.1 (toCut hr hc q).property i).trans_lt hc

/-- The slide on the distance cut with the constant cut-off `√(2c)`. -/
private abbrev cutSlide (n : ℕ) :=
  cyclicDistanceCutSampleBrokenGeodesicHomotopy hr (n := n) (k := 0) (δ := fun _ ↦ √(2 * c))
    (δ' := fun _ ↦ √(2 * c)) (fun _ ↦ hc) (fun _ ↦ le_rfl) (fun _ ↦ by simp)

/-- The slide of the vertices of a tuple of a region along its broken geodesic to the `n + 1`
equally spaced samples. -/
private def slide : C(unitInterval × freeLoopRegion hr hc n S, VertexManifold I M n) :=
  ⟨fun x ↦ BoundarylessModel.homeomorph _ _ (cutSlide hr hc n (x.1, toCut hr hc x.2)).val,
    (BoundarylessModel.homeomorph _ _).continuous.comp (continuous_subtypeVal.comp
      ((cutSlide hr hc n).continuous.comp
        (continuous_fst.prodMk ((toCut hr hc).continuous.comp continuous_snd))))⟩

private theorem homeomorph_symm_slide (x : unitInterval × freeLoopRegion hr hc n S) :
    (BoundarylessModel.homeomorph _ _).symm (slide hr hc x) =
      (cutSlide hr hc n (x.1, toCut hr hc x.2)).val :=
  Homeomorph.symm_apply_apply _ _

/-- The slide does not raise the energy. -/
private theorem cyclicDiscreteEnergy_slide_le (x : unitInterval × freeLoopRegion hr hc n S) :
    cyclicDiscreteEnergy 1 ((BoundarylessModel.homeomorph _ _).symm (slide hr hc x)) ≤
      cyclicDiscreteEnergy 1 ((BoundarylessModel.homeomorph _ _).symm x.2.val) := by
  rw [homeomorph_symm_slide]
  exact cyclicDiscreteEnergy_cyclicDistanceCutSampleBrokenGeodesicHomotopy_le hr _ _ _ _

/-- The slide starts at the given tuple. -/
private theorem slide_zero (q : freeLoopRegion hr hc n S) : slide hr hc (0, q) = q.val := by
  refine (BoundarylessModel.homeomorph _ _).symm.injective ?_
  rw [homeomorph_symm_slide, ContinuousMap.Homotopy.apply_zero, ← coe_toCut hr hc]
  exact coe_cyclicDistanceCutRepeatFirstIterate_zero_apply (fun _ ↦ le_rfl) _

/-- The slide ends at the samples of the broken geodesic. -/
private theorem homeomorph_symm_slide_one (q : freeLoopRegion hr hc n S) :
    (BoundarylessModel.homeomorph _ _).symm (slide hr hc (1, q)) =
      (freeLoopRegionMap hr hc n S q).toMoorePath.sample (n + 1) := by
  rw [homeomorph_symm_slide, ContinuousMap.Homotopy.apply_one,
    coe_cyclicDistanceCutSampleBrokenGeodesic_apply, cyclicDistanceCutBrokenGeodesic_apply,
    freeLoopRegionMap_apply_eq_brokenGeodesicLoop hr hc q (dist_homeomorph_symm_lt hr hc q)]
  simp only [coe_toCut]

/-- Over a union of path components of the free loop space, the slide stays in the region. -/
private theorem slide_mem (hS : ∀ γ ∈ S, pathComponent γ ⊆ S)
    (x : unitInterval × freeLoopRegion hr hc n S) :
    slide hr hc x ∈ freeLoopRegion hr hc n S := by
  obtain ⟨t, q⟩ := x
  have hpc := (isPathConnected_univ (X := unitInterval)).image (f := fun s ↦ slide hr hc (s, q))
    (by fun_prop)
  have hj := hpc.joinedIn _ (mem_image_of_mem _ (mem_univ 0)) _ (mem_image_of_mem _ (mem_univ t))
  rw [slide_zero] at hj
  refine mem_freeLoopRegion_of_joinedIn hr hc hS (hj.mono ?_) q.property
  rintro _ ⟨s, -, rfl⟩
  exact mem_cyclicDiscreteEnergyStrictSublevel.2
    ((cyclicDiscreteEnergy_slide_le hr hc (s, q)).trans_lt (cyclicDiscreteEnergy_lt hr hc q))

end Slide

/-! ### The interleaving -/

section Interleaving

variable {r' : ℝ} (hr' : ∀ q : M, IsNormalDomain I M q (ball 0 r')) {c' : ℝ}
  (hc' : √(2 * c') < r') (hcc' : c ≤ c') {n m : ℕ} {S : Set (MooreFreeLoopSpace M)}

include hcc' in
/-- **Fine samples have small energy**: the last point of the slide at the stage `n + m`, from a
tuple of the region for `c'` with `n + 1` vertices, lies in the region for `c` once
`(n + 1) c' < (n + m + 1) c`. -/
private theorem slide_one_repeatIterate_mem (hS : ∀ γ ∈ S, pathComponent γ ⊆ S)
    (hm : ((n : ℝ) + 1) * c' < (((n + m : ℕ) : ℝ) + 1) * c) (q : freeLoopRegion hr' hc' n S) :
    slide hr' hc' (1, repeatIterate hr' hc' n S m q) ∈ freeLoopRegion hr hc (n + m) S := by
  have hpos : (0 : ℝ) < ((n + m : ℕ) : ℝ) + 1 := by positivity
  rw [freeLoopRegion_eq_inter hr hc hr' hc' hcc']
  refine ⟨slide_mem hr' hc' hS _, mem_cyclicDiscreteEnergyStrictSublevel.2 ?_⟩
  have hE := succ_mul_cyclicDiscreteEnergy_sample_brokenGeodesicLoop_le hr' _
    (dist_homeomorph_symm_lt hr' hc' q) (n + m)
  rw [← freeLoopRegionMap_apply_eq_brokenGeodesicLoop,
    ← DFunLike.congr_fun (freeLoopRegionMap_comp_repeatIterate hr' hc' n S m) q] at hE
  rw [homeomorph_symm_slide_one, ← mul_lt_mul_iff_right₀ hpos]
  calc _ ≤ _ := hE
    _ ≤ ((n : ℝ) + 1) * c' := by gcongr; exact (cyclicDiscreteEnergy_lt hr' hc' q).le
    _ < _ := hm

include hcc' in
/-- The slide from a tuple of the region for `c`, seen in the region for `c'`, stays in the region
for `c`. -/
private theorem slide_repeatIterate_inclusion_mem (hS : ∀ γ ∈ S, pathComponent γ ⊆ S)
    (t : unitInterval) (q : freeLoopRegion hr hc n S) (q' : freeLoopRegion hr' hc' n S)
    (hq : q.val = q'.val) :
    slide hr' hc' (t, repeatIterate hr' hc' n S m q') ∈ freeLoopRegion hr hc (n + m) S := by
  rw [freeLoopRegion_eq_inter hr hc hr' hc' hcc']
  refine ⟨slide_mem hr' hc' hS _, mem_cyclicDiscreteEnergyStrictSublevel.2 ?_⟩
  refine (cyclicDiscreteEnergy_slide_le hr' hc' _).trans_lt ?_
  rw [cyclicDiscreteEnergy_repeatIterate, ← hq]
  exact cyclicDiscreteEnergy_lt hr hc q

/-- The maps repeating the base vertex agree on the regions for two cut-offs. -/
private theorem coe_repeatIterate_eq (q : freeLoopRegion hr hc n S)
    (q' : freeLoopRegion hr' hc' n S) (hq : q.val = q'.val) (k : ℕ) :
    (repeatIterate hr hc n S k q).val = (repeatIterate hr' hc' n S k q').val := by
  induction k with
  | zero => exact hq
  | succ k ih => rw [coe_repeatIterate_succ, coe_repeatIterate_succ, ih]

/-- **The regions of closed broken geodesics for two cut-offs are interleaved over the free loop
space.** Let `0 < c ≤ c'`, and let `S` be a union of path components of the free loop space. For
every `n` there are `m` and a map `s` over the free loop space from the region for `c'` with `n + 1`
vertices to the region for `c` with `n + m + 1` vertices, such that both composites of `s` with the
inclusions of the regions for `c` in those for `c'` are homotopic over the free loop space to the
maps repeating the base vertex `m` more times. -/
theorem exists_homotopic_iterate_freeLoopRegionInclusion (hpos : 0 < c)
    (hS : ∀ γ ∈ S, pathComponent γ ⊆ S) (n : ℕ) :
    ∃ m, ∃ s : MooreOverMap (freeLoopRegionMap hr' hc' n S) (freeLoopRegionMap hr hc (n + m) S),
      (s.comp (freeLoopRegionInclusion hr hc hr' hc' hcc' n S)).Homotopic
          (.iterate (fun n ↦ .ofHomotopy _ (repeatFirstVertexHomotopy hr hc n S)) n m) ∧
        ((freeLoopRegionInclusion hr hc hr' hc' hcc' (n + m) S).comp s).Homotopic
          (.iterate (fun n ↦ .ofHomotopy _ (repeatFirstVertexHomotopy hr' hc' n S)) n m) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((n : ℝ) + 1) * c' < (((n + m : ℕ) : ℝ) + 1) * c := by
    obtain ⟨m, hm⟩ := exists_nat_gt (((n : ℝ) + 1) * c' / c)
    refine ⟨m, ((div_lt_iff₀ hpos).1 hm).trans_le ?_⟩
    gcongr
    push_cast
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  -- The sampling map, and the slide to it in the region for `c'`.
  let f : C(freeLoopRegion hr' hc' n S, freeLoopRegion hr hc (n + m) S) :=
    ⟨fun q ↦ ⟨_, slide_one_repeatIterate_mem hr hc hr' hc' hcc' hS hm q⟩, by fun_prop⟩
  let i (l : ℕ) := ContinuousMap.inclusion
    (freeLoopRegion_subset_freeLoopRegion hr hc hr' hc' hcc' l S)
  let G' : (repeatIterate hr' hc' n S m).Homotopy ((i (n + m)).comp f) :=
    { toFun x := ⟨_, slide_mem hr' hc' hS (x.1, repeatIterate hr' hc' n S m x.2)⟩
      continuous_toFun := by fun_prop
      map_zero_left q := Subtype.ext (slide_zero hr' hc' _)
      map_one_left q := rfl }
  -- The slide from the region for `c` stays in the region for `c`.
  let G : (repeatIterate hr hc n S m).Homotopy (f.comp (i n)) :=
    { toFun x := ⟨_, slide_repeatIterate_inclusion_mem hr hc hr' hc' hcc' (m := m) hS x.1 x.2
        (i n x.2) rfl⟩
      continuous_toFun := by fun_prop
      map_zero_left q := Subtype.ext ((slide_zero hr' hc' _).trans
        (coe_repeatIterate_eq hr hc hr' hc' q (i n q) rfl m).symm)
      map_one_left q := rfl }
  -- The broken geodesics of the slide are the paths of the sampling map over the free loop space.
  let K : (freeLoopRegionMap hr' hc' n S).Homotopy ((freeLoopRegionMap hr hc (n + m) S).comp f) :=
    ((ContinuousMap.Homotopy.refl _).comp G').cast
      (freeLoopRegionMap_comp_repeatIterate hr' hc' n S m)
      (by rw [← ContinuousMap.comp_assoc, freeLoopRegionMap_comp_inclusion hr hc hr' hc' hcc'])
  have hK (x : unitInterval × freeLoopRegion hr' hc' n S) :
      K x = freeLoopRegionMap hr' hc' (n + m) S (G' x) := by
    simp only [K, ContinuousMap.Homotopy.cast_apply, ContinuousMap.Homotopy.comp_apply,
      ContinuousMap.Homotopy.refl_apply]
  refine ⟨m, .ofHomotopy f K, ?_, ?_⟩
  · rw [freeLoopRegionInclusion_eq_ofCompEq, MooreOverMap.ofHomotopy_comp_ofCompEq]
    refine .trans ?_ (iterate_repeatFirstVertex_homotopic hr hc n S m).symm
    refine MooreOverMap.homotopic_ofHomotopy_ofCompEq G _ _ fun x ↦ ?_
    simp only [ContinuousMap.Homotopy.cast_apply, ContinuousMap.Homotopy.compContinuousMap_apply,
      hK]
    -- `G x` and `G' (x.1, i n x.2)` have the same underlying point
    -- `slide hr' hc' (x.1, repeatIterate hr' hc' n S m (i n x.2))` by definition.
    exact (freeLoopRegionMap_eq_freeLoopRegionMap hr hc hr' hc' (G x) (G' (x.1, i n x.2)) rfl).symm
  · rw [freeLoopRegionInclusion_eq_ofCompEq, MooreOverMap.ofCompEq_comp_ofHomotopy]
    refine .trans ?_ (iterate_repeatFirstVertex_homotopic hr' hc' n S m).symm
    refine MooreOverMap.homotopic_ofHomotopy_ofCompEq G' _ _ fun x ↦ ?_
    simp only [ContinuousMap.Homotopy.cast_apply, hK]

end Interleaving

end TauCeti.Manifold
