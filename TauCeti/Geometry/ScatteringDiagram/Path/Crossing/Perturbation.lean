/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Word
public import TauCeti.Geometry.ScatteringDiagram.Path.Common
import TauCeti.Data.List.Forall2
import TauCeti.Geometry.ScatteringDiagram.Path.Perturbation
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Topology.Algebra.Affine.Span
import TauCeti.Combinatorics.Quiver.Vertices
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.RingTheory.SimpleModule.Basic

/-!
# Stability of signed wall crossings and transfer of loop consistency

Small perturbations of the endpoints of an admissible segment preserve its ordered
signed crossing events. Crossed walls retain a transverse intersection in their
relative interiors. The walls need not be closed. Away from the singular support, passing to
the closure preserves membership, so compactness keeps the segment away from the closures
of walls it misses. Simultaneous crossings persist because the incident walls share an
affine span. A polygonal path consequently retains its event list and wall product
under sufficiently small perturbations of all its vertices, including its endpoints.
For paths through a finite polyhedral complex, this also preserves the free-group
crossing word.

Uniform translation preserves every segment velocity, so sufficiently small uniform
translations preserve the signed crossing events for arbitrary functionals without any
kernel hypothesis. Combined with `TauCeti.CommonWallComplement`, a nonempty vertex list
shared across finitely many finite subfamilies of a countable family of codimension-one
polyhedra can be uniformly translated to a common admissible path for all families while
preserving the signed crossing events (or crossing words, for finite polyhedral complexes)
at every tested index.

Stability of the product and density of admissible interior vertices transfer the identity
product for loops along a prefunctor preserving vertex positions. Restriction and refinement
use `wallPathProduct_eq_one_of_mapPath` to transfer consistency.

## Attribution

Adapted from `Mei/Geometry/Convex/Polyhedron/Perturbation.lean`,
`Mei/Geometry/Convex/Polyhedron/Path/Perturbation.lean`,
`Mei/Geometry/Convex/Polyhedron/CommonPath.lean`, and
`Mei/Geometry/Convex/PolyhedralComplex/CommonPerturbation.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commits
`b8e87a259d4a511370e5f8365cc9bc604614d979` and
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original authors: Codex, Claude.
-/

public section

open Set Filter Topology

namespace TauCeti.WallComplement

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : ι → Set V} {x y x' y' : WallComplement W}

/-- At an admissible crossing, the wall direction is proper and contains the kernel
of a nonzero normal, so it equals that kernel. -/
private theorem ker_eq_direction_of_mem_crossings (e : x ⟶ y) {i : ι} {t : ℝ}
    (ht : (i, t) ∈ crossings x y) {ν : V →ₗ[ℝ] ℝ}
    (hν : LinearMap.ker ν ≤ (affineSpan ℝ (W i)).direction) :
    LinearMap.ker ν = (affineSpan ℝ (W i)).direction := by
  have htrans := e.down.transverse i ⟨t, (mem_crossings x y i t).mp ht⟩
  exact ν.ker_eq_of_le_of_ne_top hν fun h => htrans (by simp [h])

section Geometry

variable [FiniteDimensional ℝ V]

/-- The normal velocity is continuous and stays nonzero near the endpoints of an
admissible segment crossing the wall. -/
private theorem continuousAt_normalVelocity_of_mem_crossings (e : x ⟶ y) {i : ι} {t : ℝ}
    (ht : (i, t) ∈ crossings x y) {ν : V →ₗ[ℝ] ℝ}
    (hν : LinearMap.ker ν ≤ (affineSpan ℝ (W i)).direction) :
    ContinuousAt (fun q : V × V => ν (q.2 - q.1)) (x.val, y.val) ∧
      ∀ᶠ q in 𝓝 (x.val, y.val), ν (q.2 - q.1) ≠ 0 := by
  have hc : ContinuousAt (fun q : V × V => ν (q.2 - q.1)) (x.val, y.val) :=
    (ν.continuous_of_finiteDimensional.comp (continuous_snd.sub continuous_fst)).continuousAt
  exact ⟨hc, hc.eventually_ne (e.down.apply_sub_ne_zero_of_mem_crossings ht hν)⟩

/-- At a crossed wall, the contact parameter varies continuously with the endpoints.
The moved contact stays in the relative interior of the wall for sufficiently small moves. -/
private theorem exists_continuousAt_crossingParameter (e : x ⟶ y)
    {i : ι} {t : ℝ} (ht : (i, t) ∈ crossings x y) (ν : V →ₗ[ℝ] ℝ)
    (hν : LinearMap.ker ν ≤ (affineSpan ℝ (W i)).direction) :
    ∃ τ : V × V → ℝ, ContinuousAt τ (x.val, y.val) ∧ τ (x.val, y.val) = t ∧
      ∀ᶠ q in 𝓝 (x.val, y.val),
        τ q ∈ Icc (0 : ℝ) 1 ∧ AffineMap.lineMap q.1 q.2 (τ q) ∈ W i := by
  obtain ⟨hIcc, hwall⟩ := (mem_crossings x y i t).mp ht
  obtain ⟨hIoo, hinterior⟩ := e.down.crossing_mem_intrinsicInterior hIcc hwall
  have hker := ker_eq_direction_of_mem_crossings e ht hν
  let z := AffineMap.lineMap x.val y.val t
  let velocity : V × V → ℝ := fun q => ν (q.2 - q.1)
  let τ : V × V → ℝ := fun q => (ν z - ν q.1) / velocity q
  obtain ⟨hvel, hnearNe⟩ := continuousAt_normalVelocity_of_mem_crossings e ht hν
  have hne : velocity (x.val, y.val) ≠ 0 := hnearNe.self_of_nhds
  have hc : ContinuousAt τ (x.val, y.val) :=
    (continuous_const.sub (ν.continuous_of_finiteDimensional.comp continuous_fst)).continuousAt.div
      hvel hne
  have hτ : τ (x.val, y.val) = t := by
    symm
    apply ν.eq_div_of_apply_add_smul_eq hne
    simp [z, AffineMap.lineMap_apply_module', add_comm]
  have hspan : ∀ᶠ q in 𝓝 (x.val, y.val),
      AffineMap.lineMap q.1 q.2 (τ q) ∈ affineSpan ℝ (W i) := by
    filter_upwards [hnearNe] with q hq
    have hz : z ∈ affineSpan ℝ (W i) := subset_affineSpan ℝ _ hwall
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hz, ← hker, LinearMap.mem_ker,
      vsub_eq_sub]
    have hq' : ν q.2 - ν q.1 ≠ 0 := by simpa only [map_sub] using hq
    simp [AffineMap.lineMap_apply_module', τ, velocity, hq']
  have hpoint : Tendsto (fun q : V × V => AffineMap.lineMap q.1 q.2 (τ q))
      (𝓝 (x.val, y.val)) (𝓝 z) := by
    simpa only [hτ] using (continuousAt_fst.lineMap continuousAt_snd hc).tendsto
  have hnear := hpoint.eventually ((mem_intrinsicInterior_iff_eventually.mp hinterior).2)
  refine ⟨τ, hc, hτ, ?_⟩
  filter_upwards [hc.eventually_mem (isOpen_Ioo.mem_nhds (hτ ▸ hIoo)), hnear, hspan]
    with q hq hmem hqspan
  exact ⟨Ioo_subset_Icc_self hq, hmem hqspan⟩

omit [FiniteDimensional ℝ V] in
/-- A wall missed by the original segment is avoided in a neighborhood of its endpoints. -/
private theorem eventually_no_crossings (i : ι) (hclosed : IsClosed (W i))
    (hmiss : ¬∃ t, (i, t) ∈ crossings x y) :
    ∀ᶠ q in 𝓝 (x.val, y.val), ∀ s ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap q.1 q.2 s ∉ W i := by
  have hc : Continuous (fun p : (V × V) × ℝ => AffineMap.lineMap p.1.1 p.1.2 p.2) :=
    continuous_fst.fst.lineMap continuous_fst.snd continuous_snd
  have h : ∀ᶠ p : (V × V) × ℝ in 𝓝 (x.val, y.val) ×ˢ 𝓝ˢ (Icc (0 : ℝ) 1),
      AffineMap.lineMap p.1.1 p.1.2 p.2 ∉ W i := by
    refine isCompact_Icc.mem_prod_nhdsSet_of_forall fun s hs => ?_
    rw [← nhds_prod_eq]
    exact hc.continuousAt.eventually_mem (hclosed.isOpen_compl.mem_nhds
      fun hm => hmiss ⟨s, (mem_crossings x y i s).mpr ⟨hs, hm⟩⟩)
  exact h.curry.mono fun _ hq => hq.self_of_nhdsSet

/-- Pairwise order of crossing parameters is stable, including equality for coplanar walls. -/
private theorem eventually_crossingParameter_lt_iff (e : x ⟶ y) {i j : ι} {s t : ℝ}
    (hs : (i, s) ∈ crossings x y) (ht : (j, t) ∈ crossings x y)
    {σ τ : V × V → ℝ} (hcσ : ContinuousAt σ (x.val, y.val))
    (hcτ : ContinuousAt τ (x.val, y.val)) (hσ : σ (x.val, y.val) = s)
    (hτ : τ (x.val, y.val) = t)
    (hσmem : ∀ᶠ q in 𝓝 (x.val, y.val),
      AffineMap.lineMap q.1 q.2 (σ q) ∈ W i)
    (hτmem : ∀ᶠ q in 𝓝 (x.val, y.val),
      AffineMap.lineMap q.1 q.2 (τ q) ∈ W j)
    (ν : V →ₗ[ℝ] ℝ) (hν : LinearMap.ker ν ≤ (affineSpan ℝ (W j)).direction) :
    ∀ᶠ q in 𝓝 (x.val, y.val), σ q < τ q ↔ s < t := by
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · filter_upwards [hcσ.eventually_lt hcτ (by rwa [hσ, hτ])] with q hq
    exact iff_of_true hq hlt
  · -- Both perturbed points lie in the same affine span, so transversality forces equality.
    obtain ⟨hsI, hsi⟩ := (mem_crossings x y i s).mp hs
    have hspan := affineSpan_eq_of_notMem_singularSupport (e.down.regular s hsI) hsi
      ((mem_crossings x y j s).mp ht).2
    have hker := ker_eq_direction_of_mem_crossings e ht hν
    have hnearNe := (continuousAt_normalVelocity_of_mem_crossings e ht hν).2
    filter_upwards [hσmem, hτmem, hnearNe] with q hi hj hq
    have htrans : q.2 - q.1 ∉ (affineSpan ℝ (W j)).direction := by
      rwa [← hker, LinearMap.mem_ker]
    have he := (affineSpan ℝ (W j)).subsingleton_preimage_lineMap htrans
      (hspan ▸ subset_affineSpan ℝ _ hi) (subset_affineSpan ℝ _ hj)
    simp [he]
  · filter_upwards [hcτ.eventually_lt hcσ (by rwa [hσ, hτ])] with q hq
    exact iff_of_false hq.asymm hgt.asymm

end Geometry

section Events

variable [Finite ι]

/-- Matching event times in increasing order and preserving the signed sets at
those times suffices for equality of the segment event lists. -/
private theorem segmentCrossingEvents_eq_of_matching (ν : ι → V →ₗ[ℝ] ℝ)
    (e : x ⟶ y) (e' : x' ⟶ y') (f : ℝ → ℝ)
    (horder : ∀ s ∈ orderedCrossingTimes e, ∀ t ∈ orderedCrossingTimes e, s < t → f s < f t)
    (hmatch : ∀ t ∈ orderedCrossingTimes e, ∀ i,
      (i, f t) ∈ crossings x' y' ↔ (i, t) ∈ crossings x y)
    (hcover : ∀ t ∈ orderedCrossingTimes e', ∃ s ∈ orderedCrossingTimes e, f s = t)
    (hsign : ∀ i t, (i, t) ∈ crossings x y →
      (0 < ν i (y'.val - x'.val) ↔ 0 < ν i (y.val - x.val))) :
    segmentCrossingEvents ν e' = segmentCrossingEvents ν e := by
  have hsorted : ((orderedCrossingTimes e).map f).Pairwise (· < ·) :=
    List.pairwise_map.mpr <|
      (pairwise_orderedCrossingTimes e).imp_of_mem fun hs ht hlt => horder _ hs _ ht hlt
  have htimes : orderedCrossingTimes e' = (orderedCrossingTimes e).map f := by
    refine (pairwise_orderedCrossingTimes e').eq_of_mem_iff hsorted fun t => ?_
    simp only [List.mem_map]
    refine ⟨hcover t, ?_⟩
    rintro ⟨s, hs, rfl⟩
    obtain ⟨i, hi⟩ := (mem_orderedCrossingTimes e s).mp hs
    exact (mem_orderedCrossingTimes e' (f s)).mpr ⟨i, (hmatch s hs i).mpr hi⟩
  simp only [segmentCrossingEvents_def, htimes, List.map_map]
  apply List.map_congr_left
  intro t ht
  ext ⟨i, a⟩
  simp only [Function.comp_apply, mem_signedCrossingEvent, hmatch t ht]
  exact and_congr_right fun hi => by simp only [crossingExponent, hsign i t hi]

/-- An order-preserving correspondence of crossing times for the same wall indices
matches simultaneous crossings, and therefore preserves the ordered event lists. -/
private theorem segmentCrossingEvents_eq_of_crossingParameters (ν : ι → V →ₗ[ℝ] ℝ)
    (e : x ⟶ y) (e' : x' ⟶ y') (τ : ι → ℝ)
    (hmem : ∀ i s, (i, s) ∈ crossings x' y' ↔ (∃ t, (i, t) ∈ crossings x y) ∧ s = τ i)
    (horder : ∀ i j s t, (i, s) ∈ crossings x y → (j, t) ∈ crossings x y →
      (τ i < τ j ↔ s < t))
    (hsign : ∀ i t, (i, t) ∈ crossings x y →
      (0 < ν i (y'.val - x'.val) ↔ 0 < ν i (y.val - x.val))) :
    segmentCrossingEvents ν e' = segmentCrossingEvents ν e := by
  classical
  have hrep (t : ℝ) (ht : t ∈ orderedCrossingTimes e) : ∃ i, (i, t) ∈ crossings x y :=
    (mem_orderedCrossingTimes e t).mp ht
  choose i hi using hrep
  -- Each old event is represented by any one of its incident walls.
  let f (t : ℝ) := if ht : t ∈ orderedCrossingTimes e then τ (i t ht) else 0
  have hf (t) (ht : t ∈ orderedCrossingTimes e) : f t = τ (i t ht) := dite_eq_left ht
  have heq {j s t} (ht : t ∈ orderedCrossingTimes e) (hs : (j, s) ∈ crossings x y) :
      f t = τ j ↔ t = s := by
    rw [hf t ht]
    exact eq_iff_eq_of_lt_iff_lt_of_gt_iff_gt (horder _ _ _ _ (hi t ht) hs)
      (horder _ _ _ _ hs (hi t ht))
  refine segmentCrossingEvents_eq_of_matching ν e e' f ?_ ?_ ?_ hsign
  · intro s hs t ht hlt
    rw [hf s hs, hf t ht]
    exact (horder _ _ _ _ (hi s hs) (hi t ht)).mpr hlt
  · intro t ht j
    rw [hmem]
    exact ⟨fun ⟨⟨s, hs⟩, h⟩ => (heq ht hs).mp h ▸ hs, fun hs => ⟨⟨t, hs⟩, (heq ht hs).mpr rfl⟩⟩
  · intro s hs
    obtain ⟨j, hj⟩ := (mem_orderedCrossingTimes e' s).mp hs
    obtain ⟨⟨t, ht⟩, rfl⟩ := (hmem j s).mp hj
    have ht' := (mem_orderedCrossingTimes e t).mpr ⟨j, ht⟩
    exact ⟨t, ht', (heq ht' ht).mpr rfl⟩

variable [FiniteDimensional ℝ V]

/-- Continuous contact parameters can be chosen for all walls met by an admissible
segment. Nearby admissible segments cross exactly those walls, at the chosen times. -/
private theorem exists_crossingParameters (e : x ⟶ y) (hclosed : ∀ i, IsClosed (W i))
    (ν : ι → V →ₗ[ℝ] ℝ) (hν : ∀ i, LinearMap.ker (ν i) ≤ (affineSpan ℝ (W i)).direction) :
    ∃ τ : ι → V × V → ℝ, (∀ i, ContinuousAt (τ i) (x.val, y.val)) ∧
      (∀ i t, (i, t) ∈ crossings x y → τ i (x.val, y.val) = t) ∧
      ∀ᶠ q in 𝓝 (x.val, y.val), ∀ i t,
        (t ∈ Icc (0 : ℝ) 1 ∧ AffineMap.lineMap q.1 q.2 t ∈ W i) ↔
          (∃ s, (i, s) ∈ crossings x y) ∧ t = τ i q := by
  -- For a wall that is missed, only avoidance is needed.
  have hwall (i : ι) : ∃ τ : V × V → ℝ, ContinuousAt τ (x.val, y.val) ∧
      (∀ t, (i, t) ∈ crossings x y → τ (x.val, y.val) = t) ∧
      ∀ᶠ q in 𝓝 (x.val, y.val), ∀ t,
        (t ∈ Icc (0 : ℝ) 1 ∧ AffineMap.lineMap q.1 q.2 t ∈ W i) ↔
          (∃ s, (i, s) ∈ crossings x y) ∧ t = τ q := by
    by_cases h : ∃ t, (i, t) ∈ crossings x y
    · obtain ⟨t, ht⟩ := h
      obtain ⟨τ, hc, hτ, hq⟩ := exists_continuousAt_crossingParameter e ht (ν i) (hν i)
      have hker := ker_eq_direction_of_mem_crossings e ht (hν i)
      have hnearNe := (continuousAt_normalVelocity_of_mem_crossings e ht (hν i)).2
      refine ⟨τ, hc, fun s hs => hτ.trans (e.down.subsingleton_crossing i
        ((mem_crossings x y i t).mp ht) ((mem_crossings x y i s).mp hs)), ?_⟩
      filter_upwards [hq, hnearNe] with q hq hqne
      intro s
      refine ⟨fun hs => ⟨⟨t, ht⟩, ?_⟩, fun hs => hs.2.symm ▸ hq⟩
      apply (affineSpan ℝ (W i)).subsingleton_preimage_lineMap ?_
        (subset_affineSpan ℝ _ hs.2) (subset_affineSpan ℝ _ hq.2)
      rwa [vsub_eq_sub, ← hker, LinearMap.mem_ker]
    · refine ⟨fun _ => 0, continuousAt_const, fun t ht => (h ⟨t, ht⟩).elim, ?_⟩
      filter_upwards [eventually_no_crossings i (hclosed i) h] with q hq
      exact fun t => iff_of_false (fun hs => hq t hs.1 hs.2) (fun hs => h hs.1)
  choose τ hc hτ hnear using hwall
  exact ⟨τ, hc, hτ, eventually_all.mpr hnear⟩

/-- At each crossed wall the sign of the normal velocity persists under small
perturbations of the segment endpoints. -/
private theorem eventually_normalVelocity_pos_iff (e : x ⟶ y)
    (ν : ι → V →ₗ[ℝ] ℝ) (hν : ∀ i, LinearMap.ker (ν i) ≤ (affineSpan ℝ (W i)).direction) :
    ∀ᶠ q in 𝓝 (x.val, y.val), ∀ i t, (i, t) ∈ crossings x y →
      (0 < ν i (q.2 - q.1) ↔ 0 < ν i (y.val - x.val)) := by
  refine eventually_all.mpr fun i => ?_
  by_cases hi : ∃ t, (i, t) ∈ crossings x y
  · obtain ⟨t, ht⟩ := hi
    obtain ⟨hc, hnearNe⟩ := continuousAt_normalVelocity_of_mem_crossings e ht (hν i)
    rcases hnearNe.self_of_nhds.lt_or_gt with hneg | hpos
    · filter_upwards [hc.eventually_lt continuousAt_const hneg] with q hq _ _
      exact iff_of_false hq.not_gt hneg.not_gt
    · filter_upwards [continuousAt_const.eventually_lt hc hpos] with q hq _ _
      exact iff_of_true hq hpos
  · exact Eventually.of_forall fun _ t ht => (hi ⟨t, ht⟩).elim

/-- Admissible segments with endpoints sufficiently close to those of a given
admissible segment have the same ordered signed crossing events. Intersections
with several coplanar walls remain a single event. -/
private theorem eventually_segmentCrossingEvents_eq_of_isClosed (e : x ⟶ y)
    (hclosed : ∀ i, IsClosed (W i))
    (ν : ι → V →ₗ[ℝ] ℝ) (hν : ∀ i, LinearMap.ker (ν i) ≤ (affineSpan ℝ (W i)).direction) :
    ∀ᶠ q in 𝓝 (x.val, y.val), ∀ (x' y' : WallComplement W) (e' : x' ⟶ y'),
      x'.val = q.1 → y'.val = q.2 → segmentCrossingEvents ν e' = segmentCrossingEvents ν e := by
  obtain ⟨τ, hc, hτ, hnear⟩ := exists_crossingParameters e hclosed ν hν
  have hpair (i j : ι) : ∀ᶠ q in 𝓝 (x.val, y.val), ∀ s t,
      (i, s) ∈ crossings x y → (j, t) ∈ crossings x y → (τ i q < τ j q ↔ s < t) := by
    by_cases hij : (∃ s, (i, s) ∈ crossings x y) ∧ (∃ t, (j, t) ∈ crossings x y)
    · obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hij
      have hhit {k : ι} {u : ℝ} (hu : (k, u) ∈ crossings x y) :=
        hnear.mono fun q hq => ((hq k (τ k q)).mpr ⟨⟨u, hu⟩, rfl⟩).2
      filter_upwards [eventually_crossingParameter_lt_iff e hs ht (hc i) (hc j) (hτ i s hs)
        (hτ j t ht) (hhit hs) (hhit ht) (ν j) (hν j)] with q hq s' t' hs' ht'
      have hsame {k : ι} {a b : ℝ} (ha : (k, a) ∈ crossings x y)
          (hb : (k, b) ∈ crossings x y) : a = b :=
        (hτ k a ha).symm.trans (hτ k b hb)
      rwa [hsame hs' hs, hsame ht' ht]
    · exact Eventually.of_forall fun _ s t hs ht => (hij ⟨⟨s, hs⟩, ⟨t, ht⟩⟩).elim
  filter_upwards [hnear, eventually_all.mpr fun i => eventually_all.mpr (hpair i),
    eventually_normalVelocity_pos_iff e ν hν] with ⟨a, b⟩ hm ho hn
  rintro x' y' e' rfl rfl
  exact segmentCrossingEvents_eq_of_crossingParameters ν e e' (fun i => τ i (x'.val, y'.val))
    (fun i t => (mem_crossings x' y' i t).trans (hm i t)) ho hn

/-- Lifting an admissible segment to the closure of a wall family in finite dimension preserves
admissibility and signed crossing events. -/
private theorem exists_closure_segmentCrossingEvents_eq (e : x ⟶ y) (ν : ι → V →ₗ[ℝ] ℝ) :
    ∃ (x' y' : WallComplement (fun i => closure (W i))) (e' : x' ⟶ y'),
      x'.val = x.val ∧ y'.val = y.val ∧
      segmentCrossingEvents ν e' = segmentCrossingEvents ν e := by
  have hxreg : x.val ∉ singularSupport W := by
    simpa using e.down.regular 0 (left_mem_Icc.mpr zero_le_one)
  have hyreg : y.val ∉ singularSupport W := by
    simpa using e.down.regular 1 (right_mem_Icc.mpr zero_le_one)
  let x' : WallComplement (fun i => closure (W i)) :=
    ⟨x.val, fun i hi => x.notMem i ((mem_closure_iff_of_notMem_singularSupport hxreg i).mp hi)⟩
  let y' : WallComplement (fun i => closure (W i)) :=
    ⟨y.val, fun i hi => y.notMem i ((mem_closure_iff_of_notMem_singularSupport hyreg i).mp hi)⟩
  let e' : x' ⟶ y' := ⟨⟨fun i ⟨t, ht, hi⟩ => by
    rw [affineSpan_closure]
    exact e.down.transverse i ⟨t, ht,
      (mem_closure_iff_of_notMem_singularSupport (e.down.regular t ht) i).mp hi⟩,
    fun t ht => fun hs => e.down.regular t ht (singularSupport_closure_subset W hs)⟩⟩
  have hcross (i : ι) (t : ℝ) : (i, t) ∈ crossings x' y' ↔ (i, t) ∈ crossings x y := by
    simp only [mem_crossings]
    exact and_congr_right fun ht =>
      mem_closure_iff_of_notMem_singularSupport (e.down.regular t ht) i
  have htimes : orderedCrossingTimes e' = orderedCrossingTimes e :=
    (pairwise_orderedCrossingTimes e').eq_of_mem_iff (pairwise_orderedCrossingTimes e) fun t => by
      simp only [mem_orderedCrossingTimes, hcross]
  refine ⟨x', y', e', rfl, rfl, ?_⟩
  rw [segmentCrossingEvents_def, segmentCrossingEvents_def, htimes]
  refine List.map_congr_left fun t _ => ?_
  ext ⟨i, s⟩
  simp only [mem_signedCrossingEvent, hcross, x', y']

/-- In finite dimension, small endpoint perturbations preserve the signed crossing events of an
admissible segment without requiring the walls to be closed. -/
theorem eventually_segmentCrossingEvents_eq (e : x ⟶ y)
    (ν : ι → V →ₗ[ℝ] ℝ) (hν : ∀ i, LinearMap.ker (ν i) ≤ (affineSpan ℝ (W i)).direction) :
    ∀ᶠ q in 𝓝 (x.val, y.val), ∀ (x' y' : WallComplement W) (e' : x' ⟶ y'),
      x'.val = q.1 → y'.val = q.2 → segmentCrossingEvents ν e' = segmentCrossingEvents ν e := by
  obtain ⟨xc, yc, ec, hxc, hyc, hec⟩ := exists_closure_segmentCrossingEvents_eq e ν
  have hνc (i : ι) : LinearMap.ker (ν i) ≤ (affineSpan ℝ (closure (W i))).direction :=
    (hν i).trans (AffineSubspace.direction_le (affineSpan_mono ℝ subset_closure))
  have hev := eventually_segmentCrossingEvents_eq_of_isClosed ec (fun _ => isClosed_closure) ν hνc
  rw [hxc, hyc] at hev
  filter_upwards [hev] with q hq x₁ y₁ e₁ hx₁ hy₁
  obtain ⟨x₁c, y₁c, e₁c, hx₁c, hy₁c, he₁c⟩ := exists_closure_segmentCrossingEvents_eq e₁ ν
  exact he₁c.symm.trans ((hq x₁c y₁c e₁c (hx₁c.trans hx₁) (hy₁c.trans hy₁)).trans hec)

end Events

end TauCeti.WallComplement

namespace Quiver.Path

open TauCeti WallComplement

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [Finite ι] {W : ι → Set V} {x y : WallComplement W}

/-- Moving the vertices of an admissible polygonal path by sufficiently small distances
preserves the ordered list of signed events of any resulting admissible path, with
simultaneous crossings grouped together. Both endpoints may move. -/
theorem exists_pos_signedCrossingEvents_eq_of_forall₂_dist_lt (p : AdmissiblePLPath x y)
    (ν : ι → V →ₗ[ℝ] ℝ)
    (hν : ∀ i, LinearMap.ker (ν i) ≤ (affineSpan ℝ (W i)).direction) :
    ∃ ε > 0, ∀ {x' y' : WallComplement W} (q : AdmissiblePLPath x' y'),
      List.Forall₂ (fun a b => dist a b < ε) (p.vertices.map WallComplement.val)
        (q.vertices.map WallComplement.val) →
        q.signedCrossingEvents ν = p.signedCrossingEvents ν := by
  have hsplit {R : V → V → Prop} {l l' : List V} {a b : V} :
      List.Forall₂ R (l ++ [a]) (l' ++ [b]) → R a b ∧ List.Forall₂ R l l' := by
    rw [← List.forall₂_reverse_iff]
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.forall₂_cons, List.forall₂_reverse_iff, imp_self]
  induction p with
  | nil =>
    refine ⟨1, one_pos, fun q hq => ?_⟩
    cases q with
    | nil => simp
    | cons q e => simpa using hq.length_eq
  | @cons z w p e ih =>
    obtain ⟨r, hr, hp⟩ := ih
    obtain ⟨s, hs, he⟩ := Metric.eventually_nhds_iff.mp
      (eventually_segmentCrossingEvents_eq e ν hν)
    refine ⟨min r s, lt_min hr hs, fun {_ y'} q hq => ?_⟩
    cases q with
    | nil => simpa using hq.length_eq
    | @cons z' _ q e' =>
      simp only [vertices_cons, List.concat_eq_append, List.map_append, List.map_singleton] at hq
      obtain ⟨hw, hq⟩ := hsplit hq
      have hz : dist z.val z'.val < min r s := by
        have hlast := hq
        rw [← p.dropLast_append_end_eq, ← q.dropLast_append_end_eq, List.map_append,
          List.map_append, List.map_singleton, List.map_singleton] at hlast
        exact (hsplit hlast).1
      have hdist : dist (z'.val, y'.val) (z.val, w.val) < s := by
        rw [Prod.dist_eq, max_lt_iff, dist_comm z'.val, dist_comm y'.val]
        exact ⟨hz.trans_le (min_le_right _ _), hw.trans_le (min_le_right _ _)⟩
      simp only [signedCrossingEvents_cons,
        hp q (hq.imp fun _ _ hab => hab.trans_le (min_le_left _ _)),
        he hdist z' y' e' rfl rfl]

omit [FiniteDimensional ℝ V] in
/-- Sufficiently small uniform translations of an admissible polygonal path preserve its signed
crossing events for arbitrary functionals, without assuming any kernel condition on `ν` or
closedness of the walls. -/
theorem exists_pos_signedCrossingEvents_eq_of_translate (p : AdmissiblePLPath x y)
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    (ν : ι → V →ₗ[ℝ] ℝ) :
    ∃ ε > 0, ∀ (w : V) {x' y' : WallComplement W} (q : AdmissiblePLPath x' y'),
      ‖w‖ < ε →
        q.vertices.map WallComplement.val = (p.vertices.map WallComplement.val).map (· + w) →
          q.signedCrossingEvents ν = p.signedCrossingEvents ν := by
  rcases isEmpty_or_nonempty ι with hE | hne
  · exact ⟨1, one_pos, fun _ _ _ q _ _ => by simp⟩
  · obtain ⟨i₀⟩ := hne
    let : FiniteDimensional ℝ V := .of_finrank_pos (by have := hdim i₀; omega)
    have hex (i : ι) : ∃ μ : V →ₗ[ℝ] ℝ, LinearMap.ker μ = (affineSpan ℝ (W i)).direction := by
      have hq : Module.finrank ℝ (V ⧸ (affineSpan ℝ (W i)).direction) = 1 := by
        have := Submodule.finrank_quotient_add_finrank (affineSpan ℝ (W i)).direction
        have := hdim i
        omega
      obtain ⟨μ, -, hker⟩ :=
        (affineSpan ℝ (W i)).direction.exists_dual_ker_eq_of_finrank_quotient_eq_one hq
      exact ⟨μ, hker⟩
    choose μ hμ using hex
    have lengths {a b c d : WallComplement W} {p : AdmissiblePLPath a b}
        {q : AdmissiblePLPath c d} {w : V}
        (h : q.vertices.map WallComplement.val = (p.vertices.map WallComplement.val).map (· + w)) :
        q.length = p.length := by
      simpa using congrArg List.length h
    induction p with
    | nil =>
      refine ⟨1, one_pos, fun _ _ _ q _ hq => ?_⟩
      cases q with
      | nil => simp
      | cons q e =>
        have hlen := lengths hq
        simp at hlen
    | @cons z u p e ih =>
      obtain ⟨r, hr, hp⟩ := ih
      obtain ⟨s, hs, he⟩ := Metric.eventually_nhds_iff.mp
        (eventually_segmentCrossingEvents_eq e μ fun i => (hμ i).le)
      refine ⟨min r s, lt_min hr hs, fun w {x' y'} q hw hq => ?_⟩
      cases q with
      | nil =>
        have hlen := lengths hq
        simp at hlen
      | @cons z' _ q e' =>
        rw [List.map_map, map_vertices_cons_eq_iff] at hq
        obtain ⟨hq, hy'⟩ := hq
        have hz' : z'.val = z.val + w :=
          map_end_eq_of_map_vertices_eq (ψ := (· + w) ∘ WallComplement.val) hq
        have hws : ‖w‖ < s := hw.trans_le (min_le_right _ _)
        have hdist : dist (z'.val, y'.val) (z.val, u.val) < s := by
          rw [Prod.dist_eq, max_lt_iff, hz', hy']
          exact ⟨by simpa [dist_eq_norm] using hws,
            by simpa [dist_eq_norm] using hws⟩
        have hseg := segmentCrossingEvents_eq_of_sub_eq_of_eq ν μ (e := e) (e' := e')
          (by simp only [hy', hz', Function.comp_apply]; abel) (he hdist z' y' e' rfl rfl)
        rw [signedCrossingEvents_cons, signedCrossingEvents_cons,
          hp w q (hw.trans_le (min_le_left _ _)) (by simpa only [List.map_map] using hq), hseg]

/-- Wall transport is unchanged by sufficiently small movements of the vertices of
an admissible polygonal path to those of another admissible path. -/
theorem exists_pos_wallPathProduct_eq_of_forall₂_dist_lt {G : Type*} [Group G]
    (p : AdmissiblePLPath x y) (ν : ι → V →ₗ[ℝ] ℝ)
    (hν : ∀ i, LinearMap.ker (ν i) ≤ (affineSpan ℝ (W i)).direction)
    (label : ι → G) (hcomm : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) →
      Commute (label i) (label j)) :
    ∃ ε > 0, ∀ {x' y' : WallComplement W} (q : AdmissiblePLPath x' y'),
      List.Forall₂ (fun a b => dist a b < ε) (p.vertices.map WallComplement.val)
        (q.vertices.map WallComplement.val) →
        q.wallPathProduct ν label hcomm = p.wallPathProduct ν label hcomm := by
  obtain ⟨ε, hε, hq⟩ := p.exists_pos_signedCrossingEvents_eq_of_forall₂_dist_lt ν hν
  exact ⟨ε, hε, fun q h => q.wallPathProduct_eq_of_signedCrossingEvents_eq ν label hcomm p (hq q h)⟩

/-- If every loop based at a lift of `x` maps to a loop of product one, the same holds at
`x` whenever the prefunctor preserves vertex values. The source walls form a finite family
of codimension-one polyhedra. The directions of the target walls contain the kernels of the
corresponding normals. -/
theorem wallPathProduct_eq_one_of_mapPath {G κ : Type*} [Group G] [Finite κ]
    {W' : κ → Set V} (p : AdmissiblePLPath x x) (ν : ι → V →ₗ[ℝ] ℝ)
    (hν : ∀ i, LinearMap.ker (ν i) ≤ (affineSpan ℝ (W i)).direction)
    (label : ι → G) (hcomm : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) →
      Commute (label i) (label j))
    (hpoly : ∀ j, IsConvexPolyhedron (W' j))
    (hdim : ∀ j, Module.finrank ℝ (affineSpan ℝ (W' j)).direction + 1 = Module.finrank ℝ V)
    (F : WallComplement W' ⥤q WallComplement W) (b : WallComplement W') (hb : b.val = x.val)
    (hF : ∀ q : AdmissiblePLPath b b,
      (F.mapPath q).vertices.map WallComplement.val = q.vertices.map WallComplement.val)
    (hloop : ∀ q : AdmissiblePLPath b b, (F.mapPath q).wallPathProduct ν label hcomm = 1) :
    p.wallPathProduct ν label hcomm = 1 := by
  suffices ∀ (n : ℕ) (v : Fin (n + 1) → V),
      p.vertices.map val = x.val :: (List.ofFn v).concat x.val →
      p.wallPathProduct ν label hcomm = 1 by
    cases p with
    | nil => simp
    | cons q last =>
      cases q with
      | nil => simp
      | cons q e =>
        let a := (q.cons e).end
        -- The intermediate list is nonempty because it includes the penultimate vertex.
        let l := (q.vertices.map val).tail.concat a.val
        have hl : l.length = (q.vertices.map val).tail.length + 1 := by simp [l]
        let v : Fin ((q.vertices.map val).tail.length + 1) → V :=
          fun j => l.get (Fin.cast hl.symm j)
        have hv : List.ofFn v = l := (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get l)
        refine this _ v ?_
        have he : q.vertices.map val = x.val :: (q.vertices.map val).tail := by
          have hn : q.vertices.map val ≠ [] := by simpa using q.vertices_ne_nil
          exact (List.cons_head_tail hn).symm.trans (by simp)
        simp only [Quiver.Path.vertices_cons, List.map_concat, hv, l, a,
          Quiver.Path.end_cons]
        rw [he]
        simp only [List.tail_cons, List.concat_eq_append, List.cons_append]
  intro n v hp
  obtain ⟨ε, hε, hstable⟩ :=
    p.exists_pos_wallPathProduct_eq_of_forall₂_dist_lt ν hν label hcomm
  obtain ⟨w, hw, hdist⟩ :=
    (dense_admissibleInteriorVertices hpoly hdim n b.notMem b.notMem).exists_dist_lt v hε
  obtain ⟨q, hq⟩ := exists_path_of_mem_admissibleInteriorVertices hw
  have huv : List.Forall₂ (fun a c => dist a c < ε) (List.ofFn v) (List.ofFn w) :=
    List.forall₂_ofFn_left_iff.mpr ⟨w, (dist_pi_lt_iff hε).mp hdist, rfl⟩
  have hclose : List.Forall₂ (fun a c => dist a c < ε) (p.vertices.map val)
      ((F.mapPath q).vertices.map val) := by
    rw [hp, hF, hq, hb]
    simp only [List.concat_eq_append]
    exact .cons (by simpa using hε) (List.rel_append huv (.cons (by simpa using hε) .nil))
  rw [← hstable _ hclose, hloop]

end Quiver.Path

namespace Quiver.Path

open TauCeti WallComplement

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {C : FinitePolyhedralComplex h}
  {x y : WallComplement (fun P : C.walls => (P : Set V))}

/-- Sufficiently small entrywise movements of an admissible polygonal path's vertices,
including its endpoints, preserve the crossing word of the resulting admissible path. -/
theorem exists_pos_crossingWord_eq_of_forall₂_dist_lt (p : AdmissiblePLPath x y)
    (ν : C.walls → V →ₗ[ℝ] ℝ)
    (hν : ∀ P, LinearMap.ker (ν P) ≤ (affineSpan ℝ (P : Set V)).direction) :
    ∃ ε > 0, ∀ {x' y' : WallComplement (fun P : C.walls => (P : Set V))}
      (q : AdmissiblePLPath x' y'),
      List.Forall₂ (fun a b => dist a b < ε) (p.vertices.map WallComplement.val)
        (q.vertices.map WallComplement.val) →
        q.crossingWord ν = p.crossingWord ν := by
  let := h.finiteDimensional
  obtain ⟨ε, hε, hq⟩ :=
    p.exists_pos_signedCrossingEvents_eq_of_forall₂_dist_lt ν hν
  refine ⟨ε, hε, fun q hdist => ?_⟩
  rw [crossingWord_eq_prod_signedCrossingEvents, crossingWord_eq_prod_signedCrossingEvents,
    hq q hdist]

end Quiver.Path

namespace TauCeti.CommonWallComplement

open TauCeti.WallComplement

section SignedCrossingEvents

variable {V J K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : J → Type*} {W : ∀ j, ι j → Set V}

/-- Any nonempty vertex list shared by admissible paths at finitely many indices can be uniformly
translated by an arbitrarily small vector to a common admissible path preserving all of their
signed crossing events, without any kernel hypothesis on the coorientations. -/
theorem exists_translate_signedCrossingEvents_eq [Countable J] [∀ j, Countable (ι j)] [Finite K]
    (hpoly : ∀ j i, IsConvexPolyhedron (W j i))
    (hdim : ∀ j i, Module.finrank ℝ (affineSpan ℝ (W j i)).direction + 1 = Module.finrank ℝ V)
    (a : K → J) [∀ k, Finite (ι (a k))]
    {l : List V} (hl : l ≠ []) {ε : ℝ} (hε : 0 < ε)
    {x₀ y₀ : ∀ k, WallComplement (W (a k))}
    (p : ∀ k, Quiver.Path (x₀ k) (y₀ k))
    (hp : ∀ k, (p k).vertices.map WallComplement.val = l)
    (ν : ∀ k, ι (a k) → V →ₗ[ℝ] ℝ) :
    ∃ (w : V) (x y : CommonWallComplement W) (q : Quiver.Path x y),
      ‖w‖ < ε ∧
      q.vertices.map CommonWallComplement.val = l.map (· + w) ∧
      ∀ k, ((projectPrefunctor (a k)).mapPath q).signedCrossingEvents (ν k) =
        (p k).signedCrossingEvents (ν k) := by
  refine exists_translate_forall hpoly hdim a hl hε
    (fun k {_ _} q => q.signedCrossingEvents (ν k) = (p k).signedCrossingEvents (ν k)) fun k => ?_
  obtain ⟨r, hr, hpr⟩ := (p k).exists_pos_signedCrossingEvents_eq_of_translate
    (fun i => hdim (a k) i) (ν k)
  exact ⟨r, hr, fun w _ _ q hw hq => hpr w q hw (by rwa [hp k])⟩

end SignedCrossingEvents

section CrossingWord

variable {N V J K : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i}

/-- Any nonempty vertex list shared by admissible paths at finitely many finite polyhedral
complexes can be uniformly translated by an arbitrarily small vector to a common admissible path
preserving all of their crossing words, without any kernel hypothesis on the coorientations. -/
theorem exists_translate_crossingWord_eq [Countable J] [Finite K]
    (C : J → FinitePolyhedralComplex h) (a : K → J)
    {l : List V} (hl : l ≠ []) {ε : ℝ} (hε : 0 < ε)
    {x₀ y₀ : ∀ k, WallComplement (fun P : (C (a k)).walls => (P : Set V))}
    (p : ∀ k, Quiver.Path (x₀ k) (y₀ k))
    (hp : ∀ k, (p k).vertices.map WallComplement.val = l)
    (ν : ∀ k, (C (a k)).walls → V →ₗ[ℝ] ℝ) :
    ∃ (w : V) (x y : CommonWallComplement (fun j (P : (C j).walls) => (P : Set V)))
      (q : Quiver.Path x y),
      ‖w‖ < ε ∧
      q.vertices.map CommonWallComplement.val = l.map (· + w) ∧
      ∀ k, ((projectPrefunctor (a k)).mapPath q).crossingWord (ν k) =
        (p k).crossingWord (ν k) := by
  obtain ⟨w, x, y, q, hw, hq, hev⟩ := exists_translate_signedCrossingEvents_eq
    (W := fun j (P : (C j).walls) => (P : Set V))
    (fun j P => (C j).isConvexPolyhedron
      (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).1)
    (fun j P => (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).2)
    a hl hε p hp ν
  refine ⟨w, x, y, q, hw, hq, fun k => ?_⟩
  rw [Quiver.Path.crossingWord_eq_prod_signedCrossingEvents,
    Quiver.Path.crossingWord_eq_prod_signedCrossingEvents, hev k]

end CrossingWord

end TauCeti.CommonWallComplement
