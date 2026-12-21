/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocallyFlat.TwoSided
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier

/-!
# Separating locally bicollared embeddings are two-sided

A locally bicollared map `f : N → M` (`TauCeti.IsLocallyBicollared`) has a bicollar near each
point of `N`, but the two sides of these local bicollars need not fit together: the core circle
of an open Möbius band is locally bicollared and not bicollared. Brown's bicollaring theorem
(`TauCeti.IsLocallyBicollaredWithSides.exists_isBicollar`) assembles the local bicollars once
their sides are chosen consistently, with positive side in a fixed open set `A` and negative side
in a disjoint open set `B`.

This file shows that such a consistent choice exists as soon as the image of `f` separates `M`.
Let `f` be a locally bicollared embedding of a preconnected, locally connected space `N` into a
preconnected space `M`, and write the complement of its image as the union of two disjoint
nonempty open sets `A` and `B`. Then every point of the image lies in the closure of both `A` and
`B` (`TauCeti.IsLocallyBicollared.range_subset_closure`). Near any point, a local bicollar over
a preconnected neighbourhood has preconnected sides that miss the image, so each side lies in `A`
or in `B`; they cannot lie on the same side, because the image is in the closure of both. So `f`
is locally bicollared with sides `A` and `B`
(`TauCeti.IsLocallyBicollared.isLocallyBicollaredWithSides`).

For a compact domain and a Hausdorff target, Brown's theorem then gives a global bicollar
(`TauCeti.IsLocallyBicollared.exists_isBicollar`). In particular a locally bicollared injective
map from a compact, connected, locally connected space into a connected Hausdorff space is
bicollared as soon as the complement of its image is disconnected
(`TauCeti.IsLocallyBicollared.isBicollared_of_not_isPreconnected_compl_range`). This is how
Brown deduces that a locally flat `(n - 1)`-sphere in the `n`-sphere is bicollared, for `n ≥ 2`,
from the Jordan–Brouwer separation theorem.

Conversely, the two sides of a global bicollar of a map from a preconnected space into a
preconnected space lie on opposite sides of any separation of the complement of its image
(`TauCeti.IsBicollar.mapsTo_and_mapsTo_or_mapsTo_and_mapsTo`): if both lay in one part, the
collar would be a neighbourhood of the image missing the other part, which would then be clopen.
The closure of the part `A` containing one side of a bicollar is `A` together with the image, and
its frontier is the image (`TauCeti.IsBicollar.closure_eq_union_range` and
`TauCeti.IsBicollar.frontier_eq_range`). Each side of a bicollar of a preconnected space lies in a
single connected component of the complement of the image
(`TauCeti.IsBicollar.image_subset_connectedComponentIn`).

## Main results

* `TauCeti.IsLocallyBicollared.exists_isPreconnected_isBicollar`: an embedding that is locally
  bicollared has, near every point, a bicollar over a preconnected open set that meets the image
  only along its zero slice.
* `TauCeti.IsLocallyBicollared.isLocallyBicollaredWithSides_of_range_subset_closure`: the local
  bicollars can be given sides `A` and `B` when the image lies in the closure of both.
* `TauCeti.IsLocallyBicollared.range_subset_closure`: if the image of a connected domain
  separates a connected space, every point of the image is in the closure of both sides.
* `TauCeti.IsLocallyBicollared.isLocallyBicollaredWithSides`: a separating locally bicollared
  embedding of a connected domain is two-sided.
* `TauCeti.IsLocallyBicollared.exists_isBicollar` and
  `TauCeti.IsLocallyBicollared.isBicollared_of_not_isPreconnected_compl_range`: for a compact
  domain, it is bicollared.
* `TauCeti.IsLocallyBicollared.exists_isBicollar_of_not_isPreconnected_compl_range` and
  `TauCeti.IsLocallyFlat.exists_isBicollar_of_not_isPreconnected_compl_range`: an injective
  locally bicollared map, or a locally flat embedding with one-dimensional complementary model, of
  a compact, connected, locally connected space, such as a closed connected manifold, whose image
  separates a connected Hausdorff space is bicollared, the two sides of the bicollar lying in the
  two components of the complement (Brown, Theorem 1).
* `TauCeti.IsBicollar.mapsTo_and_mapsTo_or_mapsTo_and_mapsTo` and
  `TauCeti.IsBicollar.exists_isOpen_compl_range_eq_union`: the two sides of a bicollar lie on
  opposite sides of a separation of the complement of the image.
* `TauCeti.IsBicollar.closure_eq_union_range` and `TauCeti.IsBicollar.frontier_eq_range`: the
  closure and the frontier of a part of such a separation containing one side of a bicollar.
* `TauCeti.IsBicollar.image_subset_connectedComponentIn`: each side of a bicollar lies in one
  connected component of the complement of the image.
* `TauCeti.IsBicollar.connectedComponentIn_compl_range_eq_or_eq` and
  `TauCeti.IsBicollar.compl_range_eq_union_connectedComponentIn`: the complement of the image of a
  bicollared map between preconnected spaces has at most two components, those of the two sides.
* `TauCeti.IsBicollar.isPreconnected_compl_range_iff`: that complement is preconnected exactly when
  the two sides lie in the same component.
* `TauCeti.IsBicollar.not_isPreconnected_compl_range_of_disjoint`: disjoint components at the ends
  of one transverse segment imply that the complement is disconnected.
* `TauCeti.IsBicollar.closure_connectedComponentIn_compl_range_apply`: the closure of the component
  containing a side is that component together with the image.

## References

* M. Brown, *Locally flat imbeddings of topological manifolds*, Annals of Mathematics 75 (1962),
  331–341.
-/

public section

namespace TauCeti

open Function Filter Metric Set Topology

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {f : N → M} {A B : Set M}

namespace IsLocallyBicollared

/-- A locally bicollared embedding of a locally connected space has, near every point, a bicollar
over a preconnected open set whose image meets the image of the map only along the zero slice. -/
theorem exists_isPreconnected_isBicollar [LocallyConnectedSpace N] (h : IsLocallyBicollared f)
    (hf : IsEmbedding f) (x : N) :
    ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ IsPreconnected U ∧ ∃ b : U × ℝ → M,
      IsBicollar (f ∘ ((↑) : U → N)) b ∧ b ⁻¹' range f = univ ×ˢ ({0} : Set ℝ) := by
  obtain ⟨U, hU, hxU, hb⟩ := isLocallyBicollared_iff.1 h x
  obtain ⟨b, hb⟩ := isBicollared_iff.1 hb
  -- The local bicollar `b` over `U` is shrunk to a box inside an open set `O` of `M` that meets
  -- the image of `f` exactly in `f(U)`; the embedding hypothesis provides `O`.
  obtain ⟨O, hO, hOU⟩ := hf.isInducing.isOpen_iff.1 hU
  have hbO : b ⁻¹' O ∈ 𝓝 ((⟨x, hxU⟩ : U), (0 : ℝ)) := by
    refine (hO.preimage hb.isOpenEmbedding.continuous).mem_nhds ?_
    rw [mem_preimage, hb.apply_zero, comp_apply, ← mem_preimage, hOU]
    exact hxU
  -- A box `u × (-ε, ε)` around `(x, 0)` that `b` maps into `O`.
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hbO
  obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.1 hv
  -- The new domain: the component of `x` in the interior of `u`, read as a subset of `N`.
  set W : Set N := (↑) '' interior u
  have hW : IsOpen W := hU.isOpenMap_subtypeVal _ isOpen_interior
  have hxW : x ∈ W := ⟨⟨x, hxU⟩, mem_interior_iff_mem_nhds.2 hu, rfl⟩
  set V : Set N := connectedComponentIn W x
  have hV : IsOpen V := hW.connectedComponentIn
  have hVW : V ⊆ W := connectedComponentIn_subset _ _
  have hVU : V ⊆ U := fun y hy => by
    obtain ⟨z, -, rfl⟩ := hVW hy
    exact z.property
  have hVu : ∀ y : V, inclusion hVU y ∈ u := fun y => by
    obtain ⟨z, hz, hzy⟩ := hVW y.property
    obtain rfl : z = inclusion hVU y := Subtype.ext hzy
    exact interior_subset hz
  -- The new depth coordinate: `ℝ` reparametrized as `(-ε, ε)`.
  set ρ := OpenPartialHomeomorph.univBall (0 : ℝ) ε
  have hρ : IsOpenEmbedding ρ := ρ.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hρv : ∀ t, ρ t ∈ v := fun t => hεv <| by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℝ) hε]
    exact ρ.map_source (by simp [ρ])
  have hb' : IsBicollar (f ∘ ((↑) : V → N)) (b ∘ Prod.map (inclusion hVU) ρ) :=
    ⟨hb.isOpenEmbedding.comp ((IsOpenEmbedding.inclusion hVU
      (hV.preimage continuous_subtypeVal)).prodMap hρ), fun y => by
        simp [ρ, hb.apply_zero]⟩
  refine ⟨V, hV, mem_connectedComponentIn hxW, isPreconnected_connectedComponentIn, _, hb', ?_⟩
  -- The new bicollar maps into `O`, which meets the image of `f` only in `f(U)`, and there the old
  -- bicollar meets the image only along its zero slice.
  ext ⟨y, t⟩
  refine ⟨fun ⟨z, hz⟩ => ⟨mem_univ _, ?_⟩, fun ⟨_, ht⟩ => ?_⟩
  · have hzU : z ∈ U := by
      rw [← hOU, mem_preimage, hz]
      exact huv ⟨hVu y, hρv t⟩
    have hmem : (inclusion hVU y, ρ t) ∈ b ⁻¹' range (f ∘ ((↑) : U → N)) :=
      ⟨⟨z, hzU⟩, hz⟩
    rw [hb.preimage_range] at hmem
    refine hρ.injective ?_
    simpa [ρ] using hmem.2
  · obtain rfl : t = 0 := ht
    exact ⟨y, (hb'.apply_zero y).symm⟩

/-- Let `b` be a local bicollar as in `exists_isPreconnected_isBicollar`, and write the complement
of the image of `f` as the union of disjoint open sets `A` and `B`. A side of `b` at depths in a
preconnected set `s` avoiding `0` is preconnected and misses the image, so if it meets `A` then it
lies in `A`. -/
private theorem image_subset_of_inter_nonempty {U : Set N} (hU : IsPreconnected U)
    {b : U × ℝ → M} (hb : IsBicollar (f ∘ ((↑) : U → N)) b)
    (hbf : b ⁻¹' range f = univ ×ˢ ({0} : Set ℝ)) {s : Set ℝ} (hs : IsPreconnected s)
    (hs0 : (0 : ℝ) ∉ s) (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hcompl : (range f)ᶜ = A ∪ B) (hsA : (b '' (univ ×ˢ s) ∩ A).Nonempty) :
    b '' (univ ×ˢ s) ⊆ A := by
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hU
  refine IsPreconnected.subset_left_of_subset_union hA hB hAB ?_ hsA
    ((isPreconnected_univ.prod hs).image _ hb.isOpenEmbedding.continuous.continuousOn)
  rintro _ ⟨q, hq, rfl⟩
  rw [← hcompl]
  intro hqf
  rw [← mem_preimage, hbf] at hqf
  exact hs0 (hqf.2 ▸ hq.2)

omit [TopologicalSpace N] in
/-- Let `b` be a bicollar over a preconnected space `U` which meets the image of `f` only along its
zero slice, such as a local bicollar as in `exists_isPreconnected_isBicollar` or a global bicollar
of `f`. A side of `b` at depths in a preconnected set `s` avoiding `0` lies in `A` or in `B`. -/
private theorem image_subset_or_image_subset {U : Type*} [TopologicalSpace U]
    [PreconnectedSpace U] {g : U → M} {b : U × ℝ → M} (hb : IsBicollar g b)
    (hbf : b ⁻¹' range f = univ ×ˢ ({0} : Set ℝ)) {s : Set ℝ} (hs : IsPreconnected s)
    (hs0 : (0 : ℝ) ∉ s) (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hcompl : (range f)ᶜ = A ∪ B) :
    b '' (univ ×ˢ s) ⊆ A ∨ b '' (univ ×ˢ s) ⊆ B := by
  refine ((isPreconnected_univ.prod hs).image _
    hb.isOpenEmbedding.continuous.continuousOn).subset_or_subset hA hB hAB ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [← hcompl]
  intro hqf
  rw [← mem_preimage, hbf] at hqf
  exact hs0 (hqf.2 ▸ hq.2)

omit [TopologicalSpace N] in
/-- A bicollar of a map `g` with image in that of `f`, such as a local or global bicollar of `f`,
whose two sides both lie in `A` sweeps out a neighbourhood of its zero slice missing `B`. -/
private theorem notMem_closure_of_image_subset {U : Type*} [TopologicalSpace U] {g : U → M}
    {b : U × ℝ → M} (hb : IsBicollar g b) (hgf : ∀ y, g y ∈ range f) (hAB : Disjoint A B)
    (hcompl : (range f)ᶜ = A ∪ B) (hpos : b '' (univ ×ˢ Ioi 0) ⊆ A)
    (hneg : b '' (univ ×ˢ Iio 0) ⊆ A) (y : U) : g y ∉ closure B := by
  intro hy
  obtain ⟨_, ⟨⟨u, t⟩, rfl⟩, hB'⟩ := mem_closure_iff_nhds.1 hy (range b)
    (hb.isOpenEmbedding.isOpen_range.mem_nhds ⟨(y, 0), hb.apply_zero y⟩)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact disjoint_left.1 hAB (hneg ⟨(u, t), ⟨mem_univ _, ht⟩, rfl⟩) hB'
  · exact (hcompl ▸ subset_union_right : B ⊆ (range f)ᶜ) hB' (hb.apply_zero u ▸ hgf u)
  · exact disjoint_left.1 hAB (hpos ⟨(u, t), ⟨mem_univ _, ht⟩, rfl⟩) hB'

/-- **Two-sidedness from the frontier.** Let `f` be a locally bicollared embedding of a locally
connected space, and write the complement of its image as the union of disjoint open sets `A` and
`B`. If every point of the image lies in the closure of both `A` and `B`, then `f` is locally
bicollared with sides `A` and `B`. -/
theorem isLocallyBicollaredWithSides_of_range_subset_closure [LocallyConnectedSpace N]
    (h : IsLocallyBicollared f) (hf : IsEmbedding f) (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hcompl : (range f)ᶜ = A ∪ B) (hfA : range f ⊆ closure A)
    (hfB : range f ⊆ closure B) : IsLocallyBicollaredWithSides f A B := by
  refine isLocallyBicollaredWithSides_iff.2 fun x => ?_
  obtain ⟨U, hU, hxU, hUc, b, hb, hbf⟩ := h.exists_isPreconnected_isBicollar hf x
  have hcompl' : (range f)ᶜ = B ∪ A := hcompl.trans (union_comm _ _)
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hUc
  have hpos := image_subset_or_image_subset hb hbf isPreconnected_Ioi
    (lt_irrefl 0) hA hB hAB hcompl
  have hneg := image_subset_or_image_subset hb hbf isPreconnected_Iio
    (lt_irrefl 0) hA hB hAB hcompl
  -- The two sides cannot both lie in `A`, nor both in `B`, since `f x` is in both closures.
  have hx : f ((⟨x, hxU⟩ : U) : N) ∈ range f := mem_range_self _
  refine ⟨U, hU, hxU, ?_⟩
  rcases hpos with hpA | hpB <;> rcases hneg with hnA | hnB
  · exact absurd (hfB hx)
      (notMem_closure_of_image_subset (f := f) hb (fun _ => mem_range_self _) hAB hcompl hpA hnA _)
  · exact ⟨b, hb, fun p hp => hpA ⟨p, hp, rfl⟩, fun p hp => hnB ⟨p, hp, rfl⟩⟩
  · refine ⟨_, hb.comp_prodMap_id_neg, fun p hp => hnA ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩,
      fun p hp => hpB ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩⟩
    · exact neg_neg_of_pos hp.2
    · exact neg_pos.2 hp.2
  · exact absurd (hfA hx)
      (notMem_closure_of_image_subset (f := f) hb (fun _ => mem_range_self _) hAB.symm hcompl' hpB
        hnB _)

/-- **The image of a separating map lies in the closure of each side.** Let `f` be a locally
bicollared embedding of a preconnected, locally connected space into a preconnected space, and
write the complement of its image as the union of disjoint open sets `A` and `B`, with `A`
nonempty. Then every point of the image lies in the closure of `A`. -/
theorem range_subset_closure [PreconnectedSpace N] [LocallyConnectedSpace N]
    [PreconnectedSpace M] (h : IsLocallyBicollared f) (hf : IsEmbedding f) (hA : IsOpen A)
    (hB : IsOpen B) (hAB : Disjoint A B) (hcompl : (range f)ᶜ = A ∪ B) (hA₀ : A.Nonempty) :
    range f ⊆ closure A := by
  have hAf : Disjoint A (range f) := by
    rw [disjoint_comm, ← subset_compl_iff_disjoint_left, hcompl]
    exact subset_union_left
  -- The points of `N` sent into the closure of `A` form a clopen set. It is open: near such a
  -- point, some side of a preconnected local bicollar meets `A`, hence lies in `A`, and the image
  -- of the whole neighbourhood lies in the closure of that side.
  have hopen : IsOpen (f ⁻¹' closure A) := by
    refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
    obtain ⟨U, hU, hxU, hUc, b, hb, hbf⟩ := h.exists_isPreconnected_isBicollar hf x
    refine ⟨U, fun y hy => ?_, hU, hxU⟩
    rw [mem_preimage]
    obtain ⟨_, ⟨⟨u, t⟩, rfl⟩, hbA⟩ := mem_closure_iff_nhds.1 hx (range b)
      (hb.isOpenEmbedding.isOpen_range.mem_nhds ⟨(⟨x, hxU⟩, 0), hb.apply_zero _⟩)
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact closure_mono (image_subset_of_inter_nonempty hUc hb hbf isPreconnected_Iio
        (lt_irrefl 0) hA hB hAB hcompl ⟨_, ⟨(u, t), ⟨mem_univ _, ht⟩, rfl⟩, hbA⟩)
        (hb.apply_mem_closure_image (by simp) ⟨y, hy⟩)
    · exact absurd ⟨u, (hb.apply_zero u).symm⟩ (disjoint_left.1 hAf hbA)
    · exact closure_mono (image_subset_of_inter_nonempty hUc hb hbf isPreconnected_Ioi
        (lt_irrefl 0) hA hB hAB hcompl ⟨_, ⟨(u, t), ⟨mem_univ _, ht⟩, rfl⟩, hbA⟩)
        (hb.apply_mem_closure_image (by simp) ⟨y, hy⟩)
  rcases isClopen_iff.1 ⟨isClosed_closure.preimage hf.continuous, hopen⟩ with h0 | h1
  · -- If the set is empty, `A` is closed, as its closure misses `B` and the image of `f`. Then
    -- `A` is clopen in the preconnected space `M`, hence `A` is `univ`, and then `N` is empty.
    have hcl : closure A = A := by
      refine Subset.antisymm (fun p hp => ?_) subset_closure
      have hpB : p ∉ B := disjoint_left.1 (hAB.closure_left hB) hp
      have hpf : p ∉ range f := by
        rintro ⟨y, rfl⟩
        exact (eq_empty_iff_forall_notMem.1 h0 y) hp
      have hp' : p ∈ A ∪ B := hcompl ▸ hpf
      exact hp'.resolve_right hpB
    rcases isClopen_iff.1 ⟨hcl ▸ isClosed_closure, hA⟩ with hA' | hA'
    · exact absurd hA' hA₀.ne_empty
    · rintro _ ⟨y, rfl⟩
      exact absurd (by rw [mem_preimage, hcl, hA']; trivial) (eq_empty_iff_forall_notMem.1 h0 y)
  · rintro _ ⟨y, rfl⟩
    exact (h1 ▸ mem_univ y : y ∈ f ⁻¹' closure A)

/-- **A separating locally bicollared embedding is two-sided.** Let `f` be a locally bicollared
embedding of a preconnected, locally connected space into a preconnected space, and write the
complement of its image as the union of disjoint nonempty open sets `A` and `B`. Then the local
bicollars of `f` can be chosen with positive side in `A` and negative side in `B`. -/
theorem isLocallyBicollaredWithSides [PreconnectedSpace N] [LocallyConnectedSpace N]
    [PreconnectedSpace M] (h : IsLocallyBicollared f) (hf : IsEmbedding f) (hA : IsOpen A)
    (hB : IsOpen B) (hAB : Disjoint A B) (hcompl : (range f)ᶜ = A ∪ B) (hA₀ : A.Nonempty)
    (hB₀ : B.Nonempty) : IsLocallyBicollaredWithSides f A B :=
  h.isLocallyBicollaredWithSides_of_range_subset_closure hf hA hB hAB hcompl
    (h.range_subset_closure hf hA hB hAB hcompl hA₀)
    (h.range_subset_closure hf hB hA hAB.symm (hcompl.trans (union_comm _ _)) hB₀)

/-- **Brown's bicollaring theorem for separating maps.** Let `f` be an injective locally
bicollared map from a compact, preconnected, locally connected space into a preconnected
Hausdorff space, and write the complement of its image as the union of disjoint nonempty open
sets `A` and `B`. Then `f` has a global bicollar with positive side in `A` and negative side in
`B`. -/
theorem exists_isBicollar [CompactSpace N] [PreconnectedSpace N] [LocallyConnectedSpace N]
    [T2Space M] [PreconnectedSpace M] (h : IsLocallyBicollared f) (hf : Injective f)
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) (hcompl : (range f)ᶜ = A ∪ B)
    (hA₀ : A.Nonempty) (hB₀ : B.Nonempty) :
    ∃ b : N × ℝ → M, IsBicollar f b ∧ MapsTo b (univ ×ˢ Ioi 0) A ∧
      MapsTo b (univ ×ˢ Iio 0) B :=
  (h.isLocallyBicollaredWithSides (h.continuous.isClosedEmbedding hf).isEmbedding hA hB hAB
    hcompl hA₀ hB₀).exists_isBicollar hf hA hB hAB

/-- **Brown's bicollaring theorem for separating maps**, in terms of connectedness: an injective
locally bicollared map from a compact, preconnected, locally connected space into a preconnected
Hausdorff space is bicollared as soon as the complement of its image is not preconnected. -/
theorem isBicollared_of_not_isPreconnected_compl_range [CompactSpace N] [PreconnectedSpace N]
    [LocallyConnectedSpace N] [T2Space M] [PreconnectedSpace M] (h : IsLocallyBicollared f)
    (hf : Injective f) (hsep : ¬ IsPreconnected (range f)ᶜ) : IsBicollared f := by
  obtain ⟨A, B, hA, hB, hA₀, hB₀, hAB, hcompl⟩ :=
    ((isCompact_range h.continuous).isClosed.isOpen_compl.not_isPreconnected_iff).1 hsep
  obtain ⟨b, hb, -⟩ := h.exists_isBicollar hf hA hB hAB hcompl hA₀ hB₀
  exact hb.isBicollared

end IsLocallyBicollared

namespace IsBicollar

variable {b : N × ℝ → M}

/-- If both sides of a bicollar of `f` lie in `A`, where the complement of the image of `f` is the
union of disjoint open sets `A` and `B`, then `B` is clopen: the collar is an open neighbourhood of
the image of `f` which misses `B`. -/
private theorem isClosed_of_mapsTo_of_mapsTo (h : IsBicollar f b) (hA : IsOpen A)
    (hAB : Disjoint A B) (hcompl : (range f)ᶜ = A ∪ B) (hpos : MapsTo b (univ ×ˢ Ioi 0) A)
    (hneg : MapsTo b (univ ×ˢ Iio 0) A) : IsClosed B := by
  refine closure_subset_iff_isClosed.1 fun z hz => ?_
  have hzf : z ∉ range f := by
    rintro ⟨x, rfl⟩
    exact IsLocallyBicollared.notMem_closure_of_image_subset h (fun _ => mem_range_self _) hAB
      hcompl hpos.image_subset hneg.image_subset x hz
  exact ((hcompl ▸ hzf : z ∈ A ∪ B)).resolve_left
    (disjoint_right.1 (hAB.closure_right hA) hz)

/-- **The two sides of a bicollar lie on opposite sides of a separation.** Let `b` be a bicollar of
a map `f` from a preconnected space into a preconnected space, and write the complement of the
image of `f` as the union of disjoint nonempty open sets `A` and `B`. Then the positive side of
`b` lies in one of `A` and `B`, and its negative side lies in the other. -/
theorem mapsTo_and_mapsTo_or_mapsTo_and_mapsTo [PreconnectedSpace N] [PreconnectedSpace M]
    (h : IsBicollar f b) (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hcompl : (range f)ᶜ = A ∪ B) (hA₀ : A.Nonempty) (hB₀ : B.Nonempty) :
    MapsTo b (univ ×ˢ Ioi 0) A ∧ MapsTo b (univ ×ˢ Iio 0) B ∨
      MapsTo b (univ ×ˢ Ioi 0) B ∧ MapsTo b (univ ×ˢ Iio 0) A := by
  -- Each side is preconnected and misses the image of `f`, so it lies in `A` or in `B`.
  have hside {s : Set ℝ} (hs : IsPreconnected s) (hs0 : (0 : ℝ) ∉ s) :
      MapsTo b (univ ×ˢ s) A ∨ MapsTo b (univ ×ˢ s) B := by
    simpa only [mapsTo_iff_image_subset] using
      IsLocallyBicollared.image_subset_or_image_subset h h.preimage_range hs hs0 hA hB hAB hcompl
  -- Both sides in the same set would make the other set clopen, nonempty and not everything.
  have hne {A' B' : Set M} (hA' : IsOpen A') (hB' : IsOpen B') (hAB' : Disjoint A' B')
      (hcompl' : (range f)ᶜ = A' ∪ B') (hA'₀ : A'.Nonempty) (hB'₀ : B'.Nonempty)
      (hpos : MapsTo b (univ ×ˢ Ioi 0) A') (hneg : MapsTo b (univ ×ˢ Iio 0) A') : False := by
    rcases isClopen_iff.1 ⟨h.isClosed_of_mapsTo_of_mapsTo hA' hAB' hcompl' hpos hneg, hB'⟩ with
      hB'e | hB'u
    · exact hB'₀.ne_empty hB'e
    · obtain ⟨z, hz⟩ := hA'₀
      exact disjoint_left.1 hAB' hz (hB'u ▸ mem_univ z)
  rcases hside isPreconnected_Ioi (lt_irrefl 0) with hpA | hpB <;>
    rcases hside isPreconnected_Iio (lt_irrefl 0) with hnA | hnB
  · exact (hne hA hB hAB hcompl hA₀ hB₀ hpA hnA).elim
  · exact Or.inl ⟨hpA, hnB⟩
  · exact Or.inr ⟨hpB, hnA⟩
  · exact (hne hB hA hAB.symm (hcompl.trans (union_comm _ _)) hB₀ hA₀ hpB hnB).elim

/-- **A separating bicollared map has two sides.** Let `b` be a bicollar of a map `f` from a
compact preconnected space into a preconnected Hausdorff space, such that the complement of the
image of `f` is not preconnected. Then that complement is the union of two disjoint open sets,
one containing the positive side of `b` and the other its negative side. -/
theorem exists_isOpen_compl_range_eq_union [CompactSpace N] [PreconnectedSpace N] [T2Space M]
    [PreconnectedSpace M] (h : IsBicollar f b) (hsep : ¬ IsPreconnected (range f)ᶜ) :
    ∃ A B : Set M, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ (range f)ᶜ = A ∪ B ∧
      MapsTo b (univ ×ˢ Ioi 0) A ∧ MapsTo b (univ ×ˢ Iio 0) B := by
  obtain ⟨A, B, hA, hB, hA₀, hB₀, hAB, hcompl⟩ :=
    ((isCompact_range h.continuous).isClosed.isOpen_compl.not_isPreconnected_iff).1 hsep
  rcases h.mapsTo_and_mapsTo_or_mapsTo_and_mapsTo hA hB hAB hcompl hA₀ hB₀ with
    ⟨hpos, hneg⟩ | ⟨hpos, hneg⟩
  · exact ⟨A, B, hA, hB, hAB, hcompl, hpos, hneg⟩
  · exact ⟨B, A, hB, hA, hAB.symm, hcompl.trans (union_comm _ _), hpos, hneg⟩

/-- **The closure of a side of a bicollared map.** Let `b` be a bicollar of `f`, and write the
complement of the image of `f` as the union of disjoint sets `A` and `B`, with `B` open. If the
part of the collar at depths in a set `s` accumulating at `0` lies in `A`, then the closure of `A`
is `A` together with the image of `f`. -/
theorem closure_eq_union_range (h : IsBicollar f b) (hB : IsOpen B) (hAB : Disjoint A B)
    (hcompl : (range f)ᶜ = A ∪ B) {s : Set ℝ} (hs : (0 : ℝ) ∈ closure s)
    (hside : MapsTo b (univ ×ˢ s) A) : closure A = A ∪ range f := by
  refine Subset.antisymm (fun z hz => ?_) (union_subset subset_closure ?_)
  · -- The closure of `A` misses the open set `B`, so off the image of `f` it lies in `A`.
    by_cases hzf : z ∈ range f
    · exact Or.inr hzf
    · exact Or.inl ((hcompl ▸ hzf : z ∈ A ∪ B).resolve_right
        (disjoint_left.1 (hAB.closure_left hB) hz))
  · rintro _ ⟨x, rfl⟩
    exact closure_mono hside.image_subset (h.apply_mem_closure_image hs x)

/-- **The frontier of a side of a bicollared map.** Let `b` be a bicollar of `f`, and write the
complement of the image of `f` as the union of disjoint open sets `A` and `B`. If the part of the
collar at depths in a set `s` accumulating at `0` lies in `A`, then the frontier of `A` is the
image of `f`. -/
theorem frontier_eq_range (h : IsBicollar f b) (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hcompl : (range f)ᶜ = A ∪ B) {s : Set ℝ} (hs : (0 : ℝ) ∈ closure s)
    (hside : MapsTo b (univ ×ˢ s) A) : frontier A = range f := by
  have hfA : Disjoint (range f) A := by
    rw [← subset_compl_iff_disjoint_left, hcompl]
    exact subset_union_left
  rw [frontier, h.closure_eq_union_range hB hAB hcompl hs hside, hA.interior_eq, union_sdiff_left,
    hfA.sdiff_eq_left]

/-- **A side of a bicollar lies in one complementary domain.** Let `b` be a bicollar of a map `f`
from a preconnected space, and let `s` be a preconnected set of depths not containing `0`. The
part `b (N × s)` of the collar is preconnected and misses the image of `f`, so it lies in the
connected component, in the complement of that image, of any of its points. -/
theorem image_subset_connectedComponentIn [PreconnectedSpace N] (h : IsBicollar f b) {s : Set ℝ}
    (hs : IsPreconnected s) (h0 : (0 : ℝ) ∉ s) (x : N) {t : ℝ} (ht : t ∈ s) :
    b '' (univ ×ˢ s) ⊆ connectedComponentIn (range f)ᶜ (b (x, t)) :=
  ((isPreconnected_univ.prod hs).image b
    h.isOpenEmbedding.continuous.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem b ⟨mem_univ x, ht⟩)
    (image_subset_iff.2 fun _ hp hpf => h0 ((h.preimage_range.subset hpf).2 ▸ hp.2))

/-- A collar side avoids a relatively clopen part missing one of its points. -/
private theorem disjoint_image_of_notMem_isClopen [PreconnectedSpace N] (h : IsBicollar f b)
    (a : N) {s : Set ↥((range f)ᶜ)} (hs : IsClopen s) {r : Set ℝ}
    (hr : IsPreconnected r) (hr0 : (0 : ℝ) ∉ r) {t : ℝ} (ht : t ∈ r)
    (hnt : (⟨b (a, t), h.apply_mem_compl_range a (ne_of_mem_of_not_mem ht hr0)⟩ :
      ↥((range f)ᶜ)) ∉ s) :
    Disjoint (b '' (univ ×ˢ r)) (Subtype.val '' s) := by
  refine disjoint_left.mpr ?_
  rintro _ hz ⟨q, hq, rfl⟩
  have hC := h.image_subset_connectedComponentIn hr hr0 a ht hz
  have hbt : b (a, t) ∈ (range f)ᶜ := h.apply_mem_compl_range a (ne_of_mem_of_not_mem ht hr0)
  rw [connectedComponentIn_eq_image hbt] at hC
  obtain ⟨q', hq', heq⟩ := hC
  have hEq : q' = q := Subtype.ext heq
  exact (hs.compl.connectedComponent_subset hnt hq') (hEq.symm ▸ hq)

/-- A nonempty relatively clopen part of the complement must contain a collar side point. -/
private theorem mem_or_mem_of_isClopen [PreconnectedSpace M] [PreconnectedSpace N]
    (h : IsBicollar f b) (a : N) (s : Set ↥((range f)ᶜ)) (hs : IsClopen s) (hne : s.Nonempty) :
    (⟨b (a, 1), h.apply_mem_compl_range a one_ne_zero⟩ : ↥((range f)ᶜ)) ∈ s ∨
      (⟨b (a, -1), h.apply_mem_compl_range a (neg_ne_zero.2 one_ne_zero)⟩ : ↥((range f)ᶜ)) ∈ s := by
  by_contra! hn
  let B : Set M := Subtype.val '' s
  have hBsub : B ⊆ (range f)ᶜ := by
    rintro _ ⟨q, -, rfl⟩
    exact q.property
  have hp := h.disjoint_image_of_notMem_isClopen a hs
    isPreconnected_Ioi (lt_irrefl 0) one_pos hn.1
  have hm := h.disjoint_image_of_notMem_isClopen a hs
    isPreconnected_Iio (lt_irrefl 0) neg_one_lt_zero hn.2
  have hdisj : Disjoint (range b) B := by
    rw [disjoint_left]
    intro z hz hzB
    have hzf : z ∉ range f := hBsub hzB
    have hzside : z ∈ b '' (univ ×ˢ Ioi (0 : ℝ)) ∪ b '' (univ ×ˢ Iio (0 : ℝ)) := by
      rw [← h.range_diff_range_eq_union]
      exact ⟨hz, hzf⟩
    exact hzside.elim (fun hz ↦ hp.le_bot ⟨hz, hzB⟩) (fun hz ↦ hm.le_bot ⟨hz, hzB⟩)
  obtain ⟨O, hO, hOs⟩ := isOpen_induced_iff.mp hs.isOpen
  have hOF : Disjoint O (range f) := by
    refine disjoint_left.mpr ?_
    rintro z hzO ⟨u, rfl⟩
    obtain ⟨z, hzO, hzside⟩ := mem_closure_iff.mp
      (h.apply_mem_closure_image (s := Ioi 0) (by simp) u) O hO hzO
    exact hp.le_bot ⟨hzside, ⟨⟨z, by
      obtain ⟨⟨v, t⟩, ht, rfl⟩ := hzside
      exact h.apply_mem_compl_range v (ne_of_gt ht.2)⟩, by rw [← hOs]; exact hzO, rfl⟩⟩
  have hBO : B = O := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa only [← hOs, mem_preimage] using hq
    · intro hz
      refine ⟨⟨z, hOF.notMem_of_mem_left hz⟩, ?_, rfl⟩
      rw [← hOs]
      exact hz
  have hBc : IsClosed B := closure_subset_iff_isClosed.mp fun z hz ↦ by
    have hzF : z ∈ (range f)ᶜ := fun hzF ↦
      (hdisj.closure_right h.isOpenEmbedding.isOpen_range).le_bot
        ⟨h.range_subset_range hzF, hz⟩
    refine ⟨⟨z, hzF⟩, hs.isClosed.closure_subset ?_, rfl⟩
    rwa [closure_subtype]
  have hBU : B = univ := IsClopen.eq_univ ⟨hBc, hBO ▸ hO⟩ (hne.image Subtype.val)
  exact hdisj.le_bot ⟨mem_range_self (a, 0), hBU ▸ mem_univ (b (a, 0))⟩

/-- **The complement of a bicollared hypersurface has at most two components.** Let `b` be a
bicollar of a map `f` between preconnected spaces. Every connected component of the complement of
the image of `f` is the component of a point `b (a, 1)` of the positive side or of a point
`b (a, -1)` of the negative side. -/
theorem connectedComponentIn_compl_range_eq_or_eq [PreconnectedSpace M] [PreconnectedSpace N]
    (h : IsBicollar f b) {x : M} (hx : x ∈ (range f)ᶜ) (a : N) :
    connectedComponentIn (range f)ᶜ x = connectedComponentIn (range f)ᶜ (b (a, 1)) ∨
      connectedComponentIn (range f)ᶜ x = connectedComponentIn (range f)ᶜ (b (a, -1)) := by
  have hp : b (a, 1) ∈ (range f)ᶜ := h.apply_mem_compl_range a one_ne_zero
  have hm : b (a, -1) ∈ (range f)ᶜ := h.apply_mem_compl_range a (neg_ne_zero.2 one_ne_zero)
  rcases connectedComponent_eq_or_eq_of_forall_isClopen
      (⟨b (a, 1), hp⟩ : ↥((range f)ᶜ)) ⟨b (a, -1), hm⟩ ⟨x, hx⟩
      (h.mem_or_mem_of_isClopen a) with hpos | hneg
  · left
    rw [connectedComponentIn_eq_image hx, connectedComponentIn_eq_image hp, hpos]
  · right
    rw [connectedComponentIn_eq_image hx, connectedComponentIn_eq_image hm, hneg]

/-- The components of the complement of the image of a bicollared map containing the two sides
cover the complement, under the hypotheses of `connectedComponentIn_compl_range_eq_or_eq`. -/
theorem compl_range_eq_union_connectedComponentIn [PreconnectedSpace M] [PreconnectedSpace N]
    (h : IsBicollar f b) (a : N) :
    (range f)ᶜ = connectedComponentIn (range f)ᶜ (b (a, 1)) ∪
      connectedComponentIn (range f)ᶜ (b (a, -1)) := by
  refine Subset.antisymm (fun y hy ↦ ?_)
    (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _))
  rcases h.connectedComponentIn_compl_range_eq_or_eq hy a with hpos | hneg
  · exact .inl (hpos ▸ mem_connectedComponentIn hy)
  · exact .inr (hneg ▸ mem_connectedComponentIn hy)

/-- If the ends of a transverse segment lie in disjoint complementary components, the
complement is not preconnected. -/
theorem not_isPreconnected_compl_range_of_disjoint (h : IsBicollar f b) (x : N)
    (hd : Disjoint (connectedComponentIn (range f)ᶜ (b (x, 1)))
      (connectedComponentIn (range f)ᶜ (b (x, -1)))) : ¬ IsPreconnected (range f)ᶜ := by
  intro hc
  have hm := h.apply_mem_compl_range x (neg_ne_zero.2 one_ne_zero)
  exact disjoint_left.1 hd
    (hc.subset_connectedComponentIn (h.apply_mem_compl_range x one_ne_zero) subset_rfl hm)
    (mem_connectedComponentIn hm)

/-- Under the hypotheses of `connectedComponentIn_compl_range_eq_or_eq`, the complement of the
image of a bicollared map is preconnected exactly when the two sides of the bicollar lie in the
same component of it. -/
theorem isPreconnected_compl_range_iff [PreconnectedSpace M] [PreconnectedSpace N]
    (h : IsBicollar f b) (a : N) :
    IsPreconnected (range f)ᶜ ↔
      connectedComponentIn (range f)ᶜ (b (a, 1)) = connectedComponentIn (range f)ᶜ (b (a, -1)) := by
  refine ⟨fun hc ↦ ?_, fun heq ↦ ?_⟩
  · rw [hc.connectedComponentIn (h.apply_mem_compl_range a one_ne_zero),
      hc.connectedComponentIn (h.apply_mem_compl_range a (neg_ne_zero.2 one_ne_zero))]
  · rw [h.compl_range_eq_union_connectedComponentIn a, heq, union_self]
    exact isPreconnected_connectedComponentIn

/-- **The closure of a complementary component containing a side.** Let `b` be a bicollar of a map
`f` from a preconnected space. The closure of the component of the complement of the image of `f`
containing a point `b (a, t)` of the collar at a nonzero depth `t` is that component together with
the image of `f`. -/
theorem closure_connectedComponentIn_compl_range_apply [PreconnectedSpace N] (h : IsBicollar f b)
    (a : N) {t : ℝ} (ht : t ≠ 0) :
    closure (connectedComponentIn (range f)ᶜ (b (a, t))) =
      connectedComponentIn (range f)ᶜ (b (a, t)) ∪ range f := by
  refine Subset.antisymm (fun y hy ↦ ?_) (union_subset subset_closure ?_)
  · by_cases hyF : y ∈ range f
    · exact .inr hyF
    · exact .inl ((closure_connectedComponentIn_inter_self _ _).subset ⟨hy, hyF⟩)
  · rintro _ ⟨x, rfl⟩
    rcases ht.lt_or_gt with hneg | hpos
    · exact closure_mono (h.image_subset_connectedComponentIn isPreconnected_Iio (lt_irrefl 0) a
        hneg) (h.apply_mem_closure_image (by simp) x)
    · exact closure_mono (h.image_subset_connectedComponentIn isPreconnected_Ioi (lt_irrefl 0) a
        hpos) (h.apply_mem_closure_image (by simp) x)

/-- The two components of a disconnected bicollared complement contain the two collar sides.
Each is open and connected, and its closure also contains exactly the image of the zero slice. -/
theorem components_of_not_isPreconnected_compl [PreconnectedSpace M] [PreconnectedSpace N]
    (h : IsBicollar f b) (a : N) (hsep : ¬ IsPreconnected (range f)ᶜ) :
    let A := connectedComponentIn (range f)ᶜ (b (a, 1))
    let B := connectedComponentIn (range f)ᶜ (b (a, -1))
    IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
      A ∪ B = (range f)ᶜ ∧ b '' (univ ×ˢ Ioi 0) ⊆ A ∧ b '' (univ ×ˢ Iio 0) ⊆ B ∧
      closure A = A ∪ range f ∧ closure B = B ∪ range f := by
  have hp : b (a, 1) ∈ (range f)ᶜ := h.apply_mem_compl_range a one_ne_zero
  have hm : b (a, -1) ∈ (range f)ᶜ := h.apply_mem_compl_range a (neg_ne_zero.2 one_ne_zero)
  have hd := disjoint_left.2 fun _ hxA hxB ↦ hsep
    ((h.isPreconnected_compl_range_iff a).2
      ((connectedComponentIn_eq hxA).trans (connectedComponentIn_eq hxB).symm))
  have hu := (h.compl_range_eq_union_connectedComponentIn a).symm
  have hcA := h.closure_connectedComponentIn_compl_range_apply a one_ne_zero
  have hcB := h.closure_connectedComponentIn_compl_range_apply a (t := -1) (by norm_num)
  -- Each component is the complement of the closure of the other.
  have hopen {C D : Set M} (hCD : Disjoint C D) (hCDu : C ∪ D = (range f)ᶜ)
      (hD : closure D = D ∪ range f) : IsOpen C := by
    have heq : C = (closure D)ᶜ := by
      rw [hD, compl_union, ← hCDu]
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_union]
      exact ⟨fun hx ↦ ⟨disjoint_left.1 hCD hx, Or.inl hx⟩,
        fun ⟨hxD, hx⟩ ↦ hx.resolve_right hxD⟩
    rw [heq]
    exact isClosed_closure.isOpen_compl
  exact ⟨hopen hd hu hcB, hopen hd.symm (union_comm _ _ ▸ hu) hcA,
    isConnected_connectedComponentIn_iff.2 hp, isConnected_connectedComponentIn_iff.2 hm, hd, hu,
    h.image_subset_connectedComponentIn isPreconnected_Ioi (lt_irrefl 0) a (mem_Ioi.2 one_pos),
    h.image_subset_connectedComponentIn isPreconnected_Iio (lt_irrefl 0) a
      (mem_Iio.2 (by norm_num)), hcA, hcB⟩

/-- Suppose the positive complementary component of a bicollar is open, its frontier lies in
the bicollared image, and it misses the negative side. Then it avoids any preconnected root
containing the bicollared image and missing the positive side. -/
theorem disjoint_connectedComponentIn_compl_range_of_root
    (h : IsBicollar f b) {A : Set M} (hconn : IsPreconnected A) (hroot : range f ⊆ A)
    (hpos : Disjoint (b '' (univ ×ˢ Ioi 0)) A) (a : N)
    (hV : IsOpen (connectedComponentIn (range f)ᶜ (b (a, 1))))
    (hneg : Disjoint (connectedComponentIn (range f)ᶜ (b (a, 1))) (b '' (univ ×ˢ Iio 0)))
    (hfront : frontier (connectedComponentIn (range f)ᶜ (b (a, 1))) ⊆ range f) :
    Disjoint (connectedComponentIn (range f)ᶜ (b (a, 1))) A := by
  let V := connectedComponentIn (range f)ᶜ (b (a, 1))
  have hfrontier : frontier V ⊆ range b := hfront.trans h.range_subset_range
  have havoid : Disjoint (A ∩ V) (range b) := by
    refine disjoint_left.mpr ?_
    rintro x ⟨hxA, hxV⟩ hxB
    have hxS := connectedComponentIn_subset (range f)ᶜ (b (a, 1)) hxV
    have hside : x ∈ b '' (univ ×ˢ Ioi 0) ∪ b '' (univ ×ˢ Iio 0) := by
      rw [← h.range_diff_range_eq_union]
      exact ⟨hxB, hxS⟩
    rcases hside with hp | hm
    · exact disjoint_left.mp hpos hp hxA
    · exact disjoint_left.mp hneg hxV hm
  have hout : (A \ V).Nonempty := ⟨f a, hroot (mem_range_self a),
    fun hx ↦ connectedComponentIn_subset (range f)ᶜ (b (a, 1)) hx (mem_range_self a)⟩
  exact (hconn.disjoint_of_frontier_neighborhood hV h.isOpenEmbedding.isOpen_range
    hfrontier havoid hout).symm

/-- A bicollared image separating a preconnected space is closed when its source is
preconnected. It is the intersection of the closures of the two complementary components. -/
theorem isClosed_range_of_not_isPreconnected_compl [PreconnectedSpace M] [PreconnectedSpace N]
    (h : IsBicollar f b) (hsep : ¬ IsPreconnected (range f)ᶜ) :
    IsClosed (range f) := by
  rcases isEmpty_or_nonempty N with hN | hN
  · let := hN
    simpa only [range_eq_empty] using (isClosed_empty : IsClosed (∅ : Set M))
  obtain ⟨a⟩ := hN
  obtain ⟨_, _, _, _, hd, _, _, _, hcA, hcB⟩ :=
    h.components_of_not_isPreconnected_compl a hsep
  have heq : closure (connectedComponentIn (range f)ᶜ (b (a, 1))) ∩
      closure (connectedComponentIn (range f)ᶜ (b (a, -1))) = range f := by
    rw [hcA, hcB, ← inter_union_distrib_right, disjoint_iff_inter_eq_empty.mp hd, empty_union]
  exact heq ▸ isClosed_closure.inter isClosed_closure

end IsBicollar

/-- **Brown's bicollaring theorem for separating hypersurfaces.** Let `f` be an injective locally
bicollared map of a compact, connected, locally connected space `N` into a connected Hausdorff
space `M`, and suppose that the image of `f` separates `M`. Then `f` has a global bicollar `b`, and
the complement of the image consists of exactly two components, open and connected, containing the
positive and the negative side of `b` respectively. The locally flat form is
`TauCeti.IsLocallyFlat.exists_isBicollar_of_not_isPreconnected_compl_range`. -/
theorem IsLocallyBicollared.exists_isBicollar_of_not_isPreconnected_compl_range [CompactSpace N]
    [PreconnectedSpace N] [LocallyConnectedSpace N] [T2Space M] [PreconnectedSpace M]
    (h : IsLocallyBicollared f) (hinj : Injective f) (hsep : ¬ IsPreconnected (range f)ᶜ) :
    ∃ b : N × ℝ → M, IsBicollar f b ∧ ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧
      IsConnected V ∧ Disjoint U V ∧ U ∪ V = (range f)ᶜ ∧ MapsTo b (univ ×ˢ Ioi 0) U ∧
      MapsTo b (univ ×ˢ Iio 0) V := by
  obtain ⟨b, hb⟩ := isBicollared_iff.1 <|
    h.isBicollared_of_not_isPreconnected_compl_range hinj hsep
  -- The image of an empty domain is empty, and its complement `M` is preconnected.
  obtain ⟨a⟩ : Nonempty N := not_isEmpty_iff.1 fun _ => hsep <| by
    rw [range_eq_empty, compl_empty]
    exact isPreconnected_univ
  obtain ⟨hU, hV, hUc, hVc, hd, hu, hpos, hneg, -, -⟩ :=
    hb.components_of_not_isPreconnected_compl a hsep
  exact ⟨b, hb, _, _, hU, hV, hUc, hVc, hd, hu, mapsTo_iff_image_subset.2 hpos,
    mapsTo_iff_image_subset.2 hneg⟩

/-- **Brown's bicollaring theorem for locally flat separating hypersurfaces.** Let `f` be a
locally flat embedding, with one-dimensional complementary model, of a compact, connected, locally
connected space `N` into a connected Hausdorff space `M`, and suppose that the image of `f`
separates `M`. Then `f` has a global bicollar `b`, and the complement of the image consists of
exactly two components, open and connected, containing the positive and the negative side of `b`
respectively. For `N` a closed connected manifold, local connectedness comes from its charts
(`ChartedSpace.locallyConnectedSpace`).

This is Brown's Theorem 1 for locally flat embeddings. It is
`TauCeti.IsLocallyBicollared.exists_isBicollar_of_not_isPreconnected_compl_range` applied to the
local bicollars of `TauCeti.IsLocallyFlat.isLocallyBicollared`. -/
theorem IsLocallyFlat.exists_isBicollar_of_not_isPreconnected_compl_range {F : Type*}
    [TopologicalSpace F] [CompactSpace N] [PreconnectedSpace N] [LocallyConnectedSpace N]
    [T2Space M] [PreconnectedSpace M] (hf : IsLocallyFlat F ℝ f)
    (hsep : ¬ IsPreconnected (range f)ᶜ) :
    ∃ b : N × ℝ → M, IsBicollar f b ∧ ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧
      IsConnected V ∧ Disjoint U V ∧ U ∪ V = (range f)ᶜ ∧ MapsTo b (univ ×ˢ Ioi 0) U ∧
      MapsTo b (univ ×ˢ Iio 0) V :=
  hf.isLocallyBicollared.exists_isBicollar_of_not_isPreconnected_compl_range hf.injective hsep

end TauCeti
