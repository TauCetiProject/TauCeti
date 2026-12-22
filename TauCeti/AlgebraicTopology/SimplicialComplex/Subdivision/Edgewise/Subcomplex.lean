/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Realization
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

/-!
# Edgewise subdivisions of a relabelled subcomplex

Let `K` be a complex on a linearly ordered vertex type `ι`, and `L` a complex on a linearly ordered
vertex type `α` which an order embedding `e : α ↪o ι` relabels into `K`. A typical example is the
restriction of `K` to a set of vertices, relabelled along the inclusion of that set. A vertex of
the `k`-th edgewise subdivision of `L`, a monotone `k`-tuple of vertices of `L` whose entries span a
face of `L`, becomes a vertex of the edgewise subdivision of `K` after composing with `e`. This
relabelling is simplicial, and its image is the subcomplex of the edgewise subdivision of `K`
formed by the faces whose entries together span the image of a face of `L`. On realizations it
commutes with the canonical maps onto `|L|` and `|K|`.

So the edgewise subdivision of `L` is the part of the edgewise subdivision of `K` lying over the
image of `|L|`. This lets a construction carried out on the edgewise subdivision of a subcomplex,
for instance a perturbation of an embedded complex inside one coordinate chart of a manifold, be
read on the edgewise subdivision of the whole complex.

## Main definitions

* `PreAbstractSimplicialComplex.EdgewiseVertex.map`: the relabelling of the vertices of the
  edgewise subdivision of `L` as vertices of the edgewise subdivision of `K`.

## Main results

* `PreAbstractSimplicialComplex.mem_map_edgewiseSubdivision_iff`: a face of the edgewise
  subdivision of `K` comes from the edgewise subdivision of `L` exactly when its entries span the
  image of a face of `L`.
* `PreAbstractSimplicialComplex.map_edgewiseSubdivision_le`: the relabelling is simplicial.
* `AbstractSimplicialComplex.edgewiseSubdivisionRealizationMap_realizationMap_ofMapLE`: the
  relabelling commutes with the canonical maps onto the realizations of `L` and `K`.
-/

public section

open Finset TauCeti

namespace PreAbstractSimplicialComplex

variable {α ι : Type*} [LinearOrder α] [LinearOrder ι] {K : PreAbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex α} {k : ℕ} {e : α ↪o ι}

/-- A vertex of the `k`-th edgewise subdivision of a complex `L` relabelled into `K` along an order
embedding `e` is a vertex of the `k`-th edgewise subdivision of `K`, after composing its entries
with `e`: the composite is monotone, and its entries span the image of a face of `L`, a face of
`K`. -/
def EdgewiseVertex.map (h : L.map e ≤ K) : L.EdgewiseVertex k ↪ K.EdgewiseVertex k where
  toFun u := ⟨e ∘ u.val, e.monotone.comp u.property.1, by
    rw [← image_image]
    exact h (mem_map_iff.mpr ⟨_, u.property.2, rfl⟩)⟩
  inj' u w huw := Subtype.ext <| funext fun l => e.injective <| congrFun (Subtype.ext_iff.mp huw) l

@[simp]
theorem EdgewiseVertex.coe_map (h : L.map e ≤ K) (u : L.EdgewiseVertex k) :
    (EdgewiseVertex.map h u).val = e ∘ u.val :=
  (rfl)

/-- The relabelling of vertices of the edgewise subdivision is monotone for the coordinatewise
order, and reflects it. -/
theorem EdgewiseVertex.map_le_map_iff (h : L.map e ≤ K) {u w : L.EdgewiseVertex k} :
    EdgewiseVertex.map h u ≤ EdgewiseVertex.map h w ↔ u ≤ w :=
  ⟨fun huw l => e.le_iff_le.mp (huw l), fun huw l => e.monotone (huw l)⟩

/-- The entries of the relabelled image of a set of vertices are the image of its entries. -/
private theorem biUnion_image_map (h : L.map e ≤ K) (ρ : Finset (L.EdgewiseVertex k)) :
    (ρ.map (EdgewiseVertex.map h)).biUnion (fun u => univ.image u.val) =
      (ρ.biUnion fun u => univ.image u.val).image e := by
  rw [map_eq_image, image_biUnion, biUnion_image]
  refine biUnion_congr rfl fun u _ => ?_
  rw [EdgewiseVertex.coe_map, ← image_image]

/-- A vertex of the edgewise subdivision of `K` all of whose entries lie in the image of a face of
`L` comes from a vertex of the edgewise subdivision of `L`. -/
private theorem exists_map_eq (h : L.map e ≤ K) {σ : Finset α} (hσ : σ ∈ L)
    (u : K.EdgewiseVertex k) (hu : ∀ l, u.val l ∈ σ.image e) :
    ∃ u' : L.EdgewiseVertex k, EdgewiseVertex.map h u' = u := by
  choose a ha hau using fun l => mem_image.mp (hu l)
  have hmono : Monotone a := fun l l' hll' => e.le_iff_le.mp (by
    rw [hau, hau]
    exact u.property.1 hll')
  have hne : (univ.image a).Nonempty :=
    (univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero u.ne_zero⟩⟩).image a
  refine ⟨⟨a, hmono, (L.isRelLowerSet_faces hσ).2 (fun _ hb => ?_) hne⟩, ?_⟩
  · obtain ⟨l, -, rfl⟩ := mem_image.mp hb
    exact ha l
  · exact Subtype.ext (funext hau)

/-- A face of the edgewise subdivision of `K` comes from the edgewise subdivision of a complex `L`
relabelled into `K` along an order embedding `e` exactly when the entries of its vertices span the
image under `e` of a face of `L`. -/
theorem mem_map_edgewiseSubdivision_iff [DecidableEq (K.EdgewiseVertex k)] (h : L.map e ≤ K)
    {ρ : Finset (K.EdgewiseVertex k)} :
    ρ ∈ (L.edgewiseSubdivision k).toPreAbstractSimplicialComplex.map (EdgewiseVertex.map h) ↔
      ρ ∈ K.edgewiseSubdivision k ∧ ρ.biUnion (fun u => univ.image u.val) ∈ L.map e := by
  constructor
  · rintro ⟨ρ', hρ', rfl⟩
    obtain ⟨hne, hL, hchain, hcross⟩ := mem_edgewiseSubdivision_iff.mp hρ'
    have hL' := mem_map_iff.mpr ⟨_, hL, (biUnion_image_map h ρ').symm⟩
    beta_reduce
    rw [← map_eq_image]
    refine ⟨mem_edgewiseSubdivision_iff.mpr ⟨hne.map, h hL', ?_, ?_⟩, hL'⟩
    · rw [coe_map]
      exact hchain.image_of_map_rel _ _ (EdgewiseVertex.map h) fun _ _ huw =>
        (EdgewiseVertex.map_le_map_iff h).mpr huw
    · simp only [mem_map]
      rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ j j' hjj'
      exact e.monotone (hcross u hu w hw j j' hjj')
  · rintro ⟨hρK, σ, hσ, hσρ⟩
    replace hσρ : σ.image e = ρ.biUnion fun u => univ.image u.val := hσρ
    obtain ⟨hne, -, hchain, hcross⟩ := mem_edgewiseSubdivision_iff.mp hρK
    -- Every vertex of `ρ` has its entries in the image of `σ`, so it comes from `L`.
    have hrange : ∀ u ∈ ρ, u ∈ Set.range (EdgewiseVertex.map (k := k) h) := fun u hu =>
      exists_map_eq h hσ u fun l => hσρ ▸ mem_biUnion.mpr ⟨u, hu, mem_image_of_mem _ (mem_univ l)⟩
    set ρ' := ρ.preimage _ (EdgewiseVertex.map (k := k) h).injective.injOn
    have hρ' : ρ'.image (EdgewiseVertex.map h) = ρ := by
      classical
      rw [image_preimage, filter_true_of_mem hrange]
    have hmem (u : L.EdgewiseVertex k) : u ∈ ρ' ↔ EdgewiseVertex.map h u ∈ ρ := mem_preimage
    refine ⟨ρ', mem_edgewiseSubdivision_iff.mpr ⟨?_, ?_, ?_, ?_⟩, hρ'⟩
    · obtain ⟨u, hu⟩ := hne
      obtain ⟨u', rfl⟩ := hrange u hu
      exact ⟨u', (hmem u').2 hu⟩
    · -- The entries of `ρ'` are the preimage of those of `ρ`, which lie in `σ`.
      refine (L.isRelLowerSet_faces hσ).2 (fun a ha => ?_) ?_
      · obtain ⟨u, hu, ha⟩ := mem_biUnion.mp ha
        obtain ⟨l, -, rfl⟩ := mem_image.mp ha
        have hmem' : e (u.val l) ∈ σ.image e := hσρ ▸ mem_biUnion.mpr
          ⟨_, (hmem u).1 hu, mem_image_of_mem _ (mem_univ l)⟩
        obtain ⟨b, hb, hbe⟩ := mem_image.mp hmem'
        exact e.injective hbe ▸ hb
      · obtain ⟨u, hu⟩ := hne
        obtain ⟨u', rfl⟩ := hrange u hu
        exact ⟨u'.val ⟨0, Nat.pos_of_ne_zero u'.ne_zero⟩, mem_biUnion.mpr
          ⟨u', (hmem u').2 hu, mem_image_of_mem _ (mem_univ _)⟩⟩
    · intro u hu w hw huw
      exact (hchain ((hmem u).1 hu) ((hmem w).1 hw) ((EdgewiseVertex.map h).injective.ne huw)).imp
        (EdgewiseVertex.map_le_map_iff h).mp (EdgewiseVertex.map_le_map_iff h).mp
    · intro u hu w hw j j' hjj'
      exact e.le_iff_le.mp (hcross _ ((hmem u).1 hu) _ ((hmem w).1 hw) j j' hjj')

/-- The relabelling maps the faces of the edgewise subdivision of `L` to faces of the edgewise
subdivision of `K`. -/
theorem map_edgewiseSubdivision_le [DecidableEq (K.EdgewiseVertex k)] (h : L.map e ≤ K) :
    (L.edgewiseSubdivision k).toPreAbstractSimplicialComplex.map (EdgewiseVertex.map h) ≤
      (K.edgewiseSubdivision k).toPreAbstractSimplicialComplex :=
  fun _ hρ => ((mem_map_edgewiseSubdivision_iff h).mp hρ).1

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

open PreAbstractSimplicialComplex

variable {α ι : Type*} [LinearOrder α] [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : AbstractSimplicialComplex α} {k : ℕ} {e : α ↪o ι} [DecidableEq (K.EdgewiseVertex k)]

/-- The relabelling of the edgewise subdivision of a complex `L` relabelled into `K` along an order
embedding `e` commutes with the canonical maps onto the realizations: read in `|K|`, a point of
the edgewise subdivision of `L` lies where its image in `|L|` is sent by the relabelling of `L`. -/
theorem edgewiseSubdivisionRealizationMap_realizationMap_ofMapLE
    (h : L.toPreAbstractSimplicialComplex.map e ≤ K.toPreAbstractSimplicialComplex)
    (x : Realization (L.edgewiseSubdivision k)) :
    edgewiseSubdivisionRealizationMap K k
        ((SimplicialMap.ofMapLE _ (map_edgewiseSubdivision_le h)).realizationMap x) =
      (SimplicialMap.ofMapLE e h).realizationMap (edgewiseSubdivisionRealizationMap L k x) := by
  apply Subtype.ext
  simp only [edgewiseSubdivisionRealizationMap_val, SimplicialMap.realizationMap_val,
    SimplicialMap.coe_ofMapLE]
  rw [Finsupp.linearCombination_mapDomain, ← Finsupp.lmapDomain_apply ℝ ℝ,
    Finsupp.apply_linearCombination]
  refine congrArg (fun v => Finsupp.linearCombination ℝ v x.val) (funext fun u => ?_)
  simp only [Function.comp_apply, Finsupp.lmapDomain_apply]
  exact (mapDomain_edgewisePoint e u.val).symm

end AbstractSimplicialComplex
