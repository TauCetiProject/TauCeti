/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Product
import TauCeti.Combinatorics.Quiver.Path.Weight

/-!
# Wall transport after deleting identity labels

Restricting a finite wall family along an injection preserves polygonal transport when
omitted walls crossed by the path have identity labels. Each simultaneous crossing product
loses only identity factors. A path may be tested in a larger family before the labels are
mapped to a group in which some of them become trivial.

Adapted from `Mei/Geometry/Convex/Polyhedron/Path/Restriction.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Copyright (c) 2026 Mei contributors. All rights reserved.
Codex authored the original development.
-/

public section

open Set

namespace TauCeti.WallComplement

variable {V ι κ G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Finite ι] [Finite κ] [Group G] {W : ι → Set V}
  (ν : ι → V →ₗ[ℝ] ℝ) (label : ι → G)
  (hcomm : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (label i) (label j))
  (f : κ → ι) (hf : Function.Injective f)
  {x y : WallComplement W}

open Classical in
private theorem signedCrossingEvent_map_restrictPrefunctor (t : ℝ) :
    (signedCrossingEvent (ν ∘ f)
      ((restrictPrefunctor W f).obj x) ((restrictPrefunctor W f).obj y) t).map
        ((⟨f, hf⟩ : κ ↪ ι).prodMap (Function.Embedding.refl ℤ)) =
      (signedCrossingEvent ν x y t).filter (fun a => a.1 ∈ range f) := by
  classical
  let emb := (⟨f, hf⟩ : κ ↪ ι).prodMap (Function.Embedding.refl ℤ)
  let T := signedCrossingEvent ν x y t
  change _ = T.filter _
  have hpre :
      signedCrossingEvent (ν ∘ f)
        ((restrictPrefunctor W f).obj x) ((restrictPrefunctor W f).obj y) t =
      T.preimage emb emb.injective.injOn := by
    ext ⟨j, r⟩
    rw [Finset.mem_preimage]
    change _ ↔ (f j, r) ∈ signedCrossingEvent ν x y t
    rw [mem_signedCrossingEvent, mem_signedCrossingEvent,
      mem_crossings_restrictPrefunctor f x y j t,
      restrictPrefunctor_obj_val W f x, restrictPrefunctor_obj_val W f y]
    rfl
  rw [hpre, Finset.map_eq_image, Finset.image_preimage]
  ext ⟨i, r⟩
  simp [Set.range_prodMap]

include hf in
/-- Restriction preserves a simultaneous crossing product when omitted crossings have
identity labels. -/
theorem crossingEventProduct_restrictPrefunctor (e : x ⟶ y) (t : ℝ)
    (hlabel : ∀ i, (i, t) ∈ crossings x y → i ∉ range f → label i = 1) :
    crossingEventProduct (ν ∘ f) (label ∘ f) (fun i j h => hcomm (f i) (f j) h)
      ((restrictPrefunctor W f).map e) t = crossingEventProduct ν label hcomm e t := by
  classical
  let emb := (⟨f, hf⟩ : κ ↪ ι).prodMap (Function.Embedding.refl ℤ)
  let S := signedCrossingEvent (ν ∘ f)
    ((restrictPrefunctor W f).obj x) ((restrictPrefunctor W f).obj y) t
  let T := signedCrossingEvent ν x y t
  have hfilter : S.map emb = T.filter (fun a => a.1 ∈ range f) :=
    signedCrossingEvent_map_restrictPrefunctor ν f hf t
  have hs : S.map emb ⊆ T := hfilter ▸ Finset.filter_subset _ _
  have hz : ∀ a ∈ T, a ∉ S.map emb → label a.1 ^ a.2 = 1 := by
    rintro ⟨i, r⟩ hi hnot
    have hir : i ∉ range f := fun hj => hnot (hfilter ▸ Finset.mem_filter.mpr ⟨hi, hj⟩)
    simp [hlabel i ((mem_signedCrossingEvent ν x y t i r).mp hi).1 hir]
  have hc := signedCrossingEvent_pairwise ν label hcomm e t
  rw [crossingEventProduct_eq_noncommProd _ _ _ _ _
    (fun a ha b hb hab => hc (hs (Finset.mem_map.mpr ⟨a, ha, rfl⟩))
      (hs (Finset.mem_map.mpr ⟨b, hb, rfl⟩)) (emb.injective.ne hab))]
  exact (Finset.noncommProd_map S emb (fun a => label a.1 ^ a.2)
    (hc.mono (Finset.coe_subset.mpr hs))).symm.trans
      ((Finset.noncommProd_subset hs _ hc hz).trans
        (crossingEventProduct_eq_noncommProd ν label hcomm e t hc).symm)

include hf in
/-- Restriction preserves segment transport when omitted crossings have identity labels. -/
theorem segmentPathProduct_restrictPrefunctor (e : x ⟶ y)
    (hlabel : ∀ i t, (i, t) ∈ crossings x y → i ∉ range f → label i = 1) :
    segmentPathProduct (ν ∘ f) (label ∘ f) (fun i j h => hcomm (f i) (f j) h)
      ((restrictPrefunctor W f).map e) = segmentPathProduct ν label hcomm e := by
  let e' := (restrictPrefunctor W f).map e
  have hcover t (ht : t ∈ orderedCrossingTimes e') : t ∈ orderedCrossingTimes e := by
    obtain ⟨j, hj⟩ := (mem_orderedCrossingTimes e' t).mp ht
    exact (mem_orderedCrossingTimes e t).mpr
      ⟨f j, (mem_crossings_restrictPrefunctor f x y j t).mp hj⟩
  rw [segmentPathProduct_eq_prod_of_crossingTimes _ _ _ e' _
    (pairwise_orderedCrossingTimes e) hcover, segmentPathProduct_def]
  exact congrArg List.prod (List.map_congr_left fun t _ =>
    crossingEventProduct_restrictPrefunctor ν label hcomm f hf e t (fun i => hlabel i t))

end TauCeti.WallComplement

namespace Quiver.Path

open TauCeti TauCeti.WallComplement

variable {V ι κ G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Finite ι] [Finite κ] [Group G] {W : ι → Set V}

/-- Restriction preserves path transport when all omitted crossings have identity labels. -/
theorem wallPathProduct_restrictPrefunctor (ν : ι → V →ₗ[ℝ] ℝ) (label : ι → G)
    (hcomm : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (label i) (label j))
    (f : κ → ι) (hf : Function.Injective f)
    {x y : WallComplement W} (p : AdmissiblePLPath x y)
    (hlabel : ∀ j i t, (j, i, t) ∈ p.crossingEvents → i ∉ range f → label i = 1) :
    ((restrictPrefunctor W f).mapPath p).wallPathProduct (ν ∘ f) (label ∘ f)
      (fun i j h => hcomm (f i) (f j) h) = p.wallPathProduct ν label hcomm := by
  rw [wallPathProduct_eq_unop_weight, wallPathProduct_eq_unop_weight, Prefunctor.weight_mapPath]
  congr 1
  induction p with
  | nil => simp only [weight_nil]
  | cons p e ih =>
    rw [weight_cons, weight_cons, ih (fun j i t hj => hlabel j i t
      ((p.mem_crossingEvents_cons e j i t).2 (Or.inl hj)))]
    rw [segmentPathProduct_restrictPrefunctor ν label hcomm f hf e (fun i t ht =>
      hlabel p.length i t ((p.mem_crossingEvents_cons e p.length i t).2 (Or.inr ⟨rfl, ht⟩)))]

end Quiver.Path
