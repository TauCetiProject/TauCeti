/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Events
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Germ
public import TauCeti.Geometry.ScatteringDiagram.Path.Subdivision
public import TauCeti.Data.Finset.NoncommProd
public import Mathlib.Combinatorics.Quiver.Path.Weight
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Convex.Topology
import TauCeti.Combinatorics.Network.Walk
import TauCeti.Data.Finset.Sort

/-!
# Path products for indexed wall families

Labels of walls with the same affine span are assumed to commute. At each
crossing time the signed labels therefore have an unordered product, including
all coincident indexed walls. Multiplying these event products in reverse time
order gives the segment transport; concatenating segments gives polygonal
transport. The first crossing is rightmost and a positive normal velocity gives
the inverse label. Reversal inverts transport, group homomorphisms preserve it, and it lies
in every subgroup containing the labels. Polygonal transport is unchanged by subdivision and
depends only on the vertices in the ambient space
(`Quiver.Path.wallPathProduct_eq_of_map_vertices_eq`).

This evaluates `WallComplement.signedCrossingEvent` using Mathlib's
`Finset.noncommProd`, rather than choosing an enumeration of simultaneous walls.
Pointwise multiplication of locally commuting label families uses
`Finset.noncommProd_mul_distrib`. No commutation is required between events at
different times. At a regular wall germ, the product of the incident labels
computes transport along sufficiently short transverse segments. Polygonal transport
uses Mathlib's `Quiver.Path.weight` in the opposite group to reverse multiplication order.

## Attribution

The original development is adapted from `Mei/Geometry/Convex/Polyhedron/Path/Product.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), at
`9cf969cdee9748087aae45dbf4888a130890655c` (Apache 2.0).
Original author credit is retained. The regular-germ results follow
[Polyhedron/Path/LocalCrossing](https://github.com/yuma-mizuno-lean/Mei/blob/b8e87a259d4a511370e5f8365cc9bc604614d979/Mei/Geometry/Convex/Polyhedron/Path/LocalCrossing.lean)
(Apache-2.0, copyright 2026 Mei contributors).

The identity-transport lemmas support the wall-escape argument from
`Mei/Geometry/Convex/Polyhedron/Path/Escape.lean` in the same repository at
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors.

The subdivision results (`WallComplement.segmentPathProduct_subdivide` and
`Quiver.Path.IsSubdivision.wallPathProduct_eq`), including the ordered-crossing-time argument,
follow `Mei/Geometry/Convex/Polyhedron/Path/Subdivision.lean` in the same repository at
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
-/

public section

noncomputable section

open Set Filter Topology

namespace TauCeti.WallComplement

variable {V ι G K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
  [Group G] [Group K] {W : ι → Set V}
  (ν : ι → V →ₗ[ℝ] ℝ) (label : ι → G)
  (hcomm : ∀ i j, affineSpan ℝ (W i) =
    affineSpan ℝ (W j) → Commute (label i) (label j))
  {x y : WallComplement W}

include hcomm in
/-- Powers of the labels of walls crossed at the same time by an admissible segment
commute pairwise if labels commute whenever their walls have equal affine spans. -/
theorem crossingWalls_zpow_pairwise (e : x ⟶ y) (t : ℝ) (k : ι → ℤ) :
    (crossingWalls x y t : Set ι).Pairwise
      (fun i j => Commute (label i ^ k i) (label j ^ k j)) := by
  intro i hi j hj _
  exact (hcomm i j (affineSpan_eq_of_mem_crossingWalls e hi hj)).zpow_zpow _ _

include hcomm in
/-- The signed factors at one crossing time on an admissible segment commute pairwise
if labels of walls with equal affine spans commute. -/
theorem signedCrossingEvent_pairwise (e : x ⟶ y) (t : ℝ) :
    (signedCrossingEvent ν x y t : Set (ι × ℤ)).Pairwise
      (fun a b => Commute (label a.1 ^ a.2) (label b.1 ^ b.2)) := by
  rintro ⟨i, k⟩ hi ⟨j, m⟩ hj _
  obtain ⟨hiCross, hki⟩ := (mem_signedCrossingEvent ν x y t i k).mp hi
  obtain ⟨hjCross, hmj⟩ := (mem_signedCrossingEvent ν x y t j m).mp hj
  rw [hki, hmj]
  exact (crossingWalls_zpow_pairwise label hcomm e t
    (fun i => crossingExponent (ν i (y.val - x.val)))).forall₂
      ((mem_crossingWalls x y t i).mpr hiCross) ((mem_crossingWalls x y t j).mpr hjCross)

/-- Multiply all signed labels at a single time, without ordering simultaneous walls. -/
def crossingEventProduct (e : x ⟶ y) (t : ℝ) : G :=
  (signedCrossingEvent ν x y t).noncommProd (fun a => label a.1 ^ a.2)
    (signedCrossingEvent_pairwise ν label hcomm e t)

/-- Any proof that the signed factors commute computes the same event product. -/
theorem crossingEventProduct_eq_noncommProd (e : x ⟶ y) (t : ℝ)
    (comm : (signedCrossingEvent ν x y t : Set (ι × ℤ)).Pairwise
      (fun a b => Commute (label a.1 ^ a.2) (label b.1 ^ b.2))) :
    crossingEventProduct ν label hcomm e t =
      (signedCrossingEvent ν x y t).noncommProd (fun a => label a.1 ^ a.2) comm := (rfl)

/-- The event product over signed crossings is the product of the signed factors
over the wall indices crossed at that time. -/
theorem crossingEventProduct_eq_crossingWalls (e : x ⟶ y) (t : ℝ) :
    crossingEventProduct ν label hcomm e t =
      (crossingWalls x y t).noncommProd
        (fun i => label i ^ crossingExponent (ν i (y.val - x.val)))
        (crossingWalls_zpow_pairwise label hcomm e t
          (fun i => crossingExponent (ν i (y.val - x.val)))) := by
  rw [crossingEventProduct_eq_noncommProd ν label hcomm e t
    (signedCrossingEvent_pairwise ν label hcomm e t)]
  symm
  refine Finset.noncommProd_bij _ _ _ _
    (fun i _ => (i, crossingExponent (ν i (y.val - x.val)))) ?_ ?_ ?_ ?_
  · intro i hi
    exact (mem_signedCrossingEvent ν x y t i _).mpr ⟨(mem_crossingWalls x y t i).mp hi, rfl⟩
  · intro i _ j _ h
    exact congrArg Prod.fst h
  · rintro ⟨i, k⟩ hk
    obtain ⟨hi, rfl⟩ := (mem_signedCrossingEvent ν x y t i k).mp hk
    exact ⟨i, (mem_crossingWalls x y t i).mpr hi, rfl⟩
  · intro _ _
    rfl

/-- Positive rescalings of the normals preserve the simultaneous event product. -/
@[simp]
theorem crossingEventProduct_smul (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (e : x ⟶ y) (t : ℝ) :
    crossingEventProduct (fun i => r i • ν i) label hcomm e t =
      crossingEventProduct ν label hcomm e t := by
  rw [crossingEventProduct_eq_noncommProd _ _ _ e t
    (signedCrossingEvent_pairwise (fun i => r i • ν i) label hcomm e t),
    crossingEventProduct_eq_noncommProd ν label hcomm e t
      (signedCrossingEvent_pairwise ν label hcomm e t)]
  exact Finset.noncommProd_congr (signedCrossingEvent_smul ν r hr x y t) (fun _ _ => rfl) _

/-- A time with no signed crossing contributes the identity. -/
@[simp]
theorem crossingEventProduct_empty (e : x ⟶ y) (t : ℝ)
    (ht : signedCrossingEvent ν x y t = ∅) :
    crossingEventProduct ν label hcomm e t = 1 := by
  unfold crossingEventProduct
  exact (Finset.noncommProd_congr ht (fun _ _ => rfl) _).trans
    (Finset.noncommProd_empty _ _)

/-- Every enumeration without repetitions gives the same simultaneous crossing product. -/
theorem crossingEventProduct_eq_prod (e : x ⟶ y) (t : ℝ) (l : List (ι × ℤ))
    (hl : l.Nodup) (hm : ∀ a, a ∈ l ↔ a ∈ signedCrossingEvent ν x y t) :
    crossingEventProduct ν label hcomm e t = (l.map fun a => label a.1 ^ a.2).prod := by
  classical
  have hs : l.toFinset = signedCrossingEvent ν x y t := by ext a; simpa using hm a
  unfold crossingEventProduct
  exact (Finset.noncommProd_congr hs.symm (fun _ _ => rfl) _).trans
    (Finset.noncommProd_toFinset l _ _ hl)

/-- The simultaneous crossing product can be computed in the order of the signed event's list. -/
theorem crossingEventProduct_eq_prod_toList (e : x ⟶ y) (t : ℝ) :
    crossingEventProduct ν label hcomm e t =
      ((signedCrossingEvent ν x y t).toList.map fun a => label a.1 ^ a.2).prod :=
  crossingEventProduct_eq_prod ν label hcomm e t _
    (Finset.nodup_toList _) (fun _ => Finset.mem_toList)

/-- An isolated signed crossing contributes precisely the corresponding power of its label. -/
theorem crossingEventProduct_singleton (e : x ⟶ y) (t : ℝ) (a : ι × ℤ)
    (ha : signedCrossingEvent ν x y t = {a}) :
    crossingEventProduct ν label hcomm e t = label a.1 ^ a.2 := by
  unfold crossingEventProduct
  simp only [ha, Finset.noncommProd_singleton]

/-- Relabelling commutes with the simultaneous product. -/
@[simp]
theorem map_crossingEventProduct (f : G →* K) (e : x ⟶ y) (t : ℝ) :
    f (crossingEventProduct ν label hcomm e t) =
      crossingEventProduct ν (fun i => f (label i))
        (fun i j h => (hcomm i j h).map f) e t := by
  simp only [crossingEventProduct, Finset.map_noncommProd, map_zpow]

/-- Pointwise multiplication of locally commuting labels multiplies each crossing
event. The families may fail to commute at different events. -/
@[simp]
theorem crossingEventProduct_mul (ν : ι → V →ₗ[ℝ] ℝ) (a c : ι → G)
    (ha : ∀ j k, affineSpan ℝ (W j) = affineSpan ℝ (W k) → Commute (a j) (a k))
    (hc : ∀ j k, affineSpan ℝ (W j) = affineSpan ℝ (W k) → Commute (c j) (c k))
    (hac : ∀ j k, affineSpan ℝ (W j) = affineSpan ℝ (W k) → Commute (a j) (c k))
    {x y : WallComplement W} (e : x ⟶ y) (t : ℝ) :
    crossingEventProduct ν (fun j => a j * c j)
        (fun j k hjk => ((ha j k hjk).mul_right (hac j k hjk)).mul_left
          (((hac k j hjk.symm).symm).mul_right (hc j k hjk))) e t =
      crossingEventProduct ν a ha e t * crossingEventProduct ν c hc e t := by
  classical
  have hspan {j k : ι × ℤ} (hj : j ∈ signedCrossingEvent ν x y t)
      (hk : k ∈ signedCrossingEvent ν x y t) :
      affineSpan ℝ (W j.1) = affineSpan ℝ (W k.1) := by
    exact affineSpan_eq_of_mem_crossingWalls e
      ((mem_crossingWalls x y t j.1).mpr ((mem_signedCrossingEvent _ _ _ _ _ _).mp hj).1)
      ((mem_crossingWalls x y t k.1).mpr ((mem_signedCrossingEvent _ _ _ _ _ _).mp hk).1)
  let comm := fun j k hjk =>
    ((ha j k hjk).mul_right (hac j k hjk)).mul_left
      (((hac k j hjk.symm).symm).mul_right (hc j k hjk))
  rw [crossingEventProduct_eq_noncommProd ν (fun j => a j * c j) comm e t
    (signedCrossingEvent_pairwise ν _ comm e t),
    crossingEventProduct_eq_noncommProd ν a ha e t
      (signedCrossingEvent_pairwise ν a ha e t),
    crossingEventProduct_eq_noncommProd ν c hc e t
      (signedCrossingEvent_pairwise ν c hc e t)]
  have hpow (j : ι × ℤ) : (a j.1 * c j.1) ^ j.2 = a j.1 ^ j.2 * c j.1 ^ j.2 :=
    (hac _ _ rfl).mul_zpow _
  simp only [hpow]
  exact Finset.noncommProd_mul_distrib _ _ _ _
    (fun j hj k hk _ => ((hac _ _ (hspan hk hj)).symm).zpow_zpow _ _)

/-- Reversing a segment inverts each combined event and reflects its time. -/
theorem crossingEventProduct_reverse
    (hν : ∀ i, LinearMap.ker (ν i) ≤ (affineSpan ℝ (W i)).direction)
    (e : x ⟶ y) (t : ℝ) :
    crossingEventProduct ν label hcomm (Quiver.reverse e) t =
      (crossingEventProduct ν label hcomm e (1 - t))⁻¹ := by
  let S := signedCrossingEvent ν x y (1 - t)
  let f : ι × ℤ → G := fun a => label a.1 ^ a.2
  let emb := (Equiv.prodCongr (Equiv.refl ι) (Equiv.neg ℤ)).toEmbedding
  have hc := signedCrossingEvent_pairwise ν label hcomm e (1 - t)
  have hc' : (S.map emb : Set (ι × ℤ)).Pairwise (fun a b => Commute (f a) (f b)) := by
    intro a ha b hb _
    obtain ⟨a', ha', haa⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', hbb⟩ := Finset.mem_map.mp hb
    simpa only [← haa, ← hbb, f, emb, Equiv.toEmbedding_apply, Equiv.prodCongr_apply,
      Equiv.refl_apply, Equiv.neg_apply, Prod.map_fst, Prod.map_snd, zpow_neg] using
      (hc.forall₂ ha' hb').inv_inv
  calc
    _ = (S.map emb).noncommProd f hc' :=
      Finset.noncommProd_congr (signedCrossingEvent_swap ν hν e t) (fun _ _ => rfl) _
    _ = S.noncommProd (fun a => f (emb a)) _ :=
      Finset.noncommProd_map S emb f hc'
    _ = _ := by
      simpa only [f, emb, Equiv.toEmbedding_apply, Equiv.prodCongr_apply,
        Prod.map_fst, Prod.map_snd,
        Equiv.refl_apply, Equiv.neg_apply, zpow_neg, crossingEventProduct, S] using
          Finset.noncommProd_inv S f hc

/-- The segment product, with the first crossing rightmost. -/
def segmentPathProduct (e : x ⟶ y) : G :=
  ((orderedCrossingTimes e).reverse.map (crossingEventProduct ν label hcomm e)).prod

/-- Segment transport is the reverse-time product of the simultaneous events. -/
theorem segmentPathProduct_def (e : x ⟶ y) :
    segmentPathProduct ν label hcomm e =
      ((orderedCrossingTimes e).reverse.map (crossingEventProduct ν label hcomm e)).prod := (rfl)

/-- Positive rescalings of the normals preserve segment transport. -/
@[simp]
theorem segmentPathProduct_smul (r : ι → ℝ) (hr : ∀ i, 0 < r i) (e : x ⟶ y) :
    segmentPathProduct (fun i => r i • ν i) label hcomm e =
      segmentPathProduct ν label hcomm e := by
  simp only [segmentPathProduct_def]
  congr 1
  exact List.map_congr_left fun t _ => crossingEventProduct_smul ν label hcomm r hr e t

/-- Any strictly increasing list containing every crossing time computes the
segment product. Additional times contribute identity factors. -/
theorem segmentPathProduct_eq_prod_of_crossingTimes (e : x ⟶ y) (T : List ℝ)
    (hT : T.Pairwise (· < ·))
    (hcover : ∀ t ∈ orderedCrossingTimes e, t ∈ T) :
    segmentPathProduct ν label hcomm e =
      (T.reverse.map (crossingEventProduct ν label hcomm e)).prod := by
  classical
  let f := crossingEventProduct ν label hcomm e
  have hone (t : ℝ) (ht : t ∉ orderedCrossingTimes e) : f t = 1 := by
    apply crossingEventProduct_empty
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨j, r⟩ hj
    exact ht ((mem_orderedCrossingTimes e t).mpr
      ⟨j, ((mem_signedCrossingEvent ν x y t j r).mp hj).1⟩)
  have hs : (orderedCrossingTimes e).toFinset ⊆ T.toFinset := by
    intro t ht
    exact List.mem_toFinset.mpr (hcover t (List.mem_toFinset.mp ht))
  have hS : (orderedCrossingTimes e).toFinset.sort = orderedCrossingTimes e := by
    exact (Finset.sortedLT_sort _).pairwise.eq_of_mem_iff
      (pairwise_orderedCrossingTimes e) (by simp)
  have hTsort : T.toFinset.sort = T := by
    exact (Finset.sortedLT_sort _).pairwise.eq_of_mem_iff hT (by simp)
  rw [segmentPathProduct_def]
  simp only [List.map_reverse, List.prod_reverse_noncomm, List.map_map, Function.comp_def]
  exact congrArg Inv.inv (by
    simpa only [hS, hTsort] using Finset.prod_map_sort_subset hs (fun t => (f t)⁻¹)
      (fun t _ ht => by rw [hone t (by simpa only [List.mem_toFinset] using ht), inv_one]))

/-- A segment meeting no wall has identity transport. -/
theorem segmentPathProduct_eq_one_of_crossings_eq_empty (e : x ⟶ y)
    (he : crossings x y = ∅) : segmentPathProduct ν label hcomm e = 1 := by
  have ht : orderedCrossingTimes e = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t ht
    obtain ⟨i, hi⟩ := (mem_orderedCrossingTimes e t).mp ht
    simp [he] at hi
  simp [segmentPathProduct_def, ht]

/-- A segment that misses every wall with a nonidentity label has identity transport. -/
theorem segmentPathProduct_eq_one_of_forall_notMem_of_ne_one (e : x ⟶ y)
    (hseg : ∀ p ∈ segment ℝ x.val y.val, ∀ i, label i ≠ 1 → p ∉ W i) :
    segmentPathProduct ν label hcomm e = 1 := by
  rw [segmentPathProduct_def]
  apply List.prod_eq_one
  intro g hg
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hg
  rw [crossingEventProduct_eq_crossingWalls]
  refine Finset.noncommProd_induction _ _ _ (· = 1) (by simp_all) rfl fun i hi => ?_
  obtain ⟨ht, hti⟩ := mem_crossings x y i t |>.mp (mem_crossingWalls x y t i |>.mp hi)
  have he : label i = 1 := by
    by_contra hne
    exact hseg _ (lineMap_mem_segment ℝ x.val y.val ht) i hne hti
  simp [he]

/-- A stationary segment crosses no wall. -/
@[simp]
theorem segmentPathProduct_self (e : x ⟶ x) :
    segmentPathProduct ν label hcomm e = 1 := by
  apply segmentPathProduct_eq_one_of_crossings_eq_empty ν label hcomm e
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨i, t⟩ hi
  exact x.notMem i (by simpa using ((mem_crossings x x i t).mp hi).2)

/-- Homomorphisms preserve the segment transport. -/
@[simp]
theorem map_segmentPathProduct (f : G →* K) (e : x ⟶ y) :
    f (segmentPathProduct ν label hcomm e) =
      segmentPathProduct ν (fun i => f (label i))
        (fun i j h => (hcomm i j h).map f) e := by
  simp only [segmentPathProduct, map_list_prod, List.map_map, Function.comp_def,
    map_crossingEventProduct]

/-- Reversal inverts segment transport, including simultaneous crossings. -/
@[simp]
theorem segmentPathProduct_reverse
    (hν : ∀ i, LinearMap.ker (ν i) ≤ (affineSpan ℝ (W i)).direction)
    (e : x ⟶ y) :
    segmentPathProduct ν label hcomm (Quiver.reverse e) =
      (segmentPathProduct ν label hcomm e)⁻¹ := by
  simp only [segmentPathProduct, orderedCrossingTimes_reverse, List.map_reverse,
    List.reverse_reverse, List.map_map, Function.comp_def,
    crossingEventProduct_reverse ν label hcomm hν,
    sub_sub_cancel, List.prod_inv_reverse]

/-- If every crossing is at `t`, segment transport is the event product at `t`.
This includes segments with no crossings. -/
theorem segmentPathProduct_eq_crossingEventProduct_of_forall_eq (e : x ⟶ y)
    (t : ℝ) (ht : ∀ i s, (i, s) ∈ crossings x y → s = t) :
    segmentPathProduct ν label hcomm e = crossingEventProduct ν label hcomm e t := by
  simpa only [List.reverse_singleton, List.map_singleton, List.prod_singleton] using
    segmentPathProduct_eq_prod_of_crossingTimes ν label hcomm e [t] (by simp)
      (fun s hs => by
        obtain ⟨i, hi⟩ := (mem_orderedCrossingTimes e s).mp hs
        exact List.mem_singleton.mpr (ht i s hi))

section Germ

omit [Finite ι] in
include hcomm in
private theorem germCrossingFactors_pairwise {p : V} (hp : p ∉ singularSupport W) (v : V)
    {s : Finset ι} (hs : ∀ i ∈ s, p ∈ W i) :
    (s : Set ι).Pairwise (fun i j =>
      Commute (label i ^ crossingExponent (ν i v)) (label j ^ crossingExponent (ν j v))) := by
  intro i hi j hj _
  exact (hcomm i j (affineSpan_eq_of_notMem_singularSupport hp (hs i hi) (hs j hj))).zpow_zpow _ _

include hcomm in
/-- The signed product at a regular point in the direction `v`. Each incident wall
contributes its label or its inverse, with inversion for positive normal velocity.
All these walls have the same affine span, so the order of multiplication is immaterial. -/
noncomputable def germCrossingProduct (p v : V) (hp : p ∉ singularSupport W) : G :=
  (Set.toFinite {i | p ∈ W i}).toFinset.noncommProd
    (fun i => label i ^ crossingExponent (ν i v))
    (germCrossingFactors_pairwise ν label hcomm hp v (fun _ hi => by
      simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hi))

/-- Any finite set enumerating the incident wall indices computes the germ product. -/
theorem germCrossingProduct_eq_noncommProd {p v : V} (hp : p ∉ singularSupport W)
    (s : Finset ι) (hs : ∀ i, i ∈ s ↔ p ∈ W i)
    (comm : (s : Set ι).Pairwise (fun i j =>
      Commute (label i ^ crossingExponent (ν i v)) (label j ^ crossingExponent (ν j v)))) :
    germCrossingProduct ν label hcomm p v hp =
      s.noncommProd (fun i => label i ^ crossingExponent (ν i v)) comm := by
  have he : (Set.toFinite {i | p ∈ W i}).toFinset = s := by
    ext i
    exact (Set.Finite.mem_toFinset _).trans (hs i).symm
  unfold germCrossingProduct
  exact Finset.noncommProd_congr (f := fun i => label i ^ crossingExponent (ν i v)) he
    (fun _ _ => rfl) _

/-- An enumeration of the incident wall indices without repetitions computes the
germ product by an ordinary list product. -/
theorem germCrossingProduct_eq_prod {p v : V} (hp : p ∉ singularSupport W)
    (l : List ι) (hl : l.Nodup) (hmem : ∀ i, i ∈ l ↔ p ∈ W i) :
    germCrossingProduct ν label hcomm p v hp =
      (l.map fun i => label i ^ crossingExponent (ν i v)).prod := by
  classical
  have hs (i : ι) : i ∈ l.toFinset ↔ p ∈ W i := List.mem_toFinset.trans (hmem i)
  rw [germCrossingProduct_eq_noncommProd ν label hcomm hp l.toFinset hs
    (germCrossingFactors_pairwise ν label hcomm hp v (fun i => (hs i).mp))]
  exact Finset.noncommProd_toFinset l _ _ hl

/-- A regular point incident to no wall contributes the identity. -/
@[simp]
theorem germCrossingProduct_eq_one {p v : V} (hp : p ∉ singularSupport W)
    (hmiss : ∀ i, p ∉ W i) : germCrossingProduct ν label hcomm p v hp = 1 := by
  simpa using germCrossingProduct_eq_prod ν label hcomm (v := v) hp [] (by simp)
    (fun i => by simp [hmiss i])

/-- A single incident wall contributes its signed label. -/
theorem germCrossingProduct_singleton {p v : V} (hp : p ∉ singularSupport W) (i : ι)
    (hmem : ∀ j, p ∈ W j ↔ j = i) :
    germCrossingProduct ν label hcomm p v hp = label i ^ crossingExponent (ν i v) := by
  simpa using germCrossingProduct_eq_prod ν label hcomm (v := v) hp [i] (by simp)
    (fun j => by simp [hmem j])

/-- Relabelling by a group homomorphism commutes with the germ product. -/
@[simp]
theorem map_germCrossingProduct (f : G →* K) {p v : V} (hp : p ∉ singularSupport W) :
    f (germCrossingProduct ν label hcomm p v hp) =
      germCrossingProduct ν (fun i => f (label i)) (fun i j h => (hcomm i j h).map f) p v hp := by
  simp only [germCrossingProduct, Finset.map_noncommProd, map_zpow]

/-- Directions with the same positive normal-velocity predicates on the incident walls
give the same germ product. -/
theorem germCrossingProduct_congr {p v w : V} (hp : p ∉ singularSupport W)
    (hsign : ∀ i, p ∈ W i → (0 < ν i v ↔ 0 < ν i w)) :
    germCrossingProduct ν label hcomm p v hp = germCrossingProduct ν label hcomm p w hp := by
  unfold germCrossingProduct
  refine Finset.noncommProd_congr rfl (fun i hi => ?_) _
  have hpi : p ∈ W i := by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hi
  simp only [crossingExponent, hsign i hpi]

/-- A positive rescaling of the direction preserves the germ product. -/
@[simp]
theorem germCrossingProduct_smul_direction {p v : V} {a : ℝ} (hp : p ∉ singularSupport W)
    (ha : 0 < a) :
    germCrossingProduct ν label hcomm p (a • v) hp = germCrossingProduct ν label hcomm p v hp :=
  germCrossingProduct_congr ν label hcomm hp (fun i _ => by
    simp only [map_smul, smul_eq_mul, mul_pos_iff_of_pos_left ha])

private theorem crossingEventProduct_eq_germCrossingProduct_of_crossings
    {p : V} (hp : p ∉ singularSupport W) {x y : WallComplement W} (e : x ⟶ y)
    {t : ℝ} (hcross : ∀ i, (i, t) ∈ crossings x y ↔ p ∈ W i) :
    crossingEventProduct ν label hcomm e t =
      germCrossingProduct ν label hcomm p (y.val - x.val) hp := by
  rw [germCrossingProduct_eq_noncommProd ν label hcomm hp (crossingWalls x y t)
    (fun i => (mem_crossingWalls x y t i).trans (hcross i))
    (crossingWalls_zpow_pairwise label hcomm e t
      (fun i => crossingExponent (ν i (y.val - x.val))))]
  exact crossingEventProduct_eq_crossingWalls ν label hcomm e t

/-- At each time on an admissible segment, the event product is the germ product
at the corresponding point in the segment's direction. -/
theorem crossingEventProduct_eq_germCrossingProduct {x y : WallComplement W} (e : x ⟶ y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    crossingEventProduct ν label hcomm e t =
      germCrossingProduct ν label hcomm (AffineMap.lineMap x.val y.val t)
        (y.val - x.val) (e.down.regular t ht) := by
  refine crossingEventProduct_eq_germCrossingProduct_of_crossings ν label hcomm _ e ?_
  intro i
  simp only [mem_crossings, ht, true_and]

/-- When a segment meets precisely the walls through a regular point, all at the
same time, its product is the germ product. Any positive multiple of the
reference velocity gives the same signed factors. -/
theorem segmentPathProduct_eq_germCrossingProduct {p v : V} (hp : p ∉ singularSupport W)
    {x y : WallComplement W} (e : x ⟶ y) {a t : ℝ} (ha : 0 < a)
    (hdir : y.val - x.val = a • v)
    (hcross : ∀ i s, (i, s) ∈ crossings x y ↔ p ∈ W i ∧ s = t) :
    segmentPathProduct ν label hcomm e = germCrossingProduct ν label hcomm p v hp := by
  rw [segmentPathProduct_eq_crossingEventProduct_of_forall_eq ν label hcomm e t
    (fun i s hs => ((hcross i s).mp hs).2)]
  have hevent := crossingEventProduct_eq_germCrossingProduct_of_crossings ν label hcomm hp e
    (fun i => by simpa only [and_true] using hcross i t)
  rw [hdir, germCrossingProduct_smul_direction ν label hcomm hp ha] at hevent
  exact hevent

/-- In a fixed transverse direction, sufficiently short segments centered at a regular
point realize the same product of the incident labels. -/
theorem eventually_exists_segmentPathProduct_eq_germCrossingProduct [FiniteDimensional ℝ V]
    (hclosed : ∀ i, IsClosed (W i)) {p v : V} (hp : p ∉ singularSupport W)
    (hv : ∀ i, p ∈ W i → v ∉ (affineSpan ℝ (W i)).direction) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      ∃ (x y : WallComplement W) (e : x ⟶ y),
        x.val = p - a • v ∧ y.val = p + a • v ∧
          segmentPathProduct ν label hcomm e = germCrossingProduct ν label hcomm p v hp := by
  filter_upwards [eventually_exists_crossings_midpoint hclosed hp hv, self_mem_nhdsWithin]
    with a ha ha₀
  obtain ⟨x, y, e, hx, hy, hcross⟩ := ha
  have ha₀ : 0 < a := ha₀
  have hdir : y.val - x.val = (2 * a) • v := by rw [hx, hy]; module
  exact ⟨x, y, e, hx, hy, segmentPathProduct_eq_germCrossingProduct ν label hcomm hp e
    (mul_pos two_pos ha₀) hdir hcross⟩

end Germ

end TauCeti.WallComplement

namespace TauCeti.WallComplement

variable {V ι G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype ι] [CommGroup G] {W : ι → Set V}
  (ν : ι → V →ₗ[ℝ] ℝ) (label : ι → G)
  {x y : WallComplement W}

open Classical in
/-- With commutative labels, a segment contributes each crossed index exactly
once. The time grouping still retains every coincident indexed wall. -/
theorem segmentPathProduct_eq_prod (e : x ⟶ y) :
    segmentPathProduct ν label (fun _ _ _ => Commute.all _ _) e =
      ∏ j, if ∃ t, (j, t) ∈ crossings x y then
        label j ^ crossingExponent (ν j (y.val - x.val)) else 1 := by
  classical
  have hevent (t : ℝ) :
      crossingEventProduct ν label (fun _ _ _ => Commute.all _ _) e t =
        ∏ j, if (j, t) ∈ crossings x y then
          label j ^ crossingExponent (ν j (y.val - x.val)) else 1 := by
    rw [crossingEventProduct_eq_crossingWalls ν label _ e t, Finset.noncommProd_eq_prod]
    have hs : crossingWalls x y t = Finset.univ.filter (fun j => (j, t) ∈ crossings x y) := by
      ext j
      simp
    simpa only [hs] using Finset.prod_filter (s := Finset.univ)
      (fun j => (j, t) ∈ crossings x y)
      (fun j => label j ^ crossingExponent (ν j (y.val - x.val)))
  rw [segmentPathProduct_def, List.map_reverse, List.prod_reverse]
  rw [funext hevent]
  rw [← List.prod_toFinset _ (pairwise_orderedCrossingTimes e).nodup,
    Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  rw [Finset.prod_ite_one _ _ (fun s _ t _ hs ht =>
    e.down.subsingleton_crossing j ((mem_crossings _ _ _ _).mp hs)
      ((mem_crossings _ _ _ _).mp ht))]
  simp only [List.mem_toFinset, mem_orderedCrossingTimes]
  congr 1
  exact propext ⟨fun ⟨t, _, ht⟩ => ⟨t, ht⟩,
    fun ⟨t, ht⟩ => ⟨t, ⟨j, ht⟩, ht⟩⟩

end TauCeti.WallComplement

namespace TauCeti.WallComplement

variable {V ι G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι] [Group G]
  {W : ι → Set V} (ν : ι → V →ₗ[ℝ] ℝ) (label : ι → G)
  (hcomm : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (label i) (label j))
  {x y z : WallComplement W}

private theorem orderedCrossingTimes_subdivide (e : x ⟶ y) (e₁ : x ⟶ z) (e₂ : z ⟶ y)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hz : z.val = AffineMap.lineMap x.val y.val t) :
    orderedCrossingTimes e =
      (orderedCrossingTimes e₁).map (· * t) ++
        (orderedCrossingTimes e₂).map (fun s => 1 - (1 - s) * (1 - t)) := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hp : ((orderedCrossingTimes e₁).map (· * t) ++
      (orderedCrossingTimes e₂).map (fun s => 1 - (1 - s) * (1 - t))).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨(pairwise_orderedCrossingTimes e₁).map _ (fun _ _ h => mul_lt_mul_of_pos_right h ht0),
      (pairwise_orderedCrossingTimes e₂).map _ (fun a b hab => by nlinarith), ?_⟩
    rintro a ha b hb
    obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp ha
    obtain ⟨s₂, hs₂, rfl⟩ := List.mem_map.mp hb
    have hs₁I := mem_Ioo_of_mem_orderedCrossingTimes e₁ hs₁
    have hs₂I := mem_Ioo_of_mem_orderedCrossingTimes e₂ hs₂
    nlinarith [mul_lt_mul_of_pos_right hs₁I.2 ht0, mul_pos (sub_pos.mpr hs₂I.1) ht1]
  apply (pairwise_orderedCrossingTimes e).eq_of_mem_iff hp
  intro r
  rw [mem_orderedCrossingTimes, List.mem_append, List.mem_map, List.mem_map]
  simp_rw [mem_orderedCrossingTimes]
  constructor
  · rintro ⟨j, hj⟩
    rw [crossings_subdivide hz ht] at hj
    rcases hj with ⟨⟨j', s⟩, hs, he⟩ | ⟨⟨j', s⟩, hs, he⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact Or.inl ⟨s, ⟨j', hs⟩, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact Or.inr ⟨s, ⟨j', hs⟩, rfl⟩
  · rintro (⟨s, ⟨j, hj⟩, rfl⟩ | ⟨s, ⟨j, hj⟩, rfl⟩) <;> refine ⟨j, ?_⟩
    · rw [crossings_subdivide hz ht]
      exact Or.inl ⟨(j, s), hj, rfl⟩
    · rw [crossings_subdivide hz ht]
      exact Or.inr ⟨(j, s), hj, rfl⟩

/-- Splitting an admissible segment at an allowed interior vertex factors its segment transport,
with the second subsegment acting on the left. -/
theorem segmentPathProduct_subdivide (e : x ⟶ y) (e₁ : x ⟶ z) (e₂ : z ⟶ y)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hz : z.val = AffineMap.lineMap x.val y.val t) :
    segmentPathProduct ν label hcomm e =
      segmentPathProduct ν label hcomm e₂ * segmentPathProduct ν label hcomm e₁ := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hL1 (s : ℝ) (hs : s ∈ orderedCrossingTimes e₁) :
      crossingEventProduct ν label hcomm e (s * t) =
        crossingEventProduct ν label hcomm e₁ s := by
    have hsI := Ioo_subset_Icc_self (mem_Ioo_of_mem_orderedCrossingTimes e₁ hs)
    have hstI : s * t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hsI.1 ht0.le, (mul_le_of_le_one_left ht0.le hsI.2).trans ht.2.le⟩
    have hp : AffineMap.lineMap x.val y.val (s * t) = AffineMap.lineMap x.val z.val s := by
      rw [hz, AffineMap.lineMap_lineMap_right]
    have hdir : z.val - x.val = t • (y.val - x.val) := by
      rw [hz]
      simpa only [vsub_eq_sub] using AffineMap.lineMap_vsub_left x.val y.val t
    rw [crossingEventProduct_eq_germCrossingProduct ν label hcomm e hstI,
      crossingEventProduct_eq_germCrossingProduct ν label hcomm e₁ hsI]
    simp_rw [hp]
    rw [hdir, germCrossingProduct_smul_direction _ _ _ _ ht0]
  have hL2 (s : ℝ) (hs : s ∈ orderedCrossingTimes e₂) :
      crossingEventProduct ν label hcomm e (1 - (1 - s) * (1 - t)) =
        crossingEventProduct ν label hcomm e₂ s := by
    have hsI := Ioo_subset_Icc_self (mem_Ioo_of_mem_orderedCrossingTimes e₂ hs)
    have hstI : 1 - (1 - s) * (1 - t) ∈ Icc (0 : ℝ) 1 := by
      constructor <;> nlinarith [hsI.1, hsI.2, ht0, ht1]
    have hp : AffineMap.lineMap x.val y.val (1 - (1 - s) * (1 - t)) =
        AffineMap.lineMap z.val y.val s := by
      rw [hz, AffineMap.lineMap_lineMap_left]
    have hdir : y.val - z.val = (1 - t) • (y.val - x.val) := by
      rw [hz]
      simpa only [vsub_eq_sub] using AffineMap.right_vsub_lineMap x.val y.val t
    rw [crossingEventProduct_eq_germCrossingProduct ν label hcomm e hstI,
      crossingEventProduct_eq_germCrossingProduct ν label hcomm e₂ hsI]
    simp_rw [hp]
    rw [hdir, germCrossingProduct_smul_direction _ _ _ _ ht1]
  rw [segmentPathProduct_def, orderedCrossingTimes_subdivide e e₁ e₂ ht hz, List.reverse_append,
    List.map_append, List.prod_append, segmentPathProduct_def, segmentPathProduct_def]
  congr 1 <;> simp only [List.map_reverse, List.map_map, Function.comp_def]
  · congr 2
    exact List.map_congr_left hL2
  · congr 2
    exact List.map_congr_left hL1

end TauCeti.WallComplement

namespace Quiver.Path

open TauCeti WallComplement

variable {V ι G K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
  [Group G] [Group K] {W : ι → Set V}
  (ν : ι → V →ₗ[ℝ] ℝ) (label : ι → G)
  (hcomm : ∀ i j, affineSpan ℝ (W i) =
    affineSpan ℝ (W j) → Commute (label i) (label j))
  {x y z : WallComplement W}

/-- Polygonal wall transport, retaining repeated visits and combined simultaneous events. -/
def wallPathProduct (p : AdmissiblePLPath x y) : G :=
  MulOpposite.unop (p.weight (fun e => MulOpposite.op (segmentPathProduct ν label hcomm e)))

/-- Wall transport is the path weight in the opposite group, so later segment
transports multiply on the left. -/
theorem wallPathProduct_eq_unop_weight (p : AdmissiblePLPath x y) :
    p.wallPathProduct ν label hcomm =
      MulOpposite.unop (p.weight (fun e => MulOpposite.op (segmentPathProduct ν label hcomm e))) :=
  (rfl)

@[simp]
theorem wallPathProduct_nil :
    (Quiver.Path.nil : AdmissiblePLPath x x).wallPathProduct ν label hcomm = 1 := by
  simp only [wallPathProduct, weight_nil, MulOpposite.unop_one]

@[simp]
theorem wallPathProduct_cons (p : AdmissiblePLPath x y) (e : y ⟶ z) :
    (p.cons e).wallPathProduct ν label hcomm =
      segmentPathProduct ν label hcomm e * p.wallPathProduct ν label hcomm := by
  simp only [wallPathProduct, weight_cons, MulOpposite.unop_mul, MulOpposite.unop_op]

/-- Polygonal transport is the identity if all vertices lie in a convex set that misses
every wall with a nonidentity label. -/
theorem wallPathProduct_eq_one_of_vertices_mem (p : AdmissiblePLPath x y)
    {U : Set V} (hU : Convex ℝ U) (havoid : ∀ a ∈ U, ∀ i, label i ≠ 1 → a ∉ W i)
    (hvertices : ∀ a ∈ p.vertices, a.val ∈ U) : p.wallPathProduct ν label hcomm = 1 := by
  induction p with
  | nil => exact wallPathProduct_nil ν label hcomm
  | @cons y z p e ih =>
    have hp a (ha : a ∈ p.vertices) := hvertices a ((mem_vertices_cons p e).mpr (Or.inl ha))
    have hz := hvertices z (p.cons e).end_mem_vertices
    have hseg := hU.segment_subset (hp y p.end_mem_vertices) hz
    rw [wallPathProduct_cons, segmentPathProduct_eq_one_of_forall_notMem_of_ne_one ν label hcomm e
      (fun a ha => havoid a (hseg ha)), ih hp, mul_one]

@[simp]
theorem wallPathProduct_toPath (e : x ⟶ y) :
    e.toPath.wallPathProduct ν label hcomm = segmentPathProduct ν label hcomm e := by
  simp [Quiver.Hom.toPath]

/-- The second path acts on the left of the first path's transport. -/
@[simp]
theorem wallPathProduct_comp (p : AdmissiblePLPath x y) (q : AdmissiblePLPath y z) :
    (p.comp q).wallPathProduct ν label hcomm =
      q.wallPathProduct ν label hcomm * p.wallPathProduct ν label hcomm := by
  simp only [wallPathProduct, weight_comp, MulOpposite.unop_mul]

/-- Prefix two stationary segments, preserving transport and supplying a free
interior vertex even when the original path is constant. -/
theorem exists_vertices_eq_cons_wallPathProduct_eq
    (hclosed : ∀ i, IsClosed (W i)) (ν : ι → V →ₗ[ℝ] ℝ) (label : ι → G)
    (comm : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) →
      Commute (label i) (label j))
    {x y : WallComplement W} (p : AdmissiblePLPath x y) :
    ∃ q : AdmissiblePLPath x y,
      q.vertices.map WallComplement.val = x.val :: x.val :: p.vertices.map WallComplement.val ∧
      q.wallPathProduct ν label comm = p.wallPathProduct ν label comm := by
  let e : x ⟶ x := ⟨AdmissibleSegment.refl x
    (notMem_singularSupport_of_forall_notMem hclosed x.notMem)⟩
  refine ⟨(e.toPath.cons e).comp p, ?_, ?_⟩
  · simp only [vertices_comp, vertices_cons, vertices_toPath, List.concat_eq_append,
      List.cons_append, List.nil_append, List.dropLast_cons_cons,
      List.dropLast_singleton, List.map_cons]
  · simp

/-- Reversing every segment reverses the total transport. -/
@[simp]
theorem wallPathProduct_reverse
    (hν : ∀ i, LinearMap.ker (ν i) ≤ (affineSpan ℝ (W i)).direction)
    (p : AdmissiblePLPath x y) :
    p.reverse.wallPathProduct ν label hcomm = (p.wallPathProduct ν label hcomm)⁻¹ := by
  induction p with
  | nil => simp [Quiver.Path.reverse]
  | cons p e ih =>
    simp [Quiver.Path.reverse, ih, segmentPathProduct_reverse ν label hcomm hν, mul_inv_rev]

/-- The product along a segment multiplies its simultaneous signed events in reverse traversal
order. Within each event any enumeration of the signed indices gives the same product. -/
theorem segmentPathProduct_eq_prod_segmentCrossingEvents {u v : WallComplement W} (e : u ⟶ v) :
    segmentPathProduct ν label hcomm e =
      ((segmentCrossingEvents ν e).reverse.map
        (fun S => (S.toList.map (fun a => label a.1 ^ a.2)).prod)).prod := by
  classical
  simp only [segmentPathProduct_def, segmentCrossingEvents_def, List.map_reverse, List.map_map]
  congr 2
  apply List.map_congr_left
  intro t _
  exact crossingEventProduct_eq_prod_toList ν label hcomm e t

/-- Enumerate each simultaneous signed event in any finite-set order and multiply
the events in reverse traversal order to compute polygonal transport. Commutation
within each event makes the chosen finite-set enumeration immaterial. -/
theorem wallPathProduct_eq_prod_signedCrossingEvents (p : AdmissiblePLPath x y) :
    p.wallPathProduct ν label hcomm =
      ((p.signedCrossingEvents ν).reverse.map
        (fun S => (S.toList.map (fun a => label a.1 ^ a.2)).prod)).prod := by
  induction p with
  | nil => simp
  | cons p e ih =>
    simp only [wallPathProduct_cons, signedCrossingEvents_cons, List.reverse_append,
      List.map_append, List.prod_append, ih,
      segmentPathProduct_eq_prod_segmentCrossingEvents]

/-- Positive rescaling of the individual normal representatives leaves polygonal wall
transport unchanged. -/
@[simp]
theorem wallPathProduct_smul (r : ι → ℝ) (hr : ∀ i, 0 < r i) (p : AdmissiblePLPath x y) :
    p.wallPathProduct (fun i => r i • ν i) label hcomm = p.wallPathProduct ν label hcomm := by
  rw [wallPathProduct_eq_prod_signedCrossingEvents, wallPathProduct_eq_prod_signedCrossingEvents,
    signedCrossingEvents_smul _ _ hr]

/-- Flatten the signed events, in reverse traversal order, into a single list of indexed
crossings whose signed labels multiply to the polygonal transport. -/
theorem wallPathProduct_eq_prod_flatMap (p : AdmissiblePLPath x y) :
    p.wallPathProduct ν label hcomm =
      (((p.signedCrossingEvents ν).reverse.flatMap Finset.toList).map
        fun a => label a.1 ^ a.2).prod := by
  rw [wallPathProduct_eq_prod_signedCrossingEvents]
  simp [List.flatMap_def, List.prod_flatten, Function.comp_def]

/-- The ordered signed event list determines the transport, independently of crossing
parameters and of the admissibility proofs. Simultaneous indices retain all factors. -/
theorem wallPathProduct_eq_of_signedCrossingEvents_eq
    {x' y' : WallComplement W} (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
    (hpq : p.signedCrossingEvents ν = q.signedCrossingEvents ν) :
    p.wallPathProduct ν label hcomm = q.wallPathProduct ν label hcomm := by
  rw [wallPathProduct_eq_prod_signedCrossingEvents,
    wallPathProduct_eq_prod_signedCrossingEvents, hpq]

/-- Wall transport depends only on the normals and labels, not on the commutation proof. -/
theorem wallPathProduct_congr {ν₁ ν₂ : ι → V →ₗ[ℝ] ℝ} {l₁ l₂ : ι → G}
    {hc₁ : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (l₁ i) (l₁ j)}
    {hc₂ : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (l₂ i) (l₂ j)}
    (p : AdmissiblePLPath x y) (hν : ν₁ = ν₂) (hl : l₁ = l₂) :
    p.wallPathProduct ν₁ l₁ hc₁ = p.wallPathProduct ν₂ l₂ hc₂ := by
  subst hν hl
  rfl

/-- Group homomorphisms preserve all polygonal transports. -/
@[simp]
theorem map_wallPathProduct (f : G →* K) (p : AdmissiblePLPath x y) :
    f (p.wallPathProduct ν label hcomm) =
      p.wallPathProduct ν (fun i => f (label i)) (fun i j h => (hcomm i j h).map f) := by
  induction p with
  | nil => simp
  | cons p e ih => simp [map_segmentPathProduct, ih]

/-- Polygonal transport lies in every subgroup containing all labels. -/
theorem wallPathProduct_mem {S : Subgroup G} (hS : ∀ i, label i ∈ S) (p : AdmissiblePLPath x y) :
    p.wallPathProduct ν label hcomm ∈ S := by
  rw [wallPathProduct_eq_prod_flatMap]
  refine S.list_prod_mem fun g hg => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hg
  exact zpow_mem (hS a.1) _

/-- Subdividing an admissible polygonal path preserves its wall path product. -/
theorem IsSubdivision.wallPathProduct_eq {p q : AdmissiblePLPath x y} (hpq : p.IsSubdivision q) :
    q.wallPathProduct ν label hcomm = p.wallPathProduct ν label hcomm := by
  induction hpq with
  | refl => rfl
  | split e e₁ e₂ ht hz =>
    simp only [wallPathProduct_comp, wallPathProduct_toPath,
      ← segmentPathProduct_subdivide ν label hcomm e e₁ e₂ ht hz]
  | comp _ _ ihp ihq => simp only [wallPathProduct_comp, ihp, ihq]
  | trans _ _ ihpq ihqr => exact ihqr.trans ihpq

omit [Finite ι] in
/-- The ambient vertex list determines both endpoints even across wall families. -/
theorem endpoints_eq_of_map_vertices_eq {κ : Type*} {W' : κ → Set V}
    {x' y' : WallComplement W'} (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
    (hpq : p.vertices.map WallComplement.val = q.vertices.map WallComplement.val) :
    x.val = x'.val ∧ y.val = y'.val := by
  constructor
  · simpa using congrArg List.head? hpq
  · simpa only [List.getLast?_map,
      ArrowWalk.vertices_getLast? (Q := fun a b : WallComplement W => a ⟶ b) p,
      ArrowWalk.vertices_getLast? (Q := fun a b : WallComplement W' => a ⟶ b) q,
      Option.map_some, Option.some.injEq] using congrArg List.getLast? hpq

/-- Two admissible polygonal paths with the same ambient vertex list have the same wall path
product, since an admissible segment is determined by its endpoints. -/
theorem wallPathProduct_eq_of_map_vertices_eq {x₁ y₁ x₂ y₂ : WallComplement W}
    (p : AdmissiblePLPath x₁ y₁) (q : AdmissiblePLPath x₂ y₂)
    (hpq : p.vertices.map WallComplement.val = q.vertices.map WallComplement.val) :
    p.wallPathProduct ν label hcomm = q.wallPathProduct ν label hcomm := by
  have hv : p.vertices = q.vertices :=
    (List.map_injective_iff.mpr fun _ _ => WallComplement.ext) hpq
  obtain rfl : x₁ = x₂ := Option.some_injective _ <| by
    rw [← p.vertices_head?, ← q.vertices_head?, hv]
  obtain rfl : y₁ = y₂ := Option.some_injective _ <| by
    rw [← ArrowWalk.vertices_getLast? (Q := fun a b : WallComplement W => a ⟶ b) p,
      ← ArrowWalk.vertices_getLast? (Q := fun a b : WallComplement W => a ⟶ b) q]
    exact congrArg List.getLast? hv
  rw [ArrowWalk.vertices_injective (Q := fun a b : WallComplement W => a ⟶ b) hv]

/-- Along an equality of wall families, an admissible polygonal path transports to one with the
same endpoints and vertices in the ambient space and the same wall path product. -/
theorem exists_wallPathProduct_eq_of_walls_eq {W₁ W₂ : ι → Set V} (hW : W₁ = W₂)
    (hcomm₁ : ∀ i j, affineSpan ℝ (W₁ i) = affineSpan ℝ (W₁ j) → Commute (label i) (label j))
    {x y : WallComplement W₁} (p : AdmissiblePLPath x y) :
    ∃ (x' y' : WallComplement W₂) (p' : AdmissiblePLPath x' y')
      (hcomm₂ : ∀ i j, affineSpan ℝ (W₂ i) = affineSpan ℝ (W₂ j) → Commute (label i) (label j)),
      x'.val = x.val ∧ y'.val = y.val ∧
      p'.vertices.map WallComplement.val = p.vertices.map WallComplement.val ∧
      p'.wallPathProduct ν label hcomm₂ = p.wallPathProduct ν label hcomm₁ := by
  subst hW
  exact ⟨x, y, p, hcomm₁, rfl, rfl, rfl, rfl⟩

end Quiver.Path

namespace TauCeti.AdmissiblePLPath

open Metric

variable {V ι G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι] [Group G]
  {W : ι → Set V} {ν : ι → V →ₗ[ℝ] ℝ} {label : ι → G}
  {hcomm : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (label i) (label j)}

/-- If the segment between two off-wall points lies in an open set missing all walls with
nonidentity labels, the points admit an admissible polygonal path with identity transport. -/
theorem exists_wallPathProduct_eq_one_of_segment_subset
    (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    {U : Set V} (hU : IsOpen U) (havoid : ∀ a ∈ U, ∀ i, label i ≠ 1 → a ∉ W i)
    {x y : WallComplement W} (hseg : segment ℝ x.val y.val ⊆ U) :
    ∃ p : AdmissiblePLPath x y, p.wallPathProduct ν label hcomm = 1 := by
  obtain ⟨ε, hε, hthick⟩ := (isCompact_segment ℝ x.val y.val).exists_thickening_subset_open hU hseg
  have hsub := self_subset_thickening hε (segment ℝ x.val y.val)
  obtain ⟨p, -, hp⟩ := exists_length_eq_two_vertices_mem_of_isOpen hpoly hdim isOpen_thickening
    (hsub (left_mem_segment ℝ x.val y.val)) (hsub (right_mem_segment ℝ x.val y.val))
  exact ⟨p, p.wallPathProduct_eq_one_of_vertices_mem ν label hcomm
    ((convex_segment (𝕜 := ℝ) x.val y.val).thickening ε) (fun a ha => havoid a (hthick ha)) hp⟩

end TauCeti.AdmissiblePLPath
