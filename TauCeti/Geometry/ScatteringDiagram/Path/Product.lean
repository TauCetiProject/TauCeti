/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Antigravity (Gemini 4 Carbon)
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Events
public import TauCeti.Data.Finset.NoncommProd
public import Mathlib.Combinatorics.Quiver.Path.Weight
import TauCeti.Data.Finset.Sort

/-!
# Path products for indexed wall families

Labels of walls with the same affine span are assumed to commute. At each
crossing time the signed labels therefore have an unordered product, including
all coincident indexed walls. Multiplying these event products in reverse time
order gives the segment transport; concatenating segments gives polygonal
transport. The first crossing is rightmost and a positive normal velocity gives
the inverse label. Reversal inverts transport, subdivision and affine coordinate
transport preserve it, group homomorphisms preserve it, and it lies in every
subgroup containing the labels.

This evaluates `WallComplement.signedCrossingEvent` using Mathlib's
`Finset.noncommProd`, rather than choosing an enumeration of simultaneous walls.
Pointwise multiplication of locally commuting label families uses
`Finset.noncommProd_mul_distrib`. No commutation is required between events at
different times. Polygonal transport uses Mathlib's `Quiver.Path.weight` in the
opposite group to reverse multiplication order.

## Attribution

Adapted from `Mei/Geometry/Convex/Polyhedron/Path/Product.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), at
`9cf969cdee9748087aae45dbf4888a130890655c` (Apache 2.0), with path subdivision
and affine transport invariance added here.
Original author credit is retained.
-/

public section

noncomputable section

open Set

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
    (fun i => if 0 < ν i (y.val - x.val) then -1 else 1)).forall₂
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
        (fun i => label i ^ (if 0 < ν i (y.val - x.val) then -1 else 1 : ℤ))
        (crossingWalls_zpow_pairwise label hcomm e t
          (fun i => if 0 < ν i (y.val - x.val) then -1 else 1)) := by
  rw [crossingEventProduct_eq_noncommProd ν label hcomm e t
    (signedCrossingEvent_pairwise ν label hcomm e t)]
  symm
  refine Finset.noncommProd_bij _ _ _ _
    (fun i _ => (i, if 0 < ν i (y.val - x.val) then -1 else 1)) ?_ ?_ ?_ ?_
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

/-- Reversing a segment inverts segment transport, including simultaneous crossings. -/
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

/-- Continuous affine coordinate transport together with a wall-index equivalence `r : ι ≃ ι'`
preserves each simultaneous crossing-event product under pushed-forward coorientations and
reindexed labels. -/
theorem crossingEventProduct_mapReindex {U ι' : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [Finite ι'] {W' : ι' → Set U} (a : x ⟶ y) (e : V ≃ᴬ[ℝ] U) (r : ι ≃ ι')
    (hW : ∀ i, W' (r i) = e '' W i)
    {hcomm' : ∀ i' j', affineSpan ℝ (W' i') = affineSpan ℝ (W' j') →
      Commute ((label ∘ r.symm) i') ((label ∘ r.symm) j')}
    (b : x.mapReindex e r hW ⟶ y.mapReindex e r hW) (t : ℝ) :
    crossingEventProduct (fun i' => (ν (r.symm i')).comp e.toAffineEquiv.linear.symm.toLinearMap)
        (label ∘ r.symm) hcomm' b t =
      crossingEventProduct ν label hcomm a t := by
  let S := signedCrossingEvent ν x y t
  let f : ι' × ℤ → G := fun c => (label ∘ r.symm) c.1 ^ c.2
  let emb := (Equiv.prodCongr r (Equiv.refl ℤ)).toEmbedding
  have hc' : (S.map emb : Set (ι' × ℤ)).Pairwise (fun c d => Commute (f c) (f d)) := by
    rw [← signedCrossingEvent_mapReindex ν x y e r hW t]
    exact signedCrossingEvent_pairwise _ (label ∘ r.symm) hcomm' b t
  calc
    _ = (S.map emb).noncommProd f hc' :=
      Finset.noncommProd_congr (signedCrossingEvent_mapReindex ν x y e r hW t) (fun _ _ => rfl) _
    _ = S.noncommProd (fun c => f (emb c)) _ :=
      Finset.noncommProd_map S emb f hc'
    _ = _ := by
      refine Finset.noncommProd_congr rfl (fun c _ => ?_) _
      simp [f, emb]

/-- Continuous affine coordinate transport together with a wall-index equivalence `r : ι ≃ ι'`
preserves segment transport under pushed-forward coorientations and reindexed labels. -/
theorem segmentPathProduct_mapReindex {U ι' : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [Finite ι'] {W' : ι' → Set U} (a : x ⟶ y) (e : V ≃ᴬ[ℝ] U) (r : ι ≃ ι')
    (hW : ∀ i, W' (r i) = e '' W i)
    {hcomm' : ∀ i' j', affineSpan ℝ (W' i') = affineSpan ℝ (W' j') →
      Commute ((label ∘ r.symm) i') ((label ∘ r.symm) j')}
    (b : x.mapReindex e r hW ⟶ y.mapReindex e r hW) :
    segmentPathProduct (fun i' => (ν (r.symm i')).comp e.toAffineEquiv.linear.symm.toLinearMap)
        (label ∘ r.symm) hcomm' b =
      segmentPathProduct ν label hcomm a := by
  rw [segmentPathProduct_def, segmentPathProduct_def, orderedCrossingTimes_mapReindex a e r hW b,
    funext (crossingEventProduct_mapReindex ν label hcomm a e r hW b)]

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
        label j ^ (if 0 < ν j (y.val - x.val) then -1 else 1 : ℤ) else 1 := by
  classical
  have hevent (t : ℝ) :
      crossingEventProduct ν label (fun _ _ _ => Commute.all _ _) e t =
        ∏ j, if (j, t) ∈ crossings x y then
          label j ^ (if 0 < ν j (y.val - x.val) then -1 else 1 : ℤ) else 1 := by
    rw [crossingEventProduct_eq_crossingWalls ν label _ e t, Finset.noncommProd_eq_prod]
    have hs : crossingWalls x y t = Finset.univ.filter (fun j => (j, t) ∈ crossings x y) := by
      ext j
      simp
    simpa only [hs] using Finset.prod_filter (s := Finset.univ)
      (fun j => (j, t) ∈ crossings x y)
      (fun j => label j ^ (if 0 < ν j (y.val - x.val) then -1 else 1 : ℤ))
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
  let e : x ⟶ x := ⟨AdmissibleSegment.refl x (by
    intro hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp (singularSupport_subset_iUnion W hclosed hs)
    exact x.notMem i hi)⟩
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

/-- Enumerate each simultaneous signed event in any finite-set order and multiply
the events in reverse traversal order to compute polygonal transport. Commutation
within each event makes the chosen finite-set enumeration immaterial. -/
theorem wallPathProduct_eq_prod_signedCrossingEvents (p : AdmissiblePLPath x y) :
    p.wallPathProduct ν label hcomm =
      ((p.signedCrossingEvents ν).reverse.map
        (fun S => (S.toList.map (fun a => label a.1 ^ a.2)).prod)).prod := by
  classical
  have he {u v : WallComplement W} (e : u ⟶ v) :
      segmentPathProduct ν label hcomm e =
        ((segmentCrossingEvents ν e).reverse.map
          (fun S => (S.toList.map (fun a => label a.1 ^ a.2)).prod)).prod := by
    simp only [segmentPathProduct_def, segmentCrossingEvents_def, List.map_reverse,
      List.map_map]
    congr 2
    apply List.map_congr_left
    intro t _
    exact crossingEventProduct_eq_prod ν label hcomm e t _
      (Finset.nodup_toList _) (fun _ => Finset.mem_toList)
  induction p with
  | nil => simp
  | cons p e ih =>
    simp only [wallPathProduct_cons, signedCrossingEvents_cons, List.reverse_append,
      List.map_append, List.prod_append, ih, he]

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

/-- Subdividing an admissible polygonal path by allowed interior vertices preserves its
wall-crossing product. -/
theorem IsSubdivision.wallPathProduct_eq {p q : AdmissiblePLPath x y} (h : IsSubdivision p q) :
    p.wallPathProduct ν label hcomm = q.wallPathProduct ν label hcomm :=
  wallPathProduct_eq_of_signedCrossingEvents_eq ν label hcomm p q (h.signedCrossingEvents_eq ν)

end Quiver.Path

namespace TauCeti

/-- Coplanar commutation pulls back along an affine map `f : P →ᵃ[k] Q` and a reindexing
`r : ι → ι'` matching wall sets (`W' (r i) = f '' W i`) and labels (`label' (r i) = label i`). -/
theorem commute_of_affineSpan_eq_of_image {k V₁ V₂ P Q ι ι' G : Type*} [Ring k]
    [AddCommGroup V₁] [Module k V₁] [AddTorsor V₁ P]
    [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ Q] [Mul G]
    {W : ι → Set P} {W' : ι' → Set Q} {label : ι → G} {label' : ι' → G}
    {f : P →ᵃ[k] Q} {r : ι → ι'} (hW : ∀ i, W' (r i) = f '' W i)
    (hlabel : ∀ i, label' (r i) = label i)
    (hcomm' : ∀ i' j', affineSpan k (W' i') = affineSpan k (W' j') →
      Commute (label' i') (label' j'))
    (i j : ι) (hij : affineSpan k (W i) = affineSpan k (W j)) :
    Commute (label i) (label j) := by
  rw [← hlabel i, ← hlabel j]
  refine hcomm' (r i) (r j) ?_
  rw [hW i, hW j, ← AffineSubspace.map_span f, ← AffineSubspace.map_span f, hij]

end TauCeti

namespace Quiver.Path

open TauCeti WallComplement

variable {V ι G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
  [Group G] {W : ι → Set V} (ν : ι → V →ₗ[ℝ] ℝ) (label : ι → G) {x y : WallComplement W}

/-- Transporting an admissible polygonal path along a continuous affine equivalence `e` and a
wall-index equivalence `r : ι ≃ ι'` preserves its wall-crossing product under pushed-forward
coorientations and reindexed labels. -/
@[simp]
theorem wallPathProduct_affineMapReindex {U ι' : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [Finite ι'] {W' : ι' → Set U} (p : AdmissiblePLPath x y) (e : V ≃ᴬ[ℝ] U) (r : ι ≃ ι')
    (hW : ∀ i, W' (r i) = e '' W i)
    (hcomm' : ∀ i' j', affineSpan ℝ (W' i') = affineSpan ℝ (W' j') →
      Commute ((label ∘ r.symm) i') ((label ∘ r.symm) j')) :
    (p.affineMapReindex e r hW).wallPathProduct
        (fun i' => (ν (r.symm i')).comp e.toAffineEquiv.linear.symm.toLinearMap)
        (label ∘ r.symm) hcomm' =
      p.wallPathProduct ν label
        (commute_of_affineSpan_eq_of_image (f := e.toAffineMap) hW
          (fun i => congrArg label (r.symm_apply_apply i)) hcomm') := by
  induction p with
  | nil => simp
  | cons p a ih =>
    dsimp only [affineMapReindex]
    rw [Prefunctor.mapPath_cons, wallPathProduct_cons, wallPathProduct_cons, ← ih,
      segmentPathProduct_mapReindex]

/-- Transporting an admissible polygonal path along a continuous affine equivalence preserves
its wall-crossing product under pushed-forward coorientations. -/
@[simp]
theorem wallPathProduct_affineMap {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (p : AdmissiblePLPath x y) (e : V ≃ᴬ[ℝ] U)
    (hcomm' : ∀ i j, affineSpan ℝ (e '' W i) = affineSpan ℝ (e '' W j) →
      Commute (label i) (label j)) :
    (p.affineMap e).wallPathProduct
        (fun i => (ν i).comp e.toAffineEquiv.linear.symm.toLinearMap) label hcomm' =
      p.wallPathProduct ν label
        (commute_of_affineSpan_eq_of_image (f := e.toAffineMap) (r := id)
          (fun _ => rfl) (fun _ => rfl) hcomm') := by
  rw [← affineMapReindex_refl]
  exact wallPathProduct_affineMapReindex (W' := fun i => e '' W i)
    ν label p e (Equiv.refl ι) (fun _ => rfl) hcomm'

end Quiver.Path
