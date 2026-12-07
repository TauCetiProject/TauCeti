/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
import Mathlib.Data.Set.Card
import TauCeti.LinearAlgebra.AffineSpace.Basis

/-!
# The barycentric coordinates of a spanning simplex

The vertices of a simplex whose affine span is the whole space form an affine basis
(`Affine.Simplex.affineBasis`), and the barycentric coordinates of a point relative to the simplex
are its coordinates `(s.affineBasis hs).coord i` relative to that basis: affine functions on the
whole space with `λᵢ(vⱼ) = δᵢⱼ` and `∑ᵢ λᵢ = 1`.

The coordinates of an affine combination of the vertices are its weights
(`Affine.Simplex.coord_affineBasis_affineCombination`), the affine span of a face is cut out by
the vanishing of the coordinates at the vertices outside the face
(`Affine.Simplex.mem_affineSpan_face_iff`, `Affine.Simplex.mem_affineSpan_faceOpposite_iff`),
the closed and open simplex and closed facets are characterized by coordinate signs
(`Affine.Simplex.mem_closedInterior_iff_forall_coord_nonneg`,
`Affine.Simplex.mem_interior_iff_forall_coord_pos`,
`Affine.Simplex.mem_closedInterior_faceOpposite_iff`),
`Affine.Simplex.coord_affineBasis_points_self` and `Affine.Simplex.coord_affineBasis_points_of_ne`
evaluate barycentric coordinates at vertices, `Affine.Simplex.coord_faceOppositeCentroid_eq`,
`Affine.Simplex.coord_faceOppositeCentroid_pos`, and
`Affine.Simplex.faceOppositeCentroid_mem_closedInterior_faceOpposite` treat the facet centroid, and
`Affine.Simplex.exists_range_faceOpposite_points_eq_of_subset`,
`Affine.Simplex.coord_eq_mul_coord_of_range_faceOpposite_eq`,
`Affine.Simplex.coord_points_ne_zero_of_range_faceOpposite_eq`,
`Affine.Simplex.coord_eq_zero_iff_of_range_faceOpposite_eq`,
`Affine.Simplex.coord_eq_coord_of_range_faceOpposite_eq`, and
`Affine.Simplex.coord_pos_of_range_faceOpposite_eq` relate barycentric coordinates across a
common facet of two simplices.
-/

public section

open Finset

namespace Affine.Simplex

variable {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P] {n : ℕ}
  (s : Simplex k P n) (hs : affineSpan k (Set.range s.points) = ⊤)

/-- The vertices of a simplex spanning its affine space, as an affine basis. The coordinates
relative to this basis are the barycentric coordinates relative to the simplex. -/
def affineBasis : AffineBasis (Fin (n + 1)) k P :=
  ⟨s.points, s.independent, hs⟩

@[simp]
theorem coe_affineBasis : ⇑(s.affineBasis hs) = s.points :=
  (rfl)

/-- The `i`-th barycentric coordinate at the `i`-th vertex is `1`. -/
@[simp]
theorem coord_affineBasis_points_self (i : Fin (n + 1)) :
    (s.affineBasis hs).coord i (s.points i) = 1 := by
  rw [← s.coe_affineBasis hs]
  exact (s.affineBasis hs).coord_apply_eq i

/-- The `i`-th barycentric coordinate at a distinct vertex `j ≠ i` is `0`. -/
@[simp]
theorem coord_affineBasis_points_of_ne {i j : Fin (n + 1)} (hij : i ≠ j) :
    (s.affineBasis hs).coord i (s.points j) = 0 := by
  rw [← s.coe_affineBasis hs]
  exact (s.affineBasis hs).coord_apply_ne hij

/-- The barycentric coordinates of an affine combination of the vertices are its weights. -/
theorem coord_affineBasis_affineCombination {w : Fin (n + 1) → k} (hw : ∑ i, w i = 1)
    (i : Fin (n + 1)) : (s.affineBasis hs).coord i (univ.affineCombination k s.points w) = w i := by
  simpa using (s.affineBasis hs).coord_apply_combination_of_mem (mem_univ i) hw

/-- A point lies in the affine span of a face iff its barycentric coordinates at the vertices
outside the face vanish. -/
theorem mem_affineSpan_face_iff [Nontrivial k] {fs : Finset (Fin (n + 1))} {m : ℕ}
    (h : #fs = m + 1) {x : P} :
    x ∈ affineSpan k (Set.range (s.face h).points) ↔
      ∀ i ∉ fs, (s.affineBasis hs).coord i x = 0 := by
  rw [range_face_points, ← s.coe_affineBasis hs, AffineBasis.mem_affineSpan_image_iff]
  simp

/-- A point lies in the affine span of the facet opposite the vertex `vᵢ` iff its `i`-th
barycentric coordinate vanishes. -/
theorem mem_affineSpan_faceOpposite_iff [Nontrivial k] [NeZero n] (i : Fin (n + 1)) {x : P} :
    x ∈ affineSpan k (Set.range (s.faceOpposite i).points) ↔
      (s.affineBasis hs).coord i x = 0 := by
  rw [range_faceOpposite_points, ← s.coe_affineBasis hs, AffineBasis.mem_affineSpan_image_iff]
  simp

/-- A point lies in the closed simplex iff all its barycentric coordinates are nonnegative. -/
theorem mem_closedInterior_iff_forall_coord_nonneg [PartialOrder k] [IsOrderedAddMonoid k]
    {x : P} :
    x ∈ s.closedInterior ↔ ∀ i, 0 ≤ (s.affineBasis hs).coord i x := by
  have hsum := (s.affineBasis hs).sum_coord_apply_eq_one x
  conv_lhs => rw [← (s.affineBasis hs).affineCombination_coord_eq_self x, s.coe_affineBasis hs]
  rw [s.affineCombination_mem_closedInterior_iff hsum]
  refine ⟨fun h i => (h i).1, fun h i => ⟨h i, ?_⟩⟩
  exact (single_le_sum (fun j _ => h j) (mem_univ i)).trans_eq hsum

/-- A point lies in the open simplex of positive dimension iff all its barycentric coordinates are
positive. -/
theorem mem_interior_iff_forall_coord_pos [PartialOrder k] [IsOrderedAddMonoid k] [NeZero n]
    {x : P} :
    x ∈ s.interior ↔ ∀ i, 0 < (s.affineBasis hs).coord i x := by
  have hsum := (s.affineBasis hs).sum_coord_apply_eq_one x
  conv_lhs => rw [← (s.affineBasis hs).affineCombination_coord_eq_self x, s.coe_affineBasis hs]
  rw [s.affineCombination_mem_interior_iff hsum]
  refine ⟨fun h i => (h i).1, fun h i => ⟨h i, ?_⟩⟩
  obtain ⟨j, -, hji⟩ := (univ : Finset (Fin (n + 1))).exists_mem_ne
    (by simpa using NeZero.pos n) i
  exact (single_lt_sum (f := fun t => (s.affineBasis hs).coord t x)
    hji (mem_univ i) (mem_univ j) (h j) fun t _ _ => (h t).le).trans_eq hsum

/-- A point lies in the closed facet opposite vertex `r` iff its `r`-th barycentric coordinate
vanishes and all other coordinates are nonnegative. -/
theorem mem_closedInterior_faceOpposite_iff [PartialOrder k] [IsOrderedAddMonoid k] [NeZero n]
    (r : Fin (n + 1)) {x : P} :
    x ∈ (s.faceOpposite r).closedInterior ↔
      (s.affineBasis hs).coord r x = 0 ∧ ∀ i ≠ r, 0 ≤ (s.affineBasis hs).coord i x := by
  have hsum := (s.affineBasis hs).sum_coord_apply_eq_one x
  conv_lhs =>
    rw [← (s.affineBasis hs).affineCombination_coord_eq_self x, s.coe_affineBasis hs,
      Simplex.faceOpposite]
  rw [s.affineCombination_mem_closedInterior_face_iff_nonneg _ hsum]
  simp [and_comm]

end Affine.Simplex

namespace Affine.Simplex

/-- The barycentric coordinates of the centroid of the facet opposite vertex `r` are `0` at `r` and
`n⁻¹` at all other vertices. -/
@[simp]
theorem coord_faceOppositeCentroid_eq {k V P : Type*} [DivisionRing k] [CharZero k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] {n : ℕ} [NeZero n] (s : Simplex k P n)
    (hs : affineSpan k (Set.range s.points) = ⊤) (r i : Fin (n + 1)) :
    (s.affineBasis hs).coord i (s.faceOppositeCentroid r) = if i = r then 0 else (n : k)⁻¹ := by
  rw [s.faceOppositeCentroid_eq_affineCombination, ← s.coe_affineBasis hs]
  have hsum : ∑ _ ∈ ({r}ᶜ : Finset (Fin (n + 1))), (n : k)⁻¹ = 1 := by
    simp [card_compl, NeZero.ne n]
  by_cases hi : i = r
  · subst hi
    simp only [↓reduceIte]
    exact (s.affineBasis hs).coord_apply_combination_of_notMem (by simp) hsum
  · simp only [hi, ↓reduceIte]
    exact (s.affineBasis hs).coord_apply_combination_of_mem (by simp [hi]) hsum

/-- The barycentric coordinates of the facet centroid away from the opposite vertex `r` are
positive. -/
theorem coord_faceOppositeCentroid_pos {k V P : Type*} [DivisionRing k] [LinearOrder k]
    [IsStrictOrderedRing k] [AddCommGroup V] [Module k V] [AddTorsor V P] {n : ℕ} [NeZero n]
    (s : Simplex k P n) (hs : affineSpan k (Set.range s.points) = ⊤) (r : Fin (n + 1))
    {i : Fin (n + 1)} (hir : i ≠ r) :
    0 < (s.affineBasis hs).coord i (s.faceOppositeCentroid r) := by
  simp only [s.coord_faceOppositeCentroid_eq, hir, ↓reduceIte]
  exact inv_pos.2 (Nat.cast_pos.2 (NeZero.pos n))

/-- The centroid of the facet opposite vertex `r` lies in the closed facet. -/
theorem faceOppositeCentroid_mem_closedInterior_faceOpposite {k V P : Type*} [DivisionRing k]
    [LinearOrder k] [IsStrictOrderedRing k] [AddCommGroup V] [Module k V] [AddTorsor V P]
    {n : ℕ} [NeZero n] (s : Simplex k P n) (r : Fin (n + 1)) :
    s.faceOppositeCentroid r ∈ (s.faceOpposite r).closedInterior := by
  rw [Simplex.faceOppositeCentroid, Simplex.centroid_eq_affineCombination,
    (s.faceOpposite r).affineCombination_mem_closedInterior_iff
      (Finset.sum_centroidWeights_eq_one_of_nonempty k Finset.univ Finset.univ_nonempty)]
  intro i
  rw [Finset.centroidWeights_apply]
  have hcard : (1 : k) ≤ ((Finset.univ : Finset (Fin ((n - 1) + 1))).card : k) := by
    exact_mod_cast Finset.univ_nonempty.card_pos
  exact ⟨inv_nonneg.2 (zero_le_one.trans hcard), inv_le_one_of_one_le₀ hcard⟩

/-- If all vertices of the facet opposite `r` of a simplex `s` are vertices of another simplex `t`,
then that facet is the facet opposite some vertex `r'` of `t`. -/
theorem exists_range_faceOpposite_points_eq_of_subset {k V P : Type*} [Ring k] [Nontrivial k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] {n : ℕ} [NeZero n]
    (s t : Simplex k P n) {r : Fin (n + 1)}
    (hsub : Set.range (s.faceOpposite r).points ⊆ Set.range t.points) :
    ∃ r' : Fin (n + 1),
      Set.range (t.faceOpposite r').points = Set.range (s.faceOpposite r).points := by
  let S : Set (Fin (n + 1)) := t.points ⁻¹' Set.range (s.faceOpposite r).points
  have hS_card : S.ncard = n := by
    rw [Set.ncard_preimage_of_injective_subset_range t.independent.injective hsub,
      range_faceOpposite_points, Set.ncard_image_of_injective _ s.independent.injective,
      Set.ncard_compl, Nat.card_fin, Set.ncard_singleton, add_tsub_cancel_right]
  have hSc_card : Sᶜ.ncard = 1 := by
    rw [Set.ncard_compl, Nat.card_fin, hS_card, add_tsub_cancel_left]
  obtain ⟨r', hr'⟩ := Set.ncard_eq_one.1 hSc_card
  refine ⟨r', ?_⟩
  rw [range_faceOpposite_points, ← hr', compl_compl]
  exact Set.image_preimage_eq_of_subset hsub

/-- When two spanning `n`-simplices share a facet, the `r`-th barycentric coordinate of `s` is a
scalar multiple of the `r'`-th barycentric coordinate of `t`. -/
theorem coord_eq_mul_coord_of_range_faceOpposite_eq {k V P : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] {n : ℕ} [NeZero n]
    {s t : Simplex k P n} (hs : affineSpan k (Set.range s.points) = ⊤)
    (ht : affineSpan k (Set.range t.points) = ⊤) {r r' : Fin (n + 1)}
    (heq : Set.range (t.faceOpposite r').points = Set.range (s.faceOpposite r).points) (z : P) :
    (s.affineBasis hs).coord r z =
      (s.affineBasis hs).coord r (t.points r') * (t.affineBasis ht).coord r' z := by
  nontriviality k
  have hmap : (s.affineBasis hs).coord r =
      (s.affineBasis hs).coord r (t.points r') • (t.affineBasis ht).coord r' := by
    refine AffineMap.ext_on ht fun p hp => ?_
    obtain ⟨u, rfl⟩ := hp
    by_cases hu : u = r'
    · subst hu
      simp
    · have hmem : t.points u ∈ Set.range (s.faceOpposite r).points := by
        rw [← heq, range_faceOpposite_points]
        exact ⟨u, hu, rfl⟩
      have h0 : (s.affineBasis hs).coord r (t.points u) = 0 :=
        (s.mem_affineSpan_faceOpposite_iff hs r).1 (subset_affineSpan k _ hmem)
      simp [h0, t.coord_affineBasis_points_of_ne ht (Ne.symm hu)]
  simpa [smul_eq_mul] using congrArg (fun f : P →ᵃ[k] k => f z) hmap

/-- When two spanning `n`-simplices share a facet, the opposite vertex `t.points r'` has nonzero
`r`-th barycentric coordinate in `s`. -/
theorem coord_points_ne_zero_of_range_faceOpposite_eq {k V P : Type*} [Ring k] [Nontrivial k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] {n : ℕ} [NeZero n]
    {s t : Simplex k P n} (hs : affineSpan k (Set.range s.points) = ⊤)
    (ht : affineSpan k (Set.range t.points) = ⊤) {r r' : Fin (n + 1)}
    (heq : Set.range (t.faceOpposite r').points = Set.range (s.faceOpposite r).points) :
    (s.affineBasis hs).coord r (t.points r') ≠ 0 := by
  intro h0
  have hmem : t.points r' ∈ affineSpan k (Set.range (s.faceOpposite r).points) :=
    (s.mem_affineSpan_faceOpposite_iff hs r).2 h0
  rw [← heq] at hmem
  have h1 := (t.mem_affineSpan_faceOpposite_iff ht r').1 hmem
  rw [t.coord_affineBasis_points_self ht r'] at h1
  exact one_ne_zero h1

/-- For two spanning `n`-simplices sharing a facet, the opposite barycentric coordinates vanish at
the exact same points. -/
theorem coord_eq_zero_iff_of_range_faceOpposite_eq {k V P : Type*} [Ring k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] {n : ℕ} [NeZero n]
    {s t : Simplex k P n} (hs : affineSpan k (Set.range s.points) = ⊤)
    (ht : affineSpan k (Set.range t.points) = ⊤) {r r' : Fin (n + 1)}
    (heq : Set.range (t.faceOpposite r').points = Set.range (s.faceOpposite r).points) (y : P) :
    (t.affineBasis ht).coord r' y = 0 ↔ (s.affineBasis hs).coord r y = 0 := by
  nontriviality k
  rw [← t.mem_affineSpan_faceOpposite_iff ht r', heq, s.mem_affineSpan_faceOpposite_iff hs r]

/-- For two spanning `n`-simplices sharing a facet, the barycentric coordinates of any point in the
affine span of that facet at matching facet vertices are equal. -/
theorem coord_eq_coord_of_range_faceOpposite_eq {k V P : Type*} [Ring k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] {n : ℕ} [NeZero n]
    {s t : Simplex k P n} (hs : affineSpan k (Set.range s.points) = ⊤)
    (ht : affineSpan k (Set.range t.points) = ⊤) {r r' u v : Fin (n + 1)}
    (heq : Set.range (t.faceOpposite r').points = Set.range (s.faceOpposite r).points)
    (huv : t.points u = s.points v) {y : P} (hyr : (s.affineBasis hs).coord r y = 0) :
    (t.affineBasis ht).coord u y = (s.affineBasis hs).coord v y := by
  nontriviality k
  have hy_span : y ∈ affineSpan k (Set.range (s.faceOpposite r).points) :=
    (s.mem_affineSpan_faceOpposite_iff hs r).2 hyr
  refine AffineMap.eqOn_affineSpan (s := Set.range (s.faceOpposite r).points) (fun x hx => ?_)
    hy_span
  rw [range_faceOpposite_points] at hx
  obtain ⟨w, hwr, rfl⟩ := hx
  have hw_t : s.points w ∈ Set.range (t.faceOpposite r').points := by
    rw [heq, range_faceOpposite_points]
    exact ⟨w, hwr, rfl⟩
  rw [range_faceOpposite_points] at hw_t
  obtain ⟨w', -, hw'⟩ := hw_t
  have h1 : (t.affineBasis ht).coord u (s.points w) = if u = w' then 1 else 0 := by
    rw [← hw']
    by_cases h : u = w' <;> simp [h]
  have h2 : (s.affineBasis hs).coord v (s.points w) = if v = w then 1 else 0 := by
    by_cases h : v = w <;> simp [h]
  rw [h1, h2]
  have hiff : u = w' ↔ v = w :=
    ⟨fun h => s.independent.injective (by rw [← huv, h, hw']),
      fun h => t.independent.injective (by rw [huv, h, hw'])⟩
  simp [hiff]

/-- If `y` lies in the open facet opposite `r` of `s` and `t` shares that facet opposite `r'`, then
all barycentric coordinates of `y` in `t` away from `r'` are positive. -/
theorem coord_pos_of_range_faceOpposite_eq {k V P : Type*} [Ring k] [LT k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] {n : ℕ} [NeZero n]
    {s t : Simplex k P n} (hs : affineSpan k (Set.range s.points) = ⊤)
    (ht : affineSpan k (Set.range t.points) = ⊤) {r r' : Fin (n + 1)}
    (heq : Set.range (t.faceOpposite r').points = Set.range (s.faceOpposite r).points)
    {y : P} (hyr : (s.affineBasis hs).coord r y = 0)
    (hypos : ∀ v ≠ r, 0 < (s.affineBasis hs).coord v y) {u : Fin (n + 1)} (hu : u ≠ r') :
    0 < (t.affineBasis ht).coord u y := by
  have hmem : t.points u ∈ Set.range (s.faceOpposite r).points := by
    rw [← heq, range_faceOpposite_points]
    exact ⟨u, hu, rfl⟩
  rw [range_faceOpposite_points] at hmem
  obtain ⟨v, hvr, hv⟩ := hmem
  rw [coord_eq_coord_of_range_faceOpposite_eq hs ht heq hv.symm hyr]
  exact hypos v (by simpa using hvr)

end Affine.Simplex
