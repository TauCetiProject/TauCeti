/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Glue
public import TauCeti.Combinatorics.TopologicalCombinatorics.Cells
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Convex.StdSimplex.Combination
import TauCeti.Data.Fin.Tuple.Spacing
import TauCeti.LinearAlgebra.AffineSpace.Combination

/-!
# The Kuhn cells triangulate the scaled simplex

The staircase cells `kuhnCells n N` are pairs of an integer base vector and a step order. This file
realizes them as simplices: `kuhnSimplex 𝕜 c` is the vertex set of the chain `c` with coordinates in
a linearly ordered field `𝕜`, for instance `ℝ`. The simplices of the cells and their faces form a
geometric simplicial complex `kuhnComplex 𝕜 n N`, which for `N > 0` triangulates the scaled simplex
`{x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = N}`.

The partial sums `x₀ + ⋯ + xⱼ` turn the scaled simplex into the order simplex
`0 ≤ z₀ ≤ ⋯ ≤ z_(n-1) ≤ N`, and the staircase simplices into those of the Freudenthal triangulation:
with `bⱼ = v₀ + ⋯ + vⱼ`, the simplex with base `v` and step order `σ` is cut out by the inequalities
`bⱼ ≤ zⱼ ≤ bⱼ + 1` and by the differences `zⱼ - bⱼ` decreasing weakly in the order `σ`.

## Main definitions

* `TauCeti.TopologicalCombinatorics.kuhnSimplex`: the vertex set of a staircase chain in `𝕜ⁿ⁺¹`.
* `TauCeti.TopologicalCombinatorics.kuhnComplex`: the Kuhn triangulation as a
  `Geometry.SimplicialComplex`.

## Main results

* `TauCeti.TopologicalCombinatorics.mem_convexHull_kuhnSimplex_iff`: the inequalities describing a
  staircase simplex.
* `TauCeti.TopologicalCombinatorics.convexHull_inter_convexHull_kuhnSimplex_subset`: two
  staircase simplices meet in the simplex on their common vertices.
* `TauCeti.TopologicalCombinatorics.exists_mem_kuhnCells_mem_convexHull`: every point of the scaled
  simplex lies in the simplex of a cell.
* `TauCeti.TopologicalCombinatorics.space_kuhnComplex`,
  `TauCeti.TopologicalCombinatorics.facets_kuhnComplex`,
  `TauCeti.TopologicalCombinatorics.vertices_kuhnComplex`: the Kuhn triangulation covers the scaled
  simplex, its facets are the simplices of the cells and its vertices are the grid points.
* `TauCeti.TopologicalCombinatorics.exists_eq_intCast_of_sum_smul_eq_of_subset_kuhnSimplex`,
  `TauCeti.TopologicalCombinatorics.intCast_comp_mem_vectorSpan_int_of_subset_kuhnSimplex`: the
  staircase simplices and their faces are unimodular for the lattice of integer vectors.
* `TauCeti.TopologicalCombinatorics.exists_mem_kuhnCells_subset_kuhnCellVertices_iff`: a set of grid
  points lies in a cell exactly when, for any two of its points, all partial sums of one exceed
  those of the other by `0` or `1`.
* `TauCeti.TopologicalCombinatorics.image_extend_mem_kuhnComplex_faces_iff`: the Kuhn triangulation
  restricts to the Kuhn triangulation of each face of the scaled simplex.

## Implementation notes

Let `x = ∑ t, w t • p t` be a point of a staircase simplex with vertices `p t`, and let `0 ≤ s < 1`.
If `w 0 + ⋯ + w (t - 1) ≤ s < w 0 + ⋯ + w t`, the partial sums of `p t` are the integer parts of
those of `x` shifted by `s`. So the vertices of positive weight depend on `x` alone, and are common
to all staircase simplices containing `x`.

The same argument, for vertices recorded as monotone tuples, proves injectivity of the realization
map of the edgewise subdivision of an ordered abstract simplicial complex, in
`TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Realization`. On one simplex that
subdivision is this triangulation too. Here it is described by the cells of `kuhnCells`, inside the
coordinate space and over any linearly ordered field.

## References

* H. Freudenthal, *Simplizialzerlegungen von beschränkter Flachheit*, Ann. of Math. 43 (1942),
  580–582.
* H. W. Kuhn, *Some combinatorial lemmas in topology*, IBM J. Res. Develop. 4 (1960), 518–524.
-/

public section

open Finset Geometry

namespace TauCeti.TopologicalCombinatorics

variable {n N : ℕ}

section Simplex

variable {𝕜 : Type*}

/-- The vertex set of the staircase chain `c`, with coordinates in `𝕜`: the simplex it spans is
`convexHull 𝕜 (kuhnSimplex 𝕜 c)`. -/
def kuhnSimplex (𝕜 : Type*) [IntCast 𝕜] [DecidableEq 𝕜]
    (c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) : Finset (Fin (n + 1) → 𝕜) :=
  (kuhnCellVertices c).image (Int.cast ∘ ·)

/-- The vertices of a staircase simplex are the integer vectors in the vertex set of the chain,
with coordinates in `𝕜`. -/
@[simp] theorem mem_kuhnSimplex [IntCast 𝕜] [DecidableEq 𝕜]
    {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} {x : Fin (n + 1) → 𝕜} :
    x ∈ kuhnSimplex 𝕜 c ↔ ∃ y ∈ kuhnCellVertices c, Int.cast ∘ y = x := by
  simp only [kuhnSimplex, mem_image]

/-- A staircase simplex is the range of the staircase vertices. -/
theorem coe_kuhnSimplex [IntCast 𝕜] [DecidableEq 𝕜]
    (c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :
    (kuhnSimplex 𝕜 c : Set (Fin (n + 1) → 𝕜)) =
      Set.range fun t ↦ Int.cast ∘ kuhnVertex c.1 c.2 t := by
  ext x
  simp

/-- An integer vector is a vertex of a staircase simplex exactly when the chain visits it. -/
@[simp high] theorem intCast_comp_mem_kuhnSimplex_iff [AddGroupWithOne 𝕜] [CharZero 𝕜]
    [DecidableEq 𝕜] {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} {y : Fin (n + 1) → ℤ} :
    (Int.cast ∘ y : Fin (n + 1) → 𝕜) ∈ kuhnSimplex 𝕜 c ↔ y ∈ kuhnCellVertices c := by
  rw [kuhnSimplex, (Int.cast_injective.comp_left).mem_finset_image]

/-- A staircase simplex in dimension `n` has `n + 1` vertices. -/
@[simp] theorem card_kuhnSimplex [AddGroupWithOne 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]
    (c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) : #(kuhnSimplex 𝕜 c) = n + 1 := by
  rw [kuhnSimplex, card_image_of_injective _ Int.cast_injective.comp_left, card_kuhnCellVertices]

/-- Different staircase chains have different simplices. -/
theorem kuhnSimplex_injective [AddGroupWithOne 𝕜] [CharZero 𝕜] [DecidableEq 𝕜] :
    Function.Injective (kuhnSimplex 𝕜 (n := n)) :=
  (image_injective Int.cast_injective.comp_left).comp (kuhnCellVertices_injective n)

/-- Two staircase simplices are equal exactly when their chains are. -/
@[simp] theorem kuhnSimplex_inj [AddGroupWithOne 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]
    {c d : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} :
    kuhnSimplex 𝕜 c = kuhnSimplex 𝕜 d ↔ c = d :=
  kuhnSimplex_injective.eq_iff

end Simplex

section AffineIndependent

variable {𝕜 : Type*} [Ring 𝕜]

/-- The prefix sums of a combination of staircase vertices, by the partial sums of its weights. -/
private lemma prefixSum_sum_smul_kuhnVertex (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
    (w : Fin (n + 1) → 𝕜) (j : Fin n) :
    prefixSum (j.val + 1) (∑ t, w t • (Int.cast ∘ kuhnVertex v σ t : Fin (n + 1) → 𝕜)) =
      (∑ t, w t) * (((prefixSum (j.val + 1) v : ℤ) : 𝕜) + 1) -
        ∑ t ∈ Iic (σ.symm j).castSucc, w t := by
  have h (t : Fin (n + 1)) : prefixSum (j.val + 1) (Int.cast ∘ kuhnVertex v σ t : _ → 𝕜) =
      ((prefixSum (j.val + 1) v : ℤ) : 𝕜) + 1 - if t ≤ (σ.symm j).castSucc then 1 else 0 := by
    rw [Function.comp_def, ← Int.cast_prefixSum, prefixSum_kuhnVertex]
    split_ifs with h1 h2 h2
    · exact absurd h2 h1.not_ge
    · simp
    · simp
    · exact absurd (not_lt.1 h1) h2
  simp only [prefixSum_sum, prefixSum_smul, h, smul_eq_mul, mul_sub, sum_sub_distrib, sum_mul,
    mul_ite, mul_one, mul_zero]
  rw [← sum_filter, filter_ge_eq_Iic]

/-- The coordinate sum of a combination of staircase vertices. -/
private lemma sum_sum_smul_kuhnVertex (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
    (w : Fin (n + 1) → 𝕜) :
    ∑ i, (∑ t, w t • (Int.cast ∘ kuhnVertex v σ t : Fin (n + 1) → 𝕜)) i =
      (∑ t, w t) * ∑ i, (v i : 𝕜) := by
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← mul_sum, ← Int.cast_sum, sum_kuhnVertex, Int.cast_sum]

/-- The vertices of a staircase chain are affinely independent. -/
theorem affineIndependent_intCast_comp_kuhnVertex (v : Fin (n + 1) → ℤ)
    (σ : Equiv.Perm (Fin n)) :
    AffineIndependent 𝕜 fun t ↦ (Int.cast ∘ kuhnVertex v σ t : Fin (n + 1) → 𝕜) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw h
  rw [weightedVSub_eq_linear_combination _ hw] at h
  refine congrFun (eq_zero_of_forall_sum_Iic_eq_zero (Fin.lastCases ?_ fun k ↦ ?_))
  · simpa [← Fin.top_eq_last] using hw
  · simpa [h, hw] using prefixSum_sum_smul_kuhnVertex v σ w (σ k)

/-- **The simplex of a staircase chain is unimodular**: if a combination of its vertices is an
integer vector and the sum of its weights is an integer, then all the weights are integers. -/
theorem exists_eq_intCast_of_sum_smul_kuhnVertex_eq (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
    {w : Fin (n + 1) → 𝕜} {m : ℤ} {z : Fin (n + 1) → ℤ} (hm : ∑ t, w t = m)
    (hz : ∑ t, w t • (Int.cast ∘ kuhnVertex v σ t : Fin (n + 1) → 𝕜) = Int.cast ∘ z)
    (t : Fin (n + 1)) : ∃ k : ℤ, w t = k := by
  -- The partial sums of the weights are integers, and each weight is the difference of two of them.
  have h (t : Fin (n + 1)) : ∃ k : ℤ, ∑ r ∈ Iic t, w r = k := by
    refine Fin.lastCases ⟨m, by rw [← hm, ← Fin.top_eq_last, Iic_top]⟩ (fun k ↦ ?_) t
    have := prefixSum_sum_smul_kuhnVertex v σ w (σ k)
    rw [hz, hm, Equiv.symm_apply_apply, Function.comp_def, ← Int.cast_prefixSum, eq_sub_iff_add_eq,
      ← eq_sub_iff_add_eq'] at this
    exact ⟨m * (prefixSum ((σ k).val + 1) v + 1) - prefixSum ((σ k).val + 1) z,
      by rw [this]; push_cast; rfl⟩
  obtain ⟨a, ha⟩ := h t
  rw [← sum_Iio_add_eq_sum_Iic] at ha
  induction t using Fin.cases with
  | zero => exact ⟨a, by simpa [show Iio (0 : Fin (n + 1)) = ∅ by ext; simp] using ha⟩
  | succ t =>
    obtain ⟨b, hb⟩ := h t.castSucc
    have hIio : Iio t.succ = Iic t.castSucc := by
      ext r
      simp [Fin.le_castSucc_iff]
    exact ⟨a - b, by rw [Int.cast_sub, ← ha, ← hb, hIio, add_sub_cancel_left]⟩

/-- **The simplices of the staircase chains and their faces are unimodular**: if a combination of
the points of a subset of a staircase simplex is an integer vector and the sum of its weights is an
integer, then all the weights are integers. -/
theorem exists_eq_intCast_of_sum_smul_eq_of_subset_kuhnSimplex [CharZero 𝕜] [DecidableEq 𝕜]
    {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} {s : Finset (Fin (n + 1) → 𝕜)}
    (hs : s ⊆ kuhnSimplex 𝕜 c) {w : (Fin (n + 1) → 𝕜) → 𝕜} {m : ℤ} {z : Fin (n + 1) → ℤ}
    (hm : ∑ x ∈ s, w x = m) (hz : ∑ x ∈ s, w x • x = Int.cast ∘ z) {x : Fin (n + 1) → 𝕜}
    (hx : x ∈ s) : ∃ k : ℤ, w x = k := by
  -- Extend the weights by zero to all the vertices of the chain.
  let p (t : Fin (n + 1)) : Fin (n + 1) → 𝕜 := Int.cast ∘ kuhnVertex c.1 c.2 t
  have hp : Function.Injective p :=
    Int.cast_injective.comp_left.comp (kuhnVertex_injective c.1 c.2)
  have himage : image p {t | p t ∈ s} = s := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨_, ht, h⟩ ↦ h ▸ ht, fun hx ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := mem_kuhnSimplex.1 (hs hx)
    obtain ⟨t, rfl⟩ := mem_kuhnCellVertices.1 hy
    exact ⟨t, hx, rfl⟩
  obtain ⟨t, -, rfl⟩ := mem_image.1 (himage.symm ▸ hx)
  simpa [p, hx] using exists_eq_intCast_of_sum_smul_kuhnVertex_eq c.1 c.2
    (w := fun t ↦ if p t ∈ s then w (p t) else 0) (m := m) (z := z)
    (by rw [← sum_filter, ← sum_image (f := w) hp.injOn, himage, hm])
    (by
      simp only [ite_smul, zero_smul]
      rw [← sum_filter]
      exact (sum_image (f := fun x ↦ w x • x) hp.injOn).symm.trans (by rw [himage, hz])) t

/-- An integer vector parallel to a face `s` of a staircase simplex is an integer combination of
differences of points of `s`. -/
theorem intCast_comp_mem_vectorSpan_int_of_subset_kuhnSimplex [CharZero 𝕜] [DecidableEq 𝕜]
    {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} {s : Finset (Fin (n + 1) → 𝕜)}
    (hs : s ⊆ kuhnSimplex 𝕜 c) {z : Fin (n + 1) → ℤ}
    (hz : (Int.cast ∘ z : Fin (n + 1) → 𝕜) ∈ vectorSpan 𝕜 (s : Set (Fin (n + 1) → 𝕜))) :
    (Int.cast ∘ z : Fin (n + 1) → 𝕜) ∈ vectorSpan ℤ (s : Set (Fin (n + 1) → 𝕜)) := by
  obtain ⟨w, hw, hwz⟩ := mem_vectorSpan_finset_iff.1 hz
  have hint (x) (hx : x ∈ s) : ∃ k : ℤ, w x = k :=
    exists_eq_intCast_of_sum_smul_eq_of_subset_kuhnSimplex hs (m := 0) (by simpa using hw) hwz hx
  choose! b hb using hint
  refine mem_vectorSpan_finset_iff.2 ⟨b, ?_, ?_⟩
  · exact_mod_cast (sum_congr rfl fun x hx ↦ (hb x hx).symm).trans hw
  · exact (sum_congr rfl fun x hx ↦ by rw [hb x hx, Int.cast_smul_eq_zsmul]).trans hwz

/-- The vertex set of a staircase simplex is affinely independent. -/
theorem affineIndependent_kuhnSimplex [DecidableEq 𝕜] (c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :
    AffineIndependent 𝕜 ((↑) : kuhnSimplex 𝕜 c → Fin (n + 1) → 𝕜) := by
  have h := (affineIndependent_intCast_comp_kuhnVertex (𝕜 := 𝕜) c.1 c.2).range
  rwa [← coe_kuhnSimplex] at h

end AffineIndependent

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- The points of a staircase simplex are the convex combinations of the staircase vertices. -/
private lemma mem_convexHull_kuhnSimplex {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)}
    {x : Fin (n + 1) → 𝕜} :
    x ∈ convexHull 𝕜 (kuhnSimplex 𝕜 c : Set (Fin (n + 1) → 𝕜)) ↔
      ∃ w : Fin (n + 1) → 𝕜, (∀ t, 0 ≤ w t) ∧ ∑ t, w t = 1 ∧
        ∑ t, w t • (Int.cast ∘ kuhnVertex c.1 c.2 t : Fin (n + 1) → 𝕜) = x := by
  constructor
  · rw [coe_kuhnSimplex, ← Set.image_univ, mem_convexHull_image_iff_exists_stdSimplex]
    rintro ⟨w, -, rfl⟩
    exact ⟨w.weights, w.nonneg, by simp, by simp [Finsupp.sum_fintype]⟩
  · rintro ⟨w, hw, hw1, h⟩
    exact mem_convexHull_of_exists_fintype w _ hw hw1 (fun t ↦ by simp) h

/-- **The inequalities of a staircase simplex.** A point lies in the simplex with base vector `v`
and step order `σ` exactly when it has the coordinate sum of `v`, its partial sums exceed those of
`v` by at most one, and these excesses decrease weakly in the order `σ` of the steps. -/
theorem mem_convexHull_kuhnSimplex_iff {v : Fin (n + 1) → ℤ} {σ : Equiv.Perm (Fin n)}
    {x : Fin (n + 1) → 𝕜} :
    x ∈ convexHull 𝕜 (kuhnSimplex 𝕜 (v, σ) : Set (Fin (n + 1) → 𝕜)) ↔
      ∑ i, x i = ∑ i, (v i : 𝕜) ∧
      (∀ j : Fin n, ((prefixSum (j.val + 1) v : ℤ) : 𝕜) ≤ prefixSum (j.val + 1) x ∧
        prefixSum (j.val + 1) x ≤ ((prefixSum (j.val + 1) v : ℤ) : 𝕜) + 1) ∧
      Antitone fun k : Fin n ↦
        prefixSum ((σ k).val + 1) x - ((prefixSum ((σ k).val + 1) v : ℤ) : 𝕜) := by
  rw [mem_convexHull_kuhnSimplex]
  constructor
  · rintro ⟨w, hw, hw1, rfl⟩
    simp only [prefixSum_sum_smul_kuhnVertex, sum_sum_smul_kuhnVertex, hw1, one_mul,
      Equiv.symm_apply_apply]
    refine ⟨trivial, fun j ↦ ⟨?_, ?_⟩, fun k l hkl ↦ ?_⟩
    · have := sum_le_univ_sum_of_nonneg (s := Iic (σ.symm j).castSucc) hw
      linarith
    · have := sum_nonneg (s := Iic (σ.symm j).castSucc) fun t _ ↦ hw t
      linarith
    · have := sum_le_sum_of_subset_of_nonneg
        (Iic_subset_Iic.2 (Fin.castSucc_le_castSucc_iff.2 hkl)) fun t _ _ ↦ hw t
      dsimp only
      linarith
  · rintro ⟨hsum, hb, hanti⟩
    -- the partial sums of the weights are the gaps `1 - (zⱼ - bⱼ)` in the order of the steps, for
    -- the partial sums `zⱼ` of `x` and `bⱼ` of `v`
    let s : Fin n → 𝕜 := fun k ↦
      1 - (prefixSum ((σ k).val + 1) x - ((prefixSum ((σ k).val + 1) v : ℤ) : 𝕜))
    refine ⟨tupleSpacings 0 1 s, (tupleSpacings_nonneg_iff 0 1 s).2
      ⟨fun k l hkl ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, zero_le_one⟩, by simp,
      eq_of_sum_eq_of_forall_prefixSum_eq ?_ fun j ↦ ?_⟩
    · exact sub_le_sub_left (hanti hkl) 1
    · linarith [(hb (σ k)).2]
    · linarith [(hb (σ k)).1]
    · rw [sum_sum_smul_kuhnVertex, hsum]
      simp
    · rw [prefixSum_sum_smul_kuhnVertex, sum_Iic_tupleSpacings]
      simp only [s, Equiv.apply_symm_apply, Fin.snoc_castSucc, sum_tupleSpacings]
      ring

/-- Reading a point of a staircase simplex off its partial sums: if `s` lies between the weights
before the vertex `t` and those up to `t`, then the prefix sums of that vertex are the integer parts
of the prefix sums of the point shifted by `s`. -/
private lemma prefixSum_kuhnVertex_le_and_lt {v : Fin (n + 1) → ℤ} {σ : Equiv.Perm (Fin n)}
    {w x : Fin (n + 1) → 𝕜} (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (hx : ∑ t, w t • (Int.cast ∘ kuhnVertex v σ t : Fin (n + 1) → 𝕜) = x)
    {t : Fin (n + 1)} {s : 𝕜} (hs : 0 ≤ s) (hl : ∑ r ∈ Iio t, w r ≤ s)
    (hu : s < ∑ r ∈ Iic t, w r) (j : Fin n) :
    ((prefixSum (j.val + 1) (kuhnVertex v σ t) : ℤ) : 𝕜) ≤ prefixSum (j.val + 1) x + s ∧
      prefixSum (j.val + 1) x + s < ((prefixSum (j.val + 1) (kuhnVertex v σ t) : ℤ) : 𝕜) + 1 := by
  have hle (u : Finset (Fin (n + 1))) : ∑ r ∈ u, w r ≤ 1 := hw1 ▸ sum_le_univ_sum_of_nonneg hw
  simp only [← hx, prefixSum_sum_smul_kuhnVertex, hw1, one_mul, prefixSum_kuhnVertex]
  split_ifs with h
  · have := sum_le_sum_of_subset_of_nonneg (s := Iic (σ.symm j).castSucc) (t := Iio t)
      (fun r hr ↦ mem_Iio.2 ((mem_Iic.1 hr).trans_lt h)) fun r _ _ ↦ hw r
    have := sum_nonneg (s := Iic (σ.symm j).castSucc) fun r _ ↦ hw r
    have := hle (Iic t)
    push_cast
    constructor <;> linarith
  · have := sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.2 (not_lt.1 h)) fun r _ _ ↦ hw r
    have := hle (Iic (σ.symm j).castSucc)
    push_cast
    constructor <;> linarith

/-- The only integer points of a staircase simplex are its vertices. -/
@[simp] theorem intCast_comp_mem_convexHull_kuhnSimplex_iff
    {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} {y : Fin (n + 1) → ℤ} :
    (Int.cast ∘ y : Fin (n + 1) → 𝕜) ∈ convexHull 𝕜 (kuhnSimplex 𝕜 c : Set (Fin (n + 1) → 𝕜)) ↔
      y ∈ kuhnCellVertices c := by
  refine ⟨fun h ↦ ?_, fun h ↦ subset_convexHull 𝕜 _ (intCast_comp_mem_kuhnSimplex_iff.2 h)⟩
  obtain ⟨w, hw, hw1, hx⟩ := mem_convexHull_kuhnSimplex.1 h
  obtain ⟨t, hl, hu⟩ := exists_sum_Iio_le_and_lt_sum_Iic (w := w) le_rfl (hw1 ▸ zero_lt_one)
  refine mem_kuhnCellVertices.2 ⟨t, eq_of_sum_eq_of_forall_prefixSum_eq ?_ fun j ↦ ?_⟩
  · rw [sum_kuhnVertex]
    simpa only [Function.comp_apply, ← Int.cast_sum, Int.cast_inj] using
      (mem_convexHull_kuhnSimplex_iff.1 h).1.symm
  · have h := prefixSum_kuhnVertex_le_and_lt hw hw1 hx le_rfl hl hu j
    simp only [add_zero, Function.comp_def, ← Int.cast_prefixSum] at h
    norm_cast at h
    omega

/-- **Two staircase simplices meet in the simplex on their common vertices**, even when the chains
leave the grid. The reverse inclusion holds by monotonicity of the convex hull. -/
theorem convexHull_inter_convexHull_kuhnSimplex_subset
    (c d : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :
    convexHull 𝕜 (kuhnSimplex 𝕜 c : Set (Fin (n + 1) → 𝕜)) ∩ convexHull 𝕜 (kuhnSimplex 𝕜 d) ⊆
      convexHull 𝕜 ((kuhnSimplex 𝕜 c : Set (Fin (n + 1) → 𝕜)) ∩ kuhnSimplex 𝕜 d) := by
  rintro x ⟨hc, hd⟩
  obtain ⟨w, hw, hw1, hx⟩ := mem_convexHull_kuhnSimplex.1 hc
  obtain ⟨w', hw', hw1', hx'⟩ := mem_convexHull_kuhnSimplex.1 hd
  -- every vertex of `c` of positive weight is a vertex of `d`
  have key (t : Fin (n + 1)) (ht : w t ≠ 0) : kuhnVertex c.1 c.2 t ∈ kuhnCellVertices d := by
    have hu : ∑ r ∈ Iio t, w r < ∑ r ∈ Iic t, w r := by
      rw [← sum_Iio_add_eq_sum_Iic]
      exact lt_add_of_pos_right _ ((hw t).lt_of_ne' ht)
    have hs : 0 ≤ ∑ r ∈ Iio t, w r := sum_nonneg fun r _ ↦ hw r
    obtain ⟨t', hl', hu'⟩ := exists_sum_Iio_le_and_lt_sum_Iic (w := w') hs
      (hw1' ▸ hu.trans_le (hw1 ▸ sum_le_univ_sum_of_nonneg hw))
    refine mem_kuhnCellVertices.2 ⟨t', eq_of_sum_eq_of_forall_prefixSum_eq ?_ fun j ↦ ?_⟩
    · simp only [sum_kuhnVertex]
      exact_mod_cast (mem_convexHull_kuhnSimplex_iff.1 hd).1.symm.trans
        (mem_convexHull_kuhnSimplex_iff.1 hc).1
    · have h := prefixSum_kuhnVertex_le_and_lt hw hw1 hx hs le_rfl hu j
      have h' := prefixSum_kuhnVertex_le_and_lt hw' hw1' hx' hs hl' hu' j
      have h1 := h.1.trans_lt h'.2
      have h2 := h'.1.trans_lt h.2
      norm_cast at h1 h2
      omega
  have hfin := (convex_convexHull 𝕜 ((kuhnSimplex 𝕜 c : Set (Fin (n + 1) → 𝕜)) ∩
    kuhnSimplex 𝕜 d)).finsum_mem hw (by rwa [finsum_eq_sum_of_fintype])
    (z := fun t ↦ Int.cast ∘ kuhnVertex c.1 c.2 t) fun t ht ↦ subset_convexHull 𝕜 _
      ⟨by simp, mem_coe.2 (intCast_comp_mem_kuhnSimplex_iff.2 (key t ht))⟩
  rwa [finsum_eq_sum_of_fintype, hx] at hfin

/-- **The Kuhn cells cover the scaled simplex.** The scale has to be positive: for `N = 0` and
`n ≥ 1` the simplex is a point and there are no cells. -/
theorem exists_mem_kuhnCells_mem_convexHull (hN : 0 < N) {x : Fin (n + 1) → 𝕜}
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = N) :
    ∃ c ∈ kuhnCells n N, x ∈ convexHull 𝕜 (kuhnSimplex 𝕜 c : Set (Fin (n + 1) → 𝕜)) := by
  let z : Fin n → 𝕜 := fun j ↦ prefixSum (j.val + 1) x
  have hz : Monotone z := fun i j hij ↦ monotone_prefixSum hx (Nat.succ_le_succ hij)
  have hz0 (j : Fin n) : 0 ≤ z j := by simpa using monotone_prefixSum hx (Nat.zero_le (j.val + 1))
  have hzN (j : Fin n) : z j ≤ N := by
    rw [← hsum, ← prefixSum_of_le le_rfl]
    exact monotone_prefixSum hx (by omega)
  -- the integer parts of the partial sums, except that the value `N` is rounded to `N - 1`
  let a : Fin n → ℕ := fun j ↦ Nat.findGreatest (fun m ↦ (m : 𝕜) ≤ z j) (N - 1)
  have ha : Monotone a := fun i j hij ↦ Nat.findGreatest_mono_left (fun m hm ↦ hm.trans (hz hij)) _
  have haN (j : Fin n) : a j < N := (Nat.findGreatest_le _).trans_lt (by omega)
  have hal (j : Fin n) : (a j : 𝕜) ≤ z j :=
    Nat.findGreatest_spec (P := fun m ↦ (m : 𝕜) ≤ z j) (Nat.zero_le _) (by simpa using hz0 j)
  have hau (j : Fin n) : z j ≤ a j + 1 := by
    obtain h | h := (Nat.le_sub_one_of_lt (haN j)).eq_or_lt
    · refine (hzN j).trans (le_of_eq ?_)
      rw [h]
      exact_mod_cast (Nat.sub_add_cancel hN).symm
    · exact_mod_cast (not_le.1 (Nat.findGreatest_is_greatest (P := fun m ↦ (m : 𝕜) ≤ z j)
        (Nat.lt_succ_self _) h)).le
  -- the steps in decreasing order of the fractional parts, ties in decreasing order of the index
  let u : Fin n → 𝕜 := fun j ↦ z j - a j
  let σ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort u)
  let v : Fin (n + 1) → ℤ := tupleSpacings 0 (N : ℤ) fun j ↦ a j
  have hv (j : Fin n) : prefixSum (j.val + 1) v = a j := by simp [v]
  refine ⟨(v, σ), mem_kuhnCells_iff_prefixSum.2 ⟨by simp [v], fun j ↦ ?_, fun i j hij ↦ ?_,
    fun i j hij h ↦ ?_⟩, mem_convexHull_kuhnSimplex_iff.2 ⟨?_, fun j ↦ ?_, fun k l hkl ↦ ?_⟩⟩
  · simpa [hv] using haN j
  · simpa [hv] using ha hij
  · simp only [hv, Nat.cast_inj] at h
    by_contra hle
    have hle : (Tuple.sort u).symm j ≤ (Tuple.sort u).symm i := by
      simpa [σ] using hle
    have huv : u j ≤ u i := by simpa using Tuple.monotone_sort u hle
    have huv' : u i ≤ u j := by simpa [u, h] using hz hij.le
    have := Tuple.isStable_sort u hle (by simpa using huv.antisymm huv')
    simp only [Equiv.apply_symm_apply] at this
    exact this.not_gt hij
  · rw [hsum, ← Int.cast_sum]
    simp [v]
  · simpa [hv] using ⟨hal j, hau j⟩
  · simpa [hv, σ, u, z] using Tuple.monotone_sort u (Fin.rev_le_rev.2 hkl)

/-- The partial sums of a later vertex of a staircase chain exceed those of an earlier vertex by `0`
or `1`. -/
private lemma sum_Iic_kuhnVertex_le_and_le {v : Fin (n + 1) → ℤ} {σ : Equiv.Perm (Fin n)}
    {a b : Fin (n + 1)} (hab : a ≤ b) (j : Fin (n + 1)) :
    ∑ i ∈ Iic j, kuhnVertex v σ a i ≤ ∑ i ∈ Iic j, kuhnVertex v σ b i ∧
      ∑ i ∈ Iic j, kuhnVertex v σ b i ≤ ∑ i ∈ Iic j, kuhnVertex v σ a i + 1 := by
  induction j using Fin.lastCases with
  | last => simp [← Fin.top_eq_last]
  | cast j =>
    rw [sum_Iic_kuhnVertex_castSucc, sum_Iic_kuhnVertex_castSucc]
    split_ifs with h h'
    · simp
    · exact absurd (h.trans_le hab) h'
    · simp
    · simp

/-- If integers all lie in `{a, a + 1}` and one of them is `a`, then the integer part of their
average is `a`. -/
private lemma floor_sum_div_card_eq {ι : Type*} {s : Finset ι} {f : ι → ℤ} {a : ℤ}
    (h : ∀ i ∈ s, a ≤ f i ∧ f i ≤ a + 1) {i : ι} (hi : i ∈ s) (hia : f i = a) :
    ⌊(∑ i ∈ s, (f i : ℚ)) / #s⌋ = a := by
  have hpos : (0 : ℚ) < #s := by exact_mod_cast card_pos.2 ⟨i, hi⟩
  rw [Int.floor_eq_iff, le_div_iff₀ hpos, div_lt_iff₀ hpos, mul_comm, mul_comm (_ + _),
    ← nsmul_eq_mul, ← nsmul_eq_mul, ← sum_const, ← sum_const]
  exact ⟨sum_le_sum fun j hj ↦ mod_cast (h j hj).1,
    sum_lt_sum (fun j hj ↦ mod_cast (h j hj).2) ⟨i, hi, by simp [hia]⟩⟩

/-- If the average of `s` lies in the simplex of a cell, then a point `y` of `s` whose partial sums
differ from those of every point of `s` as they do for two vertices of a chain is a vertex of that
cell. -/
private lemma mem_kuhnCellVertices_of_mem_convexHull_average
    {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} (hc : c ∈ kuhnCells n N)
    {s : Finset (Fin (n + 1) → ℤ)}
    (hx : (fun i ↦ (∑ y ∈ s, (y i : ℚ)) / #s) ∈ convexHull ℚ (kuhnSimplex ℚ c : Set (_ → ℚ)))
    {y : Fin (n + 1) → ℤ} (hyN : ∑ i, y i = N) (hy : y ∈ s) (hs : ∀ z ∈ s,
      (∀ j, ∑ i ∈ Iic j, y i ≤ ∑ i ∈ Iic j, z i ∧ ∑ i ∈ Iic j, z i ≤ ∑ i ∈ Iic j, y i + 1) ∨
      ∀ j, ∑ i ∈ Iic j, z i ≤ ∑ i ∈ Iic j, y i ∧ ∑ i ∈ Iic j, y i ≤ ∑ i ∈ Iic j, z i + 1) :
    y ∈ kuhnCellVertices c := by
  classical
  have hpos : (0 : ℚ) < #s := by exact_mod_cast card_pos.2 ⟨y, hy⟩
  obtain ⟨w, hw, hw1, hwx⟩ := mem_convexHull_kuhnSimplex.1 hx
  -- the points of `s` before `y` in the chain
  let A := {z ∈ s | ¬ ∀ j, ∑ i ∈ Iic j, y i ≤ ∑ i ∈ Iic j, z i}
  have hA : #A < #s := card_lt_card
    ⟨filter_subset _ _, fun h ↦ (mem_filter.1 (h hy)).2 fun _ ↦ le_rfl⟩
  obtain ⟨t, hl, hu⟩ := exists_sum_Iio_le_and_lt_sum_Iic (w := w) (s := (#A / #s : ℚ))
    (by positivity) (by rw [hw1, div_lt_one hpos]; exact_mod_cast hA)
  refine mem_kuhnCellVertices.2 ⟨t, eq_of_sum_eq_of_forall_prefixSum_eq ?_ fun j ↦ ?_⟩
  · rw [sum_kuhnVertex, hyN]
    exact (mem_kuhnCells.1 hc).2
  · have h := prefixSum_kuhnVertex_le_and_lt hw hw1 hwx (by positivity) hl hu j
    -- shifted by the weight of the earlier points, the average has the partial sums of `y` as
    -- integer parts
    have key (z) (hz : z ∈ s) : prefixSum (j.val + 1) y ≤
        prefixSum (j.val + 1) z + (if z ∈ A then 1 else 0) ∧
        prefixSum (j.val + 1) z + (if z ∈ A then 1 else 0) ≤ prefixSum (j.val + 1) y + 1 := by
      have hj (z : Fin (n + 1) → ℤ) : prefixSum (j.val + 1) z = ∑ i ∈ Iic j.castSucc, z i := by
        rw [← prefixSum_val_add_one_eq_sum_Iic, Fin.val_castSucc]
      simp only [hj, A, mem_filter, hz, true_and]
      by_cases hle : ∀ j, ∑ i ∈ Iic j, y i ≤ ∑ i ∈ Iic j, z i
      · have h1 := hle j.castSucc
        obtain h2 | h2 := hs z hz <;> have h2 := h2 j.castSucc <;> simp only [hle] <;> grind
      · obtain h2 | h2 := hs z hz
        · exact absurd (fun j ↦ (h2 j).1) hle
        · have h2 := h2 j.castSucc
          simp only [hle]
          grind
    have hsum : prefixSum (j.val + 1) (fun i ↦ (∑ y ∈ s, (y i : ℚ)) / #s) + #A / #s =
        (∑ z ∈ s, ((prefixSum (j.val + 1) z + if z ∈ A then 1 else 0 : ℤ) : ℚ)) / #s := by
      have hcard : ∑ z ∈ s, (if z ∈ A then 1 else 0 : ℚ) = #A := by
        rw [sum_ite_mem, inter_eq_right.2 (filter_subset _ _), sum_const, nsmul_one]
      push_cast
      rw [sum_add_distrib, hcard, add_div]
      simp only [prefixSum_def, ← sum_div]
      rw [sum_comm]
    rw [hsum, ← Int.floor_eq_iff, floor_sum_div_card_eq key hy (by simp [A])] at h
    exact h.symm

/-- **Faces of cells by partial sums.** At a positive scale, a set of grid points lies in the vertex
set of a cell exactly when, for any two of its points, all partial sums of one of them exceed those
of the other by `0` or `1`. -/
theorem exists_mem_kuhnCells_subset_kuhnCellVertices_iff (hN : 0 < N)
    {s : Finset (Fin (n + 1) → ℤ)} :
    (∃ c ∈ kuhnCells n N, s ⊆ kuhnCellVertices c) ↔ s ⊆ simplexGrid n N ∧ ∀ x ∈ s, ∀ y ∈ s,
      (∀ j, ∑ i ∈ Iic j, x i ≤ ∑ i ∈ Iic j, y i ∧ ∑ i ∈ Iic j, y i ≤ ∑ i ∈ Iic j, x i + 1) ∨
      ∀ j, ∑ i ∈ Iic j, y i ≤ ∑ i ∈ Iic j, x i ∧ ∑ i ∈ Iic j, x i ≤ ∑ i ∈ Iic j, y i + 1 := by
  constructor
  · rintro ⟨⟨v, σ⟩, hc, hsc⟩
    refine ⟨hsc.trans (mem_kuhnCells_iff_kuhnCellVertices_subset.1 hc), fun x hx y hy ↦ ?_⟩
    obtain ⟨a, rfl⟩ := mem_kuhnCellVertices.1 (hsc hx)
    obtain ⟨b, rfl⟩ := mem_kuhnCellVertices.1 (hsc hy)
    exact (le_total a b).imp sum_Iic_kuhnVertex_le_and_le sum_Iic_kuhnVertex_le_and_le
  · rintro ⟨hgrid, hs⟩
    obtain rfl | hne := s.eq_empty_or_nonempty
    · obtain ⟨c, hc, -⟩ := exists_mem_kuhnCells_mem_convexHull (𝕜 := ℚ) (n := n) hN
        (x := Pi.single 0 (N : ℚ)) (fun i ↦ by simp [Pi.single_apply]; split_ifs <;> simp) (by simp)
      exact ⟨c, hc, empty_subset _⟩
    -- the barycenter of `s` lies in the simplex of a cell, and the points of `s` are vertices of
    -- that cell
    have hpos : (0 : ℚ) < #s := by exact_mod_cast hne.card_pos
    obtain ⟨c, hc, hx⟩ := exists_mem_kuhnCells_mem_convexHull (𝕜 := ℚ) (n := n) hN
      (x := fun i ↦ (∑ y ∈ s, (y i : ℚ)) / #s)
      (fun i ↦ div_nonneg (sum_nonneg fun y hy ↦
        Int.cast_nonneg ((mem_simplexGrid.1 (hgrid hy)).1 i)) hpos.le) (by
        rw [← sum_div, sum_comm, div_eq_iff hpos.ne', mul_comm, ← nsmul_eq_mul]
        exact sum_eq_card_nsmul fun y hy ↦ mod_cast (mem_simplexGrid.1 (hgrid hy)).2)
    exact ⟨c, hc, fun y hy ↦ mem_kuhnCellVertices_of_mem_convexHull_average hc hx
      (mem_simplexGrid.1 (hgrid hy)).2 hy (hs y hy)⟩

variable (𝕜) in
/-- **The Kuhn triangulation of the scaled simplex**: the simplicial complex of the staircase
simplices of the cells `kuhnCells n N` and their faces. -/
def kuhnComplex (n N : ℕ) : SimplicialComplex 𝕜 (Fin (n + 1) → 𝕜) :=
  .ofSimplices (fun c : kuhnCells n N ↦ kuhnSimplex 𝕜 c.val)
    (fun c ↦ affineIndependent_kuhnSimplex c.val)
    fun c d ↦ convexHull_inter_convexHull_kuhnSimplex_subset c.val d.val

/-- The faces of the Kuhn triangulation are the nonempty sets of vertices of its cells. -/
@[simp] theorem mem_kuhnComplex_faces {s : Finset (Fin (n + 1) → 𝕜)} :
    s ∈ (kuhnComplex 𝕜 n N).faces ↔ s.Nonempty ∧ ∃ c ∈ kuhnCells n N, s ⊆ kuhnSimplex 𝕜 c := by
  rw [kuhnComplex, SimplicialComplex.mem_ofSimplices_faces]
  simp only [Subtype.exists, exists_prop]

/-- The Kuhn triangulation has finitely many faces. -/
theorem finite_faces_kuhnComplex : (kuhnComplex 𝕜 n N).faces.Finite :=
  SimplicialComplex.finite_faces_ofSimplices

/-- The facets of the Kuhn triangulation are the staircase simplices of the cells. -/
@[simp] theorem facets_kuhnComplex :
    (kuhnComplex 𝕜 n N).facets = kuhnSimplex 𝕜 '' (kuhnCells n N : Set _) := by
  ext s
  have hface {c} (hc : c ∈ kuhnCells n N) : kuhnSimplex 𝕜 c ∈ (kuhnComplex 𝕜 n N).faces :=
    mem_kuhnComplex_faces.2 ⟨card_pos.1 (by simp), c, hc, subset_rfl⟩
  constructor
  · intro hs
    obtain ⟨-, c, hc, hsc⟩ := mem_kuhnComplex_faces.1 hs.1
    exact ⟨c, hc, (hs.2 (hface hc) hsc).symm⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨hface hc, fun t ht hct ↦ eq_of_subset_of_card_le hct ?_⟩
    obtain ⟨-, d, -, htd⟩ := mem_kuhnComplex_faces.1 ht
    simpa using card_le_card htd

/-- The points of the Kuhn triangulation have nonnegative coordinates and coordinate sum `N`, at
every scale `N`. -/
theorem space_kuhnComplex_subset :
    (kuhnComplex 𝕜 n N).space ⊆ {x : Fin (n + 1) → 𝕜 | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = (N : 𝕜)} := by
  intro x hx
  simp only [kuhnComplex, SimplicialComplex.space_ofSimplices, Set.mem_iUnion, Subtype.exists,
    exists_prop] at hx
  obtain ⟨c, hc, hx⟩ := hx
  have hsum' := (mem_convexHull_kuhnSimplex_iff.1 hx).1
  obtain ⟨w, hw, -, rfl⟩ := mem_convexHull_kuhnSimplex.1 hx
  obtain ⟨hpos, hsum⟩ := mem_kuhnCells.1 hc
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [Finset.sum_apply]
    exact sum_nonneg fun t _ ↦ mul_nonneg (hw t) (Int.cast_nonneg (hpos t i))
  · rw [hsum']
    exact_mod_cast hsum

/-- **The Kuhn cells triangulate the scaled simplex**: for `N > 0`, the underlying space of the
Kuhn triangulation is the set of points with nonnegative coordinates and coordinate sum `N`. -/
@[simp] theorem space_kuhnComplex (hN : 0 < N) :
    (kuhnComplex 𝕜 n N).space = {x : Fin (n + 1) → 𝕜 | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = (N : 𝕜)} := by
  refine space_kuhnComplex_subset.antisymm fun x hx ↦ ?_
  simpa only [kuhnComplex, SimplicialComplex.space_ofSimplices, Set.mem_iUnion, Subtype.exists,
    exists_prop] using exists_mem_kuhnCells_mem_convexHull hN hx.1 hx.2

/-! ### Faces of the scaled simplex -/

/-- Extending the points by zero along an increasing map `e` of the coordinates identifies the sets
of vertices of the cells of a smaller simplex with those of a face of the larger one. -/
theorem exists_mem_kuhnCells_image_extend_subset_iff {k : ℕ} (hN : 0 < N)
    (e : Fin (k + 1) ↪o Fin (n + 1)) {s : Finset (Fin (k + 1) → ℤ)} :
    (∃ c ∈ kuhnCells n N, s.image (Function.extend e · 0) ⊆ kuhnCellVertices c) ↔
      ∃ c ∈ kuhnCells k N, s ⊆ kuhnCellVertices c := by
  have hsum (T : Finset (Fin (n + 1))) (x : Fin (k + 1) → ℤ) :
      ∑ i ∈ T, Function.extend e x 0 i = ∑ i with e i ∈ T, x i := by
    rw [← sum_preimage e T e.injective.injOn _ fun i _ ↦
      Function.extend_apply' x (0 : Fin (n + 1) → ℤ) i]
    exact sum_congr (by ext; simp) fun i _ ↦ e.injective.extend_apply x 0 i
  -- a partial sum of an extended point is zero or a partial sum of the point
  have hIic (j : Fin (n + 1)) : ({i | e i ∈ Iic j} : Finset (Fin (k + 1))) = ∅ ∨
      ∃ m, ({i | e i ∈ Iic j} : Finset (Fin (k + 1))) = Iic m := by
    refine (eq_empty_or_nonempty _).imp_right fun h ↦ ⟨max' _ h, ?_⟩
    ext i
    refine ⟨fun hi ↦ mem_Iic.2 (le_max' _ i hi), fun hi ↦ ?_⟩
    have hm := max'_mem _ h
    simp only [mem_filter, mem_univ, true_and, mem_Iic] at hm hi ⊢
    exact (e.monotone hi).trans hm
  rw [exists_mem_kuhnCells_subset_kuhnCellVertices_iff hN,
    exists_mem_kuhnCells_subset_kuhnCellVertices_iff hN]
  simp only [forall_mem_image, image_subset_iff, mem_simplexGrid, hsum]
  refine and_congr ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
    (forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ or_congr ?_ ?_)
  · obtain ⟨h0, h1⟩ := h x hx
    exact mem_simplexGrid.2 ⟨fun i ↦ by simpa [e.injective.extend_apply] using h0 (e i),
      by simpa using h1⟩
  · obtain ⟨h0, h1⟩ := mem_simplexGrid.1 (h hx)
    refine ⟨fun i ↦ ?_, by simpa using h1⟩
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      simpa [e.injective.extend_apply] using h0 a
    · simp [Function.extend_apply' _ _ _ hi]
  all_goals
    refine ⟨fun h m ↦ ?_, fun h j ↦ ?_⟩
    · simpa only [mem_Iic, e.le_iff_le, filter_ge_eq_Iic] using h (e m)
    · obtain hj | ⟨m, hj⟩ := hIic j
      · simp only [hj, sum_empty, le_refl, zero_add, zero_le_one, and_self]
      · simpa only [hj] using h m

/-- **The Kuhn triangulation restricts to the faces of the simplex.** For an increasing map `e` of
the coordinates, extending by zero carries the faces of the Kuhn triangulation of a smaller simplex
to those faces of the larger one whose points have support in the range of `e`. -/
theorem image_extend_mem_kuhnComplex_faces_iff {k : ℕ} (hN : 0 < N)
    (e : Fin (k + 1) ↪o Fin (n + 1)) {s : Finset (Fin (k + 1) → 𝕜)} :
    s.image (Function.extend e · 0) ∈ (kuhnComplex 𝕜 n N).faces ↔
      s ∈ (kuhnComplex 𝕜 k N).faces := by
  have hcast (x : Fin (k + 1) → ℤ) : Function.extend e (Int.cast ∘ x : Fin (k + 1) → 𝕜) 0 =
      Int.cast ∘ Function.extend e x 0 := by
    funext i
    rw [Function.comp_apply, Function.apply_extend (Int.cast : ℤ → 𝕜)]
    congr 1
    exact funext fun _ ↦ Int.cast_zero.symm
  -- it suffices to treat sets of integer points
  have key (s : Finset (Fin (k + 1) → ℤ)) :
      (s.image fun x ↦ (Int.cast ∘ x : Fin (k + 1) → 𝕜)).image (Function.extend e · 0) ∈
          (kuhnComplex 𝕜 n N).faces ↔
        s.image (fun x ↦ (Int.cast ∘ x : Fin (k + 1) → 𝕜)) ∈ (kuhnComplex 𝕜 k N).faces := by
    simp only [mem_kuhnComplex_faces, image_nonempty, image_subset_iff, forall_mem_image, hcast,
      intCast_comp_mem_kuhnSimplex_iff]
    have := exists_mem_kuhnCells_image_extend_subset_iff hN e (s := s)
    simp only [image_subset_iff] at this
    exact and_congr_right fun _ ↦ this
  have hint (h : ∀ x ∈ s, ∃ y : Fin (k + 1) → ℤ, Int.cast ∘ y = x) :
      ∃ s' : Finset (Fin (k + 1) → ℤ), s'.image (fun x ↦ (Int.cast ∘ x : _ → 𝕜)) = s := by
    choose! f hf using h
    exact ⟨s.image f, by rw [image_image]; exact (image_congr hf).trans image_id⟩
  constructor
  · intro h
    obtain ⟨s', rfl⟩ := hint fun x hx ↦ by
      obtain ⟨-, c, -, hsc⟩ := mem_kuhnComplex_faces.1 h
      obtain ⟨y, -, hy⟩ := mem_kuhnSimplex.1 (hsc (mem_image_of_mem _ hx))
      exact ⟨y ∘ e, by rw [← Function.comp_assoc, hy, Function.extend_comp e.injective]⟩
    exact (key s').1 h
  · intro h
    obtain ⟨s', rfl⟩ := hint fun x hx ↦ by
      obtain ⟨-, c, -, hsc⟩ := mem_kuhnComplex_faces.1 h
      obtain ⟨y, -, hy⟩ := mem_kuhnSimplex.1 (hsc hx)
      exact ⟨y, hy⟩
    exact (key s').2 h

/-- The vertices of the Kuhn triangulation are all the grid points. -/
@[simp] theorem vertices_kuhnComplex (hN : 0 < N) :
    (kuhnComplex 𝕜 n N).vertices = (Int.cast ∘ ·) '' (simplexGrid n N : Set (Fin (n + 1) → ℤ)) := by
  ext x
  simp only [kuhnComplex, SimplicialComplex.vertices_ofSimplices, Set.mem_iUnion, Subtype.exists,
    exists_prop, mem_coe, mem_kuhnSimplex, Set.mem_image]
  constructor
  · rintro ⟨c, hc, y, hy, rfl⟩
    exact ⟨y, mem_kuhnCells_iff_kuhnCellVertices_subset.1 hc hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hpos, hsum⟩ := mem_simplexGrid.1 hy
    obtain ⟨c, hc, hyc⟩ := exists_mem_kuhnCells_mem_convexHull (𝕜 := 𝕜) (x := Int.cast ∘ y) hN
      (fun i ↦ Int.cast_nonneg (hpos i)) (by simpa using congrArg (Int.cast : ℤ → 𝕜) hsum)
    exact ⟨c, hc, y, intCast_comp_mem_convexHull_kuhnSimplex_iff.1 hyc, rfl⟩

end TauCeti.TopologicalCombinatorics
