/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Glue
public import TauCeti.Combinatorics.TopologicalCombinatorics.Cells
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Convex.StdSimplex.Combination
import TauCeti.Data.Fin.Tuple.Spacing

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
* `TauCeti.TopologicalCombinatorics.mem_convexHull_kuhnSimplex_iff_mem_Icc`: the slabs between
  consecutive integer levels that cut out a staircase simplex.
* `TauCeti.TopologicalCombinatorics.convexHull_inter_convexHull_kuhnSimplex_subset`: two
  staircase simplices meet in the simplex on their common vertices.
* `TauCeti.TopologicalCombinatorics.exists_mem_kuhnCells_mem_convexHull`: every point of the scaled
  simplex lies in the simplex of a cell.
* `TauCeti.TopologicalCombinatorics.space_kuhnComplex`,
  `TauCeti.TopologicalCombinatorics.facets_kuhnComplex`,
  `TauCeti.TopologicalCombinatorics.vertices_kuhnComplex`: the Kuhn triangulation covers the scaled
  simplex, its facets are the simplices of the cells and its vertices are the grid points.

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

/-- **The slabs of a staircase simplex.** A point lies in the simplex with base vector `v` and step
order `σ` exactly when it has the coordinate sum of `v` and lies in the following slabs of width `1`
between integer levels: its partial sums `zⱼ = x₀ + ⋯ + xⱼ` exceed the partial sums `bⱼ` of `v` by
at least `0` and at most `1`, and the excess of `zᵢ - zⱼ` over `bᵢ - bⱼ` lies in `[0, 1]` if the
step `i` is taken no later than the step `j`, and in `[-1, 0]` otherwise. -/
theorem mem_convexHull_kuhnSimplex_iff_mem_Icc {v : Fin (n + 1) → ℤ} {σ : Equiv.Perm (Fin n)}
    {x : Fin (n + 1) → 𝕜} :
    x ∈ convexHull 𝕜 (kuhnSimplex 𝕜 (v, σ) : Set (Fin (n + 1) → 𝕜)) ↔
      ∑ i, x i = ∑ i, (v i : 𝕜) ∧
      (∀ j : Fin n, prefixSum (j.val + 1) x ∈
        Set.Icc ((prefixSum (j.val + 1) v : ℤ) : 𝕜) ((prefixSum (j.val + 1) v : ℤ) + 1)) ∧
      ∀ i j : Fin n, prefixSum (i.val + 1) x - prefixSum (j.val + 1) x ∈
        Set.Icc ((prefixSum (i.val + 1) v - prefixSum (j.val + 1) v -
            if σ.symm i ≤ σ.symm j then 0 else 1 : ℤ) : 𝕜)
          ((prefixSum (i.val + 1) v - prefixSum (j.val + 1) v -
            if σ.symm i ≤ σ.symm j then 0 else 1 : ℤ) + 1) := by
  rw [mem_convexHull_kuhnSimplex_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hb ↦ ⟨fun h i j ↦ ?_, fun h k l hkl ↦ ?_⟩
  · have hi := hb i
    have hj := hb j
    rw [Set.mem_Icc]
    split_ifs with hij
    · have := h hij
      simp only [Equiv.apply_symm_apply, Int.cast_sub, Int.cast_zero] at this ⊢
      constructor <;> linarith
    · have := h (not_le.1 hij).le
      simp only [Equiv.apply_symm_apply, Int.cast_sub, Int.cast_one] at this ⊢
      constructor <;> linarith
  · have := (h (σ k) (σ l)).1
    simp only [Equiv.symm_apply_apply, hkl, ite_true, Int.cast_sub, Int.cast_zero] at this
    linarith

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

/-- The points of the Kuhn triangulation have coordinate sum `N`, at every scale `N`. -/
theorem sum_eq_of_mem_space_kuhnComplex {x : Fin (n + 1) → 𝕜} (hx : x ∈ (kuhnComplex 𝕜 n N).space) :
    ∑ i, x i = N := by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨-, c, hc, hsc⟩ := mem_kuhnComplex_faces.1 hs
  rw [(mem_convexHull_kuhnSimplex_iff.1 (convexHull_mono (coe_subset.2 hsc) hxs)).1]
  exact_mod_cast (mem_kuhnCells.1 hc).2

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

/-- **The Kuhn cells triangulate the scaled simplex**: for `N > 0`, the underlying space of the
Kuhn triangulation is the set of points with nonnegative coordinates and coordinate sum `N`. -/
@[simp] theorem space_kuhnComplex (hN : 0 < N) :
    (kuhnComplex 𝕜 n N).space = {x : Fin (n + 1) → 𝕜 | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = (N : 𝕜)} := by
  ext x
  simp only [kuhnComplex, SimplicialComplex.space_ofSimplices, Set.mem_iUnion, Subtype.exists,
    exists_prop, Set.mem_ofPred_eq]
  refine ⟨?_, fun hx ↦ exists_mem_kuhnCells_mem_convexHull hN hx.1 hx.2⟩
  rintro ⟨c, hc, hx⟩
  have hsum' := (mem_convexHull_kuhnSimplex_iff.1 hx).1
  obtain ⟨w, hw, -, rfl⟩ := mem_convexHull_kuhnSimplex.1 hx
  obtain ⟨hpos, hsum⟩ := mem_kuhnCells.1 hc
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [Finset.sum_apply]
    exact sum_nonneg fun t _ ↦ mul_nonneg (hw t) (Int.cast_nonneg (hpos t i))
  · rw [hsum']
    exact_mod_cast hsum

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
