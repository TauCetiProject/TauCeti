/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PosetPolytope.Volume
public import TauCeti.Combinatorics.TopologicalCombinatorics.Triangulation
import TauCeti.Data.Fin.Tuple.Spacing

/-!
# Sorting cells as staircase simplices

The sorting cells `TauCeti.sortingCell e` of the unit cube `[0, 1]ⁿ`, used to compute the volumes of
the order and chain polytopes, are the simplices of the staircase (Kuhn, Freudenthal) subdivision
of the scaled simplex, read in translated partial-sum coordinates.

For a base vector `v : Fin (n + 1) → ℤ` and a step order `σ`, write `zⱼ = x₀ + ⋯ + xⱼ` and
`bⱼ = v₀ + ⋯ + vⱼ` for `j < n`. A point `x` lies in the staircase simplex of `(v, σ)` exactly when
it has the coordinate sum of `v` and `j ↦ zⱼ - bⱼ` lies in the sorting cell of the word
`σ (n - 1), …, σ 1, σ 0` (`TauCeti.mem_convexHull_kuhnSimplex_iff_mem_sortingCell`).

For the scale `N = n` take the base `v = (0, 1, …, 1)`, whose partial sums are `bⱼ = j`. Every step
order gives a cell of `TopologicalCombinatorics.kuhnCells n n` with this base, so there are `n!`
such cells, and the translated coordinates `fⱼ = zⱼ - j` (`TauCeti.translatedPrefixSums`) map the
simplex of the cell `(v, σ)` bijectively onto a sorting cell. Vertex `t` goes to the indicator of
`{σ 0, …, σ (t - 1)}`, and the `n!` simplices fill the cube `j ≤ zⱼ ≤ j + 1` over the unit cube. For
`n = 0` both sides are a single point.

## Main results

* `TauCeti.mem_convexHull_kuhnSimplex_iff_mem_sortingCell`: every staircase simplex is a translated
  sorting cell in partial-sum coordinates.
* `TauCeti.card_filter_mem_kuhnCells_fst_eq_cons_zero_one`: the `n!` cells with base
  `(0, 1, …, 1)`.
* `TauCeti.bijOn_translatedPrefixSums_convexHull_kuhnSimplex`: the translated partial sums map the
  simplex of such a cell bijectively onto a sorting cell.
* `TauCeti.translatedPrefixSums_intCast_comp_kuhnVertex`: the images of the vertices.
* `TauCeti.iUnion_convexHull_kuhnSimplex_cons_zero_one`: the `n!` simplices fill the translated
  unit cube.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23, Corollary 4.2.
* H. Freudenthal, *Simplizialzerlegungen von beschränkter Flachheit*, Ann. of Math. 43 (1942),
  580–582.
-/

public section

open Finset
open scoped Nat

namespace TauCeti

open TopologicalCombinatorics

variable {n : ℕ}

/-- Reading a sorting cell along the reversed word: a tuple is monotone along the word
`σ (n - 1), …, σ 0` exactly when it is antitone along `σ`. -/
private lemma monotone_comp_symm_trans_revPerm_iff (σ : Equiv.Perm (Fin n)) (g : Fin n → ℝ) :
    Monotone (g ∘ (σ.symm.trans Fin.revPerm).symm) ↔ Antitone (g ∘ σ) := by
  constructor
  · intro h a b hab
    simpa using h (Fin.rev_le_rev.2 hab)
  · intro h a b hab
    simpa using h (Fin.rev_le_rev.2 hab)

/-- **Staircase simplices are translated sorting cells.** A point lies in the staircase simplex
with base vector `v` and step order `σ` exactly when it has the coordinate sum of `v` and its
partial sums `zⱼ = x₀ + ⋯ + xⱼ`, less the partial sums `bⱼ` of `v`, form a point of the sorting
cell of the word `σ (n - 1), …, σ 1, σ 0`: that is, `0 ≤ z_(σ (n-1)) - b_(σ (n-1)) ≤ ⋯ ≤
z_(σ 0) - b_(σ 0) ≤ 1`. -/
theorem mem_convexHull_kuhnSimplex_iff_mem_sortingCell {v : Fin (n + 1) → ℤ}
    {σ : Equiv.Perm (Fin n)} {x : Fin (n + 1) → ℝ} :
    x ∈ convexHull ℝ (kuhnSimplex ℝ (v, σ) : Set (Fin (n + 1) → ℝ)) ↔
      ∑ i, x i = ∑ i, (v i : ℝ) ∧
        (fun j : Fin n ↦ prefixSum (j.val + 1) x - ((prefixSum (j.val + 1) v : ℤ) : ℝ)) ∈
          sortingCell (σ.symm.trans Fin.revPerm) := by
  rw [mem_convexHull_kuhnSimplex_iff, mem_sortingCell, monotone_comp_symm_trans_revPerm_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ Iff.rfl
  simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, sub_nonneg,
    sub_le_iff_le_add', ← forall_and]

/-- The partial sums of the base vector `(0, 1, …, 1)` are `0, 1, …, n - 1`. -/
theorem prefixSum_cons_zero_one {k : ℕ} (hk : k ≤ n) :
    prefixSum (k + 1) (Fin.cons 0 1 : Fin (n + 1) → ℤ) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prefixSum_succ (by omega), ih (by omega), ← Fin.succ_mk _ _ (by omega), Fin.cons_succ]
    simp

/-- For every step order `σ`, the base vector `(0, 1, …, 1)` and `σ` form a cell of the staircase
subdivision of the simplex scaled by `n`. -/
theorem cons_zero_one_mem_kuhnCells (σ : Equiv.Perm (Fin n)) :
    ((Fin.cons 0 1 : Fin (n + 1) → ℤ), σ) ∈ kuhnCells n n := by
  have h (i : Fin n) : prefixSum (i.val + 1) (Fin.cons 0 1 : Fin (n + 1) → ℤ) = i :=
    prefixSum_cons_zero_one i.is_lt.le
  rw [mem_kuhnCells_iff_prefixSum]
  simp only [h]
  refine ⟨by simp [Fin.sum_cons], fun i ↦ ⟨by simp, by simp⟩, fun i j hij ↦ by simpa using hij,
    fun i j hij heq ↦ absurd (by exact_mod_cast heq) (Fin.val_ne_of_ne hij.ne)⟩

/-- There are `n!` cells of the staircase subdivision of the simplex scaled by `n` with base vector
`(0, 1, …, 1)`, one for each step order. -/
theorem card_filter_mem_kuhnCells_fst_eq_cons_zero_one :
    #{c ∈ kuhnCells n n | c.1 = (Fin.cons 0 1 : Fin (n + 1) → ℤ)} = n ! := by
  have h : {c ∈ kuhnCells n n | c.1 = (Fin.cons 0 1 : Fin (n + 1) → ℤ)} =
      {(Fin.cons 0 1 : Fin (n + 1) → ℤ)} ×ˢ univ := by
    ext ⟨v, σ⟩
    simp only [mem_filter, mem_product, mem_singleton, mem_univ, and_true]
    exact ⟨And.right, fun h ↦ ⟨h ▸ cons_zero_one_mem_kuhnCells σ, h⟩⟩
  rw [h, card_product, card_singleton, one_mul, card_univ, Fintype.card_perm, Fintype.card_fin]

/-- The *translated partial sums* `fⱼ = x₀ + ⋯ + xⱼ - j` of `x : Fin (n + 1) → ℝ`, for `j < n`. They
carry the staircase simplices with base vector `(0, 1, …, 1)` onto the sorting cells of the unit
cube. -/
def translatedPrefixSums (n : ℕ) (x : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun j ↦ prefixSum (j.val + 1) x - j

@[simp]
theorem translatedPrefixSums_apply (x : Fin (n + 1) → ℝ) (j : Fin n) :
    translatedPrefixSums n x j = prefixSum (j.val + 1) x - j :=
  (rfl)

/-- A point lies in the staircase simplex with base vector `(0, 1, …, 1)` and step order `σ` exactly
when its coordinates sum to `n` and its translated partial sums lie in the sorting cell of the word
`σ (n - 1), …, σ 0`. -/
theorem mem_convexHull_kuhnSimplex_cons_zero_one_iff {σ : Equiv.Perm (Fin n)}
    {x : Fin (n + 1) → ℝ} :
    x ∈ convexHull ℝ (kuhnSimplex ℝ ((Fin.cons 0 1 : Fin (n + 1) → ℤ), σ) :
        Set (Fin (n + 1) → ℝ)) ↔
      ∑ i, x i = n ∧ translatedPrefixSums n x ∈ sortingCell (σ.symm.trans Fin.revPerm) := by
  rw [mem_convexHull_kuhnSimplex_iff_mem_sortingCell]
  have hsum : ∑ i, (((Fin.cons 0 1 : Fin (n + 1) → ℤ) i : ℤ) : ℝ) = n := by
    simp [Fin.sum_univ_succ]
  have hf : (fun j : Fin n ↦ prefixSum (j.val + 1) x -
      ((prefixSum (j.val + 1) (Fin.cons 0 1 : Fin (n + 1) → ℤ) : ℤ) : ℝ)) =
      translatedPrefixSums n x := by
    ext j
    rw [prefixSum_cons_zero_one j.is_lt.le, translatedPrefixSums_apply, Int.cast_natCast]
  rw [hsum, hf]

/-- **The staircase simplices of the translated cube are the sorting cells.** The translated
partial sums `fⱼ = x₀ + ⋯ + xⱼ - j` map the staircase simplex with base vector `(0, 1, …, 1)` and
step order `σ` bijectively onto the sorting cell of the word `σ (n - 1), …, σ 1, σ 0`, the set
`0 ≤ f (σ (n - 1)) ≤ ⋯ ≤ f (σ 0) ≤ 1`. -/
theorem bijOn_translatedPrefixSums_convexHull_kuhnSimplex (σ : Equiv.Perm (Fin n)) :
    Set.BijOn (translatedPrefixSums n)
      (convexHull ℝ (kuhnSimplex ℝ ((Fin.cons 0 1 : Fin (n + 1) → ℤ), σ)))
      (sortingCell (σ.symm.trans Fin.revPerm)) := by
  refine ⟨fun x hx ↦ (mem_convexHull_kuhnSimplex_cons_zero_one_iff.1 hx).2, ?_, ?_⟩
  · intro x hx y hy hxy
    refine eq_of_sum_eq_of_forall_prefixSum_eq ?_ fun j ↦ ?_
    · rw [(mem_convexHull_kuhnSimplex_cons_zero_one_iff.1 hx).1,
        (mem_convexHull_kuhnSimplex_cons_zero_one_iff.1 hy).1]
    · simpa using congrFun hxy j
  · -- the point with partial sums `fⱼ + j` and coordinate sum `n`
    intro f hf
    have h : translatedPrefixSums n (tupleSpacings 0 n fun j ↦ f j + j) = f := by
      ext j
      simp
    exact ⟨_, mem_convexHull_kuhnSimplex_cons_zero_one_iff.2 ⟨by simp, by rwa [h]⟩, h⟩

/-- The translated partial sums send vertex `t` of the staircase simplex with base vector
`(0, 1, …, 1)` and step order `σ` to the indicator function of `{σ 0, …, σ (t - 1)}`, the set of the
last `t` letters of the word `σ (n - 1), …, σ 0`. -/
theorem translatedPrefixSums_intCast_comp_kuhnVertex (σ : Equiv.Perm (Fin n)) (t : Fin (n + 1)) :
    translatedPrefixSums n (Int.cast ∘ kuhnVertex (Fin.cons 0 1) σ t) =
      fun j ↦ if (σ.symm j).castSucc < t then 1 else 0 := by
  ext j
  have h := prefixSum_kuhnVertex (Fin.cons 0 1 : Fin (n + 1) → ℤ) σ t j
  rw [prefixSum_cons_zero_one j.is_lt.le] at h
  rw [translatedPrefixSums_apply, Function.comp_def, ← Int.cast_prefixSum, h]
  split_ifs <;> simp

/-- **The `n!` staircase simplices with base vector `(0, 1, …, 1)` fill the translated unit cube**:
their union is the set of points with coordinate sum `n` whose translated partial sums lie in
`[0, 1]ⁿ`, that is, with `j ≤ x₀ + ⋯ + xⱼ ≤ j + 1` for `j < n`. -/
theorem iUnion_convexHull_kuhnSimplex_cons_zero_one :
    ⋃ σ : Equiv.Perm (Fin n),
        convexHull ℝ (kuhnSimplex ℝ ((Fin.cons 0 1 : Fin (n + 1) → ℤ), σ) :
          Set (Fin (n + 1) → ℝ)) =
      {x : Fin (n + 1) → ℝ | ∑ i, x i = n ∧ translatedPrefixSums n x ∈ Set.Icc 0 1} := by
  have hcover := iUnion_sortingCell (ι := Fin n)
  rw [Fintype.card_fin] at hcover
  ext x
  simp only [Set.mem_iUnion, mem_convexHull_kuhnSimplex_cons_zero_one_iff]
  constructor
  · rintro ⟨σ, hsum, hx⟩
    exact ⟨hsum, sortingCell_subset_Icc _ hx⟩
  · rintro ⟨hsum, hx⟩
    rw [← hcover, Set.mem_iUnion] at hx
    obtain ⟨e, he⟩ := hx
    refine ⟨(e.trans Fin.revPerm).symm, hsum, ?_⟩
    convert he
    ext i
    simp

end TauCeti
