/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Height
public import TauCeti.Combinatorics.Young.PlanePartition.Solid
import Mathlib.Order.Int.ConditionallyCompleteOrder
import TauCeti.Combinatorics.Young.PlanePartition.Box
import TauCeti.Data.Set.Card

/-!
# The lozenges seen on a plane partition

Stack `π (i, j)` unit cubes over the cell `(i, j)` in the corner of the box
`[0, a] × [0, b] × [0, c]`, and look at the stack along the diagonal `(1, 1, 1)`. The linear map
`(i, j, k) ↦ (i - k, j - k)` projects the unit squares seen onto lozenges of the triangular
lattice: the tops of the columns have type `e₃`, the walls facing the row axis have type `e₁` and
the walls facing the column axis have type `e₂`. The set of the inner edges of these lozenges is
`π.boxTiling a b c`. This is the map from plane partitions to sets of lozenges in the classical
correspondence between the plane partitions in a box and the lozenge tilings of a hexagon.

When the floor and the back walls are continued without bound, exactly one point of the surface of
the stack lies over each vertex of the lattice. Minus the third coordinate of this point is a height
function on the whole lattice, `π.lozengeHeight`, which does not depend on the box, and
`π.boxTiling a b c` is contained in its plane tiling. So the lozenges seen do not overlap. They
determine the plane partition when the box contains its rows and columns, and then the number of
them of each type depends only on the box.

## Main definitions

* `TauCeti.PlanePartition.boxTiling`: the inner edges of the lozenges seen on a plane partition in
  a box.
* `TauCeti.PlanePartition.lozengeHeight`: the height function of a plane partition.

## Main results

* `TauCeti.PlanePartition.finite_boxTiling`: finitely many lozenges are seen.
* `TauCeti.PlanePartition.isHeightFunction_lozengeHeight`,
  `TauCeti.PlanePartition.boxTiling_subset_tilingOfHeight`: the height function of `π` is a height
  function, and its plane tiling contains the lozenges seen on `π`.
* `TauCeti.PlanePartition.pairwiseDisjoint_faces_boxTiling`: the lozenges seen are disjoint.
* `TauCeti.PlanePartition.ncard_boxTiling_inter_edgesOfDir_two`,
  `TauCeti.PlanePartition.ncard_boxTiling_inter_edgesOfDir_zero`,
  `TauCeti.PlanePartition.ncard_boxTiling_inter_edgesOfDir_one`: there are `a * b` of them of type
  `e₃`, `b * c` of type `e₁` if `π` has at most `a` rows, and `a * c` of type `e₂` if `π` has at
  most `b` columns.
* `TauCeti.PlanePartition.ncard_boxTiling`: so there are `a * b + b * c + c * a` of them in all if
  `π` has at most `a` rows and at most `b` columns.
* `TauCeti.PlanePartition.strictMono_sub_apply_diag`: the projections of the tops of the
  columns along a diagonal are in the order of the cells.
* `TauCeti.PlanePartition.injOn_boxTiling`: a plane partition with at most `a` rows and at most `b`
  columns is determined by `π.boxTiling a b c`.

## References

* J. Propp, *Enumeration of tilings*, in: M. Bóna (ed.), *Handbook of Enumerative Combinatorics*,
  CRC Press (2015), p. 545.
* D. M. Bressoud, *Proofs and Confirmations: The Story of the Alternating Sign Matrix Conjecture*,
  Cambridge University Press (1999), Chapter 3.
-/

public section

namespace TauCeti

namespace PlanePartition

variable {π : PlanePartition} {a b c : ℕ} {v : ℤ × ℤ}

/-! ### The lozenges seen on the stack of cubes -/

/-- **The lozenges seen on a plane partition** in the `a × b × c` box, given by their inner edges:
the tops of the columns, of direction `e₃`, the walls facing the row axis, of direction `e₁`, and
the walls facing the column axis, of direction `e₂`. The walls include the parts of the back walls
of the box not hidden by the cubes. -/
def boxTiling (a b c : ℕ) (π : PlanePartition) : Set TriEdge :=
  {e | ∃ i < a, ∃ j < b, e = ⟨((i : ℤ) - π (i, j), (j : ℤ) - π (i, j)), 2⟩} ∪
  {e | ∃ i ≤ a, ∃ j < b, ∃ k < c, π (i, j) ≤ k ∧ (i = 0 ∨ k < π (i - 1, j)) ∧
    e = ⟨((i : ℤ) - k - 1, (j : ℤ) - k), 0⟩} ∪
  {e | ∃ i < a, ∃ j ≤ b, ∃ k < c, π (i, j) ≤ k ∧ (j = 0 ∨ k < π (i, j - 1)) ∧
    e = ⟨((i : ℤ) - k, (j : ℤ) - k - 1), 1⟩}

/-- The lozenges of type `e₃` are the tops of the columns. -/
@[simp]
theorem mk_two_mem_boxTiling : ⟨v, 2⟩ ∈ π.boxTiling a b c ↔
    ∃ i < a, ∃ j < b, v = ((i : ℤ) - π (i, j), (j : ℤ) - π (i, j)) := by
  simp [boxTiling]

/-- The lozenges of type `e₁` are the walls facing the row axis. -/
@[simp]
theorem mk_zero_mem_boxTiling : ⟨v, 0⟩ ∈ π.boxTiling a b c ↔
    ∃ i ≤ a, ∃ j < b, ∃ k < c, π (i, j) ≤ k ∧ (i = 0 ∨ k < π (i - 1, j)) ∧
      v = ((i : ℤ) - k - 1, (j : ℤ) - k) := by
  simp [boxTiling]

/-- The lozenges of type `e₂` are the walls facing the column axis. -/
@[simp]
theorem mk_one_mem_boxTiling : ⟨v, 1⟩ ∈ π.boxTiling a b c ↔
    ∃ i < a, ∃ j ≤ b, ∃ k < c, π (i, j) ≤ k ∧ (j = 0 ∨ k < π (i, j - 1)) ∧
      v = ((i : ℤ) - k, (j : ℤ) - k - 1) := by
  simp [boxTiling]

variable (π) in
/-- Only finitely many lozenges are seen on a plane partition in a box. -/
theorem finite_boxTiling (a b c : ℕ) : (π.boxTiling a b c).Finite := by
  rw [boxTiling]
  refine .union (.union ?_ ?_) ?_
  · exact (((Set.finite_Iio a).prod (Set.finite_Iio b)).image fun x =>
      (⟨(x.1 - π x, x.2 - π x), 2⟩ : TriEdge)).subset
        fun _ ⟨i, hi, j, hj, he⟩ => ⟨(i, j), ⟨hi, hj⟩, he.symm⟩
  · exact (((Set.finite_Iic a).prod ((Set.finite_Iio b).prod (Set.finite_Iio c))).image fun x =>
      (⟨(x.1 - x.2.2 - 1, x.2.1 - x.2.2), 0⟩ : TriEdge)).subset
        fun _ ⟨i, hi, j, hj, k, hk, _, _, he⟩ => ⟨(i, j, k), ⟨hi, hj, hk⟩, he.symm⟩
  · exact (((Set.finite_Iio a).prod ((Set.finite_Iic b).prod (Set.finite_Iio c))).image fun x =>
      (⟨(x.1 - x.2.2, x.2.1 - x.2.2 - 1), 1⟩ : TriEdge)).subset
        fun _ ⟨i, hi, j, hj, k, hk, _, _, he⟩ => ⟨(i, j, k), ⟨hi, hj, hk⟩, he.symm⟩

/-- Transposing the plane partition reflects the lozenges seen, exchanging the directions `e₁` and
`e₂`. -/
theorem mem_boxTiling_transpose {e : TriEdge} : e ∈ π.transpose.boxTiling b a c ↔
    ⟨e.v.swap, Equiv.swap 0 1 e.k⟩ ∈ π.boxTiling a b c := by
  obtain ⟨v, k⟩ := e
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  all_goals
    simp only [mk_zero_mem_boxTiling, mk_one_mem_boxTiling, mk_two_mem_boxTiling,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, ne_eq,
      Fin.reduceEq, not_false_eq_true, ← exists_prop (a := _ < _), ← exists_prop (a := _ ≤ _)]
    rw [exists₂_comm]
    simp [Prod.ext_iff, and_comm]

/-! ### The height function -/

variable (π) in
/-- **The height function of a plane partition**: minus the third coordinate of the point over the
vertex `v` of the surface of the stack of cubes, where the floor and the two back walls are
continued without bound. -/
noncomputable def lozengeHeight (v : ℤ × ℤ) : ℤ :=
  sSup {m | m ≤ v.1 ∧ m ≤ v.2 ∧ (π ((v.1 - m).toNat, (v.2 - m).toNat) : ℤ) ≤ -m}

/-- Moving up along `(1, 1, 1)`, or in the direction of a row or of a column, keeps a point
outside the stack of cubes. -/
private theorem outside_mono {v w : ℤ × ℤ} {m n : ℤ} (hmn : n ≤ m) (h₁ : v.1 - m ≤ w.1 - n)
    (h₂ : v.2 - m ≤ w.2 - n)
    (h : m ≤ v.1 ∧ m ≤ v.2 ∧ (π ((v.1 - m).toNat, (v.2 - m).toNat) : ℤ) ≤ -m) :
    n ≤ w.1 ∧ n ≤ w.2 ∧ (π ((w.1 - n).toNat, (w.2 - n).toNat) : ℤ) ≤ -n := by
  have := π.antitone (Prod.mk_le_mk.2 ⟨Int.toNat_le_toNat h₁, Int.toNat_le_toNat h₂⟩)
  omega

/-- The point `(v.1 - m, v.2 - m, -m)` over `v` lies on or above the surface of the stack of cubes
if and only if `m ≤ π.lozengeHeight v`. -/
theorem le_lozengeHeight_iff {m : ℤ} : m ≤ π.lozengeHeight v ↔
    m ≤ v.1 ∧ m ≤ v.2 ∧ (π ((v.1 - m).toNat, (v.2 - m).toNat) : ℤ) ≤ -m := by
  have hbdd : BddAbove {m | m ≤ v.1 ∧ m ≤ v.2 ∧
      (π ((v.1 - m).toNat, (v.2 - m).toNat) : ℤ) ≤ -m} := ⟨v.1, fun _ h => h.1⟩
  refine ⟨fun h => outside_mono h (by omega) (by omega) (Int.csSup_mem ?_ hbdd),
    fun h => le_csSup hbdd h⟩
  refine ⟨min (min v.1 v.2) 0 - π.maxPart, ?_⟩
  have := π.apply_le_maxPart ((v.1 - (min (min v.1 v.2) 0 - π.maxPart)).toNat,
    (v.2 - (min (min v.1 v.2) 0 - π.maxPart)).toNat)
  simp only [Set.mem_ofPred_eq]
  omega

/-- A lattice point `(i, j, k)` of the corner lies on or above the surface of the stack of cubes if
and only if its height `k` is at least that of the surface over its projection. -/
@[simp]
theorem neg_le_lozengeHeight_iff {i j k : ℕ} :
    -(k : ℤ) ≤ π.lozengeHeight ((i : ℤ) - k, (j : ℤ) - k) ↔ π (i, j) ≤ k := by
  simp [le_lozengeHeight_iff]

/-- The height function of the empty plane partition: the surface consists of the floor and the two
back walls. -/
@[simp]
theorem lozengeHeight_zero (v : ℤ × ℤ) :
    (0 : PlanePartition).lozengeHeight v = min (min v.1 v.2) 0 :=
  eq_of_forall_le_iff fun m => by simp [le_lozengeHeight_iff]

/-- Transposing the plane partition reflects its height function. -/
@[simp]
theorem lozengeHeight_transpose (v : ℤ × ℤ) :
    π.transpose.lozengeHeight v = π.lozengeHeight v.swap :=
  eq_of_forall_le_iff fun m => by simp [le_lozengeHeight_iff, and_left_comm]

variable (π) in
/-- **The height function of a plane partition is a height function**: along each of `e₁`, `e₂` and
`e₃` it increases by `0` or `1`. -/
theorem isHeightFunction_lozengeHeight : IsHeightFunction π.lozengeHeight := by
  refine isHeightFunction_def.2 fun e => ?_
  have h₀ : e.v ≤ e.target ∧ e.target ≤ e.v + (1, 1) := by
    obtain ⟨v, k⟩ := e
    fin_cases k <;> simp [Prod.le_def]
  simp only [Prod.le_def, Prod.fst_add, Prod.snd_add] at h₀
  have h₁ := le_lozengeHeight_iff.2
    (outside_mono (w := e.target) le_rfl (by omega) (by omega)
      (le_lozengeHeight_iff.1 (le_refl (π.lozengeHeight e.v))))
  have h₂ := le_lozengeHeight_iff.2 (outside_mono (w := e.v) (sub_one_lt _).le (by omega) (by omega)
    (le_lozengeHeight_iff.1 (le_refl (π.lozengeHeight e.target))))
  omega

/-- If `i = 0` or the cube `(i - 1, j, k)` belongs to the stack, then the surface over the
projection `(i - k - 1, j - k)` of the point `(i, j + 1, k + 1)` is higher than `k`. -/
private theorem lozengeHeight_lt_neg {i j k : ℕ} (h : i = 0 ∨ k < π (i - 1, j)) :
    π.lozengeHeight ((i : ℤ) - k - 1, (j : ℤ) - k) < -k := by
  by_contra! hk
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by have := (le_lozengeHeight_iff.1 hk).1; omega⟩
  rw [Nat.cast_add_one, sub_sub, add_sub_add_right_eq_sub, neg_le_lozengeHeight_iff] at hk
  rw [Nat.add_sub_cancel] at h
  omega

variable (π) in
/-- The lozenges seen on a plane partition belong to the plane tiling of its height function. -/
theorem boxTiling_subset_tilingOfHeight (a b c : ℕ) :
    π.boxTiling a b c ⊆ tilingOfHeight π.lozengeHeight := by
  rintro ⟨v, d⟩ he
  have hd := isHeightFunction_def.1 π.isHeightFunction_lozengeHeight ⟨v, d⟩
  rw [mem_tilingOfHeight]
  obtain rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  · obtain ⟨i, -, j, -, k, -, hk, hk', rfl⟩ := mk_zero_mem_boxTiling.1 he
    have h₁ := neg_le_lozengeHeight_iff.2 hk
    have h₂ := lozengeHeight_lt_neg hk'
    simp only [TriEdge.target_mk, latticeDir_zero, Prod.mk_add_mk, sub_add_cancel, add_zero,
      neutralIncrement_mk_zero] at hd ⊢
    omega
  · obtain ⟨i, -, j, -, k, -, hk, hk', rfl⟩ := mk_one_mem_boxTiling.1 he
    have h₁ := neg_le_lozengeHeight_iff.2 hk
    have h₂ : π.lozengeHeight ((i : ℤ) - k, (j : ℤ) - k - 1) < -k := by
      simpa using lozengeHeight_lt_neg (π := π.transpose) (i := j) (j := i) (by simpa using hk')
    simp only [TriEdge.target_mk, latticeDir_one, Prod.mk_add_mk, sub_add_cancel, add_zero,
      neutralIncrement_mk_one] at hd ⊢
    omega
  · obtain ⟨i, -, j, -, rfl⟩ := mk_two_mem_boxTiling.1 he
    have h₁ := neg_le_lozengeHeight_iff.2 (le_refl (π (i, j)))
    have h₂ : π.lozengeHeight ((i : ℤ) - π (i, j) + 1, (j : ℤ) - π (i, j) + 1) < 1 - π (i, j) := by
      by_contra! h
      simpa [sub_add_eq_add_sub] using (le_lozengeHeight_iff.1 h).2.2
    simp only [TriEdge.target_mk, latticeDir_two, Prod.mk_add_mk, neutralIncrement_mk_two] at hd ⊢
    omega

variable (π) in
/-- **The lozenges seen on a plane partition do not overlap.** -/
theorem pairwiseDisjoint_faces_boxTiling (a b c : ℕ) :
    (π.boxTiling a b c).PairwiseDisjoint fun e => (e.faces : Set TriFace) :=
  (isTiling_iff_lozenges.1 π.isHeightFunction_lozengeHeight.isTiling_tilingOfHeight).2.1.subset
    (π.boxTiling_subset_tilingOfHeight a b c)

/-! ### The number of lozenges of each type -/

variable (π) in
/-- The points `(i, j, π (i, j))` have distinct projections along `(1, 1, 1)`. -/
private theorem injective_sub_apply :
    Function.Injective fun x : ℕ × ℕ => ((x.1 - π x, x.2 - π x) : ℤ × ℤ) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  rcases le_total x.1 y.1 with hxy | hxy
  · have := π.antitone (show x ≤ y from ⟨hxy, by omega⟩)
    ext <;> omega
  · have := π.antitone (show y ≤ x from ⟨hxy, by omega⟩)
    ext <;> omega

/-- A set `T` of edges whose edges of direction `d` correspond to the cells of an `m × n` rectangle,
through the projections along `(1, 1, 1)` of the points `(s, t, σ (s, t))` of a plane partition `σ`,
has `m * n` edges of direction `d`. -/
private theorem ncard_inter_edgesOfDir_eq_mul (σ : PlanePartition) {m n : ℕ} {T : Set TriEdge}
    {d : Fin 3} {g : ℤ × ℤ → ℤ × ℤ} (hg : Function.Injective g)
    (hT : ∀ v, ⟨v, d⟩ ∈ T ↔ ∃ s < m, ∃ t < n, v = g (s - σ (s, t), t - σ (s, t))) :
    (T ∩ edgesOfDir d).ncard = m * n := by
  have himage : T ∩ edgesOfDir d = (fun x : ℕ × ℕ => (⟨g (x.1 - σ x, x.2 - σ x), d⟩ : TriEdge)) ''
      ↑(Finset.range m ×ˢ Finset.range n) := by
    ext ⟨v, d'⟩
    simp only [Set.mem_inter_iff, mem_edgesOfDir, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range, Prod.exists, TriEdge.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      obtain ⟨s, hs, t, ht, rfl⟩ := (hT v).1 h
      exact ⟨s, t, ⟨hs, ht⟩, rfl, rfl⟩
    · rintro ⟨s, t, ⟨hs, ht⟩, rfl, rfl⟩
      exact ⟨(hT _).2 ⟨s, hs, t, ht, rfl⟩, rfl⟩
  have hinj : Function.Injective fun x : ℕ × ℕ =>
      (⟨g (x.1 - σ x, x.2 - σ x), d⟩ : TriEdge) := fun x y h =>
    σ.injective_sub_apply (hg (TriEdge.mk.inj h).1)
  rw [himage, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_product,
    Finset.card_range, Finset.card_range]

/-- The walls of type `e₁` are indexed by their column `j` and their height `k`: the first
coordinate of the wall over column `j` at height `k` is the number of rows `i` with `k < π (i, j)`.
The wall is the front of the last of these rows, or a part of the back wall if there are none. -/
theorem mk_zero_mem_boxTiling_iff_rowConj (h : π.numRows ≤ a) : ⟨v, 0⟩ ∈ π.boxTiling a b c ↔
    ∃ j < b, ∃ k < c, v = ((π.transpose.rowConj (j, k) : ℤ) - k - 1, (j : ℤ) - k) := by
  have hwall (i j k : ℕ) : π (i, j) ≤ k ∧ (i = 0 ∨ k < π (i - 1, j)) ↔
      i = π.transpose.rowConj (j, k) := by
    have hlt (i : ℕ) : i < π.transpose.rowConj (j, k) ↔ k < π (i, j) := by simp [lt_rowConj_apply]
    have := hlt i
    have := hlt (i - 1)
    omega
  rw [mk_zero_mem_boxTiling]
  constructor
  · rintro ⟨i, -, j, hj, k, hk, hi, hi', rfl⟩
    exact ⟨j, hj, k, hk, by rw [← (hwall i j k).1 ⟨hi, hi'⟩]⟩
  · rintro ⟨j, hj, k, hk, rfl⟩
    obtain ⟨hi, hi'⟩ := (hwall _ j k).2 rfl
    exact ⟨_, (apply_le_maxPart _ _).trans (by simpa using h), j, hj, k, hk, hi, hi', rfl⟩

/-- The walls of type `e₂` are indexed by their row `i` and their height `k`: the second coordinate
of the wall over row `i` at height `k` is the number of columns `j` with `k < π (i, j)`. The wall is
the front of the last of these columns, or a part of the back wall if there are none. -/
theorem mk_one_mem_boxTiling_iff_rowConj (h : π.numCols ≤ b) : ⟨v, 1⟩ ∈ π.boxTiling a b c ↔
    ∃ i < a, ∃ k < c, v = ((i : ℤ) - k, (π.rowConj (i, k) : ℤ) - k - 1) := by
  have := mem_boxTiling_transpose (π := π.transpose) (a := b) (b := a) (c := c) (e := ⟨v, 1⟩)
  rw [transpose_transpose] at this
  rw [this]
  simp only [Equiv.swap_apply_right]
  rw [mk_zero_mem_boxTiling_iff_rowConj (by simpa using h), transpose_transpose]
  simp [Prod.ext_iff, and_comm]

variable (π) in
/-- **The number of tops.** There are `a * b` lozenges of type `e₃` seen on a plane partition in the
`a × b × c` box. -/
@[simp]
theorem ncard_boxTiling_inter_edgesOfDir_two (a b c : ℕ) :
    (π.boxTiling a b c ∩ edgesOfDir 2).ncard = a * b :=
  ncard_inter_edgesOfDir_eq_mul π (g := id) Function.injective_id fun _ => mk_two_mem_boxTiling

/-- **The number of walls facing the row axis.** There are `b * c` lozenges of type `e₁` seen on a
plane partition with at most `a` rows in the `a × b × c` box. -/
@[simp]
theorem ncard_boxTiling_inter_edgesOfDir_zero (h : π.numRows ≤ a) :
    (π.boxTiling a b c ∩ edgesOfDir 0).ncard = b * c :=
  ncard_inter_edgesOfDir_eq_mul π.transpose.rowConj (g := fun v => latticeRot v - (1, 0))
    (sub_left_injective.comp latticeRot.injective) fun v => by
      simp [mk_zero_mem_boxTiling_iff_rowConj h]

/-- **The number of walls facing the column axis.** There are `a * c` lozenges of type `e₂` seen on
a plane partition with at most `b` columns in the `a × b × c` box. -/
@[simp]
theorem ncard_boxTiling_inter_edgesOfDir_one (h : π.numCols ≤ b) :
    (π.boxTiling a b c ∩ edgesOfDir 1).ncard = a * c :=
  ncard_inter_edgesOfDir_eq_mul π.rowConj (g := fun v => (latticeRot v - (1, 0)).swap)
    (Prod.swap_injective.comp (sub_left_injective.comp latticeRot.injective)) fun v => by
      simp [mk_one_mem_boxTiling_iff_rowConj h]

/-- **The number of lozenges.** There are `a * b + b * c + c * a` lozenges seen on a plane partition
with at most `a` rows and at most `b` columns in the `a × b × c` box. -/
@[simp]
theorem ncard_boxTiling (ha : π.numRows ≤ a) (hb : π.numCols ≤ b) :
    (π.boxTiling a b c).ncard = a * b + b * c + c * a := by
  have hdir (k : Fin 3) : TriEdge.k ⁻¹' {k} = edgesOfDir k := by
    ext
    simp
  have := Set.ncard_inter_preimage_eq_sum_ncard_inter_preimage_singleton TriEdge.k
    (π.boxTiling a b c) Set.finite_univ fun _ _ => (π.finite_boxTiling a b c).inter_of_left _
  simp only [Set.preimage_univ, Set.inter_univ, Set.Finite.toFinset_univ, hdir, Fin.sum_univ_three,
    ncard_boxTiling_inter_edgesOfDir_zero ha, ncard_boxTiling_inter_edgesOfDir_one hb,
    ncard_boxTiling_inter_edgesOfDir_two] at this
  linarith

/-! ### The plane partition is determined by the lozenges -/

variable (π) in
/-- Along the diagonal of the cells `(p + n, q + n)`, the projections of the tops of the columns
move to the right: `n - π (p + n, q + n)`, which is the first coordinate of the projection minus
`p`, is strictly increasing in `n`. So the `n`-th entry on the diagonal is recovered from the
`n`-th of these projections in increasing order. -/
theorem strictMono_sub_apply_diag (p q : ℕ) :
    StrictMono fun n : ℕ => (n : ℤ) - π (p + n, q + n) := fun m n h => by
  have := π.antitone (show (p + m, q + m) ≤ (p + n, q + n) from ⟨by simp [h.le], by simp [h.le]⟩)
  dsimp only
  omega

/-- **A plane partition is determined by the lozenges seen on it** in a box containing its rows and
columns. -/
theorem injOn_boxTiling (a b c : ℕ) :
    Set.InjOn (boxTiling a b c) {π | π.numRows ≤ a ∧ π.numCols ≤ b} := by
  -- an inclusion of the sets of lozenges gives, on each diagonal of the rectangle, an inclusion of
  -- the sets of projections of the tops of the columns
  have hsub {π ρ : PlanePartition} (h : π.boxTiling a b c ⊆ ρ.boxTiling a b c) {p q : ℕ}
      (hpq : p = 0 ∨ q = 0) :
      Set.range (fun n : Fin (min (a - p) (b - q)) => (n : ℤ) - π (p + n, q + n)) ⊆
        Set.range fun n : Fin (min (a - p) (b - q)) => (n : ℤ) - ρ (p + n, q + n) := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨i, hi, j, hj, hij⟩ := mk_two_mem_boxTiling.1
      (h (mk_two_mem_boxTiling.2 ⟨p + n, by omega, q + n, by omega, rfl⟩))
    simp only [Prod.mk.injEq] at hij
    obtain ⟨m, rfl, rfl⟩ : ∃ m, i = p + m ∧ j = q + m := ⟨i - p, by omega, by omega⟩
    exact ⟨⟨m, by omega⟩, by dsimp only; omega⟩
  intro π hπ ρ hρ h
  ext i j
  by_cases hij : i < a ∧ j < b
  · have hpq : i - min i j = 0 ∨ j - min i j = 0 := by omega
    have hdiag := congrFun
      ((((π.strictMono_sub_apply_diag _ _).comp Fin.val_strictMono).range_inj_of_wellFoundedLT
        ((ρ.strictMono_sub_apply_diag _ _).comp Fin.val_strictMono)).1
        ((hsub h.subset hpq).antisymm (hsub h.superset hpq))) ⟨min i j, by omega⟩
    simpa [Nat.sub_add_cancel (min_le_left i j), Nat.sub_add_cancel (min_le_right i j)] using hdiag
  · rw [(isInBox_def.2 ⟨hπ.1, hπ.2, le_rfl⟩).apply_eq_zero hij,
      (isInBox_def.2 ⟨hρ.1, hρ.2, le_rfl⟩).apply_eq_zero hij]

end PlanePartition

end TauCeti
