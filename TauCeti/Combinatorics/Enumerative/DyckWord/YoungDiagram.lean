/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.Enumerative.DyckWord.AreaSequence
public import TauCeti.Combinatorics.Young.Corner
public import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Combinatorics.Enumerative.DyckWord.LevelCount

/-!
# Dyck paths and the Young diagrams inside a staircase

The cells of the `n × n` square to the left of a Dyck path of size `n` form a Young diagram, whose
row lengths are the coareas of the path read from the top row down.
This identifies the Dyck paths of size `n` with the Young diagrams inside the staircase with rows
`n - 1, …, 1, 0`. Under this correspondence the area of row `n - 1 - j` of the path is
`n - 1 - (rowLen j + j)`, so the number of Dyck paths with prescribed areas of the rows
(`TauCeti.DyckArea.card_filter_map_eq`) becomes the number of Young diagrams with a prescribed
multiset of values `rowLen j + j`. For Ferrers boards this multiset determines, and is determined
by, the rook numbers, so this is the count of the Ferrers boards rook equivalent to a given one.

## Main definitions

* `TauCeti.DyckArea.toYoungDiagram`, `TauCeti.DyckArea.ofYoungDiagram`: the diagram of a Dyck path
  and the Dyck path of a diagram, bundled as `TauCeti.DyckArea.equivYoungDiagram`.
* `TauCeti.DyckArea.corners`: removable diagram corners in path coordinates.

## Main results

* `YoungDiagram.ncard_setOf_map_rowLen_add_eq`: the number of Young diagrams `ν` with at most `m`
  rows and a given multiset of values `ν.rowLen j + j`, for `j < m`, as a product of multiset
  coefficients.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §2.4, Theorem 2.4.4.
* J. R. Goldman, J. T. Joichi and D. E. White, *Rook theory I: Rook equivalence of Ferrers boards*,
  Proc. Amer. Math. Soc. 52 (1975), 485–492.
* C. Defant, AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0),
  `EnumerativeCombinatorics/InclusionExclusion/ShiftedSequenceCount.lean`:
  `YoungDiagram.ncard_setOf_map_rowLen_add_eq` corresponds to
  `EnumerativeCombinatorics.ncard_pairwise_shift_multiset_eq`, which counts weakly increasing lists
  instead of Young diagrams.
-/

public section

open Finset

namespace TauCeti

namespace DyckArea

variable {n : ℕ}

/-- The Young diagram of the cells to the left of a Dyck path of size `n`, read from the top row
down: its row `n - 1 - j` has length `a.coarea j`, the number of East steps before the `j`-th North
step. -/
def toYoungDiagram (a : DyckArea n) : YoungDiagram :=
  .ofRowLensFin (fun j ↦ a.coarea j.rev) (a.coarea_monotone.comp_antitone Fin.rev_anti)

@[simp]
theorem rowLen_toYoungDiagram (a : DyckArea n) (j : Fin n) :
    a.toYoungDiagram.rowLen j = a.coarea j.rev :=
  YoungDiagram.rowLen_ofRowLensFin _ _ j

@[simp]
theorem rowLen_toYoungDiagram_eq_zero_of_le (a : DyckArea n) {i : ℕ} (hi : n ≤ i) :
    a.toYoungDiagram.rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

/-- The diagram of a Dyck path of size `n` has at most `n` rows. -/
theorem colLen_zero_toYoungDiagram_le (a : DyckArea n) : a.toYoungDiagram.colLen 0 ≤ n :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- The number of cells of the diagram of a Dyck path is the sum of the coareas of its rows. -/
@[simp]
theorem card_toYoungDiagram (a : DyckArea n) : a.toYoungDiagram.card = ∑ j, a.coarea j := by
  simpa [toYoungDiagram] using Equiv.sum_comp Fin.revPerm a.coarea

/-- The diagram of a Dyck path of size `n` lies inside the staircase with rows `n - 1, …, 1, 0`. -/
theorem rowLen_toYoungDiagram_add_lt (a : DyckArea n) {i : ℕ} (hi : i < n) :
    a.toYoungDiagram.rowLen i + i < n := by
  have := a.rowLen_toYoungDiagram ⟨i, hi⟩
  rw [coarea_def, Fin.val_rev] at this
  dsimp only at this
  omega

/-- The Dyck path of size `n` whose cells to the left form the diagram `μ`: the area of its row
`j` is `j - μ.rowLen (n - 1 - j)`. Cells of `μ` outside the staircase with rows `n - 1, …, 1, 0`
are ignored. -/
def ofYoungDiagram (n : ℕ) (μ : YoungDiagram) : DyckArea n where
  toFun j := j - μ.rowLen j.rev
  toFun_eq_zero' j hj := by simp [hj]
  toFun_le_add_one' i j hij := by
    have := μ.rowLen_anti j.rev i.rev (by simp only [Fin.val_rev]; omega)
    omega

@[simp]
theorem ofYoungDiagram_apply (μ : YoungDiagram) (j : Fin n) :
    ofYoungDiagram n μ j = j - μ.rowLen j.rev :=
  (rfl)

/-- The coareas of the Dyck path of `μ` are the row lengths of `μ`, cut off at the staircase. -/
@[simp]
theorem coarea_ofYoungDiagram (μ : YoungDiagram) (j : Fin n) :
    (ofYoungDiagram n μ).coarea j = min (j : ℕ) (μ.rowLen j.rev) := by
  rw [coarea_def, ofYoungDiagram_apply]
  omega

@[simp]
theorem ofYoungDiagram_toYoungDiagram (a : DyckArea n) : ofYoungDiagram n a.toYoungDiagram = a := by
  ext j
  have := a.apply_add_coarea j
  rw [ofYoungDiagram_apply, rowLen_toYoungDiagram, Fin.rev_rev]
  omega

theorem toYoungDiagram_injective : Function.Injective (toYoungDiagram (n := n)) :=
  Function.LeftInverse.injective ofYoungDiagram_toYoungDiagram

@[simp]
theorem toYoungDiagram_inj {a b : DyckArea n} : a.toYoungDiagram = b.toYoungDiagram ↔ a = b :=
  toYoungDiagram_injective.eq_iff

/-- A diagram inside the staircase with rows `n - 1, …, 1, 0` is the diagram of its Dyck path. -/
theorem toYoungDiagram_ofYoungDiagram {μ : YoungDiagram}
    (hμ : ∀ i < μ.colLen 0, μ.rowLen i + i < n) : (ofYoungDiagram n μ).toYoungDiagram = μ := by
  have key : (fun j : Fin n ↦ (ofYoungDiagram n μ).coarea j.rev) = fun j : Fin n ↦ μ.rowLen j := by
    funext j
    have := hμ j
    rw [← YoungDiagram.rowLen_pos_iff] at this
    rw [coarea_ofYoungDiagram, Fin.rev_rev, Fin.val_rev]
    omega
  simp only [toYoungDiagram, key]
  exact YoungDiagram.ofRowLensFin_rowLen μ (not_lt.1 fun h ↦ by have := hμ n h; omega)

/-- **Dyck paths of size `n` are the Young diagrams inside the staircase** with rows
`n - 1, …, 1, 0`, that is, the diagrams `μ` with `μ.rowLen i + i < n` for each nonempty row `i`. -/
def equivYoungDiagram (n : ℕ) :
    DyckArea n ≃ {μ : YoungDiagram // ∀ i < μ.colLen 0, μ.rowLen i + i < n} where
  toFun a := ⟨a.toYoungDiagram, fun _ hi ↦
    a.rowLen_toYoungDiagram_add_lt (hi.trans_le a.colLen_zero_toYoungDiagram_le)⟩
  invFun μ := ofYoungDiagram n μ
  left_inv := ofYoungDiagram_toYoungDiagram
  right_inv μ := Subtype.ext (toYoungDiagram_ofYoungDiagram μ.property)

@[simp]
theorem equivYoungDiagram_apply_coe (a : DyckArea n) :
    (equivYoungDiagram n a : YoungDiagram) = a.toYoungDiagram :=
  (rfl)

@[simp]
theorem equivYoungDiagram_symm_apply
    (μ : {μ : YoungDiagram // ∀ i < μ.colLen 0, μ.rowLen i + i < n}) :
    (equivYoungDiagram n).symm μ = ofYoungDiagram n μ :=
  (rfl)

variable (a : DyckArea n)

/-- Outer corners of the cell set: the last column before the path in a row where
that column has just been crossed by an East step. -/
def corners : Finset (Fin n × Fin n) :=
  {c | (c.2.rev.val, c.1.val) ∈ a.toYoungDiagram.corners}

/-- Reversing the row index identifies path corners with removable diagram corners. -/
theorem mem_corners_iff_mem_toYoungDiagram_corners {c : Fin n × Fin n} :
    c ∈ a.corners ↔ (c.2.rev.val, c.1.val) ∈ a.toYoungDiagram.corners := by
  simp only [corners, mem_filter, mem_univ, true_and]

@[simp]
theorem mem_corners {c : Fin n × Fin n} :
    c ∈ a.corners ↔ c.1.val < a.coarea c.2 ∧
      (∀ i : Fin n, i.val < a.coarea c.2 → i ≤ c.1) ∧ ∀ j < c.2, a.coarea j ≤ c.1.val := by
  simp only [mem_corners_iff_mem_toYoungDiagram_corners, YoungDiagram.mem_corners,
    YoungDiagram.isCorner_def, YoungDiagram.mem_iff_lt_rowLen, rowLen_toYoungDiagram,
    Fin.rev_rev, not_lt]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · constructor
    · intro h i hi
      omega
    · intro h
      by_contra! hlt
      have := a.apply_add_coarea c.2
      have := h ⟨c.1.val + 1, by omega⟩ hlt
      exact (Nat.not_succ_le_self _ this)
  · constructor
    · intro h j hj
      rw [← Fin.rev_rev j, ← rowLen_toYoungDiagram]
      exact (a.toYoungDiagram.rowLen_anti _ _ (Fin.rev_lt_rev.mpr hj)).trans h
    · intro h
      by_cases hl : c.2.rev.val + 1 < n
      · let j : Fin n := ⟨c.2.rev.val + 1, hl⟩
        rw [show c.2.rev.val + 1 = j.val from rfl, rowLen_toYoungDiagram]
        apply h
        rw [← Fin.rev_lt_rev, Fin.rev_rev]
        exact Nat.lt_succ_self _
      · rw [rowLen_toYoungDiagram_eq_zero_of_le _ (by omega)]
        exact Nat.zero_le _

theorem disjoint_corners_areaCells : Disjoint a.corners a.areaCells := by
  exact disjoint_left.mpr fun _ hc he => (a.mem_corners.mp hc).1.not_ge (a.mem_areaCells.mp he).1

end DyckArea

end TauCeti

namespace YoungDiagram

open TauCeti

/-! ### Diagrams with a given multiset of values `rowLen j + j` -/

variable {m : ℕ} {M : Multiset ℕ}

/-- The area of row `m - 1 - j` of the Dyck path of `μ` is `m - 1 - (μ.rowLen j + j)`. -/
private theorem map_ofYoungDiagram (μ : YoungDiagram) (m : ℕ) :
    univ.val.map (DyckArea.ofYoungDiagram m μ) =
      ((range m).val.map fun j ↦ μ.rowLen j + j).map (m - 1 - ·) := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, map_val, Multiset.map_map,
    Multiset.map_map]
  conv_lhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, Fin.revPerm_apply, DyckArea.ofYoungDiagram_apply, Fin.rev_rev,
    Fin.val_rev, Fin.valEmbedding_apply]
  omega

/-- The diagrams with at most `m` rows and multiset `M` of values `rowLen j + j` are the diagrams of
the Dyck paths whose rows have the areas `m - 1 - x`, for `x` in `M`. -/
private theorem setOf_map_rowLen_add_eq (hM : ∀ x ∈ M, x < m) :
    {ν : YoungDiagram | ν.colLen 0 ≤ m ∧ (range m).val.map (fun j ↦ ν.rowLen j + j) = M} =
      DyckArea.toYoungDiagram '' {a : DyckArea m | univ.val.map a = M.map (m - 1 - ·)} := by
  have hinv {N : Multiset ℕ} (hN : ∀ x ∈ N, x < m) :
      (N.map (m - 1 - ·)).map (m - 1 - ·) = N := by
    rw [Multiset.map_map]
    refine (Multiset.map_congr rfl fun x hx ↦ ?_).trans N.map_id
    have := hN x hx
    simp only [Function.comp_apply, id_eq]
    omega
  ext ν
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hm, h⟩
    exact ⟨DyckArea.ofYoungDiagram m ν, by rw [map_ofYoungDiagram, h],
      DyckArea.toYoungDiagram_ofYoungDiagram fun i hi ↦
        hM _ (h ▸ Multiset.mem_map_of_mem _ (mem_range.2 (hi.trans_le hm)))⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a.colLen_zero_toYoungDiagram_le, ?_⟩
    have h := map_ofYoungDiagram a.toYoungDiagram m
    rw [DyckArea.ofYoungDiagram_toYoungDiagram, ha] at h
    rw [← hinv hM, h, hinv]
    simpa using fun j ↦ a.rowLen_toYoungDiagram_add_lt

/-- **The number of Young diagrams with a given multiset of values `rowLen j + j`.** Let `M` be a
multiset of `m` natural numbers smaller than `m`, and let `aᵢ` be the number of its elements `x`
with `x + 1 + i = m`. Then the number of Young diagrams `ν` with at most `m` rows for which `M` is
the multiset of the `ν.rowLen j + j`, for `j < m`, is `∏_{i < m} ((aᵢ, aᵢ₊₁))`, where
`((a, b)) = Nat.multichoose a b`. -/
theorem ncard_setOf_map_rowLen_add_eq (hn : M.card = m) (hM : ∀ x ∈ M, x < m) :
    {ν : YoungDiagram | ν.colLen 0 ≤ m ∧
      (range m).val.map (fun j ↦ ν.rowLen j + j) = M}.ncard =
    ∏ i ∈ range m,
      (M.countP (· + 1 + i = m)).multichoose (M.countP (· + 1 + (i + 1) = m)) := by
  have hcount (i : ℕ) : (M.map (m - 1 - ·)).count i = M.countP (· + 1 + i = m) := by
    rw [Multiset.count_map, Multiset.countP_eq_card_filter]
    refine congrArg _ (Multiset.filter_congr fun x hx ↦ ?_)
    have := hM x hx
    omega
  have hle : ∀ x ∈ M.map (m - 1 - ·), x ≤ m := fun x hx ↦ by
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
    omega
  rw [setOf_map_rowLen_add_eq hM, Set.ncard_image_of_injective _ DyckArea.toYoungDiagram_injective,
    ← coe_filter_univ, Set.ncard_coe_finset, DyckArea.card_filter_map_eq (by simpa using hn) hle]
  simp only [hcount]

end YoungDiagram
