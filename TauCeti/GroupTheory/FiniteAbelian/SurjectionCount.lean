/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Algebra.Group.Hom.SurjectionCount
public import TauCeti.GroupTheory.FiniteAbelian.PGroupClass.Basic
public import TauCeti.GroupTheory.FiniteAbelian.SelfDuality

import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.GroupTheory.FiniteAbelian.AutCount

/-!
# Surjections between finite abelian groups

For finite abelian groups `X` and `A`, duality identifies the number of surjections from
`X` to `A` with the number of injections from `A` to `X`. We use characters valued in
`ℚ/ℤ` and the classification by torsion counts to avoid choosing cyclic generators.

For finite abelian `p`-groups, `TauCeti.FinAbPGroupClass.surjCard_toGroup` gives a product
over the columns of the target partition. This form lets one compare the counts when one
column grows by a cell, as in the enlargement argument for Cohen–Lenstra moments.
The count vanishes exactly when a target column is longer than its source counterpart.
`TauCeti.FinAbPGroupClass.mul_pow_mul_surjCard_toGroup_le` is the comparison itself: while the
target stays inside the source diagram, adding `s` cells multiplies the count by at least
`p ^ s (1 - 1 / p)`.

We start with `TauCeti.FinAbPGroupClass.natCard_injective_toGroup`, which gives one factor
per row. Distribute the factor over the cells of the row, reserving the exclusion of the
span of earlier generators for the last cell. Reading the same product by columns separates
the unrestricted lifts from the choices of independent vectors.

## References

* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces
  and the Cohen–Lenstra conjecture over function fields*, Annals of Mathematics 183 (2016),
  §8.1 and Lemma 8.4, for the surjection moments and the enlargement problem.
-/

public section

namespace TauCeti

open Function

/-- Surjections onto a finite character group count injections into the dual of the source.
The source need not be finite. -/
theorem surjCard_characterModule (X A : Type*) [AddCommGroup X] [AddCommGroup A] [Finite A] :
    surjCard X (CharacterModule A) =
      Nat.card {f : A →+ CharacterModule X // Injective f} := by
  -- CharacterModule M unfolds to M →+ AddCircle (1 : ℚ). There is no double-flip
  -- lemma for the wrapper, but flipping twice restores both arguments definitionally.
  let e : (X →+ CharacterModule A) ≃ (A →+ CharacterModule X) :=
    ⟨AddMonoidHom.flip, AddMonoidHom.flip, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [surjCard_def]
  refine Nat.card_congr (e.subtypeEquiv fun f ↦ ?_)
  have he (a : A) (x : X) : e f a x = f x a := AddMonoidHom.flip_apply f x a
  let d := _root_.CharacterModule.dual f.toIntLinearMap
  have hd (φ : CharacterModule (CharacterModule A)) (x : X) : d φ x = φ (f x) := by
    dsimp only [d]
    rw [_root_.CharacterModule.dual_apply]
    -- The character coercion hides comp from rw. Apply comp_apply directly, since
    -- f.toIntLinearMap.toAddMonoidHom is definitionally f.
    exact AddMonoidHom.comp_apply φ f x
  have h : ⇑(e f) = d ∘ CharacterModule.evalLinearEquiv ℤ A := by
    funext a
    ext x
    rw [he, Function.comp_apply, hd, _root_.CharacterModule.evalLinearEquiv_apply_apply]
  rw [h, EquivLike.injective_comp]
  simpa only [AddMonoidHom.coe_toIntLinearMap] using
    (_root_.CharacterModule.dual_injective_iff_surjective (f := f.toIntLinearMap)).symm

/-- For finite abelian groups, surjections in one direction and injections in the other
direction are equinumerous. -/
theorem surjCard_eq_natCard_injective (X A : Type*) [AddCommGroup X] [AddCommGroup A]
    [Finite X] [Finite A] :
    surjCard X A = Nat.card {f : A →+ X // Injective f} := by
  obtain ⟨eX⟩ := AddCommGroup.nonempty_addEquiv_characterModule X
  obtain ⟨eA⟩ := AddCommGroup.nonempty_addEquiv_characterModule A
  rw [surjCard_congr (AddEquiv.refl X) eA, surjCard_characterModule]
  refine (Nat.card_congr (eX.addMonoidHomCongrRightEquiv.subtypeEquiv fun f ↦ ?_)).symm
  rw [AddEquiv.addMonoidHomCongrRightEquiv_apply, AddMonoidHom.coe_comp,
    AddEquiv.coe_toAddMonoidHom]
  exact (eX.injective.of_comp_iff f).symm

namespace FinAbPGroupClass

open YoungDiagram Finset

variable {p : ℕ}

-- In row j only the last cell has to avoid the span of the preceding j generators.
private def cellFactor (p : ℕ) (x a : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  if c.1 < a.colLen (c.2 + 1) then p ^ x.colLen c.2 else p ^ x.colLen c.2 - p ^ c.1

private theorem prod_cellFactor_row (p : ℕ) (x a : YoungDiagram) {j : ℕ} (hj : j < a.colLen 0) :
    ∏ i ∈ range (a.rowLen j), cellFactor p x a (j, i) =
      p ^ (∑ i ∈ range (a.rowLen j), x.colLen i) -
        p ^ j * p ^ (∑ i ∈ range (a.rowLen j - 1), x.colLen i) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (rowLen_pos_iff.mpr hj).ne'
  have h (i : ℕ) : j < a.colLen (i + 1) ↔ i < k := by
    rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, hk, Nat.succ_lt_succ_iff]
  rw [hk, prod_range_succ, sum_range_succ, Nat.succ_sub_one]
  have hf : ∏ i ∈ range k, cellFactor p x a (j, i) = p ^ ∑ i ∈ range k, x.colLen i := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun i hi ↦ ite_eq_left ((h i).mpr (mem_range.mp hi))
  rw [hf, cellFactor, ite_eq_right ((h k).not.mpr (lt_irrefl _))]
  rw [pow_add, Nat.mul_sub, mul_comm _ (p ^ j)]

private theorem surjCard_toGroup_eq_prod_cells (hp : p.Prime) (X A : FinAbPGroupClass) :
    surjCard (toGroup p X) (toGroup p A) =
      ∏ c ∈ (ofPartition A.2).cells, cellFactor p (ofPartition X.2) (ofPartition A.2) c := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [surjCard_eq_natCard_injective, natCard_injective_toGroup hp,
    prod_cells_eq_prod_range _ le_rfl]
  -- The exponent in the torsion count is the size of the first k columns.
  simp only [card_torsionBy_pow, ← Nat.Partition.sum_take_sort_conjugate_parts,
    ← sum_range_rowLen_ofPartition, ofPartition_conjugate, rowLen_transpose]
  simp only [← rowLens_ofPartition_eq_sort_parts, Fin.getElem_fin, get_rowLens]
  have hrows : (A.2.parts.sort (· ≥ ·)).length = (ofPartition A.2).colLen 0 := by
    rw [Multiset.length_sort, colLen_zero_ofPartition]
  rw [← hrows, ← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun j _ ↦ ?_
  exact (prod_cellFactor_row p _ _ (j.isLt.trans_eq hrows)).symm

private theorem prod_cellFactor_col (p : ℕ) (x a : YoungDiagram) (i : ℕ) :
    ∏ j ∈ range (a.colLen i), cellFactor p x a (j, i) =
      p ^ (x.colLen i * a.colLen (i + 1)) *
        ∏ j ∈ Ico (a.colLen (i + 1)) (a.colLen i), (p ^ x.colLen i - p ^ j) := by
  rw [← prod_range_mul_prod_Ico _ (a.colLen_anti i (i + 1) (Nat.le_succ _))]
  congr 1
  · rw [pow_mul, pow_eq_prod_const (p ^ x.colLen i)]
    exact prod_congr rfl fun j hj ↦ ite_eq_left (mem_range.mp hj)
  · exact prod_congr rfl fun j hj ↦ ite_eq_right (not_lt.mpr (mem_Ico.mp hj).1)

/-- **Exact surjection count by conjugate partitions.** Write `xᵢ` and `aᵢ` for the lengths
of column `i` of the source and target diagrams, starting at `i = 0`. The factor at `i` is
`p^(xᵢ aᵢ₊₁) ∏_{aᵢ₊₁ ≤ j < aᵢ} (p^xᵢ - p^j)`. Any bound `N` on the largest target part
suffices, so several targets can be compared over the same range. -/
theorem surjCard_toGroup (hp : p.Prime) (X A : FinAbPGroupClass) {N : ℕ}
    (hN : (ofPartition A.2).rowLen 0 ≤ N) :
    surjCard (toGroup p X) (toGroup p A) =
      ∏ i ∈ range N, p ^ ((ofPartition X.2).colLen i * (ofPartition A.2).colLen (i + 1)) *
        ∏ j ∈ Ico ((ofPartition A.2).colLen (i + 1)) ((ofPartition A.2).colLen i),
          (p ^ (ofPartition X.2).colLen i - p ^ j) := by
  let a := ofPartition A.2
  have h : a.transpose.colLen 0 ≤ N := by rwa [colLen_transpose]
  have ht := a.prod_cells_transpose (fun c ↦ cellFactor p (ofPartition X.2) a c.swap)
  rw [prod_cells_eq_prod_range _ h] at ht
  simp only [Prod.swap_swap, rowLen_transpose, Prod.swap_prod_mk] at ht
  rw [surjCard_toGroup_eq_prod_cells hp, ← ht]
  exact prod_congr rfl fun i _ ↦ prod_cellFactor_col p _ _ i

/-- **Surjections onto elementary abelian groups.** If `X` has `p`-rank `k`, the number of parts of
its partition, then it has `∏_{j < r} (p ^ k - p ^ j)` surjections onto `(ℤ/p) ^ r`. -/
theorem surjCard_toGroup_columnClass (hp : p.Prime) (X : FinAbPGroupClass) (r : ℕ) :
    surjCard (toGroup p X) (toGroup p (columnClass r)) =
      ∏ j ∈ range r, (p ^ X.2.parts.card - p ^ j) := by
  have h₀ : (ofPartition (columnClass r).2).colLen 0 = r := by
    rw [colLen_zero_ofPartition, snd_columnClass, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_replicate, fst_columnClass]
  have h₁ : (ofPartition (columnClass r).2).colLen 1 = 0 := by
    rw [colLen_ofPartition, snd_columnClass, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_eq_zero, Multiset.filter_eq_nil]
    exact fun i hi ↦ (Multiset.eq_of_mem_replicate hi).not_gt
  have hN : (ofPartition (columnClass r).2).rowLen 0 ≤ 1 := by
    rw [snd_columnClass]
    exact rowLen_ofPartition_ones_le_one _ _
  rw [surjCard_toGroup hp X _ hN, prod_range_one, h₀, h₁, mul_zero, pow_zero, one_mul,
    colLen_zero_ofPartition, range_eq_Ico]

/-- The surjection count is positive precisely when the target diagram fits in the source.
Equivalently, every conjugate-partition coordinate of the target is at most the
corresponding coordinate of the source (`YoungDiagram.colLen_le_of_le`). -/
theorem surjCard_toGroup_pos_iff (hp : p.Prime) (X A : FinAbPGroupClass) :
    0 < surjCard (toGroup p X) (toGroup p A) ↔ ofPartition A.2 ≤ ofPartition X.2 := by
  rw [surjCard_toGroup_eq_prod_cells hp, Nat.pos_iff_ne_zero, prod_ne_zero_iff]
  let a := ofPartition A.2
  let x := ofPartition X.2
  constructor
  · -- Test the last cell of every nonempty row.
    intro h
    apply le_of_forall_rowLen_le
    intro j
    rcases Nat.eq_zero_or_pos (a.rowLen j) with hj | hj
    · exact hj.le.trans (Nat.zero_le _)
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hc : (j, i) ∈ a := mem_iff_lt_rowLen.mpr (by omega)
    have hn : ¬ j < a.colLen (i + 1) := by
      rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, hi]
      exact lt_irrefl _
    have hne : cellFactor p x a (j, i) ≠ 0 := h _ hc
    rw [cellFactor, ite_eq_right hn, ← Nat.pos_iff_ne_zero, tsub_pos_iff_lt,
      Nat.pow_lt_pow_iff_right hp.one_lt, ← mem_iff_lt_colLen, mem_iff_lt_rowLen] at hne
    exact hi.le.trans hne
  · rintro h ⟨j, i⟩ hc
    have hj : j < x.colLen i := mem_iff_lt_colLen.mp (h hc)
    simp only [cellFactor]
    split
    · exact pow_ne_zero _ hp.ne_zero
    · exact (Nat.sub_pos_of_lt ((Nat.pow_lt_pow_iff_right hp.one_lt).mpr hj)).ne'

/-- **Column obstruction.** A surjection is impossible exactly when some column of the
target is longer than the corresponding column of the source. -/
theorem surjCard_toGroup_eq_zero_iff (hp : p.Prime) (X A : FinAbPGroupClass) :
    surjCard (toGroup p X) (toGroup p A) = 0 ↔
      ∃ i, (ofPartition X.2).colLen i < (ofPartition A.2).colLen i := by
  rw [← Nat.le_zero, ← not_lt, surjCard_toGroup_pos_iff hp, ← transpose_le_iff,
    le_iff_forall_rowLen_le]
  simp only [rowLen_transpose, not_forall, not_le]

/-- For diagrams `a ⊆ x`, every cell of `a` has a factor at least `p`, except possibly the last
cell of the first row. -/
private theorem le_cellFactor (hp : p.Prime) {x a : YoungDiagram} (h : a ≤ x) {c : ℕ × ℕ}
    (hc : c ∈ a) (hne : c ≠ (0, a.rowLen 0 - 1)) : p ≤ cellFactor p x a c := by
  obtain ⟨j, i⟩ := c
  have hj : j < x.colLen i := mem_iff_lt_colLen.1 (h hc)
  simp only [cellFactor]
  split_ifs with hi
  · exact Nat.le_self_pow (Nat.ne_zero_of_lt hj) p
  · -- The cell is the last one of its row, so that row is not the first one.
    have hj₀ : j ≠ 0 := by
      rintro rfl
      rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen] at hi
      rw [mem_iff_lt_rowLen] at hc
      exact hne (by rw [Prod.mk.injEq]; omega)
    calc p ≤ p ^ j * (p - 1) :=
          (Nat.le_self_pow hj₀ p).trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.one_lt))
      _ = p ^ (j + 1) - p ^ j := by rw [Nat.mul_sub_one, pow_succ]
      _ ≤ _ := Nat.sub_le_sub_right (Nat.pow_le_pow_right hp.pos hj) _

/-- For diagrams `a ⊆ x`, every cell of `a` has a factor at least `p - 1`. -/
private theorem sub_one_le_cellFactor (hp : p.Prime) {x a : YoungDiagram} (h : a ≤ x) {c : ℕ × ℕ}
    (hc : c ∈ a) : p - 1 ≤ cellFactor p x a c := by
  rcases eq_or_ne c (0, a.rowLen 0 - 1) with rfl | hne
  · have h₀ : 0 < x.colLen (a.rowLen 0 - 1) := mem_iff_lt_colLen.1 (h hc)
    have hpow := Nat.le_self_pow h₀.ne' p
    simp only [cellFactor, pow_zero]
    split_ifs <;> omega
  · exact (Nat.sub_le _ _).trans (le_cellFactor hp h hc hne)

/-- **Growing the target.** Let the target diagram `A` be contained in `B`, and `B` in the source
diagram `X`, and let `s = |B| - |A|` be the number of added cells. Then
`(p - 1) p ^ s |Sur(X, A)| ≤ p |Sur(X, B)|`: each added cell multiplies the number of surjections
from `X` by at least `p`, except that the last cell of the first row may contribute only
`p - 1`. -/
theorem mul_pow_mul_surjCard_toGroup_le (hp : p.Prime) {X A B : FinAbPGroupClass}
    (hAB : ofPartition A.2 ≤ ofPartition B.2) (hBX : ofPartition B.2 ≤ ofPartition X.2) :
    (p - 1) * p ^ (B.1 - A.1) * surjCard (toGroup p X) (toGroup p A) ≤
      p * surjCard (toGroup p X) (toGroup p B) := by
  set x := ofPartition X.2
  set b := ofPartition B.2
  rw [surjCard_toGroup_eq_prod_cells hp, surjCard_toGroup_eq_prod_cells hp,
    ← prod_sdiff (cells_subset_iff.2 hAB), ← mul_assoc]
  have hcard := card_cells_sdiff hAB
  rw [card_ofPartition, card_ofPartition] at hcard
  rw [← hcard]
  set D := b.cells \ (ofPartition A.2).cells
  have hD {c : ℕ × ℕ} (hc : c ∈ D) : c ∈ b := (mem_cells c).1 (mem_sdiff.1 hc).1
  refine Nat.mul_le_mul ?_ (prod_le_prod fun c _ ↦ ?_)
  · by_cases hd : (0, b.rowLen 0 - 1) ∈ D
    · -- Separate the last cell of the first row from the other added cells.
      rw [← mul_prod_erase _ _ hd, ← card_erase_add_one hd, pow_succ', mul_left_comm]
      gcongr
      · exact sub_one_le_cellFactor hp hBX (hD hd)
      · exact pow_card_le_prod _ _ _ fun c hc ↦
          le_cellFactor hp hBX (hD (mem_of_mem_erase hc)) (ne_of_mem_erase hc)
    · exact Nat.mul_le_mul (Nat.sub_le _ _) (pow_card_le_prod _ _ _ fun c hc ↦
        le_cellFactor hp hBX (hD hc) fun h ↦ hd (h ▸ hc))
  · -- The cells of `A` have to avoid fewer generators once columns have grown.
    have hcol := colLen_le_of_le hAB (c.2 + 1)
    unfold cellFactor
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (h₁.trans_le hcol) h₂
    · exact Nat.sub_le _ _
    · exact le_rfl

end FinAbPGroupClass

end TauCeti
