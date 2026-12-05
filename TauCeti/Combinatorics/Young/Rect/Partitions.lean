/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Rect.Basic
public import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.Combinatorics.Young.OfRowLens
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset

/-!
# Partitions in a rectangle

The Young diagrams contained in a rectangle with `d` rows and `m` columns are in bijection
with the `d`-element subsets of `Fin (d + m)`: take the beta-numbers relative to `d` rows.
Consequently there are `(d + m).choose d` such diagrams. These are the indices of the
rectangular Schur basis in Grassmannian presentations.

The rotated complement in the rectangle is again a Young diagram. It reverses containment,
is involutive, and takes a diagram of size `k` to one of size `d * m - k`. This is the
complement operation used to index complementary Schur classes.

The beta-number convention is that of I. G. Macdonald, *Symmetric Functions and Hall
Polynomials*, Chapter I, §1, Example 1, as in `YoungDiagram.betaNumber`.
-/

public section

namespace YoungDiagram

open Finset

variable {d m : ℕ}

/-- The beta-numbers of a diagram in a `d × m` rectangle, viewed as elements of
`Fin (d + m)`. The row index is read from top to bottom, so this family decreases. -/
def rectBeta (μ : Set.Iic (rect d m)) (i : Fin d) : Fin (d + m) :=
  ⟨μ.val.betaNumber d i, by
    have hm := (le_rect_iff.mp μ.property).2
    have := μ.val.rowLen_anti 0 i (Nat.zero_le _)
    simp only [betaNumber_def]
    omega⟩

/-- The value of a bounded beta-number is the row length plus its staircase shift. -/
@[simp] theorem rectBeta_val (μ : Set.Iic (rect d m)) (i : Fin d) :
    (rectBeta μ i : ℕ) = μ.val.betaNumber d i := (rfl)

/-- The bounded beta-numbers strictly decrease. -/
theorem strictAnti_rectBeta (μ : Set.Iic (rect d m)) : StrictAnti (rectBeta μ) :=
  fun _ j hij ↦ Fin.lt_def.mpr (μ.val.betaNumber_lt_betaNumber hij j.isLt)

/-- The beta-number subset of a rectangular diagram. -/
def rectBetaSet (μ : Set.Iic (rect d m)) : Finset (Fin (d + m)) :=
  univ.image (rectBeta μ)

/-- Membership in the beta-number subset is membership in the bounded beta-number family. -/
@[simp] theorem mem_rectBetaSet (μ : Set.Iic (rect d m)) (k : Fin (d + m)) :
    k ∈ rectBetaSet μ ↔ ∃ i, rectBeta μ i = k := by
  simp [rectBetaSet]

/-- The beta-number subset has one element for each row, including empty rows. -/
@[simp] theorem card_rectBetaSet (μ : Set.Iic (rect d m)) : (rectBetaSet μ).card = d := by
  rw [rectBetaSet, card_image_of_injective _ (strictAnti_rectBeta μ).injective, card_univ,
    Fintype.card_fin]

/-- The increasing enumeration of the beta-number subset reads the rows in reverse order. -/
@[simp] theorem orderEmbOfFin_rectBetaSet (μ : Set.Iic (rect d m)) (i : Fin d) :
    (rectBetaSet μ).orderEmbOfFin (card_rectBetaSet μ) i = rectBeta μ i.rev := by
  have h := Finset.orderEmbOfFin_unique (card_rectBetaSet μ)
    (fun j : Fin d ↦ (mem_rectBetaSet μ _).mpr ⟨j.rev, rfl⟩)
    (fun _ _ hij ↦ strictAnti_rectBeta μ (Fin.rev_strictAnti hij))
  exact (congrFun h i).symm

/-- A rectangular diagram is determined by its beta-number subset. -/
theorem rectBetaSet_injective : Function.Injective (rectBetaSet (d := d) (m := m)) := by
  intro μ ν h
  have hrange : Set.range (rectBeta μ) = Set.range (rectBeta ν) := by
    ext k
    simp only [Set.mem_range, ← mem_rectBetaSet, h]
  have heq := ((strictAnti_rectBeta μ).range_inj_of_wellFoundedGT
    (strictAnti_rectBeta ν)).mp hrange
  apply Subtype.ext
  apply eq_of_betaNumber_eq (le_rect_iff.mp μ.property).1 (le_rect_iff.mp ν.property).1
  intro i hi
  exact congrArg Fin.val (congrFun heq ⟨i, hi⟩)

private theorem exists_rectBetaSet (s : Finset (Fin (d + m))) (hs : s.card = d) :
    ∃ μ : Set.Iic (rect d m), rectBetaSet μ = s := by
  let f : Fin d → Fin (d + m) := fun i ↦ s.orderEmbOfFin hs i.rev
  have hf : StrictAnti (fun i ↦ (f i : ℕ)) :=
    Fin.val_strictMono.comp_strictAnti ((s.orderEmbOfFin hs).strictMono.comp_strictAnti
      Fin.rev_strictAnti)
  obtain ⟨μ, hμ, hb⟩ := exists_eq_betaNumber_of_strictAnti hf
  have hwidth : μ.rowLen 0 ≤ m := by
    by_cases hd : 0 < d
    · have hb0 := hb ⟨0, hd⟩
      have hlt := (f ⟨0, hd⟩).isLt
      simp only [betaNumber_def, Nat.sub_zero] at hb0
      omega
    · have := rowLen_eq_zero_iff.mpr (by omega : μ.colLen 0 ≤ 0)
      omega
  refine ⟨⟨μ, le_rect_iff.mpr ⟨hμ, hwidth⟩⟩, ?_⟩
  ext k
  rw [mem_rectBetaSet]
  constructor
  · rintro ⟨i, rfl⟩
    have heq : rectBeta ⟨μ, le_rect_iff.mpr ⟨hμ, hwidth⟩⟩ i = f i :=
      Fin.ext (hb i)
    rw [heq]
    exact s.orderEmbOfFin_mem hs i.rev
  · intro hk
    obtain ⟨j, hj⟩ := (s.range_orderEmbOfFin hs ▸ hk : k ∈ Set.range (s.orderEmbOfFin hs))
    refine ⟨j.rev, Fin.ext ?_⟩
    simp only [rectBeta_val, hb, f, Fin.rev_rev, hj]

/-- Rectangular diagrams correspond to fixed-cardinality subsets by their beta-numbers. -/
noncomputable def rectEquivFinset (d m : ℕ) :
    Set.Iic (rect d m) ≃ {s : Finset (Fin (d + m)) // s.card = d} :=
  Equiv.ofBijective (fun μ ↦ ⟨rectBetaSet μ, card_rectBetaSet μ⟩)
    ⟨fun _ _ h ↦ rectBetaSet_injective (congrArg Subtype.val h), fun ⟨s, hs⟩ ↦ by
      obtain ⟨μ, hμ⟩ := exists_rectBetaSet s hs
      exact ⟨μ, Subtype.ext hμ⟩⟩

/-- The rectangular-subset correspondence sends a diagram to its beta-number subset. -/
@[simp] theorem rectEquivFinset_apply (μ : Set.Iic (rect d m)) :
    (rectEquivFinset d m μ).val = rectBetaSet μ := (rfl)

/-- The inverse correspondence has the prescribed beta-number subset. -/
@[simp] theorem rectBetaSet_rectEquivFinset_symm
    (s : {s : Finset (Fin (d + m)) // s.card = d}) :
    rectBetaSet ((rectEquivFinset d m).symm s) = s.val :=
  congrArg Subtype.val ((rectEquivFinset d m).apply_symm_apply s)

/-- There are finitely many diagrams in a rectangle. -/
noncomputable instance (d m : ℕ) : Fintype (Set.Iic (rect d m)) :=
  Fintype.ofEquiv _ (rectEquivFinset d m).symm

/-- The number of Young diagrams in a `d × m` rectangle is a binomial coefficient. -/
theorem natCard_le_rect (d m : ℕ) : Nat.card (Set.Iic (rect d m)) = (d + m).choose d := by
  rw [Nat.card_congr (rectEquivFinset d m), Nat.card_eq_fintype_card, Fintype.card_finset_len,
    Fintype.card_fin]

/-- The complement of a diagram, rotated by a half-turn inside its bounding rectangle.
Its row lengths are `m - μ.rowLen (d - 1 - i)`. -/
def rectComplement (μ : Set.Iic (rect d m)) : Set.Iic (rect d m) := by
  let f : Fin d → ℕ := fun i ↦ m - μ.val.rowLen i.rev
  have hf : Antitone f := by
    intro i j hij
    exact Nat.sub_le_sub_left (μ.val.rowLen_anti j.rev i.rev (Fin.rev_le_rev.mpr hij)) m
  refine ⟨ofRowLensFin f hf, le_rect_iff.mpr ⟨colLen_zero_ofRowLensFin_le f hf, ?_⟩⟩
  by_cases hd : 0 < d
  · exact (rowLen_ofRowLensFin f hf ⟨0, hd⟩).trans_le (Nat.sub_le ..)
  · rw [rowLen_ofRowLensFin_eq_zero_of_le f hf (by omega : d ≤ 0)]
    exact Nat.zero_le _

/-- Row lengths of the rotated rectangular complement. -/
@[simp] theorem rowLen_rectComplement (μ : Set.Iic (rect d m)) (i : Fin d) :
    (rectComplement μ).val.rowLen i = m - μ.val.rowLen i.rev :=
  rowLen_ofRowLensFin _ _ i

/-- A cell is in the rotated complement exactly when its half-turn lies outside the
original diagram, with both cells taken inside the bounding rectangle. -/
@[simp] theorem mem_rectComplement_iff (μ : Set.Iic (rect d m)) (p : ℕ × ℕ) :
    p ∈ (rectComplement μ).val ↔
      p.1 < d ∧ p.2 < m ∧ (d - 1 - p.1, m - 1 - p.2) ∉ μ.val := by
  by_cases hi : p.1 < d
  · have hrow := μ.val.rowLen_anti 0 (d - 1 - p.1) (Nat.zero_le _)
    have hm := (le_rect_iff.mp μ.property).2
    have hrev : ((⟨p.1, hi⟩ : Fin d).rev : ℕ) = d - 1 - p.1 := by
      simp only [Fin.val_rev]
      omega
    rw [mem_iff_lt_rowLen, rowLen_rectComplement μ ⟨p.1, hi⟩, hrev]
    simp only [mem_iff_lt_rowLen]
    omega
  · have hc := (le_rect_iff.mp (rectComplement μ).property).1
    rw [mem_iff_lt_rowLen, rowLen_eq_zero_iff.mpr (hc.trans (by omega))]
    simp [hi]

/-- Taking the rotated complement twice recovers the original diagram. -/
@[simp] theorem rectComplement_rectComplement (μ : Set.Iic (rect d m)) :
    rectComplement (rectComplement μ) = μ := by
  apply Subtype.ext
  apply rowLen_injective
  funext i
  by_cases hi : i < d
  · have hm := (μ.val.rowLen_anti 0 i (Nat.zero_le _)).trans
      (le_rect_iff.mp μ.property).2
    simp only [rowLen_rectComplement _ ⟨i, hi⟩, rowLen_rectComplement, Fin.rev_rev,
      Nat.sub_sub_self hm]
  · rw [rowLen_eq_zero_iff.mpr ((le_rect_iff.mp
      (rectComplement (rectComplement μ)).property).1.trans (by omega)),
      rowLen_eq_zero_iff.mpr ((le_rect_iff.mp μ.property).1.trans (by omega))]

/-- Rotated complement reverses containment. -/
theorem rectComplement_antitone : Antitone (rectComplement (d := d) (m := m)) := by
  intro μ ν h p hp
  rw [mem_rectComplement_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1, fun hμ ↦ hp.2.2 (h hμ)⟩

/-- The rotated complement identifies the containment order with its dual. -/
def rectComplementOrderIso (d m : ℕ) : Set.Iic (rect d m) ≃o (Set.Iic (rect d m))ᵒᵈ where
  toFun := rectComplement
  invFun := rectComplement
  left_inv := rectComplement_rectComplement
  right_inv := rectComplement_rectComplement
  map_rel_iff' := by
    intro μ ν
    exact ⟨fun h ↦ by
      simpa only [rectComplement_rectComplement] using
        (rectComplement_antitone (a := rectComplement ν) (b := rectComplement μ) h),
      fun h ↦ rectComplement_antitone h⟩

/-- The order duality acts by rotated complement. -/
@[simp] theorem rectComplementOrderIso_apply (μ : Set.Iic (rect d m)) :
    rectComplementOrderIso d m μ = OrderDual.toDual (rectComplement μ) := (rfl)

/-- The inverse order duality also acts by rotated complement. -/
@[simp] theorem rectComplementOrderIso_symm_apply (μ : (Set.Iic (rect d m))ᵒᵈ) :
    (rectComplementOrderIso d m).symm μ = rectComplement (OrderDual.ofDual μ) := (rfl)

/-- Complementary diagrams fill the rectangle: their sizes add to `d * m`. -/
theorem card_rectComplement_add_card (μ : Set.Iic (rect d m)) :
    (rectComplement μ).val.card + μ.val.card = d * m := by
  have hsum : ∑ i : Fin d, μ.val.rowLen i.rev = μ.val.card := by
    rw [Fin.rev_bijective.sum_comp (fun i : Fin d ↦ μ.val.rowLen i)]
    simpa only [Fin.sum_univ_eq_sum_range] using
      (card_eq_sum_range_rowLen μ.val (le_rect_iff.mp μ.property).1).symm
  have hcomp : (rectComplement μ).val.card = ∑ i : Fin d, (m - μ.val.rowLen i.rev) := by
    rw [card_eq_sum_range_rowLen _ (le_rect_iff.mp (rectComplement μ).property).1,
      ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ ↦ rowLen_rectComplement μ i
  rw [hcomp, ← hsum, ← sum_add_distrib]
  calc
    ∑ i : Fin d, (m - μ.val.rowLen i.rev + μ.val.rowLen i.rev) = ∑ _ : Fin d, m := by
      apply sum_congr rfl
      intro i _
      exact Nat.sub_add_cancel ((μ.val.rowLen_anti 0 i.rev (Nat.zero_le _)).trans
        (le_rect_iff.mp μ.property).2)
    _ = d * m := by simp

end YoungDiagram
