/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.Combinatorics.Young.Rect.Basic
public import TauCeti.Data.Finset.Inversions

import Mathlib.Data.Finset.Sort

/-!
# Partitions in a rectangle, transposition, and boundary words

This file relates the two carriers for partitions fitting inside a `k × j` rectangle — antitone
maps `Fin k → Fin (j + 1)` (`YoungDiagram.BoxPartition k j`) and the order ideal
`Set.Iic (YoungDiagram.rect k j)` — and establishes the boundary-word bijection to binary words
of length `j + k` with `k` ones, preserving size as the inversion count:

* **Box-partition bridge** (`YoungDiagram.boxPartitionOrderIso`,
  `YoungDiagram.card_boxPartitionOrderIso`): `f ↦ YoungDiagram.ofRowLensFin f` is an order
  isomorphism `BoxPartition k j ≃o Set.Iic (rect k j)` sending `f` to a diagram of size
  `∑ i, (f.val i : ℕ)`.
* **Rectangular transposition** (`YoungDiagram.rectTransposeOrderIso`,
  `YoungDiagram.card_rectTransposeOrderIso`): `μ ↦ μ.transpose` is a size-preserving order
  isomorphism `Set.Iic (rect d m) ≃o Set.Iic (rect m d)`.
* **Boundary words** (`YoungDiagram.boundaryWord`): for `μ ≤ rect k j`, the binary word
  `w_μ : Fin (j + k) → Fin 2` placing `1` at the strictly increasing positions
  `i + j - μ.rowLen i` (`i : Fin k`) has exactly `k` ones (`card_boundaryWord_eq_one`),
  inversion count `μ.card` (`card_inversions_boundaryWord`), and gives a bijection onto binary
  words of length `j + k` with `k` ones (`bijective_boundaryWord`).

## Main definitions

* `YoungDiagram.BoxPartition k j`: `{f : Fin k → Fin (j + 1) // Antitone f}`.
* `YoungDiagram.boxPartitionOrderIso`: order isomorphism `BoxPartition k j ≃o Set.Iic (rect k j)`.
* `YoungDiagram.rectTransposeOrderIso`: order isomorphism
  `Set.Iic (rect d m) ≃o Set.Iic (rect m d)`.
* `YoungDiagram.boundaryWord`: the boundary word `Fin (j + k) → Fin 2` of `μ ∈ Set.Iic (rect k j)`.

## Main results

* `YoungDiagram.card_boxPartitionOrderIso`, `YoungDiagram.card_rectTransposeOrderIso`: cell-count
  identities for the two order isomorphisms.
* `YoungDiagram.card_boundaryWord_eq_one`: `#{p | boundaryWord μ p = 1} = k`.
* `YoungDiagram.card_inversions_boundaryWord`:
  `#((univ : Finset (Fin (j + k))).inversions (boundaryWord μ)) = μ.val.card`.
* `YoungDiagram.bijective_boundaryWord`: `boundaryWord` is a bijection from
  `Set.Iic (rect k j)` onto `{w : Fin (j + k) → Fin 2 // #{p | w p = 1} = k}`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition, Cambridge University Press,
  2012, Section 1.7, Proposition 1.7.3, pp. 65–67.
-/

public section

open Finset

namespace YoungDiagram

/-! ### Box partitions and rectangular transposition -/

/-- Antitone sequences `Fin k → Fin (j + 1)` representing partitions fitting inside a `k × j`
rectangle, ordered pointwise. -/
abbrev BoxPartition (k j : ℕ) := {f : Fin k → Fin (j + 1) // Antitone f}

/-- Order isomorphism between antitone tuples `Fin k → Fin (j + 1)` and Young diagrams inside the
`k × j` rectangle. -/
def boxPartitionOrderIso (k j : ℕ) :
    BoxPartition k j ≃o Set.Iic (rect k j) where
  toFun f := ⟨ofRowLensFin (fun i ↦ (f.val i : ℕ)) (fun _ _ h ↦ f.property h), by
    intro c hc
    have hc' := mem_iff_lt_rowLen.mp hc
    by_cases hi : c.1 < k
    · have h := rowLen_ofRowLensFin (fun i ↦ (f.val i : ℕ)) (fun _ _ h ↦ f.property h) ⟨c.1, hi⟩
      have := (f.val ⟨c.1, hi⟩).isLt
      exact mem_rect.mpr ⟨hi, by simp only at h; omega⟩
    · have h := rowLen_ofRowLensFin_eq_zero_of_le (fun i ↦ (f.val i : ℕ))
        (fun _ _ h ↦ f.property h) (not_lt.mp hi)
      omega⟩
  invFun μ := ⟨fun i ↦ ⟨μ.val.rowLen i, Nat.lt_succ_of_le
      ((μ.val.rowLen_anti 0 i (Nat.zero_le _)).trans (le_rect_iff.mp μ.property).2)⟩,
    fun _ _ h ↦ μ.val.rowLen_anti _ _ h⟩
  left_inv f := Subtype.ext <| funext fun i ↦ Fin.ext <|
    rowLen_ofRowLensFin (fun i ↦ (f.val i : ℕ)) (fun _ _ h ↦ f.property h) i
  right_inv μ := Subtype.ext <| ofRowLensFin_rowLen μ.val (le_rect_iff.mp μ.property).1
  map_rel_iff' {f g} := by
    change ofRowLensFin (fun i ↦ (f.val i : ℕ)) (fun _ _ h ↦ f.property h) ≤
      ofRowLensFin (fun i ↦ (g.val i : ℕ)) (fun _ _ h ↦ g.property h) ↔ f ≤ g
    have hf := rowLen_ofRowLensFin (fun i ↦ (f.val i : ℕ)) fun _ _ h ↦ f.property h
    have hg := rowLen_ofRowLensFin (fun i ↦ (g.val i : ℕ)) fun _ _ h ↦ g.property h
    constructor
    · intro h i
      by_contra hlt
      have hlt' : (g.val i : ℕ) < f.val i := not_le.mp hlt
      have hm : ((i : ℕ), (g.val i : ℕ)) ∈
          ofRowLensFin (fun i ↦ (f.val i : ℕ)) fun _ _ h ↦ f.property h :=
        mem_iff_lt_rowLen.mpr (by rw [hf]; exact hlt')
      have hle := mem_iff_lt_rowLen.mp (h hm)
      rw [hg] at hle
      exact lt_irrefl _ hle
    · intro h c hc
      have hc' := mem_iff_lt_rowLen.mp hc
      refine mem_iff_lt_rowLen.mpr ?_
      by_cases hi : c.1 < k
      · have h1 := hf ⟨c.1, hi⟩; have h2 := hg ⟨c.1, hi⟩
        have h3 : (f.val ⟨c.1, hi⟩ : ℕ) ≤ g.val ⟨c.1, hi⟩ := h _
        simp only at h1 h2; omega
      · have h1 := rowLen_ofRowLensFin_eq_zero_of_le (fun i ↦ (f.val i : ℕ))
          (fun _ _ h ↦ f.property h) (not_lt.mp hi)
        omega

/-- The cell count of `boxPartitionOrderIso k j f` is `∑ i, (f.val i : ℕ)`. -/
theorem card_boxPartitionOrderIso {k j : ℕ} (f : BoxPartition k j) :
    (boxPartitionOrderIso k j f).val.card = ∑ i, (f.val i : ℕ) :=
  card_ofRowLensFin _ fun _ _ h ↦ f.property h

/-- Transposition is an order isomorphism from diagrams in a `d × m` rectangle onto diagrams in
an `m × d` rectangle. -/
def rectTransposeOrderIso (d m : ℕ) :
    Set.Iic (rect d m) ≃o Set.Iic (rect m d) where
  toFun μ := ⟨μ.val.transpose, by
    simpa [transpose_rect] using transpose_le_iff.2 (Set.mem_Iic.mp μ.property)⟩
  invFun μ := ⟨μ.val.transpose, by
    simpa [transpose_rect] using transpose_le_iff.2 (Set.mem_Iic.mp μ.property)⟩
  left_inv μ := Subtype.ext (transpose_transpose μ.val)
  right_inv μ := Subtype.ext (transpose_transpose μ.val)
  map_rel_iff' := transpose_le_iff

/-- Transposition in a rectangle preserves the number of cells. -/
theorem card_rectTransposeOrderIso {d m : ℕ} (μ : Set.Iic (rect d m)) :
    (rectTransposeOrderIso d m μ).val.card = μ.val.card :=
  card_transpose μ.val

/-! ### Boundary words and inversions -/

/-- Position `i + j - μ.rowLen i` of the `i`-th letter `1` in the boundary word of
`μ ∈ Set.Iic (rect k j)`. -/
private def boundaryPos {k j : ℕ} (μ : Set.Iic (rect k j)) (i : Fin k) : Fin (j + k) :=
  ⟨i.val + j - μ.val.rowLen i.val, by
    have hle : μ.val.rowLen i.val ≤ j :=
      (μ.val.rowLen_anti 0 i.val (Nat.zero_le _)).trans (le_rect_iff.mp μ.property).2
    omega⟩

/-- The `1`-positions `boundaryPos μ` are strictly increasing. -/
private theorem strictMono_boundaryPos {k j : ℕ} (μ : Set.Iic (rect k j)) :
    StrictMono (boundaryPos μ) := by
  intro a b hab
  simp only [Fin.lt_def, boundaryPos]
  have ha : μ.val.rowLen a.val ≤ j :=
    (μ.val.rowLen_anti 0 a.val (Nat.zero_le _)).trans (le_rect_iff.mp μ.property).2
  have hb : μ.val.rowLen b.val ≤ j :=
    (μ.val.rowLen_anti 0 b.val (Nat.zero_le _)).trans (le_rect_iff.mp μ.property).2
  have hanti : μ.val.rowLen b.val ≤ μ.val.rowLen a.val := μ.val.rowLen_anti a.val b.val hab.le
  omega

open Classical in
/-- The boundary word of a diagram `μ` in a `k × j` rectangle: the letter `1` at the positions
`i + j - μ.rowLen i` (`i < k`), and `0` elsewhere. -/
def boundaryWord {k j : ℕ} (μ : Set.Iic (rect k j)) : Fin (j + k) → Fin 2 :=
  fun p ↦ if ∃ i : Fin k, (p : ℕ) = i + j - μ.val.rowLen i then 1 else 0

/-- An element of `Fin 2` distinct from `1` equals `0`. -/
private theorem fin2_eq_zero_of_ne_one {x : Fin 2} (h : x ≠ 1) : x = 0 :=
  Fin.ext (by have := x.isLt; have : x.val ≠ 1 := fun h1 ↦ h (Fin.ext h1); omega)

/-- Strict inequality in `Fin 2` holds precisely for `0 < 1`. -/
private theorem fin2_lt_iff {x y : Fin 2} : x < y ↔ x = 0 ∧ y = 1 := by
  constructor
  · intro h
    have := x.isLt; have := y.isLt; have : x.val < y.val := h
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl⟩; decide

/-- `boundaryWord μ p = 1` holds precisely when `p` lies in the range of `boundaryPos μ`. -/
private theorem boundaryWord_eq_one_iff {k j : ℕ} (μ : Set.Iic (rect k j)) (p : Fin (j + k)) :
    boundaryWord μ p = 1 ↔ p ∈ univ.image (boundaryPos μ) := by
  simp only [boundaryWord, mem_image, mem_univ, true_and, Fin.ext_iff, boundaryPos]
  split_ifs with h
  · exact ⟨fun _ ↦ by obtain ⟨i, hi⟩ := h; exact ⟨i, hi.symm⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ absurd h01 (by decide), fun ⟨i, hi⟩ ↦ (h ⟨i, hi.symm⟩).elim⟩

/-- The boundary word of a diagram in a `k × j` rectangle has `k` letters `1`. -/
theorem card_boundaryWord_eq_one {k j : ℕ} (μ : Set.Iic (rect k j)) :
    #{p | boundaryWord μ p = 1} = k := by
  have hset : (univ.filter fun p ↦ boundaryWord μ p = 1) = univ.image (boundaryPos μ) := by
    ext p; simp [boundaryWord_eq_one_iff]
  rw [hset, card_image_of_injective _ (strictMono_boundaryPos μ).injective, card_univ,
    Fintype.card_fin]

/-- For each `i : Fin k`, the number of positions `q > boundaryPos μ i` with
`boundaryWord μ q = 0` equals `μ.val.rowLen i`. -/
private theorem card_zero_after_boundaryPos {k j : ℕ} (μ : Set.Iic (rect k j)) (i : Fin k) :
    #{q : Fin (j + k) | boundaryPos μ i < q ∧ boundaryWord μ q = 0} = μ.val.rowLen i.val := by
  have hle : μ.val.rowLen i.val ≤ j :=
    (μ.val.rowLen_anti 0 i.val (Nat.zero_le _)).trans (le_rect_iff.mp μ.property).2
  set A : Finset (Fin (j + k)) := univ.filter fun q ↦ boundaryPos μ i < q
  have hsplit := card_filter_add_card_filter_not (s := A) (p := fun q ↦ boundaryWord μ q = 1)
  have hA : #A = j + k - 1 - (boundaryPos μ i).val := by
    have hbij : #A = #(Ioo (boundaryPos μ i).val (j + k)) := by
      refine card_nbij (fun q : Fin (j + k) ↦ q.val) (fun q hq ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
      · simp only [A, mem_coe, mem_filter, mem_univ, true_and, Fin.lt_def] at hq
        exact mem_coe.2 (mem_Ioo.2 ⟨hq, q.isLt⟩)
      · simp only [mem_coe, mem_Ioo] at hm
        exact ⟨⟨m, hm.2⟩, mem_coe.2 (mem_filter.2 ⟨mem_univ _, Fin.lt_def.2 hm.1⟩), rfl⟩
    rw [hbij, Nat.card_Ioo]; omega
  have hones : #(A.filter fun q ↦ boundaryWord μ q = 1) = k - 1 - i.val := by
    have hset : (A.filter fun q ↦ boundaryWord μ q = 1) =
        (univ.filter fun r : Fin k ↦ i < r).image (boundaryPos μ) := by
      ext q
      simp only [A, mem_filter, mem_univ, true_and, mem_image, boundaryWord_eq_one_iff]
      constructor
      · rintro ⟨hgt, r, rfl⟩
        exact ⟨r, (strictMono_boundaryPos μ).lt_iff_lt.1 hgt, rfl⟩
      · rintro ⟨r, hir, rfl⟩
        exact ⟨strictMono_boundaryPos μ hir, r, rfl⟩
    rw [hset, card_image_of_injective _ (strictMono_boundaryPos μ).injective]
    have hbij : #(univ.filter fun r : Fin k ↦ i < r) = #(Ioo i.val k) := by
      refine card_nbij (fun r : Fin k ↦ r.val) (fun r hr ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
      · simp only [mem_coe, mem_filter, mem_univ, true_and, Fin.lt_def] at hr
        exact mem_coe.2 (mem_Ioo.2 ⟨hr, r.isLt⟩)
      · simp only [mem_coe, mem_Ioo] at hm
        exact ⟨⟨m, hm.2⟩, mem_coe.2 (mem_filter.2 ⟨mem_univ _, Fin.lt_def.2 hm.1⟩), rfl⟩
    rw [hbij, Nat.card_Ioo]; omega
  have hzeros : (A.filter fun q ↦ ¬boundaryWord μ q = 1) =
      univ.filter fun q ↦ boundaryPos μ i < q ∧ boundaryWord μ q = 0 := by
    ext q
    simp only [A, mem_filter, mem_univ, true_and]
    exact and_congr_right fun _ ↦
      ⟨fin2_eq_zero_of_ne_one, fun h0 h1 ↦ absurd (h0.symm.trans h1) (by decide)⟩
  rw [hA, hones, hzeros] at hsplit
  have hpos_val : (boundaryPos μ i).val = i.val + j - μ.val.rowLen i.val := rfl
  rw [hpos_val] at hsplit
  omega

/-- The boundary word of a diagram in a `k × j` rectangle has as many inversions as the diagram has
cells. -/
theorem card_inversions_boundaryWord {k j : ℕ} (μ : Set.Iic (rect k j)) :
    #((univ : Finset (Fin (j + k))).inversions (boundaryWord μ)) = μ.val.card := by
  have hmaps : ∀ pq ∈ (univ : Finset (Fin (j + k))).inversions (boundaryWord μ),
      pq.1 ∈ univ.image (boundaryPos μ) := by
    intro pq hpq
    rw [Finset.mem_inversions] at hpq
    rw [← boundaryWord_eq_one_iff]
    exact (fin2_lt_iff.1 hpq.2.2.2).2
  rw [card_eq_sum_card_fiberwise hmaps,
    sum_image (fun _ _ _ _ h ↦ (strictMono_boundaryPos μ).injective h)]
  have hfib (i : Fin k) :
      #(((univ : Finset (Fin (j + k))).inversions (boundaryWord μ)).filter
          fun pq ↦ pq.1 = boundaryPos μ i) = μ.val.rowLen i.val := by
    rw [← card_zero_after_boundaryPos μ i]
    refine card_nbij Prod.snd (fun pq hpq ↦ ?_) (fun a ha b hb heq ↦ ?_) (fun q hq ↦ ?_)
    · simp only [mem_coe, mem_filter, Finset.mem_inversions, mem_univ, true_and] at hpq ⊢
      obtain ⟨⟨hlt, hinv⟩, hfst⟩ := hpq
      exact ⟨hfst ▸ hlt, (fin2_lt_iff.1 hinv).1⟩
    · exact Prod.ext ((mem_filter.1 (mem_coe.1 ha)).2.trans (mem_filter.1 (mem_coe.1 hb)).2.symm)
        heq
    · simp only [mem_coe, mem_filter, mem_univ, true_and] at hq
      refine ⟨(boundaryPos μ i, q), mem_coe.2 (mem_filter.2 ⟨Finset.mem_inversions.2 ?_, rfl⟩),
        rfl⟩
      have h1 : boundaryWord μ (boundaryPos μ i) = 1 :=
        (boundaryWord_eq_one_iff μ _).2 (mem_image_of_mem _ (mem_univ i))
      exact ⟨mem_univ _, mem_univ _, hq.1, by rw [h1, hq.2]; decide⟩
  simp_rw [hfib]
  have hcard := card_boxPartitionOrderIso ((boxPartitionOrderIso k j).symm μ)
  rw [(boxPartitionOrderIso k j).apply_symm_apply] at hcard
  exact hcard.symm

/-- Every strictly increasing map `e : Fin k → Fin (j + k)` satisfies `i ≤ e i ≤ i + j`. -/
private theorem le_strictMono_fin_le {k j : ℕ} {e : Fin k → Fin (j + k)} (he : StrictMono e)
    (i : Fin k) : i.val ≤ (e i).val ∧ (e i).val ≤ i.val + j := by
  have hlow : ∀ n (hn : n < k), n ≤ (e ⟨n, hn⟩).val := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 : (e ⟨n, by omega⟩).val < (e ⟨n + 1, hn⟩).val := he (by simp [Fin.lt_def])
      omega
  have hhi : ∀ d (hd : i.val + d < k), (e i).val + d ≤ (e ⟨i.val + d, hd⟩).val := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 : (e ⟨i.val + d, by omega⟩).val < (e ⟨i.val + (d + 1), hd⟩).val :=
        he (by simp [Fin.lt_def])
      omega
  refine ⟨hlow i.val i.isLt, ?_⟩
  have hlast := hhi (k - 1 - i.val) (by omega)
  have := (e ⟨i.val + (k - 1 - i.val), by omega⟩).isLt
  omega

/-- Distinct diagrams in `Set.Iic (rect k j)` have distinct boundary words. -/
private theorem boundaryWord_injective (k j : ℕ) :
    Function.Injective (boundaryWord (k := k) (j := j)) := by
  intro μ ν hbw
  have himg : univ.image (boundaryPos μ) = univ.image (boundaryPos ν) := by
    ext p; rw [← boundaryWord_eq_one_iff, ← boundaryWord_eq_one_iff, hbw]
  have hpos : boundaryPos μ = boundaryPos ν := by
    have hc := card_image_of_injective univ (strictMono_boundaryPos μ).injective
    rw [card_univ, Fintype.card_fin] at hc
    have h1 := orderEmbOfFin_unique hc (f := boundaryPos μ)
      (fun i ↦ mem_image_of_mem _ (mem_univ i)) (strictMono_boundaryPos μ)
    have h2 := orderEmbOfFin_unique hc (f := boundaryPos ν)
      (fun i ↦ himg ▸ mem_image_of_mem _ (mem_univ i)) (strictMono_boundaryPos ν)
    exact h1.trans h2.symm
  apply (boxPartitionOrderIso k j).symm.injective
  apply Subtype.ext; funext i; apply Fin.ext
  have hi := congrArg (fun f : Fin k → Fin (j + k) ↦ (f i).val) hpos
  simp only [boundaryPos] at hi
  have hμ : μ.val.rowLen i.val ≤ j :=
    (μ.val.rowLen_anti 0 i.val (Nat.zero_le _)).trans (le_rect_iff.mp μ.property).2
  have hν : ν.val.rowLen i.val ≤ j :=
    (ν.val.rowLen_anti 0 i.val (Nat.zero_le _)).trans (le_rect_iff.mp ν.property).2
  change μ.val.rowLen i.val = ν.val.rowLen i.val
  omega

/-- Strictly monotone maps on `Fin k` increase by at least `b - a` between `a ≤ b`. -/
private theorem add_sub_le_of_strictMono {k m : ℕ} {e : Fin k → Fin m} (he : StrictMono e)
    {a b : Fin k} (hab : a ≤ b) : (e a).val + (b.val - a.val) ≤ (e b).val := by
  have hstep : ∀ d (hd : a.val + d < k), (e a).val + d ≤ (e ⟨a.val + d, hd⟩).val := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd; have := ih (by omega)
      have hlt' : (e ⟨a.val + d, by omega⟩).val < (e ⟨a.val + (d + 1), hd⟩).val :=
        he (by simp [Fin.lt_def])
      omega
  have h := hstep (b.val - a.val) (by omega)
  have hidx : (⟨a.val + (b.val - a.val), by omega⟩ : Fin k) = b := Fin.ext (by simp; omega)
  rwa [hidx] at h

/-- Every binary word of length `j + k` with `k` ones is the boundary word of some diagram in
`Set.Iic (rect k j)`. -/
private theorem boundaryWord_surjective (k j : ℕ) (w : Fin (j + k) → Fin 2)
    (hw : #{p | w p = 1} = k) : ∃ μ : Set.Iic (rect k j), boundaryWord μ = w := by
  set S : Finset (Fin (j + k)) := univ.filter fun p ↦ w p = 1
  let e : Fin k ↪o Fin (j + k) := S.orderEmbOfFin hw
  have he_bnd (i : Fin k) := le_strictMono_fin_le e.strictMono i
  let f : BoxPartition k j :=
    ⟨fun i ↦ ⟨i.val + j - (e i).val, by have := (he_bnd i).1; omega⟩, by
      intro a b hab
      simp only [Fin.le_def]
      have h := add_sub_le_of_strictMono e.strictMono hab
      have := (he_bnd a).1; have := (he_bnd b).1; omega⟩
  refine ⟨boxPartitionOrderIso k j f, funext fun p ↦ ?_⟩
  have hpos : boundaryPos (boxPartitionOrderIso k j f) = e := by
    funext i; apply Fin.ext
    have hrow : (boxPartitionOrderIso k j f).val.rowLen i.val = (f.val i : ℕ) :=
      rowLen_ofRowLensFin (fun r ↦ (f.val r : ℕ)) (fun _ _ h ↦ f.property h) i
    change i.val + j - (boxPartitionOrderIso k j f).val.rowLen i.val = (e i).val
    rw [hrow]
    have := he_bnd i; simp only [f]; omega
  have hmem : p ∈ univ.image (boundaryPos (boxPartitionOrderIso k j f)) ↔ w p = 1 := by
    rw [hpos]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.1 h
      exact (mem_filter.1 (orderEmbOfFin_mem S hw i)).2
    · have hpS : p ∈ (S : Set (Fin (j + k))) := mem_coe.2 (mem_filter.2 ⟨mem_univ p, h⟩)
      rw [← range_orderEmbOfFin S hw] at hpS
      obtain ⟨i, hi⟩ := Set.mem_range.1 hpS
      exact mem_image.2 ⟨i, mem_univ i, hi⟩
  by_cases h1 : w p = 1
  · rw [h1, boundaryWord_eq_one_iff]; exact hmem.2 h1
  · have h0 : w p = 0 := fin2_eq_zero_of_ne_one h1
    have hn1 : boundaryWord (boxPartitionOrderIso k j f) p ≠ 1 := by
      rw [ne_eq, boundaryWord_eq_one_iff, hmem]; exact h1
    rw [h0, fin2_eq_zero_of_ne_one hn1]

/-- Every binary word of length `j + k` with `k` ones is the boundary word of a unique diagram in
the `k × j` rectangle. -/
theorem bijective_boundaryWord (k j : ℕ) :
    Function.Bijective fun μ : Set.Iic (rect k j) ↦
      (⟨boundaryWord μ, card_boundaryWord_eq_one μ⟩ :
        {w : Fin (j + k) → Fin 2 // #{p | w p = 1} = k}) :=
  ⟨fun _ _ h ↦ boundaryWord_injective k j (congrArg Subtype.val h),
    fun ⟨w, hw⟩ ↦ by
      obtain ⟨μ, hμ⟩ := boundaryWord_surjective k j w hw
      exact ⟨μ, Subtype.ext hμ⟩⟩

end YoungDiagram
