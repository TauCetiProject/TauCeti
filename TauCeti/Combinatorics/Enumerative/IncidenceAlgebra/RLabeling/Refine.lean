/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.RLabeling.Basic
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Finset
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Inversion
import TauCeti.Order.Chain

/-!
# The R-labeling theorem

This module proves Stanley's R-labeling theorem (`TauCeti.flagH_eq_numChainsWithDescents`): for an
R-labeling `lab` of a finite graded bounded poset `P` of rank `n` and any `S ⊆ {1, …, n - 1}`, the
flag h-vector `flagH P S` equals `numChainsWithDescents P lab S`, the number of maximal chains
whose label word has shifted descent set `S`.

The proof builds a bijection between chains of grade set `T` and maximal chains whose shifted
descent set is contained in `T`, via `refineChain` (inserting the unique increasing saturated chain
on each interval between consecutive nodes) and `restrictChain` (keeping the nodes of grades in
`T`), giving `flagF_eq_sum_numChainsWithDescents`, and then applies Möbius inversion on the Boolean
lattice (`IncidenceAlgebra.sum_Iic_eq_iff` and `Finset.mu_eq_neg_one_pow_card_sdiff`).

See `TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.RLabeling.Basic` for the definitions and
`TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.RLabeling.Mobius` for the Möbius function
consequence `neg_one_pow_mul_mu_eq_numChainsWithDescents`.

## Main results

* `TauCeti.flagF_eq_sum_numChainsWithDescents`: `flagF P T` counts maximal chains with shifted
  descent set contained in `T`.
* `TauCeti.flagH_eq_numChainsWithDescents`: the R-labeling theorem.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.14, Theorem 3.14.2.
-/

public section

namespace TauCeti

open Finset IncidenceAlgebra

namespace RLabeling

/-! ### Anchors -/

/-- The **anchors** of a set `T` of grades in a poset of rank `n`: `T` together with `0` and
`n`. -/
private def anchors (n : ℕ) (T : Finset ℕ) : Finset ℕ := insert 0 (insert n T)

@[simp]
private theorem mem_anchors {n : ℕ} {T : Finset ℕ} {a : ℕ} :
    a ∈ anchors n T ↔ a = 0 ∨ a = n ∨ a ∈ T := by
  simp [anchors]

private theorem zero_mem_anchors (n : ℕ) (T : Finset ℕ) : 0 ∈ anchors n T := mem_insert_self _ _

private theorem right_mem_anchors (n : ℕ) (T : Finset ℕ) : n ∈ anchors n T :=
  mem_insert_of_mem (mem_insert_self _ _)

private theorem mem_anchors_of_mem {n : ℕ} {T : Finset ℕ} {a : ℕ} (ha : a ∈ T) : a ∈ anchors n T :=
  mem_insert_of_mem (mem_insert_of_mem ha)

/-- The greatest anchor at most `k`. -/
private def loAnchor (n : ℕ) (T : Finset ℕ) (k : ℕ) : ℕ := ((anchors n T).filter (· ≤ k)).max' ⟨0,
  mem_filter.2 ⟨zero_mem_anchors n T, Nat.zero_le _⟩⟩

/-- The least anchor at least `k`: the minimum of the anchors `≥ k` when there is one, and
`n` otherwise. -/
private def hiAnchor (n : ℕ) (T : Finset ℕ) (k : ℕ) : ℕ :=
  if h : ((anchors n T).filter (k ≤ ·)).Nonempty then ((anchors n T).filter (k ≤ ·)).min' h
  else n

private theorem loAnchor_mem (n : ℕ) (T : Finset ℕ) (k : ℕ) : loAnchor n T k ∈ anchors n T :=
  (mem_filter.1 (max'_mem _ _)).1

private theorem loAnchor_le (n : ℕ) (T : Finset ℕ) (k : ℕ) : loAnchor n T k ≤ k :=
  (mem_filter.1 (max'_mem ((anchors n T).filter (· ≤ k)) _)).2

private theorem le_loAnchor {n : ℕ} {T : Finset ℕ} {k a : ℕ} (ha : a ∈ anchors n T) (hak : a ≤ k) :
    a ≤ loAnchor n T k :=
  le_max' _ _ (mem_filter.2 ⟨ha, hak⟩)

private theorem hiAnchor_eq (n : ℕ) (T : Finset ℕ) {k : ℕ} (hk : k ≤ n) :
    hiAnchor n T k = ((anchors n T).filter (k ≤ ·)).min'
      ⟨n, mem_filter.2 ⟨right_mem_anchors n T, hk⟩⟩ :=
  dite_eq_left _

private theorem hiAnchor_mem (n : ℕ) (T : Finset ℕ) {k : ℕ} (hk : k ≤ n) :
    hiAnchor n T k ∈ anchors n T := by
  rw [hiAnchor_eq n T hk]
  exact (mem_filter.1 (min'_mem _ _)).1

private theorem le_hiAnchor (n : ℕ) (T : Finset ℕ) {k : ℕ} (hk : k ≤ n) : k ≤ hiAnchor n T k := by
  rw [hiAnchor_eq n T hk]
  exact (mem_filter.1 (min'_mem _ _)).2

private theorem hiAnchor_le {n : ℕ} {T : Finset ℕ} {k a : ℕ} (hk : k ≤ n) (ha : a ∈ anchors n T)
    (hka : k ≤ a) : hiAnchor n T k ≤ a := by
  rw [hiAnchor_eq n T hk]
  exact min'_le _ _ (mem_filter.2 ⟨ha, hka⟩)

private theorem hiAnchor_le_right (n : ℕ) (T : Finset ℕ) {k : ℕ}
    (hk : k ≤ n) : hiAnchor n T k ≤ n :=
  hiAnchor_le hk (right_mem_anchors n T) hk

/-- An anchor is its own lower anchor. -/
private theorem loAnchor_eq_self {n : ℕ} {T : Finset ℕ} {k : ℕ} (hk : k ∈ anchors n T) :
    loAnchor n T k = k :=
  le_antisymm (loAnchor_le n T k) (le_loAnchor hk le_rfl)

/-- An anchor is its own upper anchor. -/
private theorem hiAnchor_eq_self {n : ℕ} {T : Finset ℕ} {k : ℕ} (hkn : k ≤ n)
    (hk : k ∈ anchors n T) :
    hiAnchor n T k = k :=
  le_antisymm (hiAnchor_le hkn hk le_rfl) (le_hiAnchor n T hkn)

/-- No anchor lies strictly between `k` and the next anchor above it. -/
private theorem hiAnchor_eq_hiAnchor_of_le {n : ℕ} {T : Finset ℕ} {k l : ℕ} (hkl : k ≤ l)
    (hl : l ≤ hiAnchor n T k) (hln : l ≤ n) : hiAnchor n T l = hiAnchor n T k := by
  refine le_antisymm (hiAnchor_le hln (hiAnchor_mem n T (hkl.trans hln)) hl) ?_
  exact hiAnchor_le (hkl.trans hln) (hiAnchor_mem n T hln) (hkl.trans (le_hiAnchor n T hln))

/-- No anchor lies strictly between the previous anchor below `l` and `l`. -/
private theorem loAnchor_eq_loAnchor_of_le {n : ℕ} {T : Finset ℕ} {k l : ℕ}
    (hkl : loAnchor n T l ≤ k)
    (hkl' : k ≤ l) : loAnchor n T k = loAnchor n T l := by
  refine le_antisymm (le_loAnchor (loAnchor_mem n T k) ((loAnchor_le n T k).trans hkl')) ?_
  exact le_loAnchor (loAnchor_mem n T l) hkl

/-- Stepping up from `k` to `k + 1` strictly below the next anchor does not change the lower
anchor. -/
private theorem loAnchor_succ {n : ℕ} {T : Finset ℕ} {k : ℕ} (hkn : k + 1 ≤ n)
    (hk : k + 1 < hiAnchor n T k) :
    loAnchor n T (k + 1) = loAnchor n T k := by
  refine le_antisymm ?_ (le_loAnchor (loAnchor_mem n T k)
    ((loAnchor_le n T k).trans (Nat.le_succ k)))
  have hle := loAnchor_le n T (k + 1)
  have : loAnchor n T (k + 1) ≤ k := by
    by_contra h'
    have h1 : k + 1 ≤ loAnchor n T (k + 1) := by omega
    have h3 : hiAnchor n T (k + 1) = hiAnchor n T k :=
      hiAnchor_eq_hiAnchor_of_le (Nat.le_succ k) hk.le hkn
    have h2 := hiAnchor_le (n := n) (T := T) (k := k + 1) hkn (loAnchor_mem n T (k + 1)) h1
    omega
  exact le_loAnchor (loAnchor_mem n T (k + 1)) this

private theorem loAnchor_zero (n : ℕ) (T : Finset ℕ) : loAnchor n T 0 = 0 :=
  loAnchor_eq_self (zero_mem_anchors n T)

private theorem hiAnchor_right (n : ℕ) (T : Finset ℕ) : hiAnchor n T n = n :=
  hiAnchor_eq_self le_rfl (right_mem_anchors n T)

/-! ### Refining a chain to a maximal chain -/

section Refine

variable {P : Type*} [PartialOrder P]
  [BoundedOrder P] [GradeMinOrder ℕ P] {lab : P → P → ℤ}

/-- The element of grade `a` attached to a chain `C`: `⊥` if `a = 0`, the element of `C` of grade
`a` if there is one, and `⊤` otherwise. -/
private noncomputable def chainNode (C : Finset P) (a : ℕ) : P :=
  if a = 0 then ⊥ else if h : ∃ x ∈ C, grade ℕ x = a then h.choose else ⊤

@[simp]
private theorem chainNode_zero (C : Finset P) : chainNode C 0 = ⊥ := by
  rw [chainNode, ite_eq_left rfl]

/-- The nodes attached to a chain lie in the chain together with `⊥` and `⊤`. -/
private theorem chainNode_mem_or (C : Finset P) (a : ℕ) :
    chainNode C a = ⊥ ∨ chainNode C a = ⊤ ∨ chainNode C a ∈ C := by
  rw [chainNode]
  split_ifs with h0 h
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h.choose_spec.1)
  · exact Or.inr (Or.inl rfl)

private theorem chainNode_of_mem {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) {x : P}
    (hx : x ∈ C)
    (hx0 : grade ℕ x ≠ 0) : chainNode C (grade ℕ x) = x := by
  have h : ∃ y ∈ C, grade ℕ y = grade ℕ x := ⟨x, hx, rfl⟩
  rw [chainNode, ite_eq_right hx0, dite_eq_left h]
  obtain ⟨hyC, hy⟩ := h.choose_spec
  exact (hC.injOn_of_strictMonoOn (grade_strictMono.strictMonoOn _)) hyC hx hy

private theorem chainNode_grade_top {C : Finset P} (hC : ∀ x ∈ C, grade ℕ x ≠ grade ℕ (⊤ : P))
    (hn : grade ℕ (⊤ : P) ≠ 0) : chainNode C (grade ℕ (⊤ : P)) = ⊤ := by
  rw [chainNode, ite_eq_right hn, dite_eq_right]
  rintro ⟨x, hx, h⟩
  exact hC x hx h

/-- The node of the top grade is `⊤`. -/
private theorem chainNode_top (C : Finset P) {T : Finset ℕ} (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P)))
    (hCT : C.image (grade ℕ) = T) : chainNode C (grade ℕ (⊤ : P)) = ⊤ := by
  by_cases hn : grade ℕ (⊤ : P) = 0
  · rw [hn, chainNode_zero]
    exact bot_le.eq_of_not_lt fun hlt => (grade_strictMono (𝕆 := ℕ) hlt).ne (by simp [hn])
  · refine chainNode_grade_top (fun x hx h => ?_) hn
    have := hT (hCT ▸ mem_image_of_mem (grade ℕ) hx)
    rw [h] at this
    exact (mem_Ioo.1 this).2.ne rfl

/-- The grade of the node of an anchor, for a chain whose grades lie in `T ⊆ {1, …, n - 1}`. -/
private theorem grade_chainNode {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P)))
    (hCT : C.image (grade ℕ) = T) {a : ℕ} (ha : a ∈ anchors (grade ℕ (⊤ : P)) T) :
    grade ℕ (chainNode C a) = a := by
  rcases mem_insert.1 ha with rfl | ha
  · rw [chainNode_zero, grade_bot]; rfl
  rcases mem_insert.1 ha with rfl | ha
  · rw [chainNode_top C hT hCT]
  · have hx : ∃ x ∈ C, grade ℕ x = a := by
      rw [← hCT] at ha
      exact mem_image.1 ha
    obtain ⟨x, hxC, rfl⟩ := hx
    have hx0 : grade ℕ x ≠ 0 := (mem_Ioo.1 (hT (hCT ▸ mem_image_of_mem _ hxC))).1.ne'
    rw [chainNode_of_mem hC hxC hx0]

end Refine


section RefineChain

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeMinOrder ℕ P]
  {lab : P → P → ℤ}

/-- Two nodes attached to a chain are comparable. -/
private theorem chainNode_comparable {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) (a b : ℕ) :
    chainNode C a ≤ chainNode C b ∨ chainNode C b ≤ chainNode C a := by
  have hC' : IsChain (· ≤ ·) (insert ⊥ (insert ⊤ (C : Set P))) :=
    (hC.insert fun _ _ _ => Or.inr le_top).insert fun _ _ _ => Or.inl bot_le
  have mem : ∀ a, chainNode C a ∈ insert ⊥ (insert ⊤ (C : Set P)) := fun a => by
    simpa using chainNode_mem_or C a
  exact hC'.total (mem a) (mem b)

/-- For a chain `C` whose grades are `T`, and anchors `a ≤ b`, the node of `a` is below the node
of `b`. -/
private theorem chainNode_le_chainNode {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P))
    {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T) {a b : ℕ}
    (ha : a ∈ anchors (grade ℕ (⊤ : P)) T) (hb : b ∈ anchors (grade ℕ (⊤ : P)) T) (hab : a ≤ b) :
    chainNode C a ≤ chainNode C b := by
  have hga := grade_chainNode hC hT hCT ha
  have hgb := grade_chainNode hC hT hCT hb
  rcases chainNode_comparable hC a b with h | h
  · exact h
  · have : chainNode C b = chainNode C a :=
      h.eq_of_not_lt fun hlt => (grade_strictMono (𝕆 := ℕ) hlt).ne (by
        rw [hga, hgb]
        exact le_antisymm (by rw [← hgb, ← hga]; exact grade_mono h) hab)
    exact this.ge

/-- The node of the lower anchor of `k` is below the node of the upper anchor of `k`. -/
private theorem chainNode_lo_le_hi {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T) {k : ℕ}
    (hk : k ≤ grade ℕ (⊤ : P)) :
    chainNode C (loAnchor (grade ℕ (⊤ : P)) T k) ≤ chainNode C (hiAnchor (grade ℕ (⊤ : P)) T k) :=
  chainNode_le_chainNode hC hT hCT (loAnchor_mem _ _ _) (hiAnchor_mem _ _ hk)
    ((loAnchor_le _ _ _).trans (le_hiAnchor _ _ hk))


/-- If `k` is not an anchor then the anchor above `k` is at least `k + 1`. -/
private theorem lt_hiAnchor_of_notMem {n : ℕ} {T : Finset ℕ} {k : ℕ} (hk : k ≤ n)
    (h : k ∉ anchors n T) : k < hiAnchor n T k :=
  lt_of_le_of_ne (le_hiAnchor n T hk) fun he => h (he ▸ hiAnchor_mem n T hk)

/-- The index of grade `k` inside the segment between its surrounding anchors is a valid
position of the increasing chain of that segment. -/
private theorem sub_loAnchor_lt {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T) {k : ℕ}
    (hk : k ≤ grade ℕ (⊤ : P)) :
    k - loAnchor (grade ℕ (⊤ : P)) T k <
      grade ℕ (chainNode C (hiAnchor (grade ℕ (⊤ : P)) T k)) -
        grade ℕ (chainNode C (loAnchor (grade ℕ (⊤ : P)) T k)) + 1 := by
  have h1 := loAnchor_le (grade ℕ (⊤ : P)) T k
  have h2 := grade_chainNode hC hT hCT (loAnchor_mem (grade ℕ (⊤ : P)) T k)
  have h3 := grade_chainNode hC hT hCT (hiAnchor_mem (grade ℕ (⊤ : P)) T hk)
  have h4 := le_hiAnchor (grade ℕ (⊤ : P)) T hk
  omega

/-- For a non-anchor grade `k`, its offset inside its anchor segment is strictly less than
the length of that segment. -/
private theorem sub_loAnchor_lt_length {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P))
    {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T) {k : ℕ}
    (hk : k ≤ grade ℕ (⊤ : P)) (h : k ∉ anchors (grade ℕ (⊤ : P)) T) :
    k - loAnchor (grade ℕ (⊤ : P)) T k <
      grade ℕ (chainNode C (hiAnchor (grade ℕ (⊤ : P)) T k)) -
        grade ℕ (chainNode C (loAnchor (grade ℕ (⊤ : P)) T k)) := by
  have := loAnchor_le (grade ℕ (⊤ : P)) T k
  have := grade_chainNode hC hT hCT (loAnchor_mem (grade ℕ (⊤ : P)) T k)
  have := grade_chainNode hC hT hCT (hiAnchor_mem (grade ℕ (⊤ : P)) T hk)
  have := lt_hiAnchor_of_notMem hk h
  omega

/-- The maximal chain refining the chain `C` with grade set `T`: at grade `k` it takes the value
of the increasing chain of the interval between the nodes of the anchors surrounding `k`. -/
private noncomputable def refineChain (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    (k : Fin (grade ℕ (⊤ : P) + 1)) : P :=
  rChainNat hlab (chainNode_lo_le_hi hC hT hCT (Nat.lt_succ_iff.1 k.isLt))
    (k - loAnchor (grade ℕ (⊤ : P)) T k)

/-- The grade of the refinement at position `k` is `k`. -/
private theorem grade_refineChain (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    (k : Fin (grade ℕ (⊤ : P) + 1)) : grade ℕ (refineChain hlab hC hT hCT k) = k := by
  have hk := Nat.lt_succ_iff.1 k.isLt
  have hle : (k : ℕ) - loAnchor (grade ℕ (⊤ : P)) T k ≤
      grade ℕ (chainNode C (hiAnchor (grade ℕ (⊤ : P)) T k)) -
        grade ℕ (chainNode C (loAnchor (grade ℕ (⊤ : P)) T k)) :=
    Nat.lt_succ_iff.1 (sub_loAnchor_lt hC hT hCT hk)
  rw [refineChain, grade_rChainNat hlab _ hle, grade_chainNode hC hT hCT (loAnchor_mem _ _ _)]
  have := loAnchor_le (grade ℕ (⊤ : P)) T k
  omega

/-- If `k` is an anchor then the anchor below `k + 1` is `k` or `k + 1`. -/
private theorem loAnchor_succ_of_anchor {n : ℕ} {T : Finset ℕ} {k : ℕ} (hk : k ∈ anchors n T) :
    loAnchor n T (k + 1) = k ∨ loAnchor n T (k + 1) = k + 1 := by
  have h1 : k ≤ loAnchor n T (k + 1) := le_loAnchor hk (Nat.le_succ k)
  have h2 := loAnchor_le n T (k + 1)
  omega

/-- If `k` is an anchor and `k + 1` is not, then the lower anchor of `k + 1` is `k`. -/
private theorem loAnchor_succ_eq_of_mem_of_notMem {n : ℕ} {T : Finset ℕ} {k : ℕ}
    (hk : k ∈ anchors n T) (h1 : k + 1 ∉ anchors n T) :
    loAnchor n T (k + 1) = k := by
  rcases loAnchor_succ_of_anchor hk with h' | h'
  · exact h'
  · exact absurd (h' ▸ loAnchor_mem n T (k + 1)) h1

/-- If `k` is not an anchor, the lower anchor of `k` is strictly below `k`. -/
private theorem loAnchor_lt_of_notMem {n : ℕ} {T : Finset ℕ} {k : ℕ} (h : k ∉ anchors n T) :
    loAnchor n T k < k :=
  lt_of_le_of_ne (loAnchor_le n T k) fun he => h (he ▸ loAnchor_mem n T k)

/-- If `k + 1` is not an anchor, `k` and `k + 1` have the same lower anchor. -/
private theorem loAnchor_eq_loAnchor_succ_of_notMem {n : ℕ} {T : Finset ℕ} {k : ℕ}
    (h : k + 1 ∉ anchors n T) : loAnchor n T k = loAnchor n T (k + 1) := by
  have hlt := loAnchor_lt_of_notMem h
  exact loAnchor_eq_loAnchor_of_le (by omega) (Nat.le_succ k)

/-- If `k < n` and `k` is not an anchor then `k` and `k + 1` have the same upper anchor. -/
private theorem hiAnchor_succ_eq_hiAnchor_of_notMem {n : ℕ} {T : Finset ℕ} {k : ℕ} (hk : k < n)
    (h : k ∉ anchors n T) : hiAnchor n T (k + 1) = hiAnchor n T k := by
  have := lt_hiAnchor_of_notMem (by omega) h
  exact hiAnchor_eq_hiAnchor_of_le (Nat.le_succ k) (by omega) (by omega)

/-- The refinement starts at `⊥`. -/
private theorem refineChain_zero (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T) :
    refineChain hlab hC hT hCT 0 = ⊥ := by
  rw [refineChain]
  simp only [Fin.val_zero, loAnchor_zero, Nat.sub_zero]
  rw [rChainNat_zero, chainNode_zero]

/-- The refinement ends at `⊤`. -/
private theorem refineChain_last (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T) :
    refineChain hlab hC hT hCT (Fin.last _) = ⊤ := by
  have hn : ((Fin.last (grade ℕ (⊤ : P)) : Fin (grade ℕ (⊤ : P) + 1)) : ℕ) = grade ℕ (⊤ : P) :=
    Fin.val_last _
  have key : ∀ (k : Fin (grade ℕ (⊤ : P) + 1)), (k : ℕ) = grade ℕ (⊤ : P) →
      refineChain hlab hC hT hCT k = ⊤ := by
    intro k hk
    have hhi : hiAnchor (grade ℕ (⊤ : P)) T k = grade ℕ (⊤ : P) := by rw [hk, hiAnchor_right]
    have hlen : (k : ℕ) - loAnchor (grade ℕ (⊤ : P)) T k =
        grade ℕ (chainNode C (hiAnchor (grade ℕ (⊤ : P)) T k)) -
          grade ℕ (chainNode C (loAnchor (grade ℕ (⊤ : P)) T k)) := by
      rw [grade_chainNode hC hT hCT (loAnchor_mem _ _ _),
        grade_chainNode hC hT hCT (hiAnchor_mem _ _ (Nat.lt_succ_iff.1 k.isLt)), hhi, hk]
    have h1 := rChainNat_length hlab (s := chainNode C (loAnchor (grade ℕ (⊤ : P)) T k))
      (t := chainNode C (hiAnchor (grade ℕ (⊤ : P)) T k))
      (chainNode_lo_le_hi (T := T) hC hT hCT (Nat.lt_succ_iff.1 k.isLt))
    rw [refineChain]
    simp only [hlen]
    rw [h1, hhi]
    exact chainNode_top C hT hCT
  exact key _ hn

/-- At an anchor `a`, the refinement takes the value of the node of `a`. -/
private theorem refineChain_of_anchor (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    {k : Fin (grade ℕ (⊤ : P) + 1)} (hk : (k : ℕ) ∈ anchors (grade ℕ (⊤ : P)) T) :
    refineChain hlab hC hT hCT k = chainNode C k := by
  have hlo : loAnchor (grade ℕ (⊤ : P)) T k = k := loAnchor_eq_self hk
  rw [refineChain]
  simp only [hlo, Nat.sub_self]
  exact rChainNat_zero hlab _

/-- The refinement passes through every element of `C`. -/
private theorem mem_range_refineChain (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    {x : P} (hx : x ∈ C) : ∃ k, refineChain hlab hC hT hCT k = x := by
  have hxT : grade ℕ x ∈ T := hCT ▸ mem_image_of_mem _ hx
  have hx0 : grade ℕ x ≠ 0 := (mem_Ioo.1 (hT hxT)).1.ne'
  have hxn : grade ℕ x < grade ℕ (⊤ : P) := (mem_Ioo.1 (hT hxT)).2
  refine ⟨⟨grade ℕ x, by omega⟩, ?_⟩
  rw [refineChain_of_anchor hlab hC hT hCT (mem_anchors_of_mem hxT)]
  exact chainNode_of_mem hC hx hx0


/-- The value of the refinement at grade `k`, for `k ≤ n`. -/
private theorem refineChain_eq (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    {k : ℕ} (hk : k ≤ grade ℕ (⊤ : P)) :
    refineChain hlab hC hT hCT ⟨k, by omega⟩ =
      rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) hk)
        (k - loAnchor (grade ℕ (⊤ : P)) T k) := by
  rw [refineChain]

/-- If `k` is not an anchor, the refinement at `k` and at `k + 1` are consecutive entries of the
increasing chain of the segment of `k`. -/
private theorem refineChain_succ_of_notMem (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    {k : ℕ} (hk : k < grade ℕ (⊤ : P)) (h : k ∉ anchors (grade ℕ (⊤ : P)) T) :
    refineChain hlab hC hT hCT ⟨k + 1, by omega⟩ =
      rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k) (by omega))
        (k - loAnchor (grade ℕ (⊤ : P)) T k + 1) := by
  rw [refineChain_eq hlab hC hT hCT (by omega)]
  have hk1 : k + 1 ≤ grade ℕ (⊤ : P) := by omega
  have hlo_k := loAnchor_le (grade ℕ (⊤ : P)) T k
  by_cases h1 : k + 1 ∈ anchors (grade ℕ (⊤ : P)) T
  · -- `k + 1` is an anchor, the upper anchor of `k`
    have hhi : hiAnchor (grade ℕ (⊤ : P)) T k = k + 1 :=
      le_antisymm (hiAnchor_le (by omega) h1 (by omega)) (by
        have := lt_hiAnchor_of_notMem (n := grade ℕ (⊤ : P)) (by omega) h; omega)
    have hlo1 : loAnchor (grade ℕ (⊤ : P)) T (k + 1) = k + 1 := loAnchor_eq_self h1
    have hidx : k - loAnchor (grade ℕ (⊤ : P)) T k + 1 =
        grade ℕ (chainNode C (hiAnchor (grade ℕ (⊤ : P)) T k)) -
          grade ℕ (chainNode C (loAnchor (grade ℕ (⊤ : P)) T k)) := by
      rw [grade_chainNode hC hT hCT (loAnchor_mem _ _ _),
        grade_chainNode hC hT hCT (hiAnchor_mem _ _ (by omega)), hhi]
      omega
    rw [hidx, rChainNat_length, hhi]
    have e0 : k + 1 - loAnchor (grade ℕ (⊤ : P)) T (k + 1) = 0 := by rw [hlo1]; omega
    refine Eq.symm ?_
    refine Eq.symm ((rChainNat_congr hlab _ (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) hk1)
      rfl rfl e0).trans ?_)
    rw [rChainNat_zero, hlo1]
  · have hhi := hiAnchor_succ_eq_hiAnchor_of_notMem hk h
    have hlt : k + 1 < hiAnchor (grade ℕ (⊤ : P)) T k := by
      have := lt_hiAnchor_of_notMem (n := grade ℕ (⊤ : P)) (by omega) h
      have hne : hiAnchor (grade ℕ (⊤ : P)) T k ≠ k + 1 :=
        fun he => h1 (he ▸ hiAnchor_mem _ _ (by omega))
      omega
    have hlo : loAnchor (grade ℕ (⊤ : P)) T (k + 1) = loAnchor (grade ℕ (⊤ : P)) T k :=
      loAnchor_succ hk1 hlt
    refine (rChainNat_congr hlab _ _ ?_ ?_ ?_).symm
    · exact congrArg (chainNode C) hlo.symm
    · exact congrArg (chainNode C) hhi.symm
    · rw [hlo]; omega


/-- Consecutive entries of the refinement are related by `≤`. -/
private theorem refineChain_castSucc_le_succ (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    (i : Fin (grade ℕ (⊤ : P))) :
    refineChain hlab hC hT hCT i.castSucc ≤ refineChain hlab hC hT hCT i.succ := by
  obtain ⟨m, hm⟩ := i
  have hms : (⟨m, hm⟩ : Fin (grade ℕ (⊤ : P))).castSucc = ⟨m, by omega⟩ := rfl
  have hmu : (⟨m, hm⟩ : Fin (grade ℕ (⊤ : P))).succ = ⟨m + 1, by omega⟩ := rfl
  rw [hms, hmu]
  by_cases hm_anc : m ∈ anchors (grade ℕ (⊤ : P)) T
  · rw [refineChain_of_anchor hlab hC hT hCT (k := ⟨m, by omega⟩) hm_anc]
    by_cases hm1 : m + 1 ∈ anchors (grade ℕ (⊤ : P)) T
    · rw [refineChain_of_anchor hlab hC hT hCT (k := ⟨m + 1, by omega⟩) hm1]
      exact chainNode_le_chainNode hC hT hCT hm_anc hm1 (Nat.le_succ m)
    · have hlo1 := loAnchor_succ_eq_of_mem_of_notMem hm_anc hm1
      have hlen : 0 < grade ℕ (chainNode C (hiAnchor (grade ℕ (⊤ : P)) T (m + 1))) -
          grade ℕ (chainNode C (loAnchor (grade ℕ (⊤ : P)) T (m + 1))) := by
        have := sub_loAnchor_lt_length hC hT hCT (k := m + 1) (by omega) hm1
        omega
      have step := (rChainNat_covBy hlab
        (chainNode_lo_le_hi hC hT hCT (k := m + 1) (by omega)) (i := 0) hlen).le
      rw [rChainNat_zero] at step
      rw [refineChain_eq hlab hC hT hCT (k := m + 1) (by omega)]
      have hstart : chainNode C m = chainNode C (loAnchor (grade ℕ (⊤ : P)) T (m + 1)) :=
        congrArg (chainNode C) hlo1.symm
      rw [hstart]
      exact step.trans_eq (rChainNat_congr hlab _ _ rfl rfl (by rw [hlo1]; omega))
  · rw [refineChain_eq hlab hC hT hCT (k := m) (by omega),
      refineChain_succ_of_notMem hlab hC hT hCT hm hm_anc]
    exact (rChainNat_covBy hlab (chainNode_lo_le_hi hC hT hCT (k := m) (by omega))
      (sub_loAnchor_lt_length hC hT hCT (by omega) hm_anc)).le

/-- The refinement is a saturated chain. -/
private theorem isSatChain_refineChain (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T) :
    IsSatChain (refineChain hlab hC hT hCT) := by
  rw [isSatChain_iff]
  intro i
  have h1 : grade ℕ (refineChain hlab hC hT hCT i.castSucc) = i.val :=
    grade_refineChain hlab hC hT hCT _
  have h2 : grade ℕ (refineChain hlab hC hT hCT i.succ) = i.val + 1 :=
    grade_refineChain hlab hC hT hCT _
  have hle := refineChain_castSucc_le_succ hlab hC hT hCT i
  rw [covBy_iff_lt_covBy_grade (𝕆 := ℕ)]
  refine ⟨lt_of_le_of_ne hle fun he => by rw [he] at h1; omega, ?_⟩
  rw [h1, h2]
  exact Order.covBy_succ _

/-! ### Labels along the refinement -/

/-- The step of the refinement from grade `k` to grade `k + 1` lies in the segment of `k` when
`k` is not an anchor, and otherwise in the segment of `k + 1`. In both cases the two entries are
consecutive entries of one increasing chain. We record the label in the first case. -/
private theorem label_refineChain_of_notMem (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    {k : ℕ} (hk : k < grade ℕ (⊤ : P)) (h : k ∉ anchors (grade ℕ (⊤ : P)) T) :
    lab (refineChain hlab hC hT hCT ⟨k, by omega⟩)
        (refineChain hlab hC hT hCT ⟨k + 1, by omega⟩) =
      lab (rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k) (by omega))
          (k - loAnchor (grade ℕ (⊤ : P)) T k))
        (rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k) (by omega))
          (k - loAnchor (grade ℕ (⊤ : P)) T k + 1)) := by
  rw [refineChain_eq hlab hC hT hCT (k := k) (by omega),
    refineChain_succ_of_notMem hlab hC hT hCT hk h]

/-- If `k` is an anchor and `k + 1` is not, the step from `k` to `k + 1` is the first step of the
segment of `k + 1`, which starts at `k`. -/
private theorem label_refineChain_of_mem (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    {k : ℕ} (hk : k < grade ℕ (⊤ : P)) (h : k ∈ anchors (grade ℕ (⊤ : P)) T)
    (h1 : k + 1 ∉ anchors (grade ℕ (⊤ : P)) T) :
    lab (refineChain hlab hC hT hCT ⟨k, by omega⟩)
        (refineChain hlab hC hT hCT ⟨k + 1, by omega⟩) =
      lab (rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) (by omega)) 0)
        (rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) (by omega)) 1) := by
  have hk1 : k + 1 ≤ grade ℕ (⊤ : P) := by omega
  have hlo1 := loAnchor_succ_eq_of_mem_of_notMem h h1
  have e1 : refineChain hlab hC hT hCT ⟨k + 1, by omega⟩ =
      rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) hk1) 1 := by
    rw [refineChain_eq hlab hC hT hCT (k := k + 1) hk1]
    exact rChainNat_congr hlab _ _ rfl rfl (by rw [hlo1]; omega)
  have e0 : refineChain hlab hC hT hCT ⟨k, by omega⟩ =
      rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) hk1) 0 := by
    rw [refineChain_of_anchor hlab hC hT hCT (k := ⟨k, by omega⟩) h, rChainNat_zero, hlo1]
  rw [e0, e1]

/-- If the grade `k + 1` is not an anchor, the label of the refinement on the step from `k` to
`k + 1` is at most its label on the step from `k + 1` to `k + 2`. -/
private theorem label_refineChain_le_of_notMem (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    {k : ℕ} (hk : k + 1 < grade ℕ (⊤ : P))
    (h : k + 1 ∉ anchors (grade ℕ (⊤ : P)) T) :
    lab (refineChain hlab hC hT hCT ⟨k, by omega⟩)
        (refineChain hlab hC hT hCT ⟨k + 1, by omega⟩) ≤
      lab (refineChain hlab hC hT hCT ⟨k + 1, by omega⟩)
        (refineChain hlab hC hT hCT ⟨k + 1 + 1, by omega⟩) := by
  rw [label_refineChain_of_notMem hlab hC hT hCT (k := k + 1) hk h]
  have hlen := sub_loAnchor_lt_length hC hT hCT (k := k + 1) (by omega) h
  by_cases hka : k ∈ anchors (grade ℕ (⊤ : P)) T
  · rw [label_refineChain_of_mem hlab hC hT hCT (k := k) (by omega) hka h]
    have hlo1 := loAnchor_succ_eq_of_mem_of_notMem hka h
    have hidx : k + 1 - loAnchor (grade ℕ (⊤ : P)) T (k + 1) = 1 := by rw [hlo1]; omega
    have key := rChainNat_label_le hlab
      (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) (by omega))
      (i := 0) (j := k + 1 - loAnchor (grade ℕ (⊤ : P)) T (k + 1)) (Nat.zero_le _) hlen
    simpa only [hidx] using key
  · rw [label_refineChain_of_notMem hlab hC hT hCT (k := k) (by omega) hka]
    have hlo := loAnchor_eq_loAnchor_succ_of_notMem (n := grade ℕ (⊤ : P)) (T := T) h
    have hhi := hiAnchor_succ_eq_hiAnchor_of_notMem (n := grade ℕ (⊤ : P)) (T := T)
      (k := k) (by omega) hka
    have hj : k + 1 - loAnchor (grade ℕ (⊤ : P)) T (k + 1) =
        k - loAnchor (grade ℕ (⊤ : P)) T k + 1 := by
      have := loAnchor_le (grade ℕ (⊤ : P)) T k; rw [← hlo]; omega
    have tr : ∀ a : ℕ,
        rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k) (by omega)) a =
        rChainNat hlab (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) (by omega)) a :=
      fun a => rChainNat_congr hlab _ _ (congrArg (chainNode C) hlo)
        (congrArg (chainNode C) hhi.symm) rfl
    rw [tr _, tr _]
    have key := rChainNat_label_le hlab
      (chainNode_lo_le_hi hC hT hCT (T := T) (k := k + 1) (by omega))
      (i := k - loAnchor (grade ℕ (⊤ : P)) T k)
      (j := k + 1 - loAnchor (grade ℕ (⊤ : P)) T (k + 1)) (by omega) hlen
    simpa only [hj] using key

/-- The descent set (counted from `1`) of the label word of the refinement of `C` is contained in
the grade set `T` of `C`. -/
private theorem image_descentSet_refineChain_subset (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T) :
    (descentSet (chainLabels lab (refineChain hlab hC hT hCT))).image (· + 1) ⊆ T := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
  obtain ⟨h1, hlt⟩ := mem_descentSet.1 hi
  have hmid : i + 1 ∈ anchors (grade ℕ (⊤ : P)) T := by
    by_contra hnot
    have hle := label_refineChain_le_of_notMem hlab hC hT hCT (k := i) h1 hnot
    simp only [chainLabels_apply, Fin.castSucc_mk, Fin.succ_mk] at hlt
    exact absurd hle (not_le.2 hlt)
  rcases mem_anchors.1 hmid with h0 | hn | hT'
  · omega
  · omega
  · exact hT'

/-! ### Maximal chains -/

/-- A **maximal chain** of `P`, as a saturated chain from `⊥` to `⊤` indexed by grades. -/
private abbrev IsMaxChainFun (c : Fin (grade ℕ (⊤ : P) + 1) → P) : Prop :=
  c 0 = ⊥ ∧ c (Fin.last _) = ⊤ ∧ IsSatChain c

/-- The grade of the `k`-th entry of a maximal chain is `k`. -/
private theorem grade_of_isMaxChainFun {c : Fin (grade ℕ (⊤ : P) + 1) → P} (hc : IsMaxChainFun c)
    (k : Fin (grade ℕ (⊤ : P) + 1)) : grade ℕ (c k) = k := by
  rw [(And.right (And.right hc)).grade_apply, hc.1, grade_bot]
  simp

open scoped Classical in
/-- The restriction of a maximal chain `c` to the grades in `T`: the set of entries of `c` whose
grade lies in `T`. -/
private noncomputable def restrictChain (T : Finset ℕ)
    (c : Fin (grade ℕ (⊤ : P) + 1) → P) : Finset P :=
  (univ.filter (fun k : Fin (grade ℕ (⊤ : P) + 1) => (k : ℕ) ∈ T)).image c

private theorem mem_restrictChain {T : Finset ℕ} {c : Fin (grade ℕ (⊤ : P) + 1) → P} {x : P} :
    x ∈ restrictChain T c ↔ ∃ k : Fin (grade ℕ (⊤ : P) + 1), (k : ℕ) ∈ T ∧ c k = x := by
  simp [restrictChain]

private theorem isChain_restrictChain {T : Finset ℕ} {c : Fin (grade ℕ (⊤ : P) + 1) → P}
    (hc : IsSatChain c) : IsChain (· ≤ ·) (restrictChain T c : Set P) :=
  hc.monotone.isChain_range.mono (by simp [restrictChain])

private theorem image_grade_restrictChain {T : Finset ℕ} (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P)))
    {c : Fin (grade ℕ (⊤ : P) + 1) → P} (hc : IsMaxChainFun c) :
    (restrictChain T c).image (grade ℕ) = T := by
  ext a
  simp only [mem_image, mem_restrictChain]
  constructor
  · rintro ⟨x, ⟨k, hk, rfl⟩, rfl⟩
    rwa [grade_of_isMaxChainFun hc]
  · intro ha
    have := mem_Ioo.1 (hT ha)
    exact ⟨c ⟨a, by omega⟩, ⟨⟨a, by omega⟩, ha, rfl⟩, grade_of_isMaxChainFun hc _⟩

/-- The node of a grade `a ∈ T` attached to the restriction of `c` is the entry of `c` of grade
`a`. -/
private theorem chainNode_restrictChain {T : Finset ℕ} (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P)))
    {c : Fin (grade ℕ (⊤ : P) + 1) → P} (hc : IsMaxChainFun c) {a : ℕ} (ha : a ∈ T) :
    chainNode (restrictChain T c) a = c ⟨a, by have := (mem_Ioo.1 (hT ha)).2; omega⟩ := by
  have ha' := mem_Ioo.1 (hT ha)
  have hmem : c ⟨a, by omega⟩ ∈ restrictChain T c :=
    mem_restrictChain.2 ⟨⟨a, by omega⟩, ha, rfl⟩
  have hg : grade ℕ (c ⟨a, by omega⟩) = a := grade_of_isMaxChainFun hc _
  have := chainNode_of_mem (isChain_restrictChain (T := T) (And.right (And.right hc))) hmem
    (by rw [hg]; exact ha'.1.ne')
  rwa [hg] at this

/-- The node of an anchor attached to the restriction of a maximal chain `c` is the entry of `c`
at that grade. -/
private theorem chainNode_restrictChain_anchor {T : Finset ℕ} (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P)))
    {c : Fin (grade ℕ (⊤ : P) + 1) → P} (hc : IsMaxChainFun c) {a : ℕ}
    (ha : a ∈ anchors (grade ℕ (⊤ : P)) T) (han : a ≤ grade ℕ (⊤ : P)) :
    chainNode (restrictChain T c) a = c ⟨a, by omega⟩ := by
  rcases mem_anchors.1 ha with rfl | rfl | ha
  · rw [chainNode_zero, ← hc.1]
    exact congrArg c (Fin.ext rfl)
  · refine (chainNode_top _ hT (image_grade_restrictChain hT hc)).trans ?_
    exact hc.2.1.symm.trans (congrArg c (Fin.ext (Fin.val_last _).symm)).symm
  · exact chainNode_restrictChain hT hc ha

/-- If the shifted descent set of the label word of a maximal chain `c` is contained in `T`, then
the labels of `c` weakly increase between positions whose upper end is not an anchor. -/
private theorem label_le_of_descent_subset {T : Finset ℕ} {c : Fin (grade ℕ (⊤ : P) + 1) → P}
    (hD : (descentSet (chainLabels lab c)).image (· + 1) ⊆ T) {k : ℕ}
    (hk : k + 1 < grade ℕ (⊤ : P)) (h : k + 1 ∉ anchors (grade ℕ (⊤ : P)) T) :
    chainLabels lab c ⟨k, by omega⟩ ≤ chainLabels lab c ⟨k + 1, hk⟩ := by
  by_contra hlt
  push Not at hlt
  have hd : k ∈ descentSet (chainLabels lab c) := mem_descentSet.2 ⟨by omega, hlt⟩
  have : k + 1 ∈ T := hD (mem_image.2 ⟨k, hd, rfl⟩)
  exact h (mem_anchors_of_mem this)

/-- No anchor lies strictly between the anchors surrounding `k`, for `k ≤ n`. -/
private theorem notMem_anchors_of_between {n : ℕ} {T : Finset ℕ} {k a : ℕ} (hk : k ≤ n)
    (h1 : loAnchor n T k < a) (h2 : a < hiAnchor n T k) : a ∉ anchors n T := by
  intro ha
  rcases le_or_gt a k with hak | hka
  · exact absurd (le_loAnchor ha hak) (not_le.2 h1)
  · exact absurd (hiAnchor_le hk ha hka.le) (not_le.2 h2)

/-- Between two consecutive anchors, the labels of a maximal chain whose shifted descent set lies
in `T` weakly increase. -/
private theorem label_mono_of_descent_subset {T : Finset ℕ} {c : Fin (grade ℕ (⊤ : P) + 1) → P}
    (hD : (descentSet (chainLabels lab c)).image (· + 1) ⊆ T) {k : ℕ}
    (hk : k ≤ grade ℕ (⊤ : P)) {i j : ℕ} (hij : i ≤ j)
    (hlo : loAnchor (grade ℕ (⊤ : P)) T k ≤ i)
    (hj : j < hiAnchor (grade ℕ (⊤ : P)) T k) (hjn : j < grade ℕ (⊤ : P)) :
    chainLabels lab c ⟨i, by
        have := hiAnchor_le_right (grade ℕ (⊤ : P)) T hk; omega⟩ ≤
      chainLabels lab c ⟨j, by
        have := hiAnchor_le_right (grade ℕ (⊤ : P)) T hk; omega⟩ := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    refine (ih (by omega) (by omega)).trans ?_
    have hna : j + 1 ∉ anchors (grade ℕ (⊤ : P)) T :=
      notMem_anchors_of_between hk (by omega) (by omega)
    exact label_le_of_descent_subset (lab := lab) hD (k := j) (by omega) hna


/-- A function on `Fin m` that weakly increases at each successive step is monotone. -/
private theorem monotone_of_le_succ {m : ℕ} {f : Fin m → ℤ}
    (hf : ∀ i : ℕ, (hi : i + 1 < m) → f ⟨i, by omega⟩ ≤ f ⟨i + 1, hi⟩) : Monotone f := by
  cases m with
  | zero => intro a; exact Fin.elim0 a
  | succ m =>
    exact Fin.monotone_iff_le_succ.2 fun i => hf i (Nat.succ_lt_succ i.isLt)

/-- Between two surrounding anchors of `k`, the corresponding segment of a maximal chain with
shifted descent set contained in `T` agrees with the unique increasing chain of that interval. -/
private theorem segment_eq_rChain (hlab : IsRLabeling P lab) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) {cc : Fin (grade ℕ (⊤ : P) + 1) → P}
    (hc : IsMaxChainFun cc) (hD : (descentSet (chainLabels lab cc)).image (· + 1) ⊆ T)
    {k : ℕ} (hk : k ≤ grade ℕ (⊤ : P)) :
    (fun i : Fin (grade ℕ (chainNode (restrictChain T cc) (hiAnchor (grade ℕ (⊤ : P)) T k)) -
        grade ℕ (chainNode (restrictChain T cc) (loAnchor (grade ℕ (⊤ : P)) T k)) + 1) =>
      cc ⟨loAnchor (grade ℕ (⊤ : P)) T k + i, by
        have hC := isChain_restrictChain (T := T) hc.2.2
        have hCT := image_grade_restrictChain hT hc
        have hlo := loAnchor_le (grade ℕ (⊤ : P)) T k
        have hhi := le_hiAnchor (grade ℕ (⊤ : P)) T hk
        have hgs := grade_chainNode hC hT hCT (loAnchor_mem (grade ℕ (⊤ : P)) T k)
        have hgt := grade_chainNode hC hT hCT (hiAnchor_mem (grade ℕ (⊤ : P)) T hk)
        have hhin := hiAnchor_le_right (grade ℕ (⊤ : P)) T hk
        have := i.isLt; omega⟩) =
      rChain hlab (chainNode_lo_le_hi (isChain_restrictChain (T := T) hc.2.2) hT
        (image_grade_restrictChain hT hc) hk) := by
  have hC := isChain_restrictChain (T := T) hc.2.2
  have hCT := image_grade_restrictChain hT hc
  have hlo := loAnchor_le (grade ℕ (⊤ : P)) T k
  have hhi := le_hiAnchor (grade ℕ (⊤ : P)) T hk
  have hhin := hiAnchor_le_right (grade ℕ (⊤ : P)) T hk
  have hgs := grade_chainNode hC hT hCT (loAnchor_mem (grade ℕ (⊤ : P)) T k)
  have hgt := grade_chainNode hC hT hCT (hiAnchor_mem (grade ℕ (⊤ : P)) T hk)
  have hnode_lo := chainNode_restrictChain_anchor hT hc (loAnchor_mem (grade ℕ (⊤ : P)) T k)
    (by omega)
  have hnode_hi := chainNode_restrictChain_anchor hT hc (hiAnchor_mem (grade ℕ (⊤ : P)) T hk) hhin
  refine eq_rChain hlab (chainNode_lo_le_hi hC hT hCT hk) ?_ ?_ ?_ ?_
  · exact (congrArg cc (Fin.ext (Nat.add_zero _))).trans hnode_lo.symm
  · exact (congrArg cc (Fin.ext (by simp only [Fin.val_last]; omega))).trans hnode_hi.symm
  · rw [isSatChain_iff]
    intro i
    have h := hc.2.2.covBy ⟨loAnchor (grade ℕ (⊤ : P)) T k + i, by have := i.isLt; omega⟩
    have e1 : cc ⟨loAnchor (grade ℕ (⊤ : P)) T k + i.castSucc, by have := i.isLt; omega⟩ =
        cc ⟨loAnchor (grade ℕ (⊤ : P)) T k + i, by have := i.isLt; omega⟩ :=
      congrArg cc (Fin.ext (by simp))
    have e2 : cc ⟨loAnchor (grade ℕ (⊤ : P)) T k + i.succ, by have := i.isLt; omega⟩ =
        cc ⟨loAnchor (grade ℕ (⊤ : P)) T k + i + 1, by have := i.isLt; omega⟩ :=
      congrArg cc (Fin.ext (by simp; omega))
    exact e1.symm ▸ e2.symm ▸ h
  · refine monotone_of_le_succ fun i hi => ?_
    have h1 := label_mono_of_descent_subset (lab := lab) hD hk
      (i := loAnchor (grade ℕ (⊤ : P)) T k + i)
      (j := loAnchor (grade ℕ (⊤ : P)) T k + i + 1) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      (by omega) (by omega)
    simp only [chainLabels_apply, Fin.castSucc_mk, Fin.succ_mk, Nat.add_assoc] at h1 ⊢
    exact h1

/-- A maximal chain whose shifted descent set lies in `T` agrees with the refinement of its
restriction to the grades in `T`. -/
private theorem refineChain_restrictChain (hlab : IsRLabeling P lab) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) {cc : Fin (grade ℕ (⊤ : P) + 1) → P}
    (hc : IsMaxChainFun cc) (hD : (descentSet (chainLabels lab cc)).image (· + 1) ⊆ T)
    (k : Fin (grade ℕ (⊤ : P) + 1)) :
    refineChain hlab (isChain_restrictChain (T := T) hc.2.2) hT
      (image_grade_restrictChain hT hc) k = cc k := by
  have hk : (k : ℕ) ≤ grade ℕ (⊤ : P) := Nat.lt_succ_iff.1 k.isLt
  have hkl := sub_loAnchor_lt (isChain_restrictChain (T := T) hc.2.2) hT
    (image_grade_restrictChain hT hc) hk
  rw [refineChain, rChainNat_eq_rChain hlab _ hkl, ← segment_eq_rChain hlab hT hc hD hk]
  exact congrArg cc (Fin.ext (by simp only; have := loAnchor_le (grade ℕ (⊤ : P)) T k; omega))

/-! ### The bijection between chains and maximal chains -/

/-- The grade of an entry of the refinement of `C` lies in `T` exactly when the entry lies in
`C`. -/
private theorem refineChain_mem_iff (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T)
    (k : Fin (grade ℕ (⊤ : P) + 1)) :
    (k : ℕ) ∈ T ↔ refineChain hlab hC hT hCT k ∈ C := by
  constructor
  · intro hk
    have hk0 : (k : ℕ) ≠ 0 := (mem_Ioo.1 (hT hk)).1.ne'
    have hx : ∃ x ∈ C, grade ℕ x = k := by
      rw [← hCT] at hk
      exact mem_image.1 hk
    obtain ⟨x, hxC, hxk⟩ := hx
    have h1 : refineChain hlab hC hT hCT k = chainNode C k :=
      refineChain_of_anchor hlab hC hT hCT (mem_anchors_of_mem hk)
    have h2 : chainNode C (grade ℕ x) = x :=
      chainNode_of_mem hC hxC (by rw [hxk]; exact hk0)
    rw [h1, ← hxk, h2]
    exact hxC
  · intro hk
    have := mem_image_of_mem (grade ℕ) hk
    rwa [grade_refineChain, hCT] at this

/-- Restricting the refinement of `C` to the grades in `T` gives back `C`. -/
private theorem restrictChain_refineChain (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T) :
    restrictChain T (refineChain hlab hC hT hCT) = C := by
  ext x
  rw [mem_restrictChain]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact (refineChain_mem_iff hlab hC hT hCT k).1 hk
  · intro hx
    obtain ⟨k, hk⟩ := mem_range_refineChain hlab hC hT hCT hx
    exact ⟨k, (refineChain_mem_iff hlab hC hT hCT k).2 (hk ▸ hx), hk⟩

/-- The refinement of a chain `C` with grade set `T` is a maximal chain. -/
private theorem isMaxChainFun_refineChain (hlab : IsRLabeling P lab) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hCT : C.image (grade ℕ) = T) :
    IsMaxChainFun (refineChain hlab hC hT hCT) :=
  ⟨refineChain_zero hlab hC hT hCT, refineChain_last hlab hC hT hCT,
    isSatChain_refineChain hlab hC hT hCT⟩

open scoped Classical in
/-- The flag f-vector `α(T)` counts the maximal chains whose shifted descent set is contained in
`T`, for an R-labeling and `T ⊆ {1, …, n - 1}`. -/
private theorem flagF_eq_card_image_descentSet_subset (hlab : IsRLabeling P lab) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) :
    flagF P T = Nat.card {cc : Fin (grade ℕ (⊤ : P) + 1) → P // IsMaxChainFun cc ∧
      (descentSet (chainLabels lab cc)).image (· + 1) ⊆ T} := by
  rw [flagF_eq_natCard]
  refine Nat.card_congr ?_
  refine
    { toFun := fun C => ⟨refineChain hlab C.property.1 hT C.property.2,
        isMaxChainFun_refineChain hlab C.property.1 hT C.property.2,
        image_descentSet_refineChain_subset hlab C.property.1 hT C.property.2⟩
      invFun := fun cc => ⟨restrictChain T cc.val, isChain_restrictChain cc.property.1.2.2,
        image_grade_restrictChain hT cc.property.1⟩
      left_inv := fun C => ?_
      right_inv := fun cc => ?_ }
  · exact Subtype.ext (restrictChain_refineChain hlab C.property.1 hT C.property.2)
  · refine Subtype.ext (funext fun k => ?_)
    exact refineChain_restrictChain hlab hT cc.property.1 cc.property.2 k

open scoped Classical in
/-- Grouping the maximal chains whose shifted descent set is contained in `T` by that descent
set. -/
private theorem card_image_descentSet_subset_eq_sum_numChainsWithDescents [Finite P]
    (lab : P → P → ℤ) {T : Finset ℕ} :
    Nat.card {cc : Fin (grade ℕ (⊤ : P) + 1) → P // IsMaxChainFun cc ∧
      (descentSet (chainLabels lab cc)).image (· + 1) ⊆ T} =
      ∑ U ∈ T.powerset, numChainsWithDescents P lab U := by
  classical
  have : Fintype P := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := fun cc => (descentSet (chainLabels lab cc)).image (· + 1))
    (t := T.powerset) ?_]
  · refine sum_congr rfl fun U hU => ?_
    rw [numChainsWithDescents_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext cc
    simp only [mem_filter, mem_univ, true_and, mem_powerset] at hU ⊢
    constructor
    · rintro ⟨⟨hc, -⟩, hU'⟩
      exact ⟨hc.1, hc.2.1, hc.2.2, hU'⟩
    · rintro ⟨h0, hl, hs, hU'⟩
      exact ⟨⟨⟨h0, hl, hs⟩, hU' ▸ hU⟩, hU'⟩
  · intro cc hcc
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hcc
    exact mem_powerset.2 hcc.2

end RefineChain

end RLabeling

section RLabelingResults

open RLabeling

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeMinOrder ℕ P]
  {lab : P → P → ℤ}

/-- For an R-labeling and `T ⊆ {1, …, n - 1}`, `α(T) = ∑_{U ⊆ T} γ(U)`, where `γ(U)` is the
number of maximal chains with shifted descent set `U`. -/
theorem flagF_eq_sum_numChainsWithDescents [Finite P] (hlab : IsRLabeling P lab) {T : Finset ℕ}
    (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) :
    (flagF P T : ℤ) = ∑ U ∈ T.powerset, (numChainsWithDescents P lab U : ℤ) := by
  rw [flagF_eq_card_image_descentSet_subset hlab hT,
    card_image_descentSet_subset_eq_sum_numChainsWithDescents lab]
  simp only [Nat.cast_sum]

end RLabelingResults

section RLabelingTheorem

variable (P : Type*) [PartialOrder P] [Finite P] [BoundedOrder P] [GradeMinOrder ℕ P]

/-- **The R-labeling theorem** (Stanley, EC1 Theorem 3.14.2): for an R-labeling and
`S ⊆ {1, …, n - 1}`, the flag h-vector `flagH P S` equals the number of maximal chains whose label
word has (shifted) descent set `S`. -/
theorem flagH_eq_numChainsWithDescents {lab : P → P → ℤ} (hlab : IsRLabeling P lab)
    {S : Finset ℕ} (hS : S ⊆ Ioo 0 (grade ℕ (⊤ : P))) :
    flagH P S = numChainsWithDescents P lab S := by
  classical
  let f : Finset ℕ → ℤ := fun U =>
    if U ⊆ S then (numChainsWithDescents P lab U : ℤ) else 0
  let g : Finset ℕ → ℤ := fun T => ∑ U ∈ Iic T, f U
  have hg : ∀ T ⊆ S, g T = flagF P T := fun T hT => by
    rw [flagF_eq_sum_numChainsWithDescents hlab (hT.trans hS)]
    simpa [g, f, Finset.Iic_eq_powerset] using
      Finset.sum_congr rfl fun U hU => ite_eq_left ((mem_powerset.1 hU).trans hT)
  have hinv := ((IncidenceAlgebra.sum_Iic_eq_iff f g).1 (fun _ => rfl) S).symm
  rw [Finset.Iic_eq_powerset] at hinv
  rw [flagH_def]
  calc
    ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S \ T).card * (flagF P T : ℤ)
      = ∑ T ∈ S.powerset, IncidenceAlgebra.mu ℤ T S * g T := by
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [Finset.mu_eq_neg_one_pow_card_sdiff (mem_powerset.1 hT), hg T (mem_powerset.1 hT)]
    _ = f S := hinv
    _ = numChainsWithDescents P lab S := ite_eq_left Subset.rfl

end RLabelingTheorem

end TauCeti
