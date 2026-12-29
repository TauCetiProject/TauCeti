/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.ReverseTableau
public import TauCeti.Combinatorics.Young.SkewTableau.Basic

/-!
# Reverse semistandard skew tableaux

For Young diagrams `μ ≤ λ`, a **reverse semistandard tableau of skew shape `λ/μ`** fills the cells
of `λ` outside `μ` with natural numbers that decrease weakly along the rows and strictly down the
columns. It is the order-reversed form of a semistandard skew tableau
(`TauCeti.SkewSemistandardYoungTableau`). The straight shapes `λ/∅` give the reverse semistandard
tableaux of shape `λ` (`TauCeti.ReverseSSYT`).

In a finite alphabet `{0, …, N - 1}` the complementation `e ↦ N - 1 - e` of the letters exchanges
the reverse and the ordinary semistandard skew tableaux, and it reverses the content: the letter
`k` occurs in a tableau as often as the letter `N - 1 - k` does in its complement.

## Main definitions

* `TauCeti.ReverseSkewTableau inner outer`: the reverse semistandard tableaux of shape
  `outer / inner`, functions `ℕ → ℕ → ℕ` that vanish off the skew cells.
* `TauCeti.ReverseSkewTableau.content`: the number of skew cells carrying each letter.
* `TauCeti.ReverseSkewTableau.botEquiv μ`: the reverse skew tableaux of shape `μ/∅` are the
  reverse semistandard tableaux of shape `μ`.
* `TauCeti.BoundedReverseSkewTableau N inner outer`: those with entries smaller than `N`, a finite
  type.
* `TauCeti.BoundedReverseSkewTableau.complEquiv N inner outer`: complementation, an equivalence
  with `TauCeti.BoundedSkewSSYT N inner outer`.

## Main results

* `TauCeti.BoundedReverseSkewTableau.content_complEquiv`: complementation reverses the content.
* `TauCeti.BoundedReverseSkewTableau.botEquiv_complEquiv`: on straight shapes, complementation of
  skew tableaux is the complementation `TauCeti.BoundedReverseSSYT.complEquiv`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Section 7.10, p. 314.
* C. Defant (AxiomProver), AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0): the structure `SkewReverseTableau` of
  `EnumerativeCombinatorics/Definitions.lean`, and the complementation `reverseEquiv` of
  `EnumerativeCombinatorics/SymmetricFunction/Schur/ReverseKostka.lean`.
-/

public section

namespace TauCeti

/-- A **reverse semistandard tableau of skew shape `outer / inner`**: a filling of the cells of
`outer` outside `inner` by natural numbers, weakly decreasing along each row and strictly
decreasing down each column. It is stored as a function `ℕ → ℕ → ℕ` vanishing off those cells, and
it carries the containment `inner ≤ outer`, so there are no tableaux of shape `outer / inner`
otherwise. -/
structure ReverseSkewTableau (inner outer : YoungDiagram) where
  /-- `entry i j` is the entry in row `i` and column `j`. -/
  entry : ℕ → ℕ → ℕ
  /-- The inner diagram is contained in the outer one. -/
  le : inner ≤ outer
  /-- The entries in each row of the skew shape are weakly decreasing, from left to right. -/
  row_weak' : ∀ {i j₁ j₂ : ℕ}, j₁ < j₂ → (i, j₁) ∉ inner → (i, j₂) ∈ outer →
    entry i j₂ ≤ entry i j₁
  /-- The entries in each column of the skew shape are strictly decreasing, from top to bottom. -/
  col_strict' : ∀ {i₁ i₂ j : ℕ}, i₁ < i₂ → (i₁, j) ∉ inner → (i₂, j) ∈ outer →
    entry i₂ j < entry i₁ j
  /-- `entry` vanishes off the skew cells. -/
  zeros' : ∀ {i j : ℕ}, (i, j) ∉ outer.cells \ inner.cells → entry i j = 0

namespace ReverseSkewTableau

variable {inner outer : YoungDiagram} {i i₁ i₂ j j₁ j₂ : ℕ}

instance : FunLike (ReverseSkewTableau inner outer) ℕ (ℕ → ℕ) where
  coe := entry
  coe_injective := by rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h; congr

/-- The `entry` field of a reverse skew tableau is its coercion to a function. -/
@[simp]
theorem entry_eq_coe (T : ReverseSkewTableau inner outer) : T.entry = ⇑T := rfl

@[simp]
theorem mk_apply (f : ℕ → ℕ → ℕ) (hle hr hc hz) :
    (mk (inner := inner) (outer := outer) f hle hr hc hz) i j = f i j := rfl

/-- The entries of a reverse skew tableau decrease weakly along each row of the skew shape. -/
theorem row_weak (T : ReverseSkewTableau inner outer) (hj : j₁ ≤ j₂) (h₁ : (i, j₁) ∉ inner)
    (h₂ : (i, j₂) ∈ outer) : T i j₂ ≤ T i j₁ := by
  obtain rfl | hj := hj.eq_or_lt
  · exact le_rfl
  · exact T.row_weak' hj h₁ h₂

/-- The entries of a reverse skew tableau decrease strictly down each column of the skew shape. -/
theorem col_strict (T : ReverseSkewTableau inner outer) (hi : i₁ < i₂) (h₁ : (i₁, j) ∉ inner)
    (h₂ : (i₂, j) ∈ outer) : T i₂ j < T i₁ j :=
  T.col_strict' hi h₁ h₂

/-- A reverse skew tableau vanishes off its skew cells. -/
theorem zeros_of_notMem_sdiff (T : ReverseSkewTableau inner outer)
    (h : (i, j) ∉ outer.cells \ inner.cells) : T i j = 0 :=
  T.zeros' h

/-- A reverse skew tableau vanishes on the cells of the inner diagram. -/
theorem zeros_of_mem_inner (T : ReverseSkewTableau inner outer) (h : (i, j) ∈ inner) :
    T i j = 0 :=
  T.zeros_of_notMem_sdiff (by simp [h])

/-- A reverse skew tableau vanishes off the outer diagram. -/
theorem zeros (T : ReverseSkewTableau inner outer) (h : (i, j) ∉ outer) : T i j = 0 :=
  T.zeros_of_notMem_sdiff (by simp [h])

/-- Two reverse skew tableaux that agree on the cells of their shape are equal. -/
@[ext]
theorem ext {T T' : ReverseSkewTableau inner outer}
    (h : ∀ i j, (i, j) ∈ outer.cells \ inner.cells → T i j = T' i j) : T = T' := by
  refine DFunLike.ext T T' fun i => funext fun j => ?_
  by_cases hc : (i, j) ∈ outer.cells \ inner.cells
  · exact h i j hc
  · rw [T.zeros_of_notMem_sdiff hc, T'.zeros_of_notMem_sdiff hc]

/-- The entries of a reverse skew tableau decrease weakly to the right and downwards, between cells
of the skew shape. -/
theorem entry_le_of_le (T : ReverseSkewTableau inner outer) (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂)
    (h₁ : (i₁, j₁) ∉ inner) (h₂ : (i₂, j₂) ∈ outer) : T i₂ j₂ ≤ T i₁ j₁ := by
  have h : (i₁, j₂) ∉ inner := fun h => h₁ (inner.up_left_mem le_rfl hj h)
  refine le_trans ?_ (T.row_weak hj h₁ (outer.up_left_mem hi le_rfl h₂))
  obtain rfl | hi := hi.eq_or_lt
  · exact le_rfl
  · exact (T.col_strict hi h h₂).le

/-! ### Content -/

/-- The **content** of a reverse skew tableau: `content T k` is the number of skew cells whose entry
is `k`. -/
noncomputable def content (T : ReverseSkewTableau inner outer) : ℕ →₀ ℕ :=
  ((outer.cells \ inner.cells).val.map fun c => T c.1 c.2).toFinsupp

/-- The content of a reverse skew tableau counts the skew cells carrying a given entry. -/
theorem content_apply (T : ReverseSkewTableau inner outer) (k : ℕ) :
    T.content k = ((outer.cells \ inner.cells).filter fun c => T c.1 c.2 = k).card := by
  rw [content, Multiset.toFinsupp_apply, Multiset.count_map]
  simp [Finset.card, Finset.filter_val, eq_comm]

/-- The letter on a skew cell occurs in the content. -/
theorem content_apply_pos (T : ReverseSkewTableau inner outer)
    (h : (i, j) ∈ outer.cells \ inner.cells) : 0 < T.content (T i j) := by
  rw [content_apply, Finset.card_pos]
  exact ⟨(i, j), Finset.mem_filter.mpr ⟨h, rfl⟩⟩

/-- The content of a reverse skew tableau adds up to the number of skew cells,
`|outer| - |inner|`. -/
theorem sum_content (T : ReverseSkewTableau inner outer) :
    (T.content.sum fun _ m => m) = outer.card - inner.card := by
  refine (Finsupp.card_toMultiset T.content).symm.trans ?_
  rw [content, Multiset.toFinsupp_toMultiset, Multiset.card_map, ← Finset.card_def,
    YoungDiagram.card_cells_sdiff T.le]

/-! ### Straight shapes -/

/-- **The reverse skew tableaux of straight shape `μ/∅` are the reverse semistandard tableaux of
shape `μ`**, with the same entries. -/
def botEquiv (μ : YoungDiagram) : ReverseSkewTableau ⊥ μ ≃ ReverseSSYT μ where
  toFun T :=
    { entry := T
      row_weak' hj h := T.row_weak hj.le (YoungDiagram.notMem_bot _) h
      col_strict' hi h := T.col_strict hi (YoungDiagram.notMem_bot _) h
      zeros' h := T.zeros h }
  invFun T :=
    { entry := T
      le := bot_le
      row_weak' hj _ h := T.row_weak hj.le h
      col_strict' hi _ h := T.col_strict hi h
      zeros' h := T.zeros (by simpa using h) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- `TauCeti.ReverseSkewTableau.botEquiv` keeps the entries. -/
@[simp]
theorem botEquiv_apply {μ : YoungDiagram} (T : ReverseSkewTableau ⊥ μ) (i j : ℕ) :
    botEquiv μ T i j = T i j :=
  (rfl)

/-- The inverse of `TauCeti.ReverseSkewTableau.botEquiv` keeps the entries. -/
@[simp]
theorem botEquiv_symm_apply {μ : YoungDiagram} (T : ReverseSSYT μ) (i j : ℕ) :
    (botEquiv μ).symm T i j = T i j :=
  (rfl)

end ReverseSkewTableau

/-- The reverse semistandard tableaux of skew shape `outer / inner` written in the alphabet
`{0, …, N - 1}`, that is, those all of whose entries on skew cells are smaller than `N`. -/
abbrev BoundedReverseSkewTableau (N : ℕ) (inner outer : YoungDiagram) : Type :=
  {T : ReverseSkewTableau inner outer //
    ∀ i j : ℕ, (i, j) ∈ outer.cells \ inner.cells → T i j < N}

namespace BoundedReverseSkewTableau

variable {N : ℕ} {inner outer : YoungDiagram} {i j k : ℕ}

/-- The entries on the skew cells of a tableau written in the alphabet `{0, …, N - 1}` are letters
of that alphabet. -/
theorem entry_lt (T : BoundedReverseSkewTableau N inner outer)
    (h : (i, j) ∈ outer.cells \ inner.cells) : T.val i j < N :=
  T.property i j h

/-- Letters outside the alphabet do not occur in the content. -/
theorem content_eq_zero (T : BoundedReverseSkewTableau N inner outer) (hk : N ≤ k) :
    T.val.content k = 0 := by
  rw [ReverseSkewTableau.content_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun c hc => ((T.entry_lt hc).trans_le hk).ne

/-- The complement of a reverse skew tableau. -/
private def toBoundedSkewSSYT (T : BoundedReverseSkewTableau N inner outer) :
    BoundedSkewSSYT N inner outer :=
  ⟨{ entry i j := if (i, j) ∈ outer.cells \ inner.cells then N - 1 - T.val i j else 0
     le := T.val.le
     row_weak' hj h₁ h₂ := by
      obtain ⟨m₁, m₂⟩ :=
        YoungDiagram.mem_cells_sdiff_of_le (Prod.mk_le_mk.2 ⟨le_rfl, hj.le⟩) h₁ h₂
      rw [ite_eq_left m₁, ite_eq_left m₂]
      exact Nat.sub_le_sub_left (T.val.row_weak hj.le h₁ h₂) _
     col_strict' hi h₁ h₂ := by
      obtain ⟨m₁, m₂⟩ :=
        YoungDiagram.mem_cells_sdiff_of_le (Prod.mk_le_mk.2 ⟨hi.le, le_rfl⟩) h₁ h₂
      have := T.val.col_strict hi h₁ h₂
      have := T.entry_lt m₁
      rw [ite_eq_left m₁, ite_eq_left m₂]
      omega
     zeros_inner' h := ite_eq_right (by simp [h])
     zeros' h := ite_eq_right (by simp [h]) },
    fun i j h => by
      have := T.entry_lt h
      rw [← SkewSemistandardYoungTableau.entry_eq_coe]
      simp only [h, ite_true]
      omega⟩

private theorem toBoundedSkewSSYT_entry (T : BoundedReverseSkewTableau N inner outer) (i j : ℕ) :
    (toBoundedSkewSSYT T).val i j =
      if (i, j) ∈ outer.cells \ inner.cells then N - 1 - T.val i j else 0 :=
  (rfl)

/-- The complement of a semistandard skew tableau. -/
private def ofBoundedSkewSSYT (T : BoundedSkewSSYT N inner outer) :
    BoundedReverseSkewTableau N inner outer :=
  ⟨{ entry i j := if (i, j) ∈ outer.cells \ inner.cells then N - 1 - T.val i j else 0
     le := T.val.le
     row_weak' hj h₁ h₂ := by
      obtain ⟨m₁, m₂⟩ :=
        YoungDiagram.mem_cells_sdiff_of_le (Prod.mk_le_mk.2 ⟨le_rfl, hj.le⟩) h₁ h₂
      rw [ite_eq_left m₁, ite_eq_left m₂]
      exact Nat.sub_le_sub_left (T.val.row_weak hj h₂) _
     col_strict' hi h₁ h₂ := by
      obtain ⟨m₁, m₂⟩ :=
        YoungDiagram.mem_cells_sdiff_of_le (Prod.mk_le_mk.2 ⟨hi.le, le_rfl⟩) h₁ h₂
      have := T.val.col_strict hi h₁ h₂
      have := T.entry_lt m₂
      rw [ite_eq_left m₁, ite_eq_left m₂]
      omega
     zeros' h := ite_eq_right h },
    fun i j h => by
      have := T.entry_lt h
      rw [ReverseSkewTableau.mk_apply, ite_eq_left h]
      omega⟩

private theorem ofBoundedSkewSSYT_entry (T : BoundedSkewSSYT N inner outer) (i j : ℕ) :
    (ofBoundedSkewSSYT T).val i j =
      if (i, j) ∈ outer.cells \ inner.cells then N - 1 - T.val i j else 0 :=
  (rfl)

/-- **Complementation of skew tableaux.** Replacing every entry `e` on a skew cell by `N - 1 - e`
turns the reverse semistandard tableaux of shape `outer / inner` in the alphabet `{0, …, N - 1}`
into the semistandard tableaux of the same shape and alphabet, bijectively; the inverse is given by
the same rule. -/
def complEquiv (N : ℕ) (inner outer : YoungDiagram) :
    BoundedReverseSkewTableau N inner outer ≃ BoundedSkewSSYT N inner outer where
  toFun := toBoundedSkewSSYT
  invFun := ofBoundedSkewSSYT
  left_inv T := Subtype.ext <| ReverseSkewTableau.ext fun i j h => by
    have := T.entry_lt h
    rw [ofBoundedSkewSSYT_entry, ite_eq_left h, toBoundedSkewSSYT_entry, ite_eq_left h]
    omega
  right_inv T := BoundedSkewSSYT.ext fun i j h => by
    have := T.entry_lt h
    rw [toBoundedSkewSSYT_entry, ite_eq_left h, ofBoundedSkewSSYT_entry, ite_eq_left h]
    omega

/-- The entry of the complement of a reverse skew tableau `T` at a skew cell is `N - 1` minus the
entry of `T`. -/
@[simp]
theorem complEquiv_apply_entry (T : BoundedReverseSkewTableau N inner outer)
    (h : (i, j) ∈ outer.cells \ inner.cells) :
    (complEquiv N inner outer T).val i j = N - 1 - T.val i j :=
  (toBoundedSkewSSYT_entry T i j).trans (ite_eq_left h)

/-- The entry of the complement of a semistandard skew tableau `T` at a skew cell is `N - 1` minus
the entry of `T`. -/
@[simp]
theorem complEquiv_symm_apply_entry (T : BoundedSkewSSYT N inner outer)
    (h : (i, j) ∈ outer.cells \ inner.cells) :
    ((complEquiv N inner outer).symm T).val i j = N - 1 - T.val i j :=
  (ofBoundedSkewSSYT_entry T i j).trans (ite_eq_left h)

/-- **Complementation reverses the content**: the letter `k` of the alphabet `{0, …, N - 1}` occurs
in the complement of `T` as often as the letter `N - 1 - k` does in `T`. -/
@[simp]
theorem content_complEquiv (T : BoundedReverseSkewTableau N inner outer) (hk : k < N) :
    (complEquiv N inner outer T).val.content k = T.val.content (N - 1 - k) := by
  rw [SkewSemistandardYoungTableau.content_apply, ReverseSkewTableau.content_apply]
  refine congrArg Finset.card (Finset.filter_congr fun c hc => ?_)
  have := T.entry_lt hc
  rw [complEquiv_apply_entry T hc]
  omega

/-- The letter `k` of the alphabet `{0, …, N - 1}` occurs in the complement of a semistandard skew
tableau `T` as often as the letter `N - 1 - k` does in `T`. -/
@[simp]
theorem content_complEquiv_symm (T : BoundedSkewSSYT N inner outer) (hk : k < N) :
    ((complEquiv N inner outer).symm T).val.content k = T.val.content (N - 1 - k) := by
  have h := content_complEquiv ((complEquiv N inner outer).symm T) (k := N - 1 - k) (by omega)
  rwa [Equiv.apply_symm_apply, Nat.sub_sub_self (Nat.le_sub_one_of_lt hk), eq_comm] at h

/-- There are finitely many reverse skew tableaux of a given shape in a finite alphabet. -/
noncomputable instance (N : ℕ) (inner outer : YoungDiagram) :
    Fintype (BoundedReverseSkewTableau N inner outer) :=
  .ofEquiv _ (complEquiv N inner outer).symm

/-- **The bounded reverse skew tableaux of straight shape `μ/∅` are the bounded reverse
semistandard tableaux of shape `μ`**, with the same entries. -/
def botEquiv (N : ℕ) (μ : YoungDiagram) :
    BoundedReverseSkewTableau N ⊥ μ ≃ BoundedReverseSSYT N μ :=
  (ReverseSkewTableau.botEquiv μ).subtypeEquiv fun T => by simp

/-- `TauCeti.BoundedReverseSkewTableau.botEquiv` is `TauCeti.ReverseSkewTableau.botEquiv` on the
underlying tableaux. -/
@[simp]
theorem coe_botEquiv {μ : YoungDiagram} (T : BoundedReverseSkewTableau N ⊥ μ) :
    (botEquiv N μ T).val = ReverseSkewTableau.botEquiv μ T.val :=
  (rfl)

/-- The inverse of `TauCeti.BoundedReverseSkewTableau.botEquiv` is that of
`TauCeti.ReverseSkewTableau.botEquiv` on the underlying tableaux. -/
@[simp]
theorem coe_botEquiv_symm {μ : YoungDiagram} (T : BoundedReverseSSYT N μ) :
    ((botEquiv N μ).symm T).val = (ReverseSkewTableau.botEquiv μ).symm T.val :=
  (rfl)

/-- **Complementation on straight shapes**: under the identifications of the tableaux of shape
`μ/∅` with those of shape `μ`, the complementation of skew tableaux is that of straight ones. -/
theorem botEquiv_complEquiv {μ : YoungDiagram} (T : BoundedReverseSkewTableau N ⊥ μ) :
    BoundedSkewSSYT.botEquiv N μ (complEquiv N ⊥ μ T) =
      BoundedReverseSSYT.complEquiv N μ (botEquiv N μ T) := by
  refine Subtype.ext (SemistandardYoungTableau.ext fun i j => ?_)
  rw [BoundedSkewSSYT.botEquiv_apply]
  by_cases h : (i, j) ∈ μ
  · rw [complEquiv_apply_entry T (by simpa using h), BoundedReverseSSYT.complEquiv_apply_entry _ h,
      coe_botEquiv, ReverseSkewTableau.botEquiv_apply]
  · rw [SkewSemistandardYoungTableau.zeros _ h, SemistandardYoungTableau.zeros _ h]

end BoundedReverseSkewTableau

/-- The reverse skew tableaux of a fixed shape and content are finite in number: their entries on
the skew cells are letters that the content uses. -/
instance ReverseSkewTableau.finite_content_eq (inner outer : YoungDiagram) (w : ℕ → ℕ) :
    Finite {T : ReverseSkewTableau inner outer // ⇑T.content = w} := by
  obtain _ | ⟨⟨T₀, rfl⟩⟩ :=
    isEmpty_or_nonempty {T : ReverseSkewTableau inner outer // ⇑T.content = w}
  · infer_instance
  have hlt (T : ReverseSkewTableau inner outer) (hT : ⇑T.content = ⇑T₀.content) (i j : ℕ)
      (h : (i, j) ∈ outer.cells \ inner.cells) : T i j < T₀.content.support.sup id + 1 := by
    have hpos := T.content_apply_pos h
    rw [hT] at hpos
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hpos.ne'))
  exact Finite.of_injective
    (fun T => (⟨T.val, hlt T.val T.property⟩ : BoundedReverseSkewTableau _ inner outer))
    fun T T' h => Subtype.ext (Subtype.mk.inj h)

end TauCeti
