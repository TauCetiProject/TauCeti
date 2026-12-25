/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Sum.Interval
public import TauCeti.Order.Grade

/-!
# The join of two posets

The **join** `P * Q` of a poset `P` with a greatest element and a poset `Q` with a least element is
the ordinal sum `(P \ {⊤}) ⊕ (Q \ {⊥})`: every element of `P` other than `⊤` lies below every
element of `Q` other than `⊥`. If `P` and `Q` are graded by `ℕ`, the least element of `Q` has
grade `0` and `P` has rank `p`, then the join is graded, by the grade of `P` on the first part and
by `p - 1` plus the grade of `Q` on the second. If moreover `P` has rank `p ≥ 1` and `Q` has rank
`q ≥ 1`, the join therefore has rank `p + q - 1`.

For finite bounded graded posets of positive rank, the join corresponds to the product of
ab-indices. If both posets are Eulerian, so that their cd-indices exist, it also corresponds to the
product of cd-indices.

## Main definitions

* `TauCeti.PosetJoin P Q`: the join of `P` and `Q`, a partial order.
* `TauCeti.PosetJoin.inl`, `TauCeti.PosetJoin.inr`: the inclusions of `P \ {⊤}` and `Q \ {⊥}`.
* `TauCeti.PosetJoin.instGradeOrder`, `TauCeti.PosetJoin.instGradeMinOrder`: the grading.

## Main results

* `TauCeti.PosetJoin.isChain_iff`: a subset of the join is a chain exactly when its two parts are.
* `TauCeti.PosetJoin.inl_covBy_inr`: a cover from the first part to the second comes from a coatom
  of `P` and an atom of `Q`.
* `TauCeti.PosetJoin.Icc_inl_inl`, `TauCeti.PosetJoin.Icc_inr_inr`,
  `TauCeti.PosetJoin.Icc_inl_inr`: the intervals of the join.
* `TauCeti.PosetJoin.grade_inl`, `TauCeti.PosetJoin.grade_inr`, `TauCeti.PosetJoin.grade_top`: the
  grades of the elements of the join, and its rank.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.17, (3.86).
* Ported from the formalization `AxiomMath/EnumerativeCombinatorics` (Apache-2.0, author Colin
  Defant), file `EnumerativeCombinatorics/Poset/Join.lean`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

namespace TauCeti

/-- The **join** `P * Q` of a poset `P` with a greatest element and a poset `Q` with a least
element: the ordinal sum of `P \ {⊤}` and `Q \ {⊥}`, with the first part below the second. -/
@[expose] -- The compiler needs the underlying type in modules that use the instances below.
def PosetJoin (P Q : Type*) [Top P] [Bot Q] : Type _ :=
  {x : P // x ≠ ⊤} ⊕ₗ {y : Q // y ≠ ⊥}

namespace PosetJoin

variable {P Q : Type*}

section Carrier

variable [Top P] [Bot Q]

/-- The inclusion of `P \ {⊤}` in the join `P * Q`. -/
def inl (a : {x : P // x ≠ ⊤}) : PosetJoin P Q := Sum.inlₗ a

/-- The inclusion of `Q \ {⊥}` in the join `P * Q`. -/
def inr (b : {y : Q // y ≠ ⊥}) : PosetJoin P Q := Sum.inrₗ b

/-- Every element of the join comes from `P \ {⊤}` or from `Q \ {⊥}`. -/
@[elab_as_elim, induction_eliminator, cases_eliminator]
protected theorem induction {motive : PosetJoin P Q → Prop} (inl : ∀ a, motive (inl a))
    (inr : ∀ b, motive (inr b)) (z : PosetJoin P Q) : motive z :=
  match z with
  | Sum.inl a => inl a
  | Sum.inr b => inr b

/-- The join as the type of the disjoint sum of its two parts. -/
def equivSum : PosetJoin P Q ≃ {x : P // x ≠ ⊤} ⊕ {y : Q // y ≠ ⊥} := ofLex

@[simp]
theorem equivSum_inl (a : {x : P // x ≠ ⊤}) :
    equivSum (inl a : PosetJoin P Q) = Sum.inl a := (rfl)

@[simp]
theorem equivSum_inr (b : {y : Q // y ≠ ⊥}) :
    equivSum (inr b : PosetJoin P Q) = Sum.inr b := (rfl)

@[simp]
theorem equivSum_symm_inl (a : {x : P // x ≠ ⊤}) :
    (equivSum.symm (Sum.inl a) : PosetJoin P Q) = inl a := (rfl)

@[simp]
theorem equivSum_symm_inr (b : {y : Q // y ≠ ⊥}) :
    (equivSum.symm (Sum.inr b) : PosetJoin P Q) = inr b := (rfl)

theorem inl_injective : Function.Injective (inl : {x : P // x ≠ ⊤} → PosetJoin P Q) :=
  equivSum.symm.injective.comp Sum.inl_injective

theorem inr_injective : Function.Injective (inr : {y : Q // y ≠ ⊥} → PosetJoin P Q) :=
  equivSum.symm.injective.comp Sum.inr_injective

@[simp]
theorem inl_inj {a b : {x : P // x ≠ ⊤}} : (inl a : PosetJoin P Q) = inl b ↔ a = b :=
  inl_injective.eq_iff

@[simp]
theorem inr_inj {a b : {y : Q // y ≠ ⊥}} : (inr a : PosetJoin P Q) = inr b ↔ a = b :=
  inr_injective.eq_iff

@[simp]
theorem inl_ne_inr (a : {x : P // x ≠ ⊤}) (b : {y : Q // y ≠ ⊥}) :
    (inl a : PosetJoin P Q) ≠ inr b :=
  equivSum.symm.injective.ne Sum.inl_ne_inr

@[simp]
theorem inr_ne_inl (b : {y : Q // y ≠ ⊥}) (a : {x : P // x ≠ ⊤}) :
    (inr b : PosetJoin P Q) ≠ inl a :=
  (inl_ne_inr a b).symm

/-- The join of two types with at least two elements each has at least two elements. -/
instance [Nontrivial P] [Nontrivial Q] : Nontrivial (PosetJoin P Q) :=
  let ⟨a, ha⟩ := exists_ne (⊤ : P)
  let ⟨b, hb⟩ := exists_ne (⊥ : Q)
  ⟨inl ⟨a, ha⟩, inr ⟨b, hb⟩, inl_ne_inr _ _⟩

instance [DecidableEq P] [DecidableEq Q] : DecidableEq (PosetJoin P Q) :=
  inferInstanceAs (DecidableEq ({x : P // x ≠ ⊤} ⊕ {y : Q // y ≠ ⊥}))

instance [Fintype P] [Fintype Q] [DecidablePred fun x : P => x ≠ ⊤]
    [DecidablePred fun y : Q => y ≠ ⊥] : Fintype (PosetJoin P Q) :=
  inferInstanceAs (Fintype ({x : P // x ≠ ⊤} ⊕ {y : Q // y ≠ ⊥}))

instance [Finite P] [Finite Q] : Finite (PosetJoin P Q) :=
  inferInstanceAs (Finite ({x : P // x ≠ ⊤} ⊕ {y : Q // y ≠ ⊥}))

end Carrier

/-! ### The order -/

section Order

variable [Preorder P] [Preorder Q] [Top P] [Bot Q]

/-- The order of the join: the orders of the two parts, and the first part below the second. -/
instance : Preorder (PosetJoin P Q) :=
  inferInstanceAs (Preorder ({x : P // x ≠ ⊤} ⊕ₗ {y : Q // y ≠ ⊥}))

/-- The join of two partial orders is a partial order. -/
instance {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Top P] [Bot Q] :
    PartialOrder (PosetJoin P Q) where
  le_antisymm _ _ := le_antisymm (α := {x : P // x ≠ ⊤} ⊕ₗ {y : Q // y ≠ ⊥})

@[simp]
theorem inl_le_inl {a b : {x : P // x ≠ ⊤}} : (inl a : PosetJoin P Q) ≤ inl b ↔ a ≤ b :=
  Sum.Lex.inl_le_inl_iff

@[simp]
theorem inr_le_inr {a b : {y : Q // y ≠ ⊥}} : (inr a : PosetJoin P Q) ≤ inr b ↔ a ≤ b :=
  Sum.Lex.inr_le_inr_iff

@[simp]
theorem inl_lt_inl {a b : {x : P // x ≠ ⊤}} : (inl a : PosetJoin P Q) < inl b ↔ a < b :=
  Sum.Lex.inl_lt_inl_iff

@[simp]
theorem inr_lt_inr {a b : {y : Q // y ≠ ⊥}} : (inr a : PosetJoin P Q) < inr b ↔ a < b :=
  Sum.Lex.inr_lt_inr_iff

/-- Every element of `P \ {⊤}` lies strictly below every element of `Q \ {⊥}` in the join. -/
@[simp]
theorem inl_lt_inr (a : {x : P // x ≠ ⊤}) (b : {y : Q // y ≠ ⊥}) :
    (inl a : PosetJoin P Q) < inr b :=
  Sum.Lex.inl_lt_inr _ _

/-- Every element of `P \ {⊤}` lies below every element of `Q \ {⊥}` in the join. -/
@[simp]
theorem inl_le_inr (a : {x : P // x ≠ ⊤}) (b : {y : Q // y ≠ ⊥}) :
    (inl a : PosetJoin P Q) ≤ inr b :=
  (inl_lt_inr a b).le

/-- No element of `Q \ {⊥}` lies below an element of `P \ {⊤}` in the join. -/
@[simp]
theorem not_inr_le_inl (b : {y : Q // y ≠ ⊥}) (a : {x : P // x ≠ ⊤}) :
    ¬(inr b : PosetJoin P Q) ≤ inl a :=
  (inl_lt_inr a b).not_ge

/-- No element of `Q \ {⊥}` lies strictly below an element of `P \ {⊤}` in the join. -/
@[simp]
theorem not_inr_lt_inl (b : {y : Q // y ≠ ⊥}) (a : {x : P // x ≠ ⊤}) :
    ¬(inr b : PosetJoin P Q) < inl a :=
  (inl_lt_inr a b).not_gt

/-- No element of the first part of the join covers an element of the second. -/
@[simp]
theorem not_inr_covBy_inl (b : {y : Q // y ≠ ⊥}) (a : {x : P // x ≠ ⊤}) :
    ¬(inr b : PosetJoin P Q) ⋖ inl a :=
  fun h => not_inr_lt_inl b a h.1

/-- A subset of the join is a chain exactly when its two parts are chains. -/
theorem isChain_iff {C : Set (PosetJoin P Q)} :
    IsChain (· ≤ ·) C ↔ IsChain (· ≤ ·) (inl ⁻¹' C) ∧ IsChain (· ≤ ·) (inr ⁻¹' C) := by
  refine ⟨fun h => ⟨fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩, fun h => ?_⟩
  · simpa using h ha hb (inl_injective.ne hab)
  · simpa using h ha hb (inr_injective.ne hab)
  · intro x hx y hy hxy
    cases x <;> cases y
    · simpa using h.1 hx hy (ne_of_apply_ne inl hxy)
    · simp
    · simp
    · simpa using h.2 hx hy (ne_of_apply_ne inr hxy)

end Order

/-! ### Bounds and intervals -/

section Bounds

/-- If `P` has at least two elements, the least element of `P` is the least element of the join. -/
instance instOrderBot [PartialOrder P] [BoundedOrder P] [Nontrivial P] [Preorder Q] [Bot Q] :
    OrderBot (PosetJoin P Q) :=
  letI : OrderBot {x : P // x ≠ ⊤} := Subtype.orderBot bot_ne_top
  inferInstanceAs (OrderBot ({x : P // x ≠ ⊤} ⊕ₗ {y : Q // y ≠ ⊥}))

/-- If `Q` has at least two elements, the greatest element of `Q` is the greatest element of the
join. -/
instance instOrderTop [Preorder P] [Top P] [PartialOrder Q] [BoundedOrder Q] [Nontrivial Q] :
    OrderTop (PosetJoin P Q) :=
  letI : OrderTop {y : Q // y ≠ ⊥} := Subtype.orderTop top_ne_bot
  inferInstanceAs (OrderTop ({x : P // x ≠ ⊤} ⊕ₗ {y : Q // y ≠ ⊥}))

/-- The join of two bounded posets with at least two elements each is bounded. -/
instance instBoundedOrder [PartialOrder P] [PartialOrder Q] [BoundedOrder P]
    [BoundedOrder Q] [Nontrivial P] [Nontrivial Q] : BoundedOrder (PosetJoin P Q) where

theorem bot_eq_inl [PartialOrder P] [BoundedOrder P] [Nontrivial P] [Preorder Q] [Bot Q] :
    (⊥ : PosetJoin P Q) = inl ⟨⊥, bot_ne_top⟩ := (rfl)

theorem top_eq_inr [Preorder P] [Top P] [PartialOrder Q] [BoundedOrder Q] [Nontrivial Q] :
    (⊤ : PosetJoin P Q) = inr ⟨⊤, top_ne_bot⟩ := (rfl)

end Bounds

section Icc

open Finset

variable [Preorder P] [Preorder Q] [OrderTop P] [OrderBot Q]

instance [LocallyFiniteOrder P] [LocallyFiniteOrder Q] [DecidablePred fun x : P => x ≠ ⊤]
    [DecidablePred fun y : Q => y ≠ ⊥] : LocallyFiniteOrder (PosetJoin P Q) :=
  inferInstanceAs (LocallyFiniteOrder ({x : P // x ≠ ⊤} ⊕ₗ {y : Q // y ≠ ⊥}))

variable [LocallyFiniteOrder P] [LocallyFiniteOrder Q] [DecidableEq P] [DecidableEq Q]

/-- An interval between two elements of the first part of the join lies in the first part. -/
theorem Icc_inl_inl (a b : {x : P // x ≠ ⊤}) :
    Icc (inl a : PosetJoin P Q) (inl b) = (Icc a b).image inl :=
  (Sum.Lex.Icc_inl_inl a b).trans (map_eq_image _ _)

/-- An interval between two elements of the second part of the join lies in the second part. -/
theorem Icc_inr_inr (a b : {y : Q // y ≠ ⊥}) :
    Icc (inr a : PosetJoin P Q) (inr b) = (Icc a b).image inr :=
  (Sum.Lex.Icc_inr_inr a b).trans (map_eq_image _ _)

/-- An interval from the first part of the join to the second consists of the elements above its
lower end in the first part and of those below its upper end in the second part. -/
theorem Icc_inl_inr (a : {x : P // x ≠ ⊤}) (b : {y : Q // y ≠ ⊥}) :
    Icc (inl a : PosetJoin P Q) (inr b) = (Ici a).image inl ∪ (Iic b).image inr := by
  refine (Sum.Lex.Icc_inl_inr a b).trans ?_
  rw [map_disjSum, disjUnion_eq_union, map_eq_image, map_eq_image]
  rfl

end Icc

/-! ### Covers and the grading -/

/-- The covers inside the first part of the join are the covers of `P`. -/
@[simp]
theorem inl_covBy_inl [Preorder P] [OrderTop P] [Preorder Q] [Bot Q] {a b : {x : P // x ≠ ⊤}} :
    (inl a : PosetJoin P Q) ⋖ inl b ↔ (a : P) ⋖ b := by
  refine ⟨fun h => ⟨inl_lt_inl.1 h.1, fun c hac hcb => ?_⟩, fun h => ⟨inl_lt_inl.2 h.1, ?_⟩⟩
  · exact h.2 (c := inl ⟨c, (hcb.trans_le le_top).ne⟩) (inl_lt_inl.2 hac) (inl_lt_inl.2 hcb)
  · intro c hac hcb
    cases c with
    | inl c => exact h.2 (inl_lt_inl.1 hac) (inl_lt_inl.1 hcb)
    | inr c => exact not_inr_lt_inl _ _ hcb

/-- The covers inside the second part of the join are the covers of `Q`. -/
@[simp]
theorem inr_covBy_inr [Preorder P] [Top P] [Preorder Q] [OrderBot Q] {a b : {y : Q // y ≠ ⊥}} :
    (inr a : PosetJoin P Q) ⋖ inr b ↔ (a : Q) ⋖ b := by
  refine ⟨fun h => ⟨inr_lt_inr.1 h.1, fun c hac hcb => ?_⟩, fun h => ⟨inr_lt_inr.2 h.1, ?_⟩⟩
  · exact h.2 (c := inr ⟨c, (bot_le.trans_lt hac).ne'⟩) (inr_lt_inr.2 hac) (inr_lt_inr.2 hcb)
  · intro c hac hcb
    cases c with
    | inl c => exact not_inr_lt_inl _ _ hac
    | inr c => exact h.2 (inr_lt_inr.1 hac) (inr_lt_inr.1 hcb)

variable [PartialOrder P] [PartialOrder Q] [OrderTop P] [OrderBot Q]

/-- An element of the second part covers one of the first exactly when it is an atom of `Q` and
the other is a coatom of `P`. -/
@[simp]
theorem inl_covBy_inr {a : {x : P // x ≠ ⊤}} {b : {y : Q // y ≠ ⊥}} :
    (inl a : PosetJoin P Q) ⋖ inr b ↔ (a : P) ⋖ ⊤ ∧ ⊥ ⋖ (b : Q) := by
  refine ⟨fun h => ⟨⟨lt_top_iff_ne_top.2 a.property, fun c hac hct => ?_⟩,
    ⟨bot_lt_iff_ne_bot.2 b.property, fun c hbc hcb => ?_⟩⟩, fun h => ⟨inl_lt_inr a b, ?_⟩⟩
  · exact h.2 (c := inl ⟨c, hct.ne⟩) (inl_lt_inl.2 hac) (inl_lt_inr _ _)
  · exact h.2 (c := inr ⟨c, hbc.ne'⟩) (inl_lt_inr _ _) (inr_lt_inr.2 hcb)
  · intro c hac hcb
    cases c with
    | inl c => exact h.1.2 (inl_lt_inl.1 hac) (lt_top_iff_ne_top.2 c.property)
    | inr c => exact h.2.2 (bot_lt_iff_ne_bot.2 c.property) (inr_lt_inr.1 hcb)

section Grade

variable [GradeOrder ℕ P] [GradeMinOrder ℕ Q]

/-- If `P` and `Q` are graded and the least element of `Q` has grade `0`, then the join is graded:
by the grade of `P` on `P \ {⊤}`, and by `p - 1` plus the grade of `Q` on `Q \ {⊥}`, where `p` is
the rank of `P`. -/
instance instGradeOrder : GradeOrder ℕ (PosetJoin P Q) where
  grade z := Sum.elim (fun a : {x : P // x ≠ ⊤} => grade ℕ (a : P))
    (fun b : {y : Q // y ≠ ⊥} => grade ℕ (⊤ : P) - 1 + grade ℕ (b : Q)) (equivSum z)
  grade_strictMono x y h := by
    cases x with
    | inl a =>
      cases y with
      | inl b => simpa using grade_strictMono (𝕆 := ℕ) (Subtype.coe_lt_coe.2 (inl_lt_inl.1 h))
      | inr b =>
        have ha := grade_strictMono (𝕆 := ℕ) (lt_top_iff_ne_top.2 a.property)
        have hb := grade_strictMono (𝕆 := ℕ) (bot_lt_iff_ne_bot.2 b.property)
        simp only [equivSum_inl, equivSum_inr, Sum.elim_inl, Sum.elim_inr]
        omega
    | inr a =>
      cases y with
      | inl b => exact absurd h (not_inr_lt_inl _ _)
      | inr b => simpa using grade_strictMono (𝕆 := ℕ) (Subtype.coe_lt_coe.2 (inr_lt_inr.1 h))
  covBy_grade x y h := by
    rw [Nat.covBy_iff_add_one_eq]
    cases x with
    | inl a =>
      cases y with
      | inl b => simpa using (inl_covBy_inl.1 h).grade_eq_add_one.symm
      | inr b =>
        have ha := (inl_covBy_inr.1 h).1.grade_eq_add_one
        have hb := (inl_covBy_inr.1 h).2.grade_eq_add_one
        have h0 : grade ℕ (⊥ : Q) = 0 := grade_bot
        simp only [equivSum_inl, equivSum_inr, Sum.elim_inl, Sum.elim_inr]
        omega
    | inr a =>
      cases y with
      | inl b => exact absurd h.1 (not_inr_lt_inl _ _)
      | inr b =>
        have hb := (inr_covBy_inr.1 h).grade_eq_add_one
        simp only [equivSum_inr, Sum.elim_inr]
        omega

/-- The grade of an element of `P \ {⊤}` in the join is its grade in `P`. -/
@[simp]
theorem grade_inl (a : {x : P // x ≠ ⊤}) :
    grade ℕ (inl a : PosetJoin P Q) = grade ℕ (a : P) := (rfl)

/-- The grade of an element of `Q \ {⊥}` in the join is `p - 1` plus its grade in `Q`, where `p`
is the rank of `P`. -/
@[simp]
theorem grade_inr (b : {y : Q // y ≠ ⊥}) :
    grade ℕ (inr b : PosetJoin P Q) = grade ℕ (⊤ : P) - 1 + grade ℕ (b : Q) := (rfl)

end Grade

/-- If `P` has at least two elements, and the gradings of `P` and `Q` give minimal elements grade
`0`, then so does the grading of the join. -/
instance instGradeMinOrder [Nontrivial P] [GradeMinOrder ℕ P] [GradeMinOrder ℕ Q] :
    GradeMinOrder ℕ (PosetJoin P Q) where
  toGradeOrder := instGradeOrder
  isMin_grade z hz := by
    cases z with
    | inl a =>
      have ha : IsMin (a : P) := fun x hx =>
        inl_le_inl.1 (hz (b := inl ⟨x, (hx.trans_lt (lt_top_iff_ne_top.2 a.property)).ne⟩)
          (inl_le_inl.2 hx))
      have h := ha.grade ℕ
      rwa [← grade_inl (Q := Q)] at h
    | inr b =>
      obtain ⟨a, ha⟩ := exists_ne (⊤ : P)
      exact absurd (hz (inl_le_inr ⟨a, ha⟩ b)) (not_inr_le_inl _ _)

/-- The join of a poset of rank `p ≥ 1` and a poset of rank `q ≥ 1` has rank `p + q - 1`. -/
@[simp]
theorem grade_top {P Q : Type*} [PartialOrder P] [PartialOrder Q] [OrderTop P] [BoundedOrder Q]
    [Nontrivial P] [Nontrivial Q] [GradeOrder ℕ P] [GradeMinOrder ℕ Q] :
    grade ℕ (⊤ : PosetJoin P Q) = grade ℕ (⊤ : P) + grade ℕ (⊤ : Q) - 1 := by
  obtain ⟨a, ha⟩ := exists_ne (⊤ : P)
  have hp := grade_strictMono (𝕆 := ℕ) (lt_top_iff_ne_top.2 ha)
  rw [top_eq_inr, grade_inr, Nat.sub_add_comm (Nat.one_le_of_lt hp)]

end PosetJoin

end TauCeti
