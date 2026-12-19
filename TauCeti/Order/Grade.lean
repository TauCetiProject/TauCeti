/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Grade
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Data.Finset.Basic
public import TauCeti.Order.Pi

import Mathlib.Data.Finset.Max
import Mathlib.Logic.Embedding.Set
import Mathlib.Algebra.BigOperators.Fin

/-!
# Natural-number gradings

In an `ℕ`-graded order the grade goes up by exactly one along a covering relation `⋖`. Hence along
a saturated finite set, one in which two elements with nothing of the set strictly between them are
related by `⋖`, the grade takes every intermediate value between the grades of two comparable
elements of the set.

A finite product of naturally graded orders has the coordinate-sum grading `Pi.gradeOrder`, and
a product of two of them has the grading `Prod.gradeOrder` by the sum of the two grades.
In particular, for a product of finite chains this is the rank used to specify symmetric
chain decompositions. The bound `TauCeti.grade_piFin_le` gives the sum of the coordinate
maxima as an upper bound for this rank.

## Main results

* `TauCeti.grade_eq_add_of_forall_covBy` gives the grade after a sequence of covers by adding
  its length to the initial grade.
* `Function.Injective.exists_embedding_grade_add_one_of_covBy`: an injective map sending each
  element to a cover restricts to an embedding into the next grade.

* `Finset.exists_mem_grade_eq_of_covBy`: along a saturated finite set in an `ℕ`-graded order, the
  grade takes every value between the grades of two comparable elements.
* `Pi.gradeOrder`, `Pi.gradeMinOrder`: the coordinate-sum grading of a finite product.
* `Prod.gradeOrder`: the grading of a product of two graded orders by the sum of the grades.
* `TauCeti.grade_piFin_le`: the grade of a product of finite chains is at most the sum of the
  coordinate maxima.
* `TauCeti.IsSatChain`: finite saturated chains and their monotonicity and grade formulas.
* `TauCeti.grade_pos_of_ne_bot`, `TauCeti.grade_lt_grade_top_of_ne_top`,
  `TauCeti.bot_eq_top_iff_grade_top_eq_zero`: grade bounds in bounded `ℕ`-graded orders.
-/

public section

/-- In an `ℕ`-graded preorder, a cover increases the grade by exactly one. -/
theorem CovBy.grade_eq_add_one {α : Type*} [Preorder α] [GradeOrder ℕ α]
    {a b : α} (h : a ⋖ b) : grade ℕ b = grade ℕ a + 1 :=
  (Nat.covBy_iff_add_one_eq.mp (h.grade ℕ)).symm

/-- The grade at the end of a saturated chain is the initial grade plus its length. -/
theorem TauCeti.grade_eq_add_of_forall_covBy {α : Type*} [Preorder α] [GradeOrder ℕ α]
    {p : ℕ → α} {n : ℕ}
    (h : ∀ t < n, p t ⋖ p (t + 1)) : grade ℕ (p n) = grade ℕ (p 0) + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [(h n (Nat.lt_succ_self n)).grade_eq_add_one, ih (fun t ht ↦ h t (by omega)), Nat.add_assoc]

/-- An injective map sending each element of grade `i` to an element covering it restricts
to an embedding into grade `i + 1` with the same underlying values. -/
theorem Function.Injective.exists_embedding_grade_add_one_of_covBy {α : Type*}
    [Preorder α] [GradeOrder ℕ α] {i : ℕ} {f : {x : α // grade ℕ x = i} → α}
    (hf : Function.Injective f) (hcover : ∀ x, x.val ⋖ f x) :
    ∃ e : {x : α // grade ℕ x = i} ↪ {y : α // grade ℕ y = i + 1},
      ∀ x, (e x).val = f x := by
  have hgrade (x : {x : α // grade ℕ x = i}) : grade ℕ (f x) = i + 1 :=
    (hcover x).grade_eq_add_one.trans (congrArg (· + 1) x.property)
  exact ⟨Function.Embedding.codRestrict {y | grade ℕ y = i + 1} ⟨f, hf⟩ hgrade, fun _ ↦ rfl⟩

namespace Finset

/-- Let `c` be a finite set in an `ℕ`-graded order that is saturated: two of its elements with no
element of `c` strictly between them are related by `⋖`. Then the grade takes every value between
the grades of two comparable elements of `c`, since it goes up by exactly one at each step. -/
theorem exists_mem_grade_eq_of_covBy {α : Type*} [PartialOrder α] [GradeOrder ℕ α]
    {c : Finset α} (hc : ∀ x ∈ c, ∀ y ∈ c, x < y → (∀ z ∈ c, x < z → ¬z < y) → x ⋖ y)
    {x y : α} {k : ℕ} (hx : x ∈ c) (hy : y ∈ c) (hxy : x ≤ y) (hxk : grade ℕ x ≤ k)
    (hky : k ≤ grade ℕ y) : ∃ z ∈ c, grade ℕ z = k := by
  classical
  -- `a` is the highest element of `c` below `y` with grade at most `k`.
  obtain ⟨a, ha, hamax⟩ := exists_max_image {z ∈ c | z ≤ y ∧ grade ℕ z ≤ k} (grade ℕ)
    ⟨x, mem_filter.2 ⟨hx, hxy, hxk⟩⟩
  obtain ⟨hac, hay, hak⟩ := mem_filter.1 ha
  refine ⟨a, hac, hak.antisymm (not_lt.1 fun hak' ↦ ?_)⟩
  have hay' : a < y := hay.lt_of_ne fun h ↦ hak'.not_ge (h ▸ hky)
  -- `b` is the next element of `c` after `a`, so `a ⋖ b` and `b` has grade at most `k`.
  obtain ⟨b, hb, hbmin⟩ := exists_min_image {z ∈ c | a < z ∧ z ≤ y} (grade ℕ)
    ⟨y, mem_filter.2 ⟨hy, hay', le_rfl⟩⟩
  obtain ⟨hbc, hab, hby⟩ := mem_filter.1 hb
  have hcov : a ⋖ b := hc a hac b hbc hab fun z hz haz hzb ↦
    (grade_strictMono hzb).not_ge (hbmin z (mem_filter.2 ⟨hz, haz, hzb.le.trans hby⟩))
  have hgrade : grade ℕ a + 1 = grade ℕ b := hcov.grade_eq_add_one.symm
  have := hamax b (mem_filter.2 ⟨hbc, hby, by omega⟩)
  omega

end Finset

open scoped BigOperators

namespace Fin

/-- Grade a finite chain by its value, sending minimal elements to zero. -/
instance gradeMinOrder (n : ℕ) : GradeMinOrder ℕ (Fin n) :=
  GradeMinOrder.finToNat n

/-- The natural grade of a point in a finite chain is its value. -/
@[simp] theorem grade_eq_val {n : ℕ} (x : Fin n) : grade ℕ x = (x : ℕ) := rfl

end Fin

namespace Pi

variable {ι : Type*} {α : ι → Type*} [Fintype ι] [∀ i, PartialOrder (α i)]

/-- Grade a finite product of naturally graded orders by the sum of its coordinate grades. -/
instance gradeOrder [∀ i, GradeOrder ℕ (α i)] : GradeOrder ℕ (∀ i, α i) where
  grade x := ∑ i, grade ℕ (x i)
  grade_strictMono := by
    intro x y h
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp h
    exact Finset.sum_lt_sum (fun j _ ↦ grade_mono (hle j))
      ⟨i, Finset.mem_univ i, grade_strictMono hi⟩
  covBy_grade := by
    intro x y h
    obtain ⟨i, hi, heq⟩ := Pi.covBy_iff.mp h
    classical
    apply Nat.covBy_iff_add_one_eq.mpr
    have hstep : grade ℕ (x i) + 1 = grade ℕ (y i) :=
      hi.grade_eq_add_one.symm
    have hsum : ∑ j ∈ Finset.univ.erase i, grade ℕ (x j) =
        ∑ j ∈ Finset.univ.erase i, grade ℕ (y j) :=
      Finset.sum_congr rfl fun j hj ↦ congrArg (grade ℕ) (heq j (Finset.ne_of_mem_erase hj))
    have hx := Finset.sum_erase_add Finset.univ (fun j ↦ grade ℕ (x j)) (Finset.mem_univ i)
    have hy := Finset.sum_erase_add Finset.univ (fun j ↦ grade ℕ (y j)) (Finset.mem_univ i)
    omega

/-- The natural grade in a finite product is the sum of the coordinate grades. -/
@[simp] theorem grade_eq_sum [∀ i, GradeOrder ℕ (α i)] (x : ∀ i, α i) :
    grade ℕ x = ∑ i, grade ℕ (x i) := rfl

/-- Reindexing a finite product preserves its coordinate-sum grade. -/
@[simp 1100] theorem grade_piCongrLeft' {κ : Type*} [Fintype κ] [∀ i, GradeOrder ℕ (α i)]
    (e : ι ≃ κ) (x : ∀ i, α i) : grade ℕ (OrderIso.piCongrLeft' α e x) = grade ℕ x := by
  simp only [Pi.grade_eq_sum, OrderIso.piCongrLeft'_apply]
  exact e.symm.sum_comp fun i ↦ grade ℕ (x i)

/-- In a finite product, minimal elements have grade zero if they do in every factor. -/
instance gradeMinOrder [∀ i, GradeMinOrder ℕ (α i)] : GradeMinOrder ℕ (∀ i, α i) where
  toGradeOrder := Pi.gradeOrder
  isMin_grade := by
    intro x hx
    have hzero : (∑ i, grade ℕ (x i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ isMin_iff_eq_bot.mp ((hx.apply i).grade ℕ)
    have hgrade : grade ℕ x = 0 := (Pi.grade_eq_sum x).trans hzero
    exact isMin_iff_eq_bot.mpr hgrade

end Pi

namespace Prod

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [GradeOrder ℕ α] [GradeOrder ℕ β]

/-- Grade a product of two naturally graded orders by the sum of the coordinate grades. -/
instance gradeOrder : GradeOrder ℕ (α × β) where
  grade x := grade ℕ x.1 + grade ℕ x.2
  grade_strictMono x y h := by
    rcases Prod.lt_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Nat.add_lt_add_of_lt_of_le (grade_strictMono h₁) (grade_mono h₂)
    · exact Nat.add_lt_add_of_le_of_lt (grade_mono h₁) (grade_strictMono h₂)
  covBy_grade x y h := by
    rw [Nat.covBy_iff_add_one_eq]
    rcases Prod.covBy_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₂, ← Nat.covBy_iff_add_one_eq.1 (h₁.grade ℕ)]
      omega
    · rw [h₂, ← Nat.covBy_iff_add_one_eq.1 (h₁.grade ℕ)]
      omega

/-- The natural grade of a pair is the sum of the grades of its coordinates. -/
@[simp] theorem grade_eq_add (x : α × β) : grade ℕ x = grade ℕ x.1 + grade ℕ x.2 := rfl

end Prod

namespace Pi

/-- The grade of a tuple is the grade of its initial coordinates plus that of its last
coordinate. -/
theorem grade_eq_init_add_last {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, PartialOrder (α i)] [∀ i, GradeOrder ℕ (α i)] (x : ∀ i, α i) :
    grade ℕ x = grade ℕ (Fin.init x) + grade ℕ (x (Fin.last n)) := by
  simp only [Pi.grade_eq_sum, Fin.sum_univ_castSucc, Fin.init]

/-- Appending the last coordinate preserves the coordinate-sum grade. -/
@[simp 1100] theorem grade_snocOrderIso {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, PartialOrder (α i)] [∀ i, GradeOrder ℕ (α i)]
    (x : α (Fin.last n) × (∀ i : Fin n, α i.castSucc)) :
    grade ℕ (Fin.snocOrderIso α x) = grade ℕ x := by
  simp [Pi.grade_eq_sum, Prod.grade_eq_add, Fin.sum_univ_castSucc, Nat.add_comm]

end Pi

namespace TauCeti

variable {ι : Type*} {t : ι → ℕ}

/-- The grade of a product of finite chains is the sum of its coordinate values. -/
@[simp] theorem grade_piFin [Fintype ι] (x : (i : ι) → Fin (t i + 1)) :
    grade ℕ x = ∑ i, (x i : ℕ) := by
  simp only [Pi.grade_eq_sum, Fin.grade_eq_val]

/-- The grade of a point with coordinates in `Fin (t i + 1)` is at most `∑ i, t i`. -/
theorem grade_piFin_le [Fintype ι] (x : (i : ι) → Fin (t i + 1)) : grade ℕ x ≤ ∑ i, t i := by
  simp only [Pi.grade_eq_sum, Fin.grade_eq_val]
  exact Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (x i).isLt


/-- In an `ℕ`-graded order with minimal elements of grade `0`, every non-bottom element has
positive grade. -/
theorem grade_pos_of_ne_bot {P : Type*} [PartialOrder P] [OrderBot P] [GradeMinOrder ℕ P]
    {x : P} (hx : x ≠ ⊥) : 0 < grade ℕ x := by
  simpa using grade_strictMono (𝕆 := ℕ) (bot_le.lt_of_ne (Ne.symm hx))

/-- In an `ℕ`-graded order with a top element, every non-top element has grade strictly less than
the grade of `⊤`. -/
theorem grade_lt_grade_top_of_ne_top {P : Type*} [PartialOrder P] [OrderTop P] [GradeOrder ℕ P]
    {x : P} (hx : x ≠ ⊤) : grade ℕ x < grade ℕ (⊤ : P) :=
  grade_strictMono (𝕆 := ℕ) (lt_top_iff_ne_top.2 hx)

/-- In an `ℕ`-graded bounded order with minimal elements of grade `0`, `⊥ = ⊤` if and only if
`⊤` has grade `0`. -/
theorem bot_eq_top_iff_grade_top_eq_zero {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeMinOrder ℕ P] : (⊥ : P) = ⊤ ↔ grade ℕ (⊤ : P) = 0 := by
  constructor
  · intro h
    rw [← h]
    simp
  · intro h
    by_contra hne
    have := grade_pos_of_ne_bot (Ne.symm hne)
    omega

/-- A finite sequence `c` is a **saturated chain** when each entry is covered by the next. -/
def IsSatChain {α : Type*} [LT α] {m : ℕ} (c : Fin (m + 1) → α) : Prop :=
  ∀ i : Fin m, c i.castSucc ⋖ c i.succ

/-- Characterization of a saturated chain: every consecutive pair is related by `⋖`. -/
theorem isSatChain_iff {α : Type*} [LT α] {m : ℕ} {c : Fin (m + 1) → α} :
    IsSatChain c ↔ ∀ i : Fin m, c i.castSucc ⋖ c i.succ := by
  rw [IsSatChain]

/-- Along a saturated chain, each entry is covered by the next. -/
theorem IsSatChain.covBy {α : Type*} [LT α] {m : ℕ} {c : Fin (m + 1) → α}
    (hc : IsSatChain c) (i : Fin m) : c i.castSucc ⋖ c i.succ :=
  (isSatChain_iff.1 hc) i

/-- A saturated chain is strictly monotone. -/
theorem IsSatChain.strictMono {α : Type*} [PartialOrder α] {m : ℕ} {c : Fin (m + 1) → α}
    (hc : IsSatChain c) : StrictMono c :=
  Fin.strictMono_iff_lt_succ.2 fun i => (hc.covBy i).lt

/-- In an `ℕ`-graded order, the grade increases by one at each step of a saturated chain. -/
theorem IsSatChain.grade_apply {α : Type*} [PartialOrder α] [GradeOrder ℕ α] {m : ℕ}
    {c : Fin (m + 1) → α} (hc : IsSatChain c) (i : Fin (m + 1)) :
    grade ℕ (c i) = grade ℕ (c 0) + i := by
  let p : ℕ → α := fun k => if h : k < m + 1 then c ⟨k, h⟩ else c 0
  have hcov : ∀ t < (i : ℕ), p t ⋖ p (t + 1) := fun t ht => by
    have htm : t < m := by omega
    have h1 : p t = c (⟨t, htm⟩ : Fin m).castSucc := dite_eq_left (by omega)
    have h2 : p (t + 1) = c (⟨t, htm⟩ : Fin m).succ := dite_eq_left (by omega)
    rw [h1, h2]
    exact hc.covBy ⟨t, htm⟩
  have hi : p i = c i := dite_eq_left i.isLt
  have h0 : p 0 = c 0 := dite_eq_left (Nat.succ_pos m)
  rw [← hi, ← h0]
  exact TauCeti.grade_eq_add_of_forall_covBy hcov

/-- A saturated chain is monotone. -/
theorem IsSatChain.monotone {α : Type*} [PartialOrder α] {m : ℕ} {c : Fin (m + 1) → α}
    (hc : IsSatChain c) : Monotone c :=
  hc.strictMono.monotone

end TauCeti
