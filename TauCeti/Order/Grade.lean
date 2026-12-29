/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Atoms
public import Mathlib.Order.Grade
public import Mathlib.Order.RelSeries
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Data.Finset.Basic
public import TauCeti.Order.Atoms.Finite
public import TauCeti.Order.Pi

import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Embedding.Set
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Preorder.Finite
import TauCeti.Order.Hom.Set

/-!
# Natural-number gradings

In an `ℕ`-graded order the grade goes up by exactly one along a covering relation `⋖`. Hence along
a saturated set, one in which two elements with nothing of the set strictly between them are related
by `⋖`, the grade takes every intermediate value between the grades of two comparable
elements of the set.

Conversely, let `P` be strongly coatomic, for instance finite or with finite principal ideals. Then
every function `ρ : P → ℕ` that vanishes on minimal elements and satisfies `ρ b = ρ a + 1` whenever
`a ⋖ b` is a grading of `P` (`GradeMinOrder.ofCovBy`). Strict monotonicity of `ρ` is a conclusion,
not a hypothesis: a function from `P` to a well-founded order is strictly monotone as soon as it
increases along covers (`TauCeti.strictMono_of_covBy`).

A finite product of naturally graded orders has the coordinate-sum grading `Pi.gradeOrder`, and
a product of two of them has the grading `Prod.gradeOrder` by the sum of the two grades.
In particular, for a product of finite chains this is the rank used to specify symmetric
chain decompositions. The bound `TauCeti.grade_piFin_le` gives the sum of the coordinate
maxima as an upper bound for this rank.

## Main results

* `LE.le.covBy_iff_grade_eq_add_one`: for `a ≤ b`, `b` covers `a` exactly when its grade is one
  more.
* `LE.le.grade_sub_grade_eq_zero_iff`: a closed interval has length zero exactly when its endpoints
  are equal.
* `LE.le.exists_mem_Icc_grade_eq`: a closed interval has an element of each intermediate grade.
* `TauCeti.grade_eq_add_of_forall_covBy` gives the grade after a sequence of covers by adding
  its length to the initial grade.
* `TauCeti.grade_le_of_forall_isMax`: in an order without infinite strictly increasing sequences,
  for instance a finite one, a bound for the grades of the maximal elements bounds all grades.
* `Function.Injective.exists_embedding_grade_add_one_of_covBy`: an injective map sending each
  element to a cover restricts to an embedding into the next grade.
* `TauCeti.strictMono_of_covBy`: a function from a strongly coatomic order to a well-founded order
  is strictly monotone if it increases along covers.
* `GradeMinOrder.ofCovBy`: the grading given by a function that vanishes on minimal elements and
  rises by one along covers.
* `Set.exists_mem_grade_eq_of_covBy`: along a saturated set in an `ℕ`-graded order, the grade
  takes every value between the grades of two comparable elements.
* `OrderEmbedding.grade_apply_eq_add_card`, `OrderIso.grade_eq_add_card`: along an interval
  isomorphic to the lattice of subsets of a finite set, the grade increases by the cardinality.
* `OrderIso.grade_eq_add_card_apply`: the grade of an element of an interval isomorphic to the
  lattice of finite subsets of a type, in terms of the corresponding subset.
* `GradeOrder.isStronglyCoatomic`: in an `ℕ`-graded order, if `a < b` then some element `≥ a` is
  covered by `b`.
* `TauCeti.exists_le_grade_eq`, `TauCeti.exists_isChain_image_grade_eq`: if minimal elements have
  grade `0`, every `k ≤ grade ℕ x` is the grade of an element below `x`, and every finite set of
  such `k` is the set of grades of a chain below `x`.
* `Pi.gradeOrder`, `Pi.gradeMinOrder`: the coordinate-sum grading of a finite product.
* `Prod.gradeOrder`, `Prod.gradeMinOrder`: the grading of a product of two graded orders by the
  sum of the grades.
* `Prod.grade_eq_add_of_isMax`: if the maximal elements of the two factors have grades `m` and
  `n`, those of the product have grade `m + n`.
* `TauCeti.grade_piFin_le`: the grade of a product of finite chains is at most the sum of the
  coordinate maxima.
* `TauCeti.covBy_piFin_iff`: in a product of finite chains, `y` covers `x` exactly when it is
  obtained from `x` by increasing one coordinate by one.
* `RelSeries.grade_apply_of_covBy`: along a saturated chain `RelSeries {(a, b) | a ⋖ b}`, the
  grade increases by one at each step.
* `RelSeries.length_eq_grade_last_sub_grade_head`: the length of a saturated chain equals the
  grade difference between its endpoints.
* `LTSeries.grade_head_add_length_le_grade_last`: along a strict chain the grade rises at least by
  its length.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.1, p. 281, and
  §3.2, pp. 283–284 (products).
* `TauCeti.strictMono_of_covBy` and `GradeMinOrder.ofCovBy` are adapted from
  `EnumerativeCombinatorics/Poset/Graded.lean` by Colin Defant in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0).
-/

public section

/-- In an `ℕ`-graded preorder, a cover increases the grade by exactly one. -/
theorem CovBy.grade_eq_add_one {α : Type*} [Preorder α] [GradeOrder ℕ α]
    {a b : α} (h : a ⋖ b) : grade ℕ b = grade ℕ a + 1 :=
  (Nat.covBy_iff_add_one_eq.mp (h.grade ℕ)).symm

/-- In an `ℕ`-graded partial order, `b` covers `a ≤ b` exactly when its grade is one more. -/
theorem LE.le.covBy_iff_grade_eq_add_one {α : Type*} [PartialOrder α] [GradeOrder ℕ α]
    {a b : α} (h : a ≤ b) : a ⋖ b ↔ grade ℕ b = grade ℕ a + 1 := by
  refine ⟨CovBy.grade_eq_add_one, fun hab ↦ covBy_iff_lt_covBy_grade.2
    ⟨h.lt_of_ne ?_, Nat.covBy_iff_add_one_eq.2 hab.symm⟩⟩
  rintro rfl
  omega

/-- In an `ℕ`-graded partial order, an interval `[a, b]` with `a ≤ b` has length zero exactly when
its endpoints are equal. -/
theorem LE.le.grade_sub_grade_eq_zero_iff {α : Type*} [PartialOrder α] [GradeOrder ℕ α]
    {a b : α} (h : a ≤ b) : grade ℕ b - grade ℕ a = 0 ↔ a = b := by
  refine ⟨fun hab ↦ h.eq_of_not_lt fun hlt ↦ ?_, by rintro rfl; exact Nat.sub_self _⟩
  exact (Nat.sub_pos_of_lt (grade_strictMono hlt)).ne' hab

/-- For `a ≤ b` in an `ℕ`-graded partial order, the interval `[a, b]` has an element of each grade
between the grades of `a` and `b`. -/
theorem LE.le.exists_mem_Icc_grade_eq {α : Type*} [PartialOrder α] [GradeOrder ℕ α] {a b : α}
    (hab : a ≤ b) {k : ℕ} (hak : grade ℕ a ≤ k) (hkb : k ≤ grade ℕ b) :
    ∃ u ∈ Set.Icc a b, grade ℕ u = k := by
  induction k, hak using Nat.le_induction with
  | base => exact ⟨a, Set.left_mem_Icc.2 hab, rfl⟩
  | succ k _ ih =>
    obtain ⟨u, hu, rfl⟩ := ih (Nat.le_of_succ_le hkb)
    obtain ⟨v, huv, hvb⟩ := exists_covBy_le_of_lt
      (hu.2.lt_of_ne (by rintro rfl; exact Nat.not_succ_le_self _ hkb))
    exact ⟨v, ⟨hu.1.trans huv.le, hvb⟩, huv.grade_eq_add_one⟩

/-- An `ℕ`-graded order is strongly coatomic: if `a < b`, then some element `≥ a` is covered
by `b`. -/
instance GradeOrder.isStronglyCoatomic {α : Type*} [Preorder α] [GradeOrder ℕ α] :
    IsStronglyCoatomic α where
  exists_covBy_le_of_gt b a hab := by
    -- An element of `[a, b)` of the greatest possible grade is covered by `b`.
    have hfin : (grade ℕ '' Set.Ico a b).Finite :=
      (Set.finite_Iio (grade ℕ b)).subset <| by
        rintro _ ⟨x, hx, rfl⟩
        exact Set.mem_Iio.2 (grade_strictMono hx.2)
    obtain ⟨x, hx, hmax⟩ := hfin.exists_maximalFor' (grade ℕ) _ ⟨a, le_rfl, hab⟩
    exact ⟨x, ⟨hx.2, fun y hxy hyb => (grade_strictMono hxy).not_ge
      (hmax ⟨hx.1.trans hxy.le, hyb⟩ (grade_strictMono hxy).le)⟩, hx.1⟩

/-- In an `ℕ`-graded order whose minimal elements have grade `0`, every natural number up to the
grade of `x` is the grade of an element below `x`. -/
theorem TauCeti.exists_le_grade_eq {α : Type*} [Preorder α] [GradeMinOrder ℕ α] {x : α} {k : ℕ}
    (hk : k ≤ grade ℕ x) : ∃ y ≤ x, grade ℕ y = k := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    obtain rfl | hlt := hk.eq_or_lt
    · exact ⟨x, le_rfl, rfl⟩
    have hx : ¬IsMin x := fun h => by simp [isMin_iff_eq_bot.1 (h.grade ℕ)] at hlt
    obtain ⟨w, hw⟩ := not_isMin_iff.1 hx
    obtain ⟨z, -, hz⟩ := exists_le_covBy_of_lt hw
    have := hz.grade_eq_add_one
    obtain ⟨y, hy, hyk⟩ := ih z hz.lt (by omega)
    exact ⟨y, hy.trans hz.le, hyk⟩

/-- In an `ℕ`-graded order whose minimal elements have grade `0`, every finite set of natural
numbers up to the grade of `x` is the set of grades of a chain of elements below `x`. -/
theorem TauCeti.exists_isChain_image_grade_eq {α : Type*} [Preorder α] [GradeMinOrder ℕ α]
    {x : α} {S : Finset ℕ} (hS : ∀ k ∈ S, k ≤ grade ℕ x) :
    ∃ C : Finset α, IsChain (· ≤ ·) (C : Set α) ∧ (∀ y ∈ C, y ≤ x) ∧ C.image (grade ℕ) = S := by
  classical
  induction S using Finset.induction_on_max generalizing x with
  | empty => exact ⟨∅, by simp⟩
  | insert m S hm ih =>
    -- Take `y ≤ x` of the largest grade `m`, and a chain below `y` with the remaining grades.
    obtain ⟨y, hyx, rfl⟩ := exists_le_grade_eq (hS m (Finset.mem_insert_self m S))
    obtain ⟨C, hC, hCy, rfl⟩ := ih fun k hk => (hm k hk).le
    refine ⟨insert y C, ?_, ?_, Finset.image_insert _ _ _⟩
    · rw [Finset.coe_insert]
      exact hC.insert fun z hz _ => .inr (hCy z hz)
    · exact Finset.forall_mem_insert _ _ _ |>.2 ⟨hyx, fun z hz => (hCy z hz).trans hyx⟩

/-- The grade at the end of a saturated chain is the initial grade plus its length. -/
theorem TauCeti.grade_eq_add_of_forall_covBy {α : Type*} [Preorder α] [GradeOrder ℕ α]
    {p : ℕ → α} {n : ℕ}
    (h : ∀ t < n, p t ⋖ p (t + 1)) : grade ℕ (p n) = grade ℕ (p 0) + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [(h n (Nat.lt_succ_self n)).grade_eq_add_one, ih (fun t ht ↦ h t (by omega)), Nat.add_assoc]

/-- In an `ℕ`-graded partial order, if `a ⩿ b` then the grade of `b` is at most one more than that
of `a`. -/
theorem WCovBy.grade_le_add_one {α : Type*} [PartialOrder α] [GradeOrder ℕ α] {a b : α}
    (h : a ⩿ b) : grade ℕ b ≤ grade ℕ a + 1 := by
  obtain h | rfl := h.covBy_or_eq
  · exact h.grade_eq_add_one.le
  · exact Nat.le_succ _

/-- If every maximal element of a graded order without infinite strictly increasing sequences, for
instance a finite one, has grade at most `m`, then all grades are at most `m`. -/
theorem TauCeti.grade_le_of_forall_isMax {𝕆 α : Type*} [Preorder 𝕆] [Preorder α] [GradeOrder 𝕆 α]
    [WellFoundedGT α] {m : 𝕆} (hm : ∀ a : α, IsMax a → grade 𝕆 a ≤ m) (a : α) :
    grade 𝕆 a ≤ m := by
  obtain ⟨c, hac, hc⟩ := exists_maximal_ge_of_wellFoundedGT (fun _ : α ↦ True) a trivial
  rw [maximal_true] at hc
  by_cases hca : c ≤ a
  · exact hm a (hc.mono hca)
  · exact (grade_strictMono (hac.lt_of_not_ge hca)).le.trans (hm c hc)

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

section OfCovBy

variable {P : Type*} [Preorder P] [IsStronglyCoatomic P]

/-- In a strongly coatomic order, for instance one whose principal ideals are finite, a function
to a well-founded order, for instance `ℕ`, that increases along every cover is strictly
monotone. -/
theorem TauCeti.strictMono_of_covBy {β : Type*} [Preorder β] [WellFoundedLT β] {ρ : P → β}
    (hcov : ∀ a b, a ⋖ b → ρ a < ρ b) : StrictMono ρ := by
  intro a b hab
  induction hn : ρ b using WellFoundedLT.induction generalizing b with
  | ind n ih =>
    subst hn
    obtain ⟨u, hub, hau⟩ := exists_covBy_le_of_gt hab
    by_cases hua : u ≤ a
    · exact hcov a b (hub.of_le_of_lt hua hab)
    · exact (ih (ρ u) (hcov u b hub) (hau.lt_of_not_ge hua) rfl).trans (hcov u b hub)

/-- The grading of a strongly coatomic order, for instance one whose principal ideals are finite,
by a function that vanishes on minimal elements and rises by one along every cover. -/
@[instance_reducible]
def GradeMinOrder.ofCovBy (ρ : P → ℕ) (h0 : ∀ a, IsMin a → ρ a = 0)
    (hcov : ∀ a b, a ⋖ b → ρ b = ρ a + 1) : GradeMinOrder ℕ P where
  grade := ρ
  grade_strictMono := TauCeti.strictMono_of_covBy fun a b h => by simp [hcov a b h]
  covBy_grade a b h := Nat.covBy_iff_add_one_eq.2 (hcov a b h).symm
  isMin_grade a ha := isMin_iff_eq_bot.2 (h0 a ha)

/-- The grade function of `GradeMinOrder.ofCovBy ρ` is `ρ`. -/
@[simp]
theorem GradeMinOrder.grade_ofCovBy (ρ : P → ℕ) (h0 : ∀ a, IsMin a → ρ a = 0)
    (hcov : ∀ a b, a ⋖ b → ρ b = ρ a + 1) (a : P) :
    @grade ℕ P _ _ (GradeMinOrder.ofCovBy ρ h0 hcov).toGradeOrder a = ρ a := (rfl)

end OfCovBy

/-- An order embedding `f` of the finite subsets of `α` with order-connected range, into any
`ℕ`-graded order, raises the grade by the cardinality. -/
theorem OrderEmbedding.grade_apply_eq_add_card {α P : Type*} [Preorder P] [GradeOrder ℕ P]
    (f : Finset α ↪o P) (hf : (Set.range f).OrdConnected) (s : Finset α) :
    grade ℕ (f s) = grade ℕ (f ∅) + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [((Finset.covBy_insert ha).image f hf).grade_eq_add_one, ih,
      Finset.card_insert_of_notMem ha, add_assoc]

/-- If the interval `[a, b]` of an `ℕ`-graded preorder is isomorphic to the lattice of subsets of a
finite type `α`, then the grades of `a` and `b` differ by the cardinality of `α`. -/
theorem OrderIso.grade_eq_add_card {α P : Type*} [Fintype α] [Preorder P] [GradeOrder ℕ P]
    {a b : P} (e : Set.Icc a b ≃o Finset α) : grade ℕ b = grade ℕ a + Fintype.card α := by
  obtain ⟨f, hf, rfl, rfl⟩ := e.exists_orderEmbedding_range_eq_Icc
  simpa only [Finset.top_eq_univ, Finset.bot_eq_empty, Finset.card_univ] using
    f.grade_apply_eq_add_card (hf ▸ Set.ordConnected_Icc) Finset.univ

/-- If an interval `[a, b]` of an `ℕ`-graded preorder is isomorphic to the lattice of finite subsets
of `α`, then the grade of an element of `[a, b]` is the grade of `a` plus the cardinality of the
corresponding subset. -/
theorem OrderIso.grade_eq_add_card_apply {α P : Type*} [Preorder P] [GradeOrder ℕ P] {a b : P}
    (e : Set.Icc a b ≃o Finset α) (s : Set.Icc a b) :
    grade ℕ (s : P) = grade ℕ a + (e s).card := by
  let f : Finset α ↪o P := e.symm.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hf : (Set.range f).OrdConnected :=
    ((e.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe) ▸ Set.ordConnected_Icc
  have hab : a ≤ b := s.property.1.trans s.property.2
  have h0 : e ⟨a, le_rfl, hab⟩ = ∅ := e.map_bot' (fun x => x.property.1) fun _ => bot_le
  simpa [f, ← h0] using f.grade_apply_eq_add_card hf (e s)

/-- Let `c` be a set in an `ℕ`-graded order that is saturated: two of its elements with no
element of `c` strictly between them are related by `⋖`. Then the grade takes every value between
the grades of two comparable elements of `c`, since it goes up by exactly one at each step. -/
theorem Set.exists_mem_grade_eq_of_covBy {α : Type*} [PartialOrder α] [GradeOrder ℕ α]
    {c : Set α} (hc : ∀ x ∈ c, ∀ y ∈ c, x < y → (∀ z ∈ c, x < z → ¬z < y) → x ⋖ y)
    {x y : α} {k : ℕ} (hx : x ∈ c) (hy : y ∈ c) (hxy : x ≤ y) (hxk : grade ℕ x ≤ k)
    (hky : k ≤ grade ℕ y) : ∃ z ∈ c, grade ℕ z = k := by
  -- Since `c` is saturated, the grade of the ambient order restricts to a grading of `c`.
  let : GradeOrder ℕ c := .liftRight Subtype.val (Subtype.val_strictMono _) fun a b h ↦
    hc a a.property b b.property h.lt fun z hz haz hzb ↦ h.2 (c := ⟨z, hz⟩) haz hzb
  obtain ⟨z, -, hz⟩ :=
    LE.le.exists_mem_Icc_grade_eq (a := (⟨x, hx⟩ : c)) (b := ⟨y, hy⟩) hxy hxk hky
  exact ⟨z, z.property, hz⟩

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

/-- If all maximal elements of `α` have grade `m` and all maximal elements of `β` have grade `n`,
then all maximal elements of the product have grade `m + n`. -/
theorem grade_eq_add_of_isMax {m n : ℕ} (hm : ∀ a : α, IsMax a → grade ℕ a = m)
    (hn : ∀ b : β, IsMax b → grade ℕ b = n) {x : α × β} (hx : IsMax x) : grade ℕ x = m + n := by
  rw [grade_eq_add, hm _ hx.fst, hn _ hx.snd]

/-- In a product of two graded orders, minimal elements have grade zero if they do in both
factors. -/
instance gradeMinOrder {α β : Type*} [PartialOrder α] [PartialOrder β] [GradeMinOrder ℕ α]
    [GradeMinOrder ℕ β] : GradeMinOrder ℕ (α × β) where
  isMin_grade x hx := by
    have h₁ : grade ℕ x.1 = 0 := isMin_iff_eq_bot.1 (hx.fst.grade ℕ)
    have h₂ : grade ℕ x.2 = 0 := isMin_iff_eq_bot.1 (hx.snd.grade ℕ)
    exact isMin_iff_eq_bot.2 ((grade_eq_add x).trans (by simp [h₁, h₂]))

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

/-- In a product of finite chains, `y` covers `x` exactly when `y` is obtained from `x` by
increasing a single coordinate by one. -/
theorem covBy_piFin_iff {n : ι → ℕ} {x y : (i : ι) → Fin (n i)} :
    x ⋖ y ↔ ∃ i, (x i : ℕ) + 1 = y i ∧ ∀ j ≠ i, x j = y j := by
  simp only [Pi.covBy_iff, Fin.covBy_iff, Nat.covBy_iff_add_one_eq]

end TauCeti

namespace RelSeries

/-- In an `ℕ`-graded preorder, the grade increases by one at each step of a saturated chain. -/
theorem grade_apply_of_covBy {α : Type*} [Preorder α] [GradeOrder ℕ α]
    (s : RelSeries {(a, b) : α × α | a ⋖ b}) (i : Fin (s.length + 1)) :
    grade ℕ (s i) = grade ℕ s.head + i := by
  let p : ℕ → α := fun k => if h : k < s.length + 1 then s ⟨k, h⟩ else s.head
  have hcov : ∀ t < (i : ℕ), p t ⋖ p (t + 1) := fun t ht => by
    have htm : t < s.length := by omega
    have h1 : p t = s (⟨t, htm⟩ : Fin s.length).castSucc := dite_eq_left (by omega)
    have h2 : p (t + 1) = s (⟨t, htm⟩ : Fin s.length).succ := dite_eq_left (by omega)
    rw [h1, h2]
    exact s.step ⟨t, htm⟩
  have hi : p i = s i := dite_eq_left i.isLt
  have h0 : p 0 = s.head := dite_eq_left (Nat.succ_pos s.length)
  rw [← hi, ← h0]
  exact TauCeti.grade_eq_add_of_forall_covBy hcov

/-- In an `ℕ`-graded preorder, the length of a saturated chain equals the grade difference between
its endpoints. -/
theorem length_eq_grade_last_sub_grade_head {α : Type*} [Preorder α] [GradeOrder ℕ α]
    (s : RelSeries {(a, b) : α × α | a ⋖ b}) :
    s.length = grade ℕ s.last - grade ℕ s.head := by
  have h := s.grade_apply_of_covBy (Fin.last _)
  rw [RelSeries.apply_last, Fin.val_last] at h
  omega

end RelSeries

/-- Along a strict chain in an order graded by `ℕ`, the grade rises at least by the length of the
chain. -/
theorem LTSeries.grade_head_add_length_le_grade_last {P : Type*} [Preorder P] [GradeOrder ℕ P]
    (p : LTSeries P) : grade ℕ p.head + p.length ≤ grade ℕ p.last := by
  simpa using LTSeries.head_add_length_le_nat (p.map (grade ℕ) grade_strictMono)
