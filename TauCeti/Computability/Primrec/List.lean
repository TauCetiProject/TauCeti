/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.Sort
public import TauCeti.Data.List.Sections

/-!
# Primitive-recursive list operations

Rotation and cyclic-permutation testing are primitive recursive on the standard list
encoding. The bounded rotation criterion includes the empty list, so it also applies to
cyclic reductions of trivial free-group words.

Being a prefix of a list is a primitive-recursive relation (`List.primrecRel_isPrefix`).

Searching a list for its first element passing a test, `List.find?`, is primitive recursive.
Over `List.range n` this is the bounded least-witness search of finite-stage constructions,
returning `none` when no number below `n` passes the test. A relation searched over all numbers
up to the length of a primitive-recursively computed list stays primitive recursive
(`PrimrecRel.exists_le_length`).

Repeating an element and enumerating the sections of a list of lists (`List.sections`, all
ways of choosing one entry from each list) are primitive recursive. Together they enumerate
the tuples of a given length over a finite list of choices, which is the search space of
bounded exhaustive searches; in particular, `List.allBoolLists` is primitive recursive
(`Primrec.list_allBoolLists`). The product of two lists (`l₁ ×ˢ l₂`) and, when addition is
primitive recursive, the sum of a list are primitive recursive as well.

Extracting `Fin n`-indexed tuples from lists with a default entry (`List.getD`), and `Fin.cons`,
`Fin.snoc`, and `Fin.tail` on tuples are also primitive recursive. Ordered insertion
(`Primrec.list_orderedInsert`), insertion sort (`Primrec.list_insertionSort`), and lexicographic
comparison (`PrimrecRel.list_lex`) are primitive recursive whenever the underlying comparison
relation is.
-/

public section

namespace Primrec

variable {α : Type*} [Primcodable α]

/-- Rotating a list by a natural number is primitive recursive. -/
theorem list_rotate : Primrec₂ (List.rotate : List α → ℕ → List α) := by
  have index : Primrec fun p : List α × ℕ => p.2 % p.1.length :=
    nat_mod.comp snd (list_length.comp fst)
  exact (list_append.comp (list_drop.comp index fst)
    (list_take.comp index fst)).to₂.of_eq fun l n =>
      (List.rotate_eq_drop_append_take_mod (l := l) (n := n)).symm

/-- The first element of a list passing a test, if any, is primitive recursive, uniformly in a
parameter on which the list and the test depend primitive recursively. -/
theorem list_find? {β : Type*} [Primcodable β] {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) : Primrec fun a => (f a).find? (p a) :=
  (list_getElem?.comp hf (list_findIdx hf hp)).of_eq fun _ =>
    List.find?_eq_getElem?_findIdx.symm

/-- The list of `n` copies of an element is primitive recursive in `n` and the element. -/
theorem list_replicate : Primrec₂ (List.replicate : ℕ → α → List α) :=
  (nat_rec' fst (const []) (list_cons.comp (snd.comp fst) (snd.comp snd)).to₂).to₂.of_eq
    fun n a => by induction n <;> simp_all [List.replicate_succ]

/-- The sections of a list of lists, all ways of choosing one entry from each list, are
primitive recursive. -/
theorem list_sections : Primrec (List.sections : List (List α) → List (List α)) := by
  have step : Primrec₂ fun (_ : List (List α)) (q : List α × List (List α)) =>
      q.2.flatMap fun s => q.1.map fun a => a :: s :=
    (list_flatMap (snd.comp snd) (list_map (fst.comp (snd.comp fst))
      (list_cons.comp snd (snd.comp fst)).to₂).to₂).to₂
  exact (list_foldr .id (const [[]]) step).of_eq fun L => by
    induction L <;> simp_all [List.sections]

/-- Enumerating all Boolean lists of length `n` is primitive recursive. -/
theorem list_allBoolLists : Primrec List.allBoolLists :=
  (list_sections.comp (list_replicate.comp .id (const [false, true]))).of_eq fun n =>
    (List.allBoolLists_def n).symm

/-- The product `l₁ ×ˢ l₂` of two lists, all pairs of an entry of `l₁` and an entry of `l₂`, is
primitive recursive. -/
theorem list_product {β : Type*} [Primcodable β] :
    Primrec₂ ((· ×ˢ ·) : List α → List β → List (α × β)) :=
  (list_flatMap fst (list_map (snd.comp fst) (pair (snd.comp fst) snd).to₂).to₂).to₂.of_eq
    fun _ _ => rfl

/-- The sum of a list is primitive recursive when addition is. Mathlib's `Primrec.list_sum` is
the special case of lists of natural numbers. -/
theorem list_sum_of_add [Add α] [Zero α] (hadd : Primrec₂ ((· + ·) : α → α → α)) :
    Primrec (List.sum : List α → α) :=
  (list_foldr .id (const 0) (hadd.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun l => by
    induction l <;> simp_all

/-- Extracting the first `n` entries of a list with default `d` as a finite tuple `Fin n → α` is
primitive recursive in the list and the default value. -/
theorem list_getD_fin {n : ℕ} :
    Primrec₂ fun (l : List α) (d : α) => (fun i : Fin n => l.getD i d) :=
  fin_curry.2
    ((option_getD.comp (list_getElem?.comp (fst.comp fst) (fin_val.comp snd))
      (snd.comp fst)).of_eq fun p => by simp [List.getD_eq_getElem?_getD])

/-- Prepending an element to a finite tuple `Fin n → α` via `Fin.cons` is primitive recursive. -/
theorem fin_cons {n : ℕ} : Primrec₂ (@Fin.cons n (fun _ => α)) :=
  (vector_get'.comp (vector_cons.comp fst (vector_ofFn'.comp snd))).to₂.of_eq fun _ _ =>
    funext fun i => Fin.cases (by simp) (by simp) i

/-- Appending an element to a finite tuple `Fin n → α` via `Fin.snoc` is primitive recursive. -/
theorem fin_snoc {n : ℕ} : Primrec₂ (@Fin.snoc n (fun _ => α)) := by
  have h : ∀ i : Fin (n + 1),
      Primrec fun p : (Fin n → α) × α => Fin.snoc (α := fun _ => α) p.1 p.2 i := fun i => by
    induction i using Fin.lastCases with
    | last => exact snd.of_eq fun p => (Fin.snoc_last (α := fun _ => α) p.2 p.1).symm
    | cast j =>
      exact (fin_app.comp fst (const j)).of_eq fun p =>
        (Fin.snoc_castSucc (α := fun _ => α) p.2 p.1 j).symm
  exact fin_curry.2 ((fin_curry₁.2 h).comp snd fst)

/-- Dropping the first element of a finite tuple `Fin (n + 1) → α` via `Fin.tail` is primitive
recursive. -/
theorem fin_tail {n : ℕ} : Primrec (Fin.tail : (Fin (n + 1) → α) → Fin n → α) :=
  (vector_get'.comp (vector_tail.comp vector_ofFn')).of_eq fun _ =>
    funext fun _ => by simp [Fin.tail]

/-- Looking up an entry of a `List (Option α)` and flattening the nested option is primitive
recursive. -/
theorem list_getElem?_bind_id :
    Primrec₂ fun (l : List (Option α)) (z : ℕ) => l[z]?.bind id :=
  (option_bind₁ Primrec.id).comp list_getElem?

/-- Inserting an element into a list with `List.orderedInsert` is primitive recursive when the
comparison relation is. -/
theorem list_orderedInsert (r : α → α → Prop) [DecidableRel r] (hr : PrimrecRel r) :
    Primrec₂ (List.orderedInsert r) := by
  refine (list_rec snd (list_cons.comp fst (const []))
    (ite (hr.comp (fst.comp fst) (fst.comp snd))
      (list_cons.comp (fst.comp fst)
        (list_cons.comp (fst.comp snd) (fst.comp (snd.comp snd))))
      (list_cons.comp (fst.comp snd) (snd.comp (snd.comp snd)))).to₂).to₂.of_eq ?_
  intro a l
  induction l with
  | nil => simp [List.orderedInsert_nil]
  | cons b l ih => simp [List.orderedInsert_cons, ih]

/-- Sorting a list with `List.insertionSort` is primitive recursive when the comparison relation
is. -/
theorem list_insertionSort (r : α → α → Prop) [DecidableRel r] (hr : PrimrecRel r) :
    Primrec (List.insertionSort r) :=
  (list_foldr .id (const [])
    ((list_orderedInsert r hr).comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun l => by
      dsimp only [id_eq]
      induction l with
      | nil => simp
      | cons a l ih => simp [ih]

end Primrec

namespace PrimrecRel

/-- A relation searched over all `n ≤ (f b).length`, for `f` primitive recursive, stays
primitive recursive. -/
theorem exists_le_length {β γ : Type*} [Primcodable β] [Primcodable γ]
    {f : β → List γ} {R : ℕ → β → Prop} (hR : PrimrecRel R) (hf : Primrec f) :
    PrimrecPred fun b => ∃ n ≤ (f b).length, R n b :=
  (hR.exists_mem_list.comp
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp hf)))
    Primrec.id).of_eq fun _ => by simp only [List.mem_range, Nat.lt_succ_iff, id_eq]

/-- Lexicographic order `List.Lex r` on `List α` is primitive recursive when `r` is. -/
theorem list_lex {α : Type*} [Primcodable α] {r : α → α → Prop} (hr : PrimrecRel r) :
    PrimrecRel (List.Lex r) := by
  let : LT α := ⟨r⟩
  let : DecidableRel r := Classical.decRel r
  have h1 : PrimrecPred fun p : List α × List α =>
      p.1 = p.2.take p.1.length ∧ p.1.length < p.2.length :=
    (Primrec.eq.comp .fst (Primrec.list_take.comp (Primrec.list_length.comp .fst) .snd)).and
      (Primrec.nat_lt.comp (Primrec.list_length.comp .fst) (Primrec.list_length.comp .snd))
  have hpref : PrimrecRel fun (i : ℕ) (p : List α × List α) => p.1.take i = p.2.take i :=
    Primrec.eq.comp (Primrec.list_take.comp .fst (Primrec.fst.comp .snd))
      (Primrec.list_take.comp .fst (Primrec.snd.comp .snd))
  have hcmp : PrimrecRel fun (i : ℕ) (p : List α × List α) =>
      (p.1[i]?.bind fun a => p.2[i]?.map fun b => decide (r a b)) = some true :=
    Primrec.eq.comp
      (Primrec.option_bind (Primrec.list_getElem?.comp (Primrec.fst.comp .snd) .fst)
        (Primrec.option_map (Primrec.list_getElem?.comp
            (Primrec.snd.comp (Primrec.snd.comp .fst)) (Primrec.fst.comp .fst))
          (hr.decide.comp (Primrec.snd.comp .fst) .snd).to₂).to₂)
      (Primrec.const (some true))
  have h2 := (hpref.and hcmp).primrecRel.exists_mem_list.comp
    (Primrec.list_range.comp (Primrec.list_length.comp .fst)) Primrec.id
  refine (h1.or h2).primrecRel.of_eq fun l₁ l₂ => ?_
  -- Under the local `LT α := ⟨r⟩` instance, `· < ·` on `α` is `r`.
  have hlex : List.Lex r l₁ l₂ ↔ l₁ < l₂ := (List.lt_iff_lex_lt l₁ l₂).symm
  rw [hlex, List.lt_iff_exists]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, hi, htake, hlt'⟩
    simp only [id_eq, List.mem_range, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      List.getElem?_eq_some_iff, decide_eq_true_eq] at hi hlt'
    obtain ⟨a, ⟨_, rfl⟩, b, ⟨hi₂, rfl⟩, hab⟩ := hlt'
    refine ⟨i, hi, hi₂, fun j hj => ?_, hab⟩
    simpa [id_eq, List.getElem?_take_of_lt hj, Nat.lt_trans hj hi, Nat.lt_trans hj hi₂] using
      congrArg (·[j]?) htake
  · rintro ⟨i, hi₁, hi₂, hpre, hlt'⟩
    refine ⟨i, List.mem_range.2 hi₁,
      List.ext_getElem (by simp [Nat.le_of_lt hi₁, Nat.le_of_lt hi₂]) fun j hj₁ _ =>
        by simpa using hpre j (by simpa [Nat.le_of_lt hi₁] using hj₁), ?_⟩
    simp only [id_eq, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
      Option.bind_some, Option.map_some, Option.some.injEq, decide_eq_true_eq]
    exact hlt'

end PrimrecRel

namespace List

variable {α : Type*} [Primcodable α]

/-- Being a prefix is a primitive-recursive relation. -/
theorem primrecRel_isPrefix : PrimrecRel (IsPrefix : List α → List α → Prop) :=
  (Primrec.eq.comp Primrec.fst
    (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)).of_eq
    fun _ => prefix_iff_eq_take.symm

/-- Cyclic permutation is a primitive-recursive relation, including for empty lists. -/
theorem primrecRel_isRotated : PrimrecRel (IsRotated : List α → List α → Prop) := by
  have test : PrimrecRel fun n (p : List α × List α) => p.1.rotate n = p.2 :=
    Primrec.eq.comp (Primrec.list_rotate.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (Primrec.snd.comp Primrec.snd)
  exact (test.exists_mem_list.comp
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.fst)))
    Primrec.id).primrecRel.of_eq fun u v => by
      simp only [List.mem_range, Nat.lt_succ_iff, id_eq, isRotated_iff_mod]

end List
