/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Rotate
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
`Fin.snoc`, and `Fin.tail` on tuples are also primitive recursive.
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

private theorem list_lt_iff_findIdx {α : Type*} [LinearOrder α] (l₁ l₂ : List α) :
    l₁ < l₂ ↔
      match (List.range (min l₁.length l₂.length)).find?
        (fun k => decide (l₁[k]? ≠ l₂[k]?)) with
      | none => l₁.length < l₂.length
      | some k => match l₁[k]?, l₂[k]? with
        | some a, some b => a < b
        | _, _ => False := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b l₂ =>
      have hrange : List.range (min (l₁.length + 1) (l₂.length + 1)) =
          0 :: (List.range (min l₁.length l₂.length)).map (· + 1) := by
        rw [show min (l₁.length + 1) (l₂.length + 1) = min l₁.length l₂.length + 1 by omega,
          List.range_succ_eq_map]
      simp only [List.length_cons, hrange, List.find?_cons, List.getElem?_cons_zero,
        ne_eq, decide_not]
      by_cases hab : a = b
      · subst hab
        simp only [decide_true, Bool.not_true, List.find?_map, Function.comp_def,
          List.getElem?_cons_succ]
        have := ih l₂
        simp only [ne_eq, decide_not] at this
        cases hf : (List.range (min l₁.length l₂.length)).find?
            (fun k => !decide (l₁[k]? = l₂[k]?)) with
        | none =>
          rw [hf] at this
          simpa [List.lt_iff_lex_lt, List.lex_cons_iff] using this
        | some k =>
          rw [hf] at this
          simpa [List.lt_iff_lex_lt, List.lex_cons_iff] using this
      · have hlt : (a :: l₁) < (b :: l₂) ↔ a < b := by
          -- The `LinearOrder (List α)` instance defines `<` as `List.Lex (· < ·)`.
          change List.Lex (· < ·) (a :: l₁) (b :: l₂) ↔ a < b
          exact ⟨fun h => by cases h with | rel h => exact h | cons _ => exact (hab rfl).elim,
            List.Lex.rel⟩
        simp [hab, hlt]

/-- Lexicographic strict order on `List α` is primitive recursive when strict order on `α` is. -/
theorem list_lt {α : Type*} [Primcodable α] [LinearOrder α]
    (hlt : PrimrecRel ((· < ·) : α → α → Prop)) :
    PrimrecRel ((· < ·) : List α → List α → Prop) := by
  let diffIdx (p : List α × List α) : Option ℕ :=
    (List.range (min p.1.length p.2.length)).find? fun k => decide (p.1[k]? ≠ p.2[k]?)
  have hdiff : Primrec diffIdx :=
    Primrec.list_find?
      (Primrec.list_range.comp (Primrec.nat_min.comp
        (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)))
      ((Primrec.eq.comp
        (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).not.decide).to₂
  have hcmp : Primrec fun r : ((List α × List α) × ℕ) × α =>
      (r.1.1.2[r.1.2]?.map (fun b => decide (r.2 < b))).getD false :=
    Primrec.option_getD.comp
      (Primrec.option_map
        (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst))
        (hlt.decide.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)
      (Primrec.const false)
  have hopt : Primrec fun q : (List α × List α) × ℕ =>
      (q.1.1[q.2]?.map fun a => (q.1.2[q.2]?.map fun b => decide (a < b)).getD false).getD false :=
    Primrec.option_getD.comp
      (Primrec.option_map
        (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        hcmp.to₂)
      (Primrec.const false)
  have hbool : Primrec fun p : List α × List α =>
      ((diffIdx p).map fun k =>
        (p.1[k]?.map fun a => (p.2[k]?.map fun b => decide (a < b)).getD false).getD false).getD
        (decide (p.1.length < p.2.length)) :=
    Primrec.option_getD.comp
      (Primrec.option_map hdiff hopt.to₂)
      ((Primrec.nat_lt.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd)).decide)
  refine (Primrec.eq.comp hbool (Primrec.const true)).primrecRel.of_eq fun l₁ l₂ => ?_
  rw [list_lt_iff_findIdx]
  dsimp only [diffIdx]
  cases (List.range (min l₁.length l₂.length)).find? (fun k => decide (l₁[k]? ≠ l₂[k]?)) with
  | none => simp
  | some k =>
    cases h1 : l₁[k]? <;> cases h2 : l₂[k]? <;> simp [h1, h2]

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
