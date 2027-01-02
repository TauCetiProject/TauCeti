/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.Sort
public import TauCeti.Data.List.GetD
public import TauCeti.Data.List.Sections

/-!
# Primitive-recursive list operations

Rotation and cyclic-permutation testing are primitive recursive on the standard list
encoding. The bounded rotation criterion includes the empty list, so it also applies to
cyclic reductions of trivial free-group words.

Being a prefix of a list is a primitive-recursive relation (`List.primrecRel_isPrefix`). Checking
adjacent list elements against a primitive-recursive relation (`List.primrecPred_isChain`), and in
particular checking that a list is strictly increasing (`List.primrecPred_sortedLT`), is a
primitive-recursive predicate.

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

Extracting `Fin n`-indexed tuples from lists with a default entry (`List.getD`), contiguous
windows `(l.drop m).take n` (`Primrec.list_take_drop`), and `Fin.cons`, `Fin.snoc`, and
`Fin.tail` on tuples are also primitive recursive. Interleaving two lists by parity up to a fixed
length with a default padding entry (`List.interleaveGetD`) is primitive recursive as well
(`Primrec.list_interleaveGetD`).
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

/-- Interleaving two lists by parity up to length `m`, padding missing entries with a default `d`,
is primitive recursive. -/
theorem list_interleaveGetD :
    Primrec fun q : List α × List α × ℕ × α =>
      q.1.interleaveGetD q.2.1 q.2.2.1 q.2.2.2 := by
  have hget {sel : List α × List α × ℕ × α → List α} (hsel : Primrec sel) :
      Primrec fun r : (List α × List α × ℕ × α) × ℕ =>
        (sel r.1).getD (r.2 / 2) r.1.2.2.2 :=
    (option_getD.comp (list_getElem?.comp (hsel.comp fst) (nat_div.comp snd (const 2)))
      (snd.comp (snd.comp (snd.comp fst)))).of_eq fun _ => by
        simp [List.getD_eq_getElem?_getD]
  exact (list_map (list_range.comp (fst.comp (snd.comp snd)))
    (ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 0))
      (hget fst) (hget (fst.comp snd))).to₂).of_eq fun q =>
    List.ext_getElem (by simp) fun z hz₁ hz₂ => by
      simp [List.getElem_interleaveGetD _ _ _ _ hz₂]

/-- Extracting a contiguous window `(l.drop m).take n` of a list is primitive recursive in
`(l, m, n)`. -/
theorem list_take_drop :
    Primrec fun p : List α × ℕ × ℕ => (p.1.drop p.2.1).take p.2.2 :=
  list_take.comp (snd.comp snd) (list_drop.comp (fst.comp snd) fst)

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

/-- Adjacent elements of a list satisfying a primitive-recursive relation `R` is a
primitive-recursive predicate. -/
theorem primrecPred_isChain {R : α → α → Prop} (hR : PrimrecRel R) :
    PrimrecPred (IsChain R) := by
  classical
  have hstep : Primrec fun q : α × List α × Bool =>
      Option.casesOn q.2.1.head? true (fun b => decide (R q.1 b)) && q.2.2 :=
    Primrec.and.comp
      (Primrec.option_casesOn
        (Primrec.list_head?.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.const true)
        (hR.decide.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)
      (Primrec.snd.comp Primrec.snd)
  refine Primrec.primrecPred
    ((Primrec.list_rec Primrec.id (Primrec.const true)
      (hstep.comp Primrec.snd).to₂).of_eq fun l => ?_)
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b u => simpa using congrArg (decide (R a b) && ·) ih

/-- Being strictly increasing (`List.SortedLT`) is a primitive-recursive predicate whenever `<` is
a primitive-recursive relation. -/
theorem primrecPred_sortedLT [Preorder α] (hlt : PrimrecRel ((· < ·) : α → α → Prop)) :
    PrimrecPred (SortedLT (α := α)) :=
  (primrecPred_isChain hlt).of_eq fun _ => sortedLT_iff_isChain.symm

end List
