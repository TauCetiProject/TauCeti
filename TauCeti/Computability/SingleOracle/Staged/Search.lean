/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Code
import TauCeti.Computability.Partrec.Search
import TauCeti.Computability.SingleOracle.Combinators
import TauCeti.Data.PFun.Basic

/-!
# Compiling the search of a stage table

A program that computes finite observations on paired inputs can be compiled into a program
that searches those observations in order. The transformation is primitive recursive on code
syntax and is independent of the oracle. The compiler uses Mathlib's encoding of optional
natural numbers, with zero for an absent observation and `y + 1` for an observation of `y`.

The exact semantics also cover a program that fails to return an observation: if it diverges
before the first success, the search cannot reach that success. For a total stage program this
specializes to Mathlib's `Nat.rfindOpt`, and for a persistent stage table it computes the
presented partial function.

## Main results

* `TauCeti.Oracle.Single.Code.searchStagesIndex` and its Boolean specialization
  (`eval_searchStagesIndex_bool`, `dom_eval_searchStagesIndex_bool_iff`,
  `eval_searchStagesIndex_bool_eq_some`): least-nonzero-stage search and least-witness search for
  Boolean programs (including partial programs terminating up to the first witness), valid for
  arbitrary partial oracles.
* `TauCeti.Oracle.Single.Code.exists_code_answers`: a single oracle program computes the encoded
  finite prefix `v 0, …, v (k - 1)` from `Nat.pair a k`, uniformly for every partial oracle `O`
  supplying `v j ∈ O j` for all `j < k`.
* `TauCeti.Oracle.Single.Code.exists_code_answers_apply_bound`: a single oracle program applies
  any computable function `g : α → List ℕ → σ` (for `Primcodable α σ`) to an encoded input
  `a : α` and the finite oracle prefix `O 0, …, O (b a - 1)` of computable length `b a`,
  uniformly for every total oracle `O`.
* `TauCeti.Oracle.Single.Code.exists_code_answers_apply`: a single oracle program applies any
  computable function to `(n, k)` and the finite prefix `v 0, …, v (k - 1)`, uniformly for every
  partial oracle `O` supplying `v j ∈ O j` for all `j < k`.
* `TauCeti.Oracle.Single.Code.exists_code_rfindOpt_answers`: a single oracle program evaluates to
  the option-valued least search `Nat.rfindOpt` of a computable function on `(n, k)` and
  `O 0, …, O (k - 1)`, uniformly for every total oracle `O`.
* `TauCeti.Oracle.Single.Code.exists_code_rfind_answers`: a single oracle program evaluates to the
  least witness `k` satisfying a computable predicate on `(n, k)` and
  `O 0, …, O (k - 1)`, uniformly for every total oracle `O`.
* `TauCeti.Oracle.Single.Code.exists_code_dom_iff_exists_answers`: domain characterization of
  `exists_code_rfind_answers`.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter I.3
  (least-number search) and Chapter III.1 (relativization).
-/

public section

open Encodable

namespace TauCeti.Oracle.Single.Code

variable {O : ℕ →. ℕ}

/-- Turn the encoded observation into a test for minimization. An absent observation returns
one, so the search continues, and every present observation returns zero. -/
private def stageSearchTest : Code :=
  comp (prec succ zero) (pair zero (pair left right))

private theorem eval_stageSearchTest (n : ℕ) :
    eval O stageSearchTest n = Part.some (if n = 0 then 1 else 0) := by
  rw [stageSearchTest, eval_comp, eval_pair_zero_left_right, PFun.some_bind]
  induction n with
  | zero => simp
  | succ n ih => simp [eval_prec_succ, ih]

/-- Remove the successor tag used to encode a successful observation. -/
private def stageSearchOutput : Code :=
  comp (prec zero (comp left right)) (pair zero (pair left right))

private theorem eval_stageSearchOutput (n : ℕ) :
    eval O stageSearchOutput n = Part.some n.pred := by
  rw [stageSearchOutput, eval_comp, eval_pair_zero_left_right, PFun.some_bind]
  induction n with
  | zero => simp
  | succ n ih => simp [eval_prec_succ, ih]

/-- Compile a program `c` on paired inputs `Nat.pair x s` into a program on `x` searching for
the least stage `s` at which `c` returns a nonzero value (returning `0` at every earlier
stage). -/
def searchStagesIndex (c : Code) : Code :=
  comp (rfind' (comp stageSearchTest c)) (pair (pair left right) zero)

/-- Compiling least-nonzero-stage search is primitive recursive on codes. -/
theorem primrec_searchStagesIndex : Primrec searchStagesIndex :=
  primrec₂_comp.comp (primrec_rfind'.comp <|
    primrec₂_comp.comp (Primrec.const stageSearchTest) Primrec.id) (Primrec.const _)

/-- Evaluating `c.searchStagesIndex` on `x` searches for the least `s` at which `c` returns a
nonzero value on `Nat.pair x s`. -/
theorem eval_searchStagesIndex (c : Code) (x : ℕ) :
    eval O c.searchStagesIndex x =
      Nat.rfind fun s => (eval O c (Nat.pair x s)).map (fun n => decide (n ≠ 0)) := by
  rw [searchStagesIndex, eval_comp, eval_pair_left_right_zero, PFun.some_bind, eval_rfind']
  simp only [Nat.add_zero, Part.map_eq_map, Part.map_id' (fun _ => rfl)]
  congr 1
  funext s
  have htest : eval O stageSearchTest = fun n => Part.some (if n = 0 then 1 else 0) :=
    funext eval_stageSearchTest
  rw [eval_comp, htest, Part.bind_eq_bind, Part.bind_some_eq_map, Part.map_map]
  congr 1
  funext n
  by_cases h : n = 0 <;> simp [Function.comp_apply, h]

/-- Compile a program on paired inputs `Nat.pair x s` returning encoded optional observations.
The compiled program on `x` returns the first present value when every earlier stage explicitly
returns encoded `none`. -/
def searchStages (c : Code) : Code :=
  comp (comp stageSearchOutput c) (pair (pair left right) c.searchStagesIndex)

/-- Compiling the search of a stage table is primitive recursive on codes. -/
theorem primrec_searchStages : Primrec searchStages :=
  primrec₂_comp.comp (primrec₂_comp.comp (Primrec.const stageSearchOutput) Primrec.id)
    (primrec₂_pair.comp (Primrec.const _) primrec_searchStagesIndex)

private theorem eval_searchStages_bind (c : Code) (x : ℕ) :
    eval O c.searchStages x =
      (Nat.rfind fun s => (eval O c (Nat.pair x s)).map (fun n => decide (n ≠ 0))).bind
        fun s => (eval O c (Nat.pair x s)).map Nat.pred := by
  have hout : eval O stageSearchOutput = fun n => Part.some n.pred := funext eval_stageSearchOutput
  rw [searchStages, eval_comp, eval_pair_of_left_eq_some (eval_pair_left_right x),
    eval_searchStagesIndex]
  refine (Part.bind_map _ _ _).trans ?_
  congr 1
  funext s
  rw [eval_comp, hout, Part.bind_eq_bind, Part.bind_some_eq_map]

/-- The compiled search returns `y` precisely when the source program reports `y` at some
stage and explicitly reports an absent observation at every earlier stage. This holds for
partial oracles and for source programs that themselves may diverge. -/
theorem mem_eval_searchStages {c : Code} {x y : ℕ} :
    y ∈ eval O (c.searchStages) x ↔
      ∃ s, encode (some y) ∈ eval O c (Nat.pair x s) ∧
        ∀ t < s, encode (none : Option ℕ) ∈ eval O c (Nat.pair x t) := by
  rw [eval_searchStages_bind, Part.mem_bind_iff]
  simp only [encode_none, encode_some, encode_nat]
  constructor
  · rintro ⟨s, hfind, hout⟩
    obtain ⟨n, hn, hne⟩ := (Part.mem_map_iff _).1 (Nat.rfind_spec hfind)
    obtain ⟨v, hv, hy⟩ := (Part.mem_map_iff _).1 hout
    have hvn : v = n := Part.mem_unique hv hn
    subst v
    refine ⟨s, ?_, fun t ht => ?_⟩
    · have hz : n ≠ 0 := fun h => by simp [h] at hne
      have he : n = y + 1 :=
        (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hz)).symm.trans (congrArg Nat.succ hy)
      simpa only [he, Nat.succ_eq_add_one] using hn
    · obtain ⟨m, hm, hzero⟩ := (Part.mem_map_iff _).1 (Nat.rfind_min hfind ht)
      by_cases h : m = 0
      · simpa only [h] using hm
      · simp [h] at hzero
  · rintro ⟨s, hs, hbefore⟩
    refine ⟨s, Nat.mem_rfind.2 ⟨?_, fun ht => ?_⟩, (Part.mem_map_iff _).2 ⟨_, hs, rfl⟩⟩
    · exact (Part.mem_map_iff _).2 ⟨_, hs, by simp⟩
    · exact (Part.mem_map_iff _).2 ⟨0, hbefore _ ht, by simp⟩

/-- The compiler realizes least-stage search for any source program that computes a total
table of optional observations relative to the given oracle. -/
theorem eval_searchStages {c : Code} {A : ℕ → Option ℕ} {x : ℕ}
    (hA : ∀ s, eval O c (Nat.pair x s) = Part.some (encode (A s))) :
    eval O c.searchStages x = Nat.rfindOpt A := by
  ext y
  simp only [mem_eval_searchStages, Nat.mem_rfindOpt_iff, hA, Part.mem_some_iff, encode_inj,
    eq_comm]

/-- Evaluating `c.searchStagesIndex` on `a` when `c` computes a total Boolean predicate `b` on
`Nat.pair a y` yields `Nat.rfind (fun y => Part.some (b y))`. -/
theorem eval_searchStagesIndex_bool {c : Code} {a : ℕ} {b : ℕ → Bool}
    (hc : ∀ y, eval O c (Nat.pair a y) = Part.some (encode (b y))) :
    eval O c.searchStagesIndex a = Nat.rfind (fun y => Part.some (b y)) := by
  rw [eval_searchStagesIndex]
  congr 1
  funext y
  rw [hc y, Part.map_some]
  cases b y <;> simp

/-- `c.searchStagesIndex` halts on `a` iff the total Boolean predicate `b` holds at some `y`. -/
theorem dom_eval_searchStagesIndex_bool_iff {c : Code} {a : ℕ} {b : ℕ → Bool}
    (hc : ∀ y, eval O c (Nat.pair a y) = Part.some (encode (b y))) :
    (eval O c.searchStagesIndex a).Dom ↔ ∃ y, b y = true := by
  rw [eval_searchStagesIndex_bool hc]
  exact (Nat.rfind_dom (p := fun y => (Part.some (b y) : Part Bool))).trans (by simp)

/-- When a witness exists and `c` computes `b` on all stages up to and including `Nat.find hex`,
`c.searchStagesIndex` halts with the least witness `Nat.find hex`. -/
theorem eval_searchStagesIndex_bool_eq_some {c : Code} {a : ℕ} {b : ℕ → Bool}
    (hex : ∃ y, b y = true)
    (hc : ∀ y ≤ Nat.find hex, eval O c (Nat.pair a y) = Part.some (encode (b y))) :
    eval O c.searchStagesIndex a = Part.some (Nat.find hex) := by
  rw [eval_searchStagesIndex, Part.eq_some_iff]
  refine (Nat.mem_rfind
    (p := fun s => (eval O c (Nat.pair a s)).map (fun n => decide (n ≠ 0)))).2
    ⟨?_, fun {m} hm => ?_⟩
  · rw [hc _ le_rfl, Nat.find_spec hex]
    simp
  · rw [hc m hm.le]
    have hmin : b m ≠ true := Nat.find_min hex hm
    cases hb : b m <;> simp_all

/-! ### Uniform prefix search -/

/-- A program sending `Nat.pair a k` to the code of the string `v 0, …, v (k - 1)`, relative to
every partial oracle `O` supplying `v j ∈ O j` for all `j < k`. -/
theorem exists_code_answers : ∃ c : Code, ∀ (O : ℕ →. ℕ) (v : ℕ → ℕ) (a k : ℕ),
    (∀ j < k, v j ∈ O j) →
      eval O c (Nat.pair a k) = Part.some (encode ((List.range k).map v)) := by
  obtain ⟨cs, hcs⟩ := exists_code_of_computable₂ (Computable.list_concat (α := ℕ))
  refine ⟨boundedFold zero (fun c₁ c₂ => comp cs (pair c₁ c₂)) (comp oracle right),
    fun O v a k hO => ?_⟩
  have h := eval_boundedFold (O := O) (A := List ℕ) (B := ℕ)
    (init := zero) (op := fun c₁ c₂ => comp cs (pair c₁ c₂)) (c := comp oracle right)
    (b₀ := []) (f := fun l x => l ++ [x]) (a := a) (k := k) (v := v)
    (by simp [encode_list_nil])
    (fun {c₁ c₂ n x y} hx hy => by
      rw [eval_comp_pair hx hy, hcs O x y])
    (fun y hy => by
      rw [eval_comp, eval_right, Nat.unpair_pair, PFun.some_bind, eval_oracle, encode_nat]
      exact hO y hy)
  have hfold : ∀ (l acc : List ℕ), l.foldl (fun s x => s ++ [x]) acc = acc ++ l := fun l => by
    induction l with
    | nil => simp
    | cons x xs ih => intro acc; simp [ih]
  rwa [hfold, List.nil_append] at h

/-- A program applying a computable function `g` to an encoded input `a : α` and the finite
oracle string `O 0, …, O (b a - 1)` of computable length `b a`, relative to every total
oracle `O`. -/
theorem exists_code_answers_apply_bound {α σ : Type*} [Primcodable α] [Primcodable σ]
    {b : α → ℕ} {g : α → List ℕ → σ} (hb : Computable b) (hg : Computable₂ g) :
    ∃ c : Code, ∀ (O : ℕ → ℕ) (a : α),
      eval (O : ℕ →. ℕ) c (encode a) = Part.some (encode (g a ((List.range (b a)).map O))) := by
  obtain ⟨ca, hca⟩ := exists_code_answers
  obtain ⟨pad, hpad⟩ := exists_forall_eval_eq_of_partrec
    (Partrec.bind_decode₂_iff.1 (Primrec₂.natPair.to_comp.comp Computable.encode hb).partrec)
  obtain ⟨cg, hcg⟩ := exists_code_of_computable₂ hg
  refine ⟨comp cg (pair (pair left right) (comp ca pad)), fun O a => ?_⟩
  rw [eval_comp, eval_pair_of_left_eq_some (eval_pair_left_right _), eval_comp, hpad]
  simp only [decode₂_encode, Part.coe_some, Part.bind_some, PFun.coe_val,
    Part.map_some, encode_nat, PFun.some_bind, hca (O : ℕ →. ℕ) O (encode a) (b a) (fun _ _ => by simp), hcg]

/-- A program applying a computable function `g` to `(n, k, [v 0, …, v (k - 1)])` on the
input `Nat.pair n k`, relative to every partial oracle `O` supplying `v j ∈ O j` for all `j < k`. -/
theorem exists_code_answers_apply {g : ℕ × ℕ × List ℕ → ℕ} (hg : Computable g) :
    ∃ c : Code, ∀ (O : ℕ →. ℕ) (v : ℕ → ℕ) (n k : ℕ),
      (∀ j < k, v j ∈ O j) →
        eval O c (Nat.pair n k) = Part.some (g (n, k, (List.range k).map v)) := by
  obtain ⟨ca, hca⟩ := exists_code_answers
  obtain ⟨cg, hcg⟩ := exists_code_of_computable₂
    (f := fun (n : ℕ) (q : ℕ × List ℕ) => g (n, q)) hg.to₂
  refine ⟨comp cg (pair left (pair right ca)), fun O v n k hO => ?_⟩
  have hleft : n ∈ eval O left (Nat.pair n k) := by simp
  have hright : eval O right (Nat.pair n k) = Part.some k := by simp
  have hq : Nat.pair k (encode ((List.range k).map v)) ∈
      eval O (pair right ca) (Nat.pair n k) := by
    rw [eval_pair_of_left_eq_some hright, hca O v n k hO, Part.map_some]
    exact Part.mem_some _
  rw [eval_comp_pair hleft hq]
  simpa only [encode_prod_val, encode_nat] using hcg O n (k, (List.range k).map v)

/-- A single program whose evaluation on `n`, relative to every total oracle `O`, is the
option-valued least search `Nat.rfindOpt` of a computable function `g` on `(n, k)` and
the finite oracle string `O 0, …, O (k - 1)`. -/
theorem exists_code_rfindOpt_answers {g : ℕ × ℕ × List ℕ → Option ℕ} (hg : Computable g) :
    ∃ c : Code, ∀ (O : ℕ → ℕ) n,
      eval (O : ℕ →. ℕ) c n =
        Nat.rfindOpt fun k => g (n, k, (List.range k).map O) := by
  obtain ⟨t, ht⟩ := exists_code_answers_apply (g := fun q => encode (g q))
    (Primrec.encode.to_comp.comp hg)
  exact ⟨t.searchStages, fun O n =>
    eval_searchStages fun s => ht (O : ℕ →. ℕ) O n s fun _ _ => by simp⟩

/-- A single program whose evaluation on `n`, relative to every total oracle `O`, is the least
witness `k` at which a computable predicate holds of `(n, k)` and the finite oracle string
`O 0, …, O (k - 1)`. -/
theorem exists_code_rfind_answers {p : ℕ × ℕ × List ℕ → Bool} (hp : Computable p) :
    ∃ c : Code, ∀ (O : ℕ → ℕ) n,
      eval (O : ℕ →. ℕ) c n =
        Nat.rfind fun k => Part.some (p (n, k, (List.range k).map O)) := by
  obtain ⟨t, ht⟩ := exists_code_answers_apply (g := fun q => encode (p q))
    (Primrec.encode.to_comp.comp hp)
  exact ⟨t.searchStagesIndex, fun O n =>
    eval_searchStagesIndex_bool fun s => ht (O : ℕ →. ℕ) O n s fun _ _ => by simp⟩

/-- A single program whose domain on `n`, relative to every total oracle `O`, is the set of inputs
admitting a witness `k` at which a computable predicate holds of `(n, k)` and the finite
oracle string `O 0, …, O (k - 1)`. -/
theorem exists_code_dom_iff_exists_answers {p : ℕ × ℕ × List ℕ → Bool} (hp : Computable p) :
    ∃ c : Code, ∀ (O : ℕ → ℕ) n,
      (eval (O : ℕ →. ℕ) c n).Dom ↔ ∃ k, p (n, k, (List.range k).map O) = true := by
  obtain ⟨c, hc⟩ := exists_code_rfind_answers hp
  refine ⟨c, fun O n => ?_⟩
  rw [hc]
  exact (Nat.rfind_dom (p := fun k =>
    (Part.some (p (n, k, (List.range k).map O)) : Part Bool))).trans (by simp)

end TauCeti.Oracle.Single.Code
