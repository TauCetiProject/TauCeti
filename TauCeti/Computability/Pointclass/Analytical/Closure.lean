/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Pointclass.Analytical.Basic
public import TauCeti.Computability.TypeTwo.Computable
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.SingleOracle.Combinators
import TauCeti.Computability.SingleOracle.Evaln
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Computability.SingleOracle.Staged.Search
import TauCeti.Computability.SingleOracle.Substitution.Basic
import TauCeti.Computability.TypeTwo.Composition
import TauCeti.Data.PFun.Basic

/-!
# Closure properties of analytical pointsets

This file proves the basic closure properties of the lightface and relativized analytical
pointclasses `Σ¹₁`, `Π¹₁`, and `Δ¹₁` on `α × (ℕ → ℕ)` defined in
`TauCeti.Computability.Pointclass.Analytical.Basic`:

* closure under computable substitution (discrete and Type-2);
* closure under finite conjunction and disjunction;
* closure under existential and universal quantification over `ℕ` and any `Primcodable` type;
* closure of `Σ¹₁` under existential quantification over Baire space `ℕ → ℕ`, and dually of
  `Π¹₁` under universal quantification over Baire space, together with the projections to
  discrete predicates.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd ed., AMS, 2009, Chapters 3E and 4A.
* A. Montalbán, *Computable Structure Theory: Beyond the Arithmetic* (draft of 2025-04-22),
  Chapter IV.
-/

public section

open Encodable TauCeti.Oracle.Single TauCeti.TypeTwo

namespace TauCeti

/-! ### Private code-construction helpers -/

/-- Pull back a program along a computable reindexing of oracle addresses. -/
private theorem exists_code_subst_pullback {f : ℕ → ℕ} (hf : Computable f) (c : Code) :
    ∃ c' : Code, ∀ O : ℕ → ℕ,
      Code.eval (O : ℕ →. ℕ) c' = Code.eval ((O ∘ f : ℕ → ℕ) : ℕ →. ℕ) c := by
  obtain ⟨cf, hcf⟩ := Code.exists_code_of_computable hf
  refine ⟨c.subst (.comp .oracle cf), fun O => ?_⟩
  rw [Code.eval_subst]
  congr 1
  funext n
  rw [Code.eval_comp_oracle (hcf _ n), PFun.coe_val, PFun.coe_val, Function.comp_apply]

/-- Address map reading `join y (fun k => x (2 * k))` inside `join y x`. -/
private def evenRightAddr (n : ℕ) : ℕ :=
  if n % 2 = 0 then n else 4 * (n / 2) + 1

/-- Address map reading `join y (fun k => x (2 * k + 1))` inside `join y x`. -/
private def oddRightAddr (n : ℕ) : ℕ :=
  if n % 2 = 0 then n else 4 * (n / 2) + 3

/-- Address map reading `join y (fun k => x (k + 1))` inside `join y x`. -/
private def tailRightAddr (n : ℕ) : ℕ :=
  if n % 2 = 0 then n else 2 * (n / 2 + 1) + 1

/-- Address map reading `join y (fun i => x (Nat.pair k i))` inside `join y x`. -/
private def unstackRightAddr (k z : ℕ) : ℕ :=
  if z % 2 = 0 then z else 2 * Nat.pair k (z / 2) + 1

private theorem join_comp_evenRightAddr (y x : ℕ → ℕ) :
    join y x ∘ evenRightAddr = join y (fun k => x (2 * k)) := by
  funext n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · simp [evenRightAddr]
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    have h4 : 4 * k + 1 = 2 * (2 * k) + 1 := by omega
    simp [evenRightAddr, hdiv, h4]

private theorem join_comp_oddRightAddr (y x : ℕ → ℕ) :
    join y x ∘ oddRightAddr = join y (fun k => x (2 * k + 1)) := by
  funext n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · simp [oddRightAddr]
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    have h4 : 4 * k + 3 = 2 * (2 * k + 1) + 1 := by omega
    simp [oddRightAddr, hdiv, h4]

private theorem join_comp_tailRightAddr (y x : ℕ → ℕ) :
    join y x ∘ tailRightAddr = join y (fun k => x (k + 1)) := by
  funext n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · simp [tailRightAddr]
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    simp [tailRightAddr, hdiv]

private theorem join_comp_unstackRightAddr (y x : ℕ → ℕ) (k : ℕ) :
    join y x ∘ unstackRightAddr k = join y (fun i => x (Nat.pair k i)) := by
  funext z
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' z
  · simp [unstackRightAddr]
  · have hdiv : (2 * j + 1) / 2 = j := by omega
    simp [unstackRightAddr, hdiv]

private theorem computable_evenRightAddr : Computable evenRightAddr := by
  open Primrec in
  exact (ite (Primrec.eq.comp (nat_mod.comp .id (const 2)) (const 0)) .id
    (nat_add.comp (nat_mul.comp (const 4) (nat_div.comp .id (const 2))) (const 1))).to_comp

private theorem computable_oddRightAddr : Computable oddRightAddr := by
  open Primrec in
  exact (ite (Primrec.eq.comp (nat_mod.comp .id (const 2)) (const 0)) .id
    (nat_add.comp (nat_mul.comp (const 4) (nat_div.comp .id (const 2))) (const 3))).to_comp

private theorem computable_tailRightAddr : Computable tailRightAddr := by
  open Primrec in
  exact (ite (Primrec.eq.comp (nat_mod.comp .id (const 2)) (const 0)) .id
    (nat_add.comp (nat_mul.comp (const 2) (nat_add.comp (nat_div.comp .id (const 2)) (const 1)))
      (const 1))).to_comp

private theorem primrec₂_unstackRightAddr : Primrec₂ unstackRightAddr := by
  open Primrec in
  exact (ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 0)) snd
    (nat_add.comp (nat_mul.comp (const 2)
      (Primrec₂.natPair.comp fst (nat_div.comp snd (const 2)))) (const 1))).to₂

/-- A program computing `encode ∘ f` on encoded inputs `encode b`. -/
private theorem exists_code_encode_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {f : β → α} (hf : Computable f) :
    ∃ cf : Code, ∀ (O : ℕ →. ℕ) (b : β),
      Code.eval O cf (encode b) = Part.some (encode (f b)) := by
  have hg : Computable fun n : ℕ => ((decode (α := β) n).map (fun b => encode (f b))).getD 0 :=
    Primrec.option_getD.to_comp.comp
      (Computable.decode.option_map (Computable.encode.comp (hf.comp Computable.snd)).to₂)
      (Computable.const 0)
  obtain ⟨cf, hcf⟩ := Code.exists_code_of_computable hg
  exact ⟨cf, fun O b => by simpa [encodek] using hcf O (encode b)⟩

/-- A program halting exactly when at least one of `c₁` and `c₂` halts on the same oracle and
input. -/
private theorem exists_code_dom_or (c₁ c₂ : Code) :
    ∃ d : Code, ∀ (O : ℕ → ℕ) (n : ℕ),
      (Code.eval (O : ℕ →. ℕ) d n).Dom ↔
        (Code.eval (O : ℕ →. ℕ) c₁ n).Dom ∨ (Code.eval (O : ℕ →. ℕ) c₂ n).Dom := by
  let p : ℕ × ℕ × List ℕ → Bool := fun q =>
    (Code.evaln (fun z => q.2.2[z]?) q.2.1 c₁ q.1).isSome ||
    (Code.evaln (fun z => q.2.2[z]?) q.2.1 c₂ q.1).isSome
  have hp : Primrec p :=
    Primrec.or.comp
      (Primrec.option_isSome.comp (Code.primrec_evaln_list.comp
        ((Primrec.snd.comp Primrec.snd).pair ((Primrec.fst.comp Primrec.snd).pair
          ((Primrec.const c₁).pair Primrec.fst)))))
      (Primrec.option_isSome.comp (Code.primrec_evaln_list.comp
        ((Primrec.snd.comp Primrec.snd).pair ((Primrec.fst.comp Primrec.snd).pair
          ((Primrec.const c₂).pair Primrec.fst)))))
  obtain ⟨d, hd⟩ := Code.exists_code_dom_iff_exists_answers hp
  refine ⟨d, fun O n => (hd O n).trans ?_⟩
  simp only [p, Bool.or_eq_true, exists_or, Part.dom_iff_mem,
    Code.mem_eval_iff_exists_evaln_range_map, Option.isSome_iff_exists]
  exact or_congr
    ⟨fun ⟨k, r, hr⟩ => ⟨r.output, k, r, hr, rfl⟩, fun ⟨_, k, r, hr, _⟩ => ⟨k, r, hr⟩⟩
    ⟨fun ⟨k, r, hr⟩ => ⟨r.output, k, r, hr, rfl⟩, fun ⟨_, k, r, hr, _⟩ => ⟨k, r, hr⟩⟩

/-- A halting test gated on `1 < k` matches the full domain of `c`. -/
private theorem exists_evaln_gt_one_iff_dom (O : ℕ → ℕ) (c : Code) (n : ℕ) :
    (∃ k, 1 < k ∧ (Code.evaln (fun z => ((List.range k).map O)[z]?) k c n).isSome) ↔
      (Code.eval (O : ℕ →. ℕ) c n).Dom := by
  rw [Part.dom_iff_mem]
  simp only [Code.mem_eval_iff_exists_evaln_range_map, Option.isSome_iff_exists]
  constructor
  · rintro ⟨k, -, r, hr⟩
    exact ⟨r.output, k, r, hr, rfl⟩
  · rintro ⟨_, k, r, hr, _⟩
    refine ⟨max k 2, by omega, r, ?_⟩
    rw [Code.evaln_range_map] at hr ⊢
    exact Code.evaln_mono (le_max_left k 2) hr

/-- A program selecting between `c₁` and `c₂` based on whether `O 1 = 0`. -/
private theorem exists_code_dom_select (c₁ c₂ : Code) :
    ∃ d : Code, ∀ (O : ℕ → ℕ) (n : ℕ),
      (Code.eval (O : ℕ →. ℕ) d n).Dom ↔
        (O 1 = 0 ∧ (Code.eval (O : ℕ →. ℕ) c₁ n).Dom) ∨
        (O 1 ≠ 0 ∧ (Code.eval (O : ℕ →. ℕ) c₂ n).Dom) := by
  let p : ℕ × ℕ × List ℕ → Bool := fun q =>
    decide (1 < q.2.1) &&
      if q.2.2.getD 1 0 = 0 then (Code.evaln (fun z => q.2.2[z]?) q.2.1 c₁ q.1).isSome
      else (Code.evaln (fun z => q.2.2[z]?) q.2.1 c₂ q.1).isSome
  have hp : Primrec p := by
    open Primrec in
    exact Primrec.and.comp
      (nat_lt.comp (const 1) (fst.comp snd)).decide
      (ite (Primrec.eq.comp ((list_getD 0).comp (snd.comp snd) (const 1)) (const 0))
        (option_isSome.comp (Code.primrec_evaln_list.comp
          ((snd.comp snd).pair ((fst.comp snd).pair ((const c₁).pair fst)))))
        (option_isSome.comp (Code.primrec_evaln_list.comp
          ((snd.comp snd).pair ((fst.comp snd).pair ((const c₂).pair fst))))))
  obtain ⟨d, hd⟩ := Code.exists_code_dom_iff_exists_answers hp
  refine ⟨d, fun O n => (hd O n).trans ?_⟩
  have hget : ∀ k, 1 < k → ((List.range k).map O).getD 1 0 = O 1 := fun k hk => by
    simp [List.getD_eq_getElem?_getD, hk]
  by_cases hO : O 1 = 0
  · simp only [p, Bool.and_eq_true, decide_eq_true_eq, hO, true_and, ne_eq, not_true_eq_false,
      false_and, or_false]
    rw [← exists_evaln_gt_one_iff_dom O c₁ n]
    exact exists_congr fun k => and_congr_right fun hk => by rw [hget k hk, ite_eq_left hO]
  · simp only [p, Bool.and_eq_true, decide_eq_true_eq, hO, false_and, ne_eq, not_false_eq_true,
      true_and, false_or]
    rw [← exists_evaln_gt_one_iff_dom O c₂ n]
    exact exists_congr fun k => and_congr_right fun hk => by rw [hget k hk, ite_eq_right hO]

/-- Search predicate for decoding a countable stack of witnesses encoded via `Nat.pair`. -/
private def unstackPred (c : Code) (q : ℕ × ℕ × List ℕ) : Bool :=
  let k := q.2.1.unpair.1
  let s := q.2.1.unpair.2.unpair.1
  ((List.range s).all fun z => decide (unstackRightAddr k z < q.2.2.length)) &&
    (Code.evaln (fun z => ((List.range s).map fun j => q.2.2.getD (unstackRightAddr k j) 0)[z]?)
      s c (Nat.pair q.1 k)).isSome

private theorem primrec_unstackPred (c : Code) : Primrec (unstackPred c) := by
  open Primrec in
  let k : ℕ × ℕ × List ℕ → ℕ := fun q => q.2.1.unpair.1
  let s : ℕ × ℕ × List ℕ → ℕ := fun q => q.2.1.unpair.2.unpair.1
  have hk : Primrec k := fst.comp (unpair.comp (fst.comp snd))
  have hs : Primrec s := fst.comp (unpair.comp (snd.comp (unpair.comp (fst.comp snd))))
  have hL : Primrec (fun q : ℕ × ℕ × List ℕ => q.2.2) := snd.comp snd
  have hall : Primrec fun q : ℕ × ℕ × List ℕ =>
      (List.range (s q)).all fun z => decide (unstackRightAddr (k q) z < q.2.2.length) :=
    list_all (list_range.comp hs)
      ((nat_lt.comp (primrec₂_unstackRightAddr.comp (hk.comp fst) snd)
        (list_length.comp (hL.comp fst))).decide).to₂
  have htape : Primrec fun q : ℕ × ℕ × List ℕ =>
      (List.range (s q)).map fun j => q.2.2.getD (unstackRightAddr (k q) j) 0 :=
    list_map (list_range.comp hs)
      (((list_getD 0).comp (hL.comp fst)
        (primrec₂_unstackRightAddr.comp (hk.comp fst) snd))).to₂
  have hev : Primrec fun q : ℕ × ℕ × List ℕ =>
      (Code.evaln (fun z => ((List.range (s q)).map fun j =>
        q.2.2.getD (unstackRightAddr (k q) j) 0)[z]?) (s q) c (Nat.pair q.1 (k q))).isSome :=
    option_isSome.comp (Code.primrec_evaln_list.comp
      (htape.pair (hs.pair ((const c).pair (Primrec₂.natPair.comp fst hk)))))
  exact Primrec.and.comp hall hev

/-- A program halting on `join y x` iff for some `k`, `c` halts on `Nat.pair n k` against
`join y (fun i => x (Nat.pair k i))`. -/
private theorem exists_code_unstack (c : Code) :
    ∃ d : Code, ∀ (y x : ℕ → ℕ) (n : ℕ),
      (Code.eval (join y x : ℕ →. ℕ) d n).Dom ↔
        ∃ k, (Code.eval (join y (fun i => x (Nat.pair k i)) : ℕ →. ℕ) c (Nat.pair n k)).Dom := by
  obtain ⟨d, hd⟩ := Code.exists_code_dom_iff_exists_answers (primrec_unstackPred c)
  refine ⟨d, fun y x n => (hd (join y x) n).trans ?_⟩
  constructor
  · rintro ⟨m, hm⟩
    simp only [unstackPred, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq, List.length_map, List.length_range, Option.isSome_iff_exists] at hm
    obtain ⟨hbound, r, hr⟩ := hm
    refine ⟨m.unpair.1, Part.dom_iff_mem.2 ⟨r.output, ?_⟩⟩
    rw [Code.mem_eval_iff_exists_evaln_range_map]
    refine ⟨m.unpair.2.unpair.1, r, ?_, rfl⟩
    refine Code.evaln_eq_some_of_eqOn hr fun z hz => ?_
    have hzs : z < m.unpair.2.unpair.1 := lt_of_lt_of_le hz (Code.evaln_use_le hr)
    have haddr := hbound z hzs
    have hcomp := congrFun (join_comp_unstackRightAddr y x m.unpair.1) z
    simp only [List.getElem?_map, List.getElem?_range hzs, Option.map_some, Option.some_inj,
      List.getD_eq_getElem?_getD, List.getElem?_range haddr, Option.getD_some]
    exact hcomp
  · rintro ⟨k, hk⟩
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 hk
    obtain ⟨s, r, hr, -⟩ := Code.mem_eval_iff_exists_evaln_range_map.1 hv
    let B : ℕ := (Finset.range s).sup fun j => unstackRightAddr k j + 1
    let m : ℕ := Nat.pair k (Nat.pair s B)
    have hB : B ≤ m := (Nat.right_le_pair s B).trans (Nat.right_le_pair k _)
    have hbound : ∀ z < s, unstackRightAddr k z < m := fun z hz =>
      lt_of_lt_of_le (Nat.lt_succ_of_le (le_refl _))
        ((Finset.le_sup (f := fun j => unstackRightAddr k j + 1) (Finset.mem_range.2 hz)).trans hB)
    refine ⟨m, ?_⟩
    simp only [unstackPred, m, Nat.unpair_pair, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq, List.length_map, List.length_range, Option.isSome_iff_exists]
    refine ⟨hbound, r, ?_⟩
    refine Code.evaln_eq_some_of_eqOn hr fun z hz => ?_
    have hzs : z < s := lt_of_lt_of_le hz (Code.evaln_use_le hr)
    have haddr := hbound z hzs
    have hcomp := congrFun (join_comp_unstackRightAddr y x k) z
    have hmap : ((List.range s).map fun j => ((List.range m).map (join y x)).getD
        (unstackRightAddr k j) 0)[z]? = some (join y x (unstackRightAddr k z)) := by
      simp only [List.getElem?_map, List.getElem?_range hzs, Option.map_some,
        List.getD_eq_getElem?_getD, List.getElem?_range haddr, Option.getD_some]
    rw [List.getElem?_map, List.getElem?_range hzs, Option.map_some, hmap, Option.some_inj]
    exact hcomp.symm

/-- Reassociate addresses from `join (join y w) x` to `join y (join w x)`. -/
private def assocWitnessAddr (n : ℕ) : ℕ :=
  if n % 2 = 0 then
    if (n / 2) % 2 = 0 then 2 * (n / 4) else 2 * (2 * (n / 4)) + 1
  else 2 * (2 * (n / 2) + 1) + 1

private theorem join_comp_assocWitnessAddr (y w x : ℕ → ℕ) :
    join y (join w x) ∘ assocWitnessAddr = join (join y w) x := by
  funext n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · have h1 : (2 * (2 * m)) % 2 = 0 := by omega
      have h3 : 2 * (2 * m) / 4 = m := by omega
      simp [assocWitnessAddr, h1, h3]
    · have h1 : (2 * (2 * m + 1)) % 2 = 0 := by omega
      have h3 : 2 * (2 * m + 1) / 4 = m := by omega
      simp [assocWitnessAddr, h1, h3]
  · have h2 : (2 * k + 1) / 2 = k := by omega
    simp [assocWitnessAddr, h2]

private theorem computable_assocWitnessAddr : Computable assocWitnessAddr := by
  open Primrec in
  exact (ite (Primrec.eq.comp (nat_mod.comp .id (const 2)) (const 0))
    (ite (Primrec.eq.comp (nat_mod.comp (nat_div.comp .id (const 2)) (const 2)) (const 0))
      (nat_mul.comp (const 2) (nat_div.comp .id (const 4)))
      (nat_add.comp (nat_mul.comp (const 2)
        (nat_mul.comp (const 2) (nat_div.comp .id (const 4)))) (const 1)))
    (nat_add.comp (nat_mul.comp (const 2)
      (nat_add.comp (nat_mul.comp (const 2) (nat_div.comp .id (const 2))) (const 1)))
      (const 1))).to_comp

/-- A program that diverges on every oracle and input. -/
private def divergeCode : Code :=
  Code.rfind' (Code.comp Code.succ Code.zero)

private theorem not_dom_eval_divergeCode (O : ℕ →. ℕ) (n : ℕ) :
    ¬ (Code.eval O divergeCode n).Dom := by
  intro hdom
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hdom
  rw [divergeCode, ← Nat.pair_unpair n, Code.eval_rfind', Part.mem_map_iff] at hy
  obtain ⟨j, hj, -⟩ := hy
  have hspec := Nat.rfind_spec hj
  simp at hspec

namespace AnalyticalPointset

/-! ### Closure of analytical pointsets under substitution -/

section Substitution

variable {α β : Type*} [Primcodable α] [Primcodable β] {z : ℕ → ℕ}
  {P Q : α × (ℕ → ℕ) → Prop}

/-- `Σ¹₁` pointsets are closed under computable substitution in the discrete coordinate. -/
theorem IsSigma11.preimage_fst (hP : IsSigma11 P) {f : β → α} (hf : Computable f) :
    IsSigma11 fun q : β × (ℕ → ℕ) => P (f q.1, q.2) := by
  obtain ⟨c, hc⟩ := isSigma11_iff.1 hP
  obtain ⟨cf, hcf⟩ := exists_code_encode_comp hf
  refine isSigma11_iff.2 ⟨Code.comp c cf, fun b y => (hc (f b) y).trans (exists_congr fun x => ?_)⟩
  rw [Code.eval_comp, hcf _ b, PFun.some_bind]

/-- `Π¹₁` pointsets are closed under computable substitution in the discrete coordinate. -/
theorem IsPi11.preimage_fst (hP : IsPi11 P) {f : β → α} (hf : Computable f) :
    IsPi11 fun q : β × (ℕ → ℕ) => P (f q.1, q.2) :=
  isPi11_iff.2 (IsSigma11.preimage_fst (isPi11_iff.1 hP) hf)

/-- `Δ¹₁` pointsets are closed under computable substitution in the discrete coordinate. -/
theorem IsDelta11.preimage_fst (hP : IsDelta11 P) {f : β → α} (hf : Computable f) :
    IsDelta11 fun q : β × (ℕ → ℕ) => P (f q.1, q.2) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hP).1.preimage_fst hf, (isDelta11_iff.1 hP).2.preimage_fst hf⟩

/-- `Σ¹₁` pointsets are closed under Type-2 computable substitution in the Baire coordinate. -/
theorem IsSigma11.preimage_snd (hP : IsSigma11 P) {F : (ℕ → ℕ) → ℕ → ℕ} (hF : Type2Computable F) :
    IsSigma11 fun q : α × (ℕ → ℕ) => P (q.1, F q.2) := by
  obtain ⟨c, hc⟩ := isSigma11_iff.1 hP
  obtain ⟨eF, heF⟩ := type2Computable_iff.1 hF
  obtain ⟨ce, hce⟩ := Code.exists_code_of_computable Primrec.nat_double.to_comp
  obtain ⟨co, hco⟩ := Code.exists_code_of_computable Primrec.nat_double_succ.to_comp
  obtain ⟨J, -, hJ⟩ := Code.exists_parityJoin
  let evenQ : Code := .comp .oracle ce
  let oddQ : Code := .comp .oracle co
  refine isSigma11_iff.2
    ⟨c.subst (J (eF.subst evenQ) oddQ), fun a y => (hc a (F y)).trans (exists_congr fun x => ?_)⟩
  have hq : Code.eval (join y x : ℕ →. ℕ) (J (eF.subst evenQ) oddQ) =
      (join (F y) x : ℕ →. ℕ) := funext fun n => by
    have heven : Code.eval (join y x : ℕ →. ℕ) evenQ = (y : ℕ →. ℕ) := funext fun k => by
      rw [Code.eval_comp_oracle (hce _ k), PFun.coe_val, PFun.coe_val, join_two_mul]
    have h1 : Code.eval (join y x : ℕ →. ℕ) (eF.subst evenQ) (n / 2) = Part.some (F y (n / 2)) := by
      rw [Code.eval_subst, heven, heF y (n / 2)]
    have h2 : Code.eval (join y x : ℕ →. ℕ) oddQ (n / 2) = Part.some (x (n / 2)) := by
      rw [Code.eval_comp_oracle (hco _ (n / 2)), PFun.coe_val, join_two_mul_add_one]
    rw [hJ n h1 h2, PFun.coe_val, join_apply]
  rw [Code.eval_subst, hq]

/-- `Π¹₁` pointsets are closed under Type-2 computable substitution in the Baire coordinate. -/
theorem IsPi11.preimage_snd (hP : IsPi11 P) {F : (ℕ → ℕ) → ℕ → ℕ} (hF : Type2Computable F) :
    IsPi11 fun q : α × (ℕ → ℕ) => P (q.1, F q.2) :=
  isPi11_iff.2 (IsSigma11.preimage_snd (isPi11_iff.1 hP) hF)

/-- `Δ¹₁` pointsets are closed under Type-2 computable substitution in the Baire coordinate. -/
theorem IsDelta11.preimage_snd (hP : IsDelta11 P) {F : (ℕ → ℕ) → ℕ → ℕ} (hF : Type2Computable F) :
    IsDelta11 fun q : α × (ℕ → ℕ) => P (q.1, F q.2) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hP).1.preimage_snd hF, (isDelta11_iff.1 hP).2.preimage_snd hF⟩

/-- `Σ¹₁` pointsets are closed under combined computable and Type-2 computable substitution. -/
theorem IsSigma11.preimage (hP : IsSigma11 P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : Computable f) (hF : Type2Computable F) :
    IsSigma11 fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  (hP.preimage_fst hf).preimage_snd hF

/-- `Π¹₁` pointsets are closed under combined computable and Type-2 computable substitution. -/
theorem IsPi11.preimage (hP : IsPi11 P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : Computable f) (hF : Type2Computable F) :
    IsPi11 fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  (hP.preimage_fst hf).preimage_snd hF

/-- `Δ¹₁` pointsets are closed under combined computable and Type-2 computable substitution. -/
theorem IsDelta11.preimage (hP : IsDelta11 P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : Computable f) (hF : Type2Computable F) :
    IsDelta11 fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hP).1.preimage hf hF, (isDelta11_iff.1 hP).2.preimage hf hF⟩

/-- `Σ¹₁(z)` pointsets are closed under computable substitution in the discrete coordinate. -/
theorem IsSigma11In.preimage_fst (hP : IsSigma11In z P) {f : β → α} (hf : Computable f) :
    IsSigma11In z fun q : β × (ℕ → ℕ) => P (f q.1, q.2) := by
  obtain ⟨R, hR, hPR⟩ := isSigma11In_iff_exists_isSigma11.1 hP
  exact isSigma11In_iff_exists_isSigma11.2
    ⟨_, hR.preimage_fst hf, fun b y => hPR (f b) y⟩

/-- `Π¹₁(z)` pointsets are closed under computable substitution in the discrete coordinate. -/
theorem IsPi11In.preimage_fst (hP : IsPi11In z P) {f : β → α} (hf : Computable f) :
    IsPi11In z fun q : β × (ℕ → ℕ) => P (f q.1, q.2) :=
  isPi11In_iff.2 (IsSigma11In.preimage_fst (isPi11In_iff.1 hP) hf)

/-- `Δ¹₁(z)` pointsets are closed under computable substitution in the discrete coordinate. -/
theorem IsDelta11In.preimage_fst (hP : IsDelta11In z P) {f : β → α} (hf : Computable f) :
    IsDelta11In z fun q : β × (ℕ → ℕ) => P (f q.1, q.2) :=
  isDelta11In_iff.2
    ⟨(isDelta11In_iff.1 hP).1.preimage_fst hf, (isDelta11In_iff.1 hP).2.preimage_fst hf⟩

/-- `Σ¹₁(z)` pointsets are closed under `z`-computable Type-2 substitution in the Baire
coordinate. -/
theorem IsSigma11In.preimage_snd (hP : IsSigma11In z P) {F : (ℕ → ℕ) → ℕ → ℕ}
    (hF : Type2ComputableIn z F) :
    IsSigma11In z fun q : α × (ℕ → ℕ) => P (q.1, F q.2) := by
  obtain ⟨c, hc⟩ := isSigma11In_iff.1 hP
  obtain ⟨eF, heF⟩ := type2ComputableIn_iff.1 hF
  obtain ⟨ce, hce⟩ := Code.exists_code_of_computable Primrec.nat_double.to_comp
  obtain ⟨co, hco⟩ := Code.exists_code_of_computable Primrec.nat_double_succ.to_comp
  obtain ⟨J, -, hJ⟩ := Code.exists_parityJoin
  let evenQ : Code := .comp .oracle ce
  let oddQ : Code := .comp .oracle co
  let leftEvenQ : Code := .comp .oracle (.comp ce ce)
  let G : Code := J (J (leftEvenQ) (eF.subst evenQ)) oddQ
  refine isSigma11In_iff.2 ⟨c.subst G, fun a y => (hc a (F y)).trans (exists_congr fun x => ?_)⟩
  have heven : Code.eval (join (join z y) x : ℕ →. ℕ) evenQ = (join z y : ℕ →. ℕ) :=
    funext fun k => by
    rw [Code.eval_comp_oracle (hce _ k), PFun.coe_val, PFun.coe_val, join_two_mul]
  have hinner : ∀ k, Code.eval (join (join z y) x : ℕ →. ℕ) (J leftEvenQ (eF.subst evenQ)) k =
      Part.some (join z (F y) k) := fun k => by
    have h1 : Code.eval (join (join z y) x : ℕ →. ℕ) leftEvenQ (k / 2) = Part.some (z (k / 2)) := by
      have : Code.eval (join (join z y) x : ℕ →. ℕ) (.comp ce ce) (k / 2) =
          Part.some (2 * (2 * (k / 2))) := by
        rw [Code.eval_comp, hce, PFun.some_bind, hce]
      rw [Code.eval_comp_oracle this, PFun.coe_val, join_two_mul, join_two_mul]
    have h2 : Code.eval (join (join z y) x : ℕ →. ℕ) (eF.subst evenQ) (k / 2) =
        Part.some (F y (k / 2)) := by
      rw [Code.eval_subst, heven, computesIn_iff.1 heF y (k / 2)]
    rw [hJ k h1 h2, join_apply]
  have houter : Code.eval (join (join z y) x : ℕ →. ℕ) G =
      (join (join z (F y)) x : ℕ →. ℕ) := funext fun n => by
    have h2 : Code.eval (join (join z y) x : ℕ →. ℕ) oddQ (n / 2) = Part.some (x (n / 2)) := by
      rw [Code.eval_comp_oracle (hco _ (n / 2)), PFun.coe_val, join_two_mul_add_one]
    rw [hJ n (hinner (n / 2)) h2, PFun.coe_val, ← join_apply]
  rw [Code.eval_subst, houter]

/-- `Π¹₁(z)` pointsets are closed under `z`-computable Type-2 substitution in the Baire
coordinate. -/
theorem IsPi11In.preimage_snd (hP : IsPi11In z P) {F : (ℕ → ℕ) → ℕ → ℕ}
    (hF : Type2ComputableIn z F) :
    IsPi11In z fun q : α × (ℕ → ℕ) => P (q.1, F q.2) :=
  isPi11In_iff.2 (IsSigma11In.preimage_snd (isPi11In_iff.1 hP) hF)

/-- `Δ¹₁(z)` pointsets are closed under `z`-computable Type-2 substitution in the Baire
coordinate. -/
theorem IsDelta11In.preimage_snd (hP : IsDelta11In z P) {F : (ℕ → ℕ) → ℕ → ℕ}
    (hF : Type2ComputableIn z F) :
    IsDelta11In z fun q : α × (ℕ → ℕ) => P (q.1, F q.2) :=
  isDelta11In_iff.2
    ⟨(isDelta11In_iff.1 hP).1.preimage_snd hF, (isDelta11In_iff.1 hP).2.preimage_snd hF⟩

/-- `Σ¹₁(z)` pointsets are closed under combined computable and `z`-computable substitution. -/
theorem IsSigma11In.preimage (hP : IsSigma11In z P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : Computable f) (hF : Type2ComputableIn z F) :
    IsSigma11In z fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  (hP.preimage_fst hf).preimage_snd hF

/-- `Π¹₁(z)` pointsets are closed under combined computable and `z`-computable substitution. -/
theorem IsPi11In.preimage (hP : IsPi11In z P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : Computable f) (hF : Type2ComputableIn z F) :
    IsPi11In z fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  (hP.preimage_fst hf).preimage_snd hF

/-- `Δ¹₁(z)` pointsets are closed under combined computable and `z`-computable substitution. -/
theorem IsDelta11In.preimage (hP : IsDelta11In z P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : Computable f) (hF : Type2ComputableIn z F) :
    IsDelta11In z fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  isDelta11In_iff.2
    ⟨(isDelta11In_iff.1 hP).1.preimage hf hF, (isDelta11In_iff.1 hP).2.preimage hf hF⟩

end Substitution

/-! ### Boolean closure of analytical pointsets -/

section BooleanClosure

variable {α : Type*} [Primcodable α] {z : ℕ → ℕ} {P Q : α × (ℕ → ℕ) → Prop}

/-- The constant-false pointset is `Σ¹₁`. -/
theorem isSigma11_false : IsSigma11 fun _ : α × (ℕ → ℕ) => False :=
  isSigma11_iff.2 ⟨.zero, fun _ _ => by simp⟩

/-- The constant-true pointset is `Σ¹₁`. -/
theorem isSigma11_true : IsSigma11 fun _ : α × (ℕ → ℕ) => True :=
  isSigma11_iff.2 ⟨divergeCode, fun _ _ => by simp [not_dom_eval_divergeCode]⟩

/-- `Σ¹₁` pointsets are closed under finite conjunction. -/
theorem IsSigma11.and (hP : IsSigma11 P) (hQ : IsSigma11 Q) :
    IsSigma11 fun q => P q ∧ Q q := by
  obtain ⟨c₁, hc₁⟩ := isSigma11_iff.1 hP
  obtain ⟨c₂, hc₂⟩ := isSigma11_iff.1 hQ
  obtain ⟨c₁', hc₁'⟩ := exists_code_subst_pullback computable_evenRightAddr c₁
  obtain ⟨c₂', hc₂'⟩ := exists_code_subst_pullback computable_oddRightAddr c₂
  obtain ⟨d, hd⟩ := exists_code_dom_or c₁' c₂'
  refine isSigma11_iff.2 ⟨d, fun a y => ?_⟩
  rw [hc₁ a y, hc₂ a y]
  constructor
  · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    refine ⟨join x₁ x₂, ?_⟩
    rw [hd (join y (join x₁ x₂)), not_or, hc₁', hc₂',
      join_comp_evenRightAddr, join_comp_oddRightAddr]
    have he : (fun k => join x₁ x₂ (2 * k)) = x₁ := funext fun k => join_two_mul x₁ x₂ k
    have ho : (fun k => join x₁ x₂ (2 * k + 1)) = x₂ := funext fun k => join_two_mul_add_one x₁ x₂ k
    rw [he, ho]
    exact ⟨hx₁, hx₂⟩
  · rintro ⟨x, hx⟩
    rw [hd (join y x), not_or, hc₁', hc₂', join_comp_evenRightAddr, join_comp_oddRightAddr] at hx
    exact ⟨⟨fun k => x (2 * k), hx.1⟩, ⟨fun k => x (2 * k + 1), hx.2⟩⟩

/-- `Σ¹₁` pointsets are closed under finite disjunction. -/
theorem IsSigma11.or (hP : IsSigma11 P) (hQ : IsSigma11 Q) :
    IsSigma11 fun q => P q ∨ Q q := by
  obtain ⟨c₁, hc₁⟩ := isSigma11_iff.1 hP
  obtain ⟨c₂, hc₂⟩ := isSigma11_iff.1 hQ
  obtain ⟨c₁', hc₁'⟩ := exists_code_subst_pullback computable_tailRightAddr c₁
  obtain ⟨c₂', hc₂'⟩ := exists_code_subst_pullback computable_tailRightAddr c₂
  obtain ⟨d, hd⟩ := exists_code_dom_select c₁' c₂'
  refine isSigma11_iff.2 ⟨d, fun a y => ?_⟩
  rw [hc₁ a y, hc₂ a y]
  have h1 : (1 : ℕ) = 2 * 0 + 1 := rfl
  constructor
  · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · refine ⟨fun k => match k with | 0 => 0 | k + 1 => x k, ?_⟩
      rw [hd, h1, join_two_mul_add_one, hc₁', join_comp_tailRightAddr]
      simp [hx]
    · refine ⟨fun k => match k with | 0 => 1 | k + 1 => x k, ?_⟩
      rw [hd, h1, join_two_mul_add_one, hc₂', join_comp_tailRightAddr]
      simp [hx]
  · rintro ⟨x, hx⟩
    rw [hd, h1, join_two_mul_add_one, hc₁', hc₂', join_comp_tailRightAddr] at hx
    by_cases h0 : x 0 = 0
    · simp only [h0, true_and, ne_eq, not_true_eq_false, false_and, or_false] at hx
      exact Or.inl ⟨fun k => x (k + 1), hx⟩
    · simp only [h0, false_and, ne_eq, not_false_eq_true, true_and, false_or] at hx
      exact Or.inr ⟨fun k => x (k + 1), hx⟩

/-- `Π¹₁` pointsets are closed under finite conjunction. -/
theorem IsPi11.and (hP : IsPi11 P) (hQ : IsPi11 Q) : IsPi11 fun q => P q ∧ Q q :=
  isPi11_iff.2 ((IsSigma11.or (isPi11_iff.1 hP) (isPi11_iff.1 hQ)).of_eq fun _ => not_and_or.symm)

/-- `Π¹₁` pointsets are closed under finite disjunction. -/
theorem IsPi11.or (hP : IsPi11 P) (hQ : IsPi11 Q) : IsPi11 fun q => P q ∨ Q q :=
  isPi11_iff.2 ((IsSigma11.and (isPi11_iff.1 hP) (isPi11_iff.1 hQ)).of_eq fun _ => not_or.symm)

/-- `Δ¹₁` pointsets are closed under finite conjunction. -/
theorem IsDelta11.and (hP : IsDelta11 P) (hQ : IsDelta11 Q) : IsDelta11 fun q => P q ∧ Q q :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hP).1.and (isDelta11_iff.1 hQ).1,
    (isDelta11_iff.1 hP).2.and (isDelta11_iff.1 hQ).2⟩

/-- `Δ¹₁` pointsets are closed under finite disjunction. -/
theorem IsDelta11.or (hP : IsDelta11 P) (hQ : IsDelta11 Q) : IsDelta11 fun q => P q ∨ Q q :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hP).1.or (isDelta11_iff.1 hQ).1,
    (isDelta11_iff.1 hP).2.or (isDelta11_iff.1 hQ).2⟩

/-- `Σ¹₁(z)` pointsets are closed under finite conjunction. -/
theorem IsSigma11In.and (hP : IsSigma11In z P) (hQ : IsSigma11In z Q) :
    IsSigma11In z fun q => P q ∧ Q q := by
  obtain ⟨P', hP', hPP'⟩ := isSigma11In_iff_exists_isSigma11.1 hP
  obtain ⟨Q', hQ', hQQ'⟩ := isSigma11In_iff_exists_isSigma11.1 hQ
  exact isSigma11In_iff_exists_isSigma11.2
    ⟨fun q => P' q ∧ Q' q, hP'.and hQ', fun a y => and_congr (hPP' a y) (hQQ' a y)⟩

/-- `Σ¹₁(z)` pointsets are closed under finite disjunction. -/
theorem IsSigma11In.or (hP : IsSigma11In z P) (hQ : IsSigma11In z Q) :
    IsSigma11In z fun q => P q ∨ Q q := by
  obtain ⟨P', hP', hPP'⟩ := isSigma11In_iff_exists_isSigma11.1 hP
  obtain ⟨Q', hQ', hQQ'⟩ := isSigma11In_iff_exists_isSigma11.1 hQ
  exact isSigma11In_iff_exists_isSigma11.2
    ⟨fun q => P' q ∨ Q' q, hP'.or hQ', fun a y => or_congr (hPP' a y) (hQQ' a y)⟩

/-- `Π¹₁(z)` pointsets are closed under finite conjunction. -/
theorem IsPi11In.and (hP : IsPi11In z P) (hQ : IsPi11In z Q) :
    IsPi11In z fun q => P q ∧ Q q :=
  isPi11In_iff.2 ((IsSigma11In.or (isPi11In_iff.1 hP) (isPi11In_iff.1 hQ)).of_eq
    fun _ => not_and_or.symm)

/-- `Π¹₁(z)` pointsets are closed under finite disjunction. -/
theorem IsPi11In.or (hP : IsPi11In z P) (hQ : IsPi11In z Q) :
    IsPi11In z fun q => P q ∨ Q q :=
  isPi11In_iff.2 ((IsSigma11In.and (isPi11In_iff.1 hP) (isPi11In_iff.1 hQ)).of_eq
    fun _ => not_or.symm)

/-- `Δ¹₁(z)` pointsets are closed under finite conjunction. -/
theorem IsDelta11In.and (hP : IsDelta11In z P) (hQ : IsDelta11In z Q) :
    IsDelta11In z fun q => P q ∧ Q q :=
  isDelta11In_iff.2 ⟨(isDelta11In_iff.1 hP).1.and (isDelta11In_iff.1 hQ).1,
    (isDelta11In_iff.1 hP).2.and (isDelta11In_iff.1 hQ).2⟩

/-- `Δ¹₁(z)` pointsets are closed under finite disjunction. -/
theorem IsDelta11In.or (hP : IsDelta11In z P) (hQ : IsDelta11In z Q) :
    IsDelta11In z fun q => P q ∨ Q q :=
  isDelta11In_iff.2 ⟨(isDelta11In_iff.1 hP).1.or (isDelta11In_iff.1 hQ).1,
    (isDelta11In_iff.1 hP).2.or (isDelta11In_iff.1 hQ).2⟩

end BooleanClosure

/-! ### Closure under number and Baire-space quantifiers -/

section Quantifiers

variable {α β : Type*} [Primcodable α] [Primcodable β] {z : ℕ → ℕ}

/-- `Σ¹₁` pointsets are closed under existential quantification over `ℕ`. -/
theorem IsSigma11.exists_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsSigma11 P) :
    IsSigma11 fun q : α × (ℕ → ℕ) => ∃ k : ℕ, P ((q.1, k), q.2) := by
  obtain ⟨c, hc⟩ := isSigma11_iff.1 hP
  obtain ⟨c', hc'⟩ := exists_code_subst_pullback computable_tailRightAddr c
  let c'' : Code := Code.comp c' (Code.pair (Code.pair .left .right)
    (.comp .oracle (.comp .succ .zero)))
  refine isSigma11_iff.2 ⟨c'', fun a y => ?_⟩
  have h1 : 0 + 1 = 2 * 0 + 1 := rfl
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨x, hx⟩ := (hc (a, k) y).1 hk
    refine ⟨fun i => match i with | 0 => k | i + 1 => x i, ?_⟩
    dsimp only [c'']
    rw [Code.eval_comp_pair (a := encode a) (b := k)
      (by simp) (by
        rw [Code.eval_comp, Code.eval_comp, Code.eval_zero, PFun.some_bind, Code.eval_succ,
          PFun.some_bind, Code.eval_oracle, PFun.coe_val, h1, join_two_mul_add_one]
        exact Part.mem_some k)]
    rw [hc', join_comp_tailRightAddr]
    simpa [Encodable.encode_prod_val] using hx
  · rintro ⟨x, hx⟩
    refine ⟨x 0, (hc (a, x 0) y).2 ⟨fun i => x (i + 1), ?_⟩⟩
    dsimp only [c''] at hx
    rw [Code.eval_comp_pair (a := encode a) (b := x 0)
      (by simp) (by
        rw [Code.eval_comp, Code.eval_comp, Code.eval_zero, PFun.some_bind, Code.eval_succ,
          PFun.some_bind, Code.eval_oracle, PFun.coe_val, h1, join_two_mul_add_one]
        exact Part.mem_some (x 0))] at hx
    rw [hc', join_comp_tailRightAddr] at hx
    simpa [Encodable.encode_prod_val] using hx

/-- `Σ¹₁` pointsets are closed under universal quantification over `ℕ`. -/
theorem IsSigma11.forall_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsSigma11 P) :
    IsSigma11 fun q : α × (ℕ → ℕ) => ∀ k : ℕ, P ((q.1, k), q.2) := by
  obtain ⟨c, hc⟩ := isSigma11_iff.1 hP
  obtain ⟨d, hd⟩ := exists_code_unstack c
  refine isSigma11_iff.2 ⟨d, fun a y => ?_⟩
  constructor
  · intro hall
    have hchoose : ∀ k,
        ∃ x : ℕ → ℕ, ¬ (Code.eval (join y x : ℕ →. ℕ) c (Nat.pair (encode a) k)).Dom :=
      fun k => by simpa [Encodable.encode_prod_val] using (hc (a, k) y).1 (hall k)
    choose X hX using hchoose
    refine ⟨fun m => X m.unpair.1 m.unpair.2, ?_⟩
    rw [hd y _ (encode a), not_exists]
    intro k
    simpa using hX k
  · rintro ⟨x, hx⟩ k
    rw [hd y x (encode a), not_exists] at hx
    exact (hc (a, k) y).2 ⟨fun i => x (Nat.pair k i), by
      simpa [Encodable.encode_prod_val] using hx k⟩

/-- `Π¹₁` pointsets are closed under existential quantification over `ℕ`. -/
theorem IsPi11.exists_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsPi11 P) :
    IsPi11 fun q : α × (ℕ → ℕ) => ∃ k : ℕ, P ((q.1, k), q.2) :=
  isPi11_iff.2 ((IsSigma11.forall_nat (isPi11_iff.1 hP)).of_eq fun _ => by simp)

/-- `Π¹₁` pointsets are closed under universal quantification over `ℕ`. -/
theorem IsPi11.forall_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsPi11 P) :
    IsPi11 fun q : α × (ℕ → ℕ) => ∀ k : ℕ, P ((q.1, k), q.2) :=
  isPi11_iff.2 ((IsSigma11.exists_nat (isPi11_iff.1 hP)).of_eq fun _ => by simp)

/-- `Δ¹₁` pointsets are closed under existential quantification over `ℕ`. -/
theorem IsDelta11.exists_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsDelta11 P) :
    IsDelta11 fun q : α × (ℕ → ℕ) => ∃ k : ℕ, P ((q.1, k), q.2) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hP).1.exists_nat, (isDelta11_iff.1 hP).2.exists_nat⟩

/-- `Δ¹₁` pointsets are closed under universal quantification over `ℕ`. -/
theorem IsDelta11.forall_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsDelta11 P) :
    IsDelta11 fun q : α × (ℕ → ℕ) => ∀ k : ℕ, P ((q.1, k), q.2) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hP).1.forall_nat, (isDelta11_iff.1 hP).2.forall_nat⟩

/-- `Σ¹₁` pointsets are closed under existential quantification over any `Primcodable` type. -/
theorem IsSigma11.exists_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsSigma11 P) :
    IsSigma11 fun q : α × (ℕ → ℕ) => ∃ b : β, P ((q.1, b), q.2) := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact isSigma11_false.of_eq fun _ => by simp [IsEmpty.exists_iff]
  · obtain ⟨b₀⟩ := hβ
    let f : α × ℕ → α × β := fun p => (p.1, (decode (α := β) p.2).getD b₀)
    have hf : Computable f := Computable.fst.pair
      (Primrec.option_getD.to_comp.comp (Computable.decode.comp Computable.snd)
        (Computable.const b₀))
    refine (IsSigma11.exists_nat (hP.preimage_fst hf)).of_eq fun q => ?_
    constructor
    · rintro ⟨k, hk⟩; exact ⟨(decode (α := β) k).getD b₀, hk⟩
    · rintro ⟨b, hb⟩; exact ⟨encode b, by simpa [f, encodek] using hb⟩

/-- `Σ¹₁` pointsets are closed under universal quantification over any `Primcodable` type. -/
theorem IsSigma11.forall_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsSigma11 P) :
    IsSigma11 fun q : α × (ℕ → ℕ) => ∀ b : β, P ((q.1, b), q.2) := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact isSigma11_true.of_eq fun _ => by simp [IsEmpty.forall_iff]
  · obtain ⟨b₀⟩ := hβ
    let f : α × ℕ → α × β := fun p => (p.1, (decode (α := β) p.2).getD b₀)
    have hf : Computable f := Computable.fst.pair
      (Primrec.option_getD.to_comp.comp (Computable.decode.comp Computable.snd)
        (Computable.const b₀))
    refine (IsSigma11.forall_nat (hP.preimage_fst hf)).of_eq fun q => ?_
    constructor
    · intro h b; simpa [f, encodek] using h (encode b)
    · intro h k; exact h ((decode (α := β) k).getD b₀)

/-- `Π¹₁` pointsets are closed under existential quantification over any `Primcodable` type. -/
theorem IsPi11.exists_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsPi11 P) :
    IsPi11 fun q : α × (ℕ → ℕ) => ∃ b : β, P ((q.1, b), q.2) :=
  isPi11_iff.2 ((IsSigma11.forall_primcodable (isPi11_iff.1 hP)).of_eq fun _ => by simp)

/-- `Π¹₁` pointsets are closed under universal quantification over any `Primcodable` type. -/
theorem IsPi11.forall_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsPi11 P) :
    IsPi11 fun q : α × (ℕ → ℕ) => ∀ b : β, P ((q.1, b), q.2) :=
  isPi11_iff.2 ((IsSigma11.exists_primcodable (isPi11_iff.1 hP)).of_eq fun _ => by simp)

/-- `Δ¹₁` pointsets are closed under existential quantification over any `Primcodable` type. -/
theorem IsDelta11.exists_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsDelta11 P) :
    IsDelta11 fun q : α × (ℕ → ℕ) => ∃ b : β, P ((q.1, b), q.2) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hP).1.exists_primcodable,
    (isDelta11_iff.1 hP).2.exists_primcodable⟩

/-- `Δ¹₁` pointsets are closed under universal quantification over any `Primcodable` type. -/
theorem IsDelta11.forall_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsDelta11 P) :
    IsDelta11 fun q : α × (ℕ → ℕ) => ∀ b : β, P ((q.1, b), q.2) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hP).1.forall_primcodable,
    (isDelta11_iff.1 hP).2.forall_primcodable⟩

/-- `Σ¹₁(z)` pointsets are closed under existential quantification over `ℕ`. -/
theorem IsSigma11In.exists_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsSigma11In z P) :
    IsSigma11In z fun q : α × (ℕ → ℕ) => ∃ k : ℕ, P ((q.1, k), q.2) := by
  obtain ⟨Q, hQ, hPQ⟩ := isSigma11In_iff_exists_isSigma11.1 hP
  exact isSigma11In_iff_exists_isSigma11.2
    ⟨_, hQ.exists_nat, fun a y => exists_congr fun k => hPQ (a, k) y⟩

/-- `Σ¹₁(z)` pointsets are closed under universal quantification over `ℕ`. -/
theorem IsSigma11In.forall_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsSigma11In z P) :
    IsSigma11In z fun q : α × (ℕ → ℕ) => ∀ k : ℕ, P ((q.1, k), q.2) := by
  obtain ⟨Q, hQ, hPQ⟩ := isSigma11In_iff_exists_isSigma11.1 hP
  exact isSigma11In_iff_exists_isSigma11.2
    ⟨_, hQ.forall_nat, fun a y => forall_congr' fun k => hPQ (a, k) y⟩

/-- `Π¹₁(z)` pointsets are closed under existential quantification over `ℕ`. -/
theorem IsPi11In.exists_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsPi11In z P) :
    IsPi11In z fun q : α × (ℕ → ℕ) => ∃ k : ℕ, P ((q.1, k), q.2) :=
  isPi11In_iff.2 ((IsSigma11In.forall_nat (isPi11In_iff.1 hP)).of_eq fun _ => by simp)

/-- `Π¹₁(z)` pointsets are closed under universal quantification over `ℕ`. -/
theorem IsPi11In.forall_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsPi11In z P) :
    IsPi11In z fun q : α × (ℕ → ℕ) => ∀ k : ℕ, P ((q.1, k), q.2) :=
  isPi11In_iff.2 ((IsSigma11In.exists_nat (isPi11In_iff.1 hP)).of_eq fun _ => by simp)

/-- `Δ¹₁(z)` pointsets are closed under existential quantification over `ℕ`. -/
theorem IsDelta11In.exists_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsDelta11In z P) :
    IsDelta11In z fun q : α × (ℕ → ℕ) => ∃ k : ℕ, P ((q.1, k), q.2) :=
  isDelta11In_iff.2 ⟨(isDelta11In_iff.1 hP).1.exists_nat, (isDelta11In_iff.1 hP).2.exists_nat⟩

/-- `Δ¹₁(z)` pointsets are closed under universal quantification over `ℕ`. -/
theorem IsDelta11In.forall_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsDelta11In z P) :
    IsDelta11In z fun q : α × (ℕ → ℕ) => ∀ k : ℕ, P ((q.1, k), q.2) :=
  isDelta11In_iff.2 ⟨(isDelta11In_iff.1 hP).1.forall_nat, (isDelta11In_iff.1 hP).2.forall_nat⟩

/-- `Σ¹₁` pointsets are closed under existential quantification over Baire space. -/
theorem IsSigma11.exists_baire {P : α × (ℕ → ℕ) → Prop} (hP : IsSigma11 P) :
    IsSigma11 fun q : α × (ℕ → ℕ) => ∃ w : ℕ → ℕ, P (q.1, join q.2 w) := by
  obtain ⟨c, hc⟩ := isSigma11_iff.1 hP
  obtain ⟨c', hc'⟩ := exists_code_subst_pullback computable_assocWitnessAddr c
  refine isSigma11_iff.2 ⟨c', fun a y => ?_⟩
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨x, hx⟩ := (hc a (join y w)).1 hw
    exact ⟨join w x, by rw [hc', join_comp_assocWitnessAddr]; exact hx⟩
  · rintro ⟨v, hv⟩
    refine ⟨fun k => v (2 * k), (hc a _).2 ⟨fun k => v (2 * k + 1), ?_⟩⟩
    have heq : join (fun k => v (2 * k)) (fun k => v (2 * k + 1)) = v := funext fun n => by
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp
    rw [← join_comp_assocWitnessAddr y (fun k => v (2 * k)) (fun k => v (2 * k + 1)), heq]
    rwa [hc'] at hv

/-- `Π¹₁` pointsets are closed under universal quantification over Baire space. -/
theorem IsPi11.forall_baire {P : α × (ℕ → ℕ) → Prop} (hP : IsPi11 P) :
    IsPi11 fun q : α × (ℕ → ℕ) => ∀ w : ℕ → ℕ, P (q.1, join q.2 w) :=
  isPi11_iff.2 ((IsSigma11.exists_baire (isPi11_iff.1 hP)).of_eq fun _ => by simp)

/-- Projecting a `Σ¹₁` pointset along Baire space yields a discrete `Σ¹₁` predicate. -/
theorem IsSigma11.exists_baire_fst {P : α × (ℕ → ℕ) → Prop} (hP : IsSigma11 P) :
    TauCeti.IsSigma11 fun a : α => ∃ y : ℕ → ℕ, P (a, y) := by
  obtain ⟨c, hc⟩ := isSigma11_iff.1 hP
  refine TauCeti.isSigma11_iff.2 ⟨c, fun a => ?_⟩
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := (hc a y).1 hy
    exact ⟨join y x, hx⟩
  · rintro ⟨v, hv⟩
    refine ⟨fun k => v (2 * k), (hc a _).2 ⟨fun k => v (2 * k + 1), ?_⟩⟩
    have heq : join (fun k => v (2 * k)) (fun k => v (2 * k + 1)) = v := funext fun n => by
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp
    rwa [heq]

/-- Universal quantification of a `Π¹₁` pointset along Baire space yields a discrete `Π¹₁`
predicate. -/
theorem IsPi11.forall_baire_fst {P : α × (ℕ → ℕ) → Prop} (hP : IsPi11 P) :
    TauCeti.IsPi11 fun a : α => ∀ y : ℕ → ℕ, P (a, y) :=
  TauCeti.isPi11_iff.2 ((IsSigma11.exists_baire_fst (isPi11_iff.1 hP)).of_eq fun _ => by simp)

/-- `Σ¹₁(z)` pointsets are closed under existential quantification over Baire space. -/
theorem IsSigma11In.exists_baire {P : α × (ℕ → ℕ) → Prop} (hP : IsSigma11In z P) :
    IsSigma11In z fun q : α × (ℕ → ℕ) => ∃ w : ℕ → ℕ, P (q.1, join q.2 w) := by
  rw [isSigma11In_iff_join_right] at hP ⊢
  obtain ⟨c, hc⟩ := hP
  let f : ℕ → ℕ := fun n => if n % 2 = 0 then n else 2 * assocWitnessAddr (n / 2) + 1
  have hf : Computable f := by
    have hpred : Computable fun n : ℕ => decide (n % 2 = 0) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 0)).decide.to_comp
    have hodd : Computable fun n : ℕ => 2 * assocWitnessAddr (n / 2) + 1 :=
      Computable.succ.comp (Primrec.nat_mul.to_comp.comp (.const 2)
        (computable_assocWitnessAddr.comp (Primrec.nat_div.to_comp.comp .id (.const 2))))
    exact (Computable.cond hpred .id hodd).of_eq fun n => by
      by_cases h : n % 2 = 0 <;> simp [f, h]
  obtain ⟨c', hc'⟩ := exists_code_subst_pullback hf c
  refine ⟨c', fun a y => ?_⟩
  have hcomp : ∀ w x, join z (join y (join w x)) ∘ f = join z (join (join y w) x) :=
    fun w x => funext fun n => by
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
      · simp [f]
      · have hdiv : (2 * k + 1) / 2 = k := by omega
        have hfval : f (2 * k + 1) = 2 * assocWitnessAddr k + 1 := by simp [f, hdiv]
        have ha := congrFun (join_comp_assocWitnessAddr y w x) k
        rw [Function.comp_apply, hfval, join_two_mul_add_one, join_two_mul_add_one]
        exact ha
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨x, hx⟩ := (hc a (join y w)).1 hw
    exact ⟨join w x, by rw [hc', hcomp]; exact hx⟩
  · rintro ⟨v, hv⟩
    refine ⟨fun k => v (2 * k), (hc a _).2 ⟨fun k => v (2 * k + 1), ?_⟩⟩
    have heq : join (fun k => v (2 * k)) (fun k => v (2 * k + 1)) = v := funext fun n => by
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp
    rw [← hcomp, heq]
    rwa [hc'] at hv

/-- `Π¹₁(z)` pointsets are closed under universal quantification over Baire space. -/
theorem IsPi11In.forall_baire {P : α × (ℕ → ℕ) → Prop} (hP : IsPi11In z P) :
    IsPi11In z fun q : α × (ℕ → ℕ) => ∀ w : ℕ → ℕ, P (q.1, join q.2 w) :=
  isPi11In_iff.2 ((IsSigma11In.exists_baire (isPi11In_iff.1 hP)).of_eq fun _ => by simp)

/-- Projecting a `Σ¹₁(z)` pointset along Baire space yields a discrete `Σ¹₁(z)` predicate. -/
theorem IsSigma11In.exists_baire_fst {P : α × (ℕ → ℕ) → Prop} (hP : IsSigma11In z P) :
    TauCeti.IsSigma11In z fun a : α => ∃ y : ℕ → ℕ, P (a, y) := by
  obtain ⟨c, hc⟩ := isSigma11In_iff_join_right.1 hP
  refine TauCeti.isSigma11In_iff.2 ⟨c, fun a => ?_⟩
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := (hc a y).1 hy
    exact ⟨join y x, hx⟩
  · rintro ⟨v, hv⟩
    refine ⟨fun k => v (2 * k), (hc a _).2 ⟨fun k => v (2 * k + 1), ?_⟩⟩
    have heq : join (fun k => v (2 * k)) (fun k => v (2 * k + 1)) = v := funext fun n => by
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp
    rwa [heq]

/-- Universal quantification of a `Π¹₁(z)` pointset along Baire space yields a discrete `Π¹₁(z)`
predicate. -/
theorem IsPi11In.forall_baire_fst {P : α × (ℕ → ℕ) → Prop} (hP : IsPi11In z P) :
    TauCeti.IsPi11In z fun a : α => ∀ y : ℕ → ℕ, P (a, y) :=
  TauCeti.isPi11In_iff.2 ((IsSigma11In.exists_baire_fst (isPi11In_iff.1 hP)).of_eq fun _ => by simp)

end Quantifiers

end AnalyticalPointset

end TauCeti
