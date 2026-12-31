/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Pointclass.Arithmetical.Basic
public import TauCeti.Computability.SingleOracle.Evaln
public import TauCeti.SetTheory.Descriptive.WellFoundedTree
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Computability.SingleOracle.Staged.Search
import TauCeti.Computability.TypeTwo.Join.Basic

/-!
# Halting trees and prefix characterizations of level-one pointsets

This file defines the canonical halting tree `TauCeti.ArithmeticalPointset.haltingTree c n` of an
oracle program `c` on input `n`, proves its uniform computability and body characterization, and
derives the computable-prefix and descriptive-tree characterizations of `Σ⁰₁` and `Π⁰₁` pointsets:

* `TauCeti.ArithmeticalPointset.haltingTree`: finite sequences `l` on which `c` does not halt
  within fuel `l.length` against `fun z => l[z]?`.
* `TauCeti.ArithmeticalPointset.computablePred_mem_haltingTree`: uniform computability of
  membership in `(c, n, l)`.
* `TauCeti.ArithmeticalPointset.mem_body_haltingTree_iff`: `x` lies in the body of
  `haltingTree c n` iff `Code.eval (x : ℕ →. ℕ) c n` diverges.
* `TauCeti.ArithmeticalPointset.isPi_one_iff_exists_computable_tree`,
  `TauCeti.ArithmeticalPointset.isPi_one_iff_exists_computablePred`,
  `TauCeti.ArithmeticalPointset.isSigma_one_iff_exists_computablePred`, and
  `TauCeti.ArithmeticalPointset.isPi_one_prod_iff_exists_computable_tree`.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd edition, AMS, 2009, Chapter 3C.
-/

public section

open Encodable TauCeti.Oracle.Single TauCeti.TypeTwo

namespace TauCeti.ArithmeticalPointset

/-! ### Canonical halting trees -/

/-- The **halting tree** of an oracle program `c` on input `n`: the finite oracle strings `l`
against which `c` fails to halt on `n` within fuel `l.length`. -/
def haltingTree (c : Code) (n : ℕ) : Descriptive.tree ℕ :=
  ⟨{l | Code.evaln (fun z => l[z]?) l.length c n = none},
    fun _ _ => Code.evaln_eq_none_of_prefix (List.prefix_append _ _)⟩

/-- Membership in `haltingTree c n`. -/
@[simp]
theorem mem_haltingTree {c : Code} {n : ℕ} {l : List ℕ} :
    l ∈ haltingTree c n ↔ Code.evaln (fun z => l[z]?) l.length c n = none :=
  Iff.rfl

/-- Membership in `haltingTree` is uniformly computable in `(c, n, l)`. -/
theorem computablePred_mem_haltingTree :
    ComputablePred (fun p : (Code × ℕ) × List ℕ => p.2 ∈ haltingTree p.1.1 p.1.2) := by
  have hcomp : Computable fun p : (Code × ℕ) × List ℕ =>
      !(Code.evaln (fun z => p.2[z]?) p.2.length p.1.1 p.1.2).isSome :=
    (Primrec.not.comp <| Primrec.option_isSome.comp <| Code.primrec_evaln_list.comp <|
      Primrec.snd.pair <| (Primrec.list_length.comp Primrec.snd).pair <|
        (Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.fst)).to_comp
  exact ComputablePred.computable_iff.2 ⟨_, hcomp, funext fun p => propext <| by
    simp only [Bool.not_eq_true', Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
      mem_haltingTree]⟩

/-- The body of `haltingTree c n` is the non-halting set of `c` on input `n`. -/
theorem mem_body_haltingTree_iff {c : Code} {n : ℕ} {x : ℕ → ℕ} :
    x ∈ Descriptive.Tree.body (haltingTree c n) ↔ ¬ (Code.eval (x : ℕ →. ℕ) c n).Dom := by
  rw [Descriptive.Tree.mem_body, Code.dom_eval_iff_exists_evaln_range_map]
  simp [Descriptive.Tree.initialSegment_eq_range_map, Option.isSome_iff_ne_none]

/-! ### Prefix and tree characterizations of level-one pointsets -/

variable {α : Type*} [Primcodable α] {P : α × (ℕ → ℕ) → Prop}

private theorem isPi_one_of_exists_computablePred
    (h : ∃ R : α × List ℕ → Prop, ComputablePred R ∧
      ∀ a x, P (a, x) ↔ ∀ k, R (a, Descriptive.Tree.initialSegment x k)) : IsPi 1 P := by
  obtain ⟨R, hR, heq⟩ := h
  obtain ⟨b, hb, hbeq⟩ := ComputablePred.computable_iff.1 hR
  obtain ⟨t, ht⟩ := Code.exists_code_answers_apply (g := fun q : ℕ × ℕ × List ℕ => encode q.2.2)
    (Primrec.encode.comp (Primrec.snd.comp Primrec.snd))
  have hpref : TypeTwo.UniformComputable
      (fun q : (α × ℕ) × (ℕ → ℕ) => Descriptive.Tree.initialSegment q.2 q.1.2) :=
    uniformComputable_iff.2 ⟨Code.comp t (Code.pair Code.zero Code.right), fun p x => by
      have h2 : p.2 ∈ Code.eval (x : ℕ →. ℕ) Code.right (encode p) := by
        rw [encode_prod_val, encode_nat, Code.eval_right, Nat.unpair_pair]
        exact Part.mem_some _
      rw [Code.eval_comp_pair (Code.eval_zero (encode p) ▸ Part.mem_some _) h2, ht x 0 p.2,
        Descriptive.Tree.initialSegment_eq_range_map]⟩
  have hpair : TypeTwo.UniformComputable
      (fun q : (α × ℕ) × (ℕ → ℕ) => (q.1.1, Descriptive.Tree.initialSegment q.2 q.1.2)) :=
    (UniformComputable.of_computable Computable.fst).pair hpref
  refine isPi_succ_iff.2 ⟨fun q => R (q.1.1, Descriptive.Tree.initialSegment q.2 q.1.2),
    ?_, fun p => heq p.1 p.2⟩
  exact isSigma_zero_iff.2 ⟨fun q => b (q.1.1, Descriptive.Tree.initialSegment q.2 q.1.2),
    hpair.comp_computable hb, fun q => by dsimp only; rw [congrFun hbeq _]⟩

private theorem exists_computable_tree_of_isPi_one (h : IsPi 1 P) :
    ∃ T : α → Descriptive.tree ℕ,
      ComputablePred (fun p : α × List ℕ => p.2 ∈ T p.1) ∧
      ∀ (a : α) (x : ℕ → ℕ), P (a, x) ↔ x ∈ Descriptive.Tree.body (T a) := by
  obtain ⟨c, hc⟩ := isPi_one_iff_exists_code.1 h
  refine ⟨fun a => haltingTree c (encode a), ?_, fun a x => ?_⟩
  · have hmap : Computable (fun p : α × List ℕ => ((c, encode p.1), p.2)) :=
      ((Computable.const c).pair (Computable.encode.comp Computable.fst)).pair Computable.snd
    obtain ⟨b, hb, hbeq⟩ := ComputablePred.computable_iff.1 computablePred_mem_haltingTree
    exact ComputablePred.computable_iff.2 ⟨fun p => b ((c, encode p.1), p.2), hb.comp hmap,
      funext fun p => congrFun hbeq ((c, encode p.1), p.2)⟩
  · rw [hc a x, mem_body_haltingTree_iff]

/-- A pointset is `Π⁰₁` if and only if its sections are the bodies of a computable family of
descriptive trees on `ℕ`. -/
theorem isPi_one_iff_exists_computable_tree : IsPi 1 P ↔
    ∃ T : α → Descriptive.tree ℕ,
      ComputablePred (fun p : α × List ℕ => p.2 ∈ T p.1) ∧
      ∀ (a : α) (x : ℕ → ℕ), P (a, x) ↔ x ∈ Descriptive.Tree.body (T a) :=
  ⟨exists_computable_tree_of_isPi_one, fun ⟨T, hT, heq⟩ =>
    isPi_one_of_exists_computablePred ⟨fun p => p.2 ∈ T p.1, hT,
      fun a x => (heq a x).trans Descriptive.Tree.mem_body⟩⟩

/-- A pointset is `Π⁰₁` if and only if it holds along all finite initial segments of the real for
some computable predicate on finite sequences. -/
theorem isPi_one_iff_exists_computablePred : IsPi 1 P ↔
    ∃ R : α × List ℕ → Prop, ComputablePred R ∧
      ∀ (a : α) (x : ℕ → ℕ), P (a, x) ↔ ∀ k, R (a, Descriptive.Tree.initialSegment x k) :=
  ⟨fun h => let ⟨T, hT, heq⟩ := exists_computable_tree_of_isPi_one h
    ⟨fun p => p.2 ∈ T p.1, hT, fun a x => (heq a x).trans Descriptive.Tree.mem_body⟩,
    isPi_one_of_exists_computablePred⟩

/-- A pointset is `Σ⁰₁` if and only if some finite initial segment of the real satisfies a
computable predicate. -/
theorem isSigma_one_iff_exists_computablePred : IsSigma 1 P ↔
    ∃ R : α × List ℕ → Prop, ComputablePred R ∧
      ∀ (a : α) (x : ℕ → ℕ), P (a, x) ↔ ∃ k, R (a, Descriptive.Tree.initialSegment x k) := by
  rw [← isPi_not_iff, isPi_one_iff_exists_computablePred]
  constructor
  · rintro ⟨R, hR, heq⟩
    exact ⟨fun p => ¬ R p, hR.not, fun a x => by simpa using (heq a x).not⟩
  · rintro ⟨R, hR, heq⟩
    exact ⟨fun p => ¬ R p, hR.not, fun a x => by simp [heq a x]⟩

/-- Pair form of the tree characterization: coding two reals `(x, y)` via `Nat.pair`, a `Π⁰₁`
pointset consists of the pairs whose coordinatewise pairing lies in the body of a computable
family of descriptive trees on `ℕ`. -/
theorem isPi_one_prod_iff_exists_computable_tree {R : α × (ℕ → ℕ) × (ℕ → ℕ) → Prop} :
    IsPi 1 (fun q : α × (ℕ → ℕ) => R (q.1, fun i => q.2 (2 * i), fun i => q.2 (2 * i + 1))) ↔
      ∃ T : α → Descriptive.tree ℕ,
        ComputablePred (fun p : α × List ℕ => p.2 ∈ T p.1) ∧
        ∀ (a : α) (x y : ℕ → ℕ),
          R (a, x, y) ↔ (fun i => Nat.pair (x i) (y i)) ∈ Descriptive.Tree.body (T a) := by
  have heq : IsPi 1 (fun q : α × (ℕ → ℕ) =>
        R (q.1, fun i => q.2 (2 * i), fun i => q.2 (2 * i + 1))) ↔
      IsPi 1 (fun q : α × (ℕ → ℕ) => R (q.1, fun i => (q.2 i).unpair.1,
        fun i => (q.2 i).unpair.2)) := by
    constructor
    · intro h
      exact (h.preimage_snd type2Computable_join_unpair).of_eq fun q => by
        simp [join_two_mul, join_two_mul_add_one]
    · intro h
      exact (h.preimage_snd type2Computable_pair_even_odd).of_eq fun q => by
        simp
  rw [heq, isPi_one_iff_exists_computable_tree]
  refine exists_congr fun T => and_congr_right fun _ => ?_
  constructor
  · intro h a x y
    simpa using h a (fun i => Nat.pair (x i) (y i))
  · intro h a w
    simpa using h a (fun i => (w i).unpair.1) (fun i => (w i).unpair.2)

end TauCeti.ArithmeticalPointset
