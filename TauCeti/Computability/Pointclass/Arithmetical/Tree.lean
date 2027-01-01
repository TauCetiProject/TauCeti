/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Pointclass.Arithmetical.Basic
public import TauCeti.SetTheory.Descriptive.WellFoundedTree
import TauCeti.Computability.SingleOracle.HaltingTree.Basic

/-!
# Prefix and tree characterizations of level-one pointsets

Using the canonical halting tree `TauCeti.Oracle.Single.Code.haltingTree`, this file proves the
computable-prefix and descriptive-tree characterizations of `Σ⁰₁` and `Π⁰₁` pointsets:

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

/-! ### Prefix and tree characterizations of level-one pointsets -/

variable {α : Type*} [Primcodable α] {P : α × (ℕ → ℕ) → Prop}

private theorem isPi_one_of_exists_computablePred
    (h : ∃ R : α × List ℕ → Prop, ComputablePred R ∧
      ∀ a x, P (a, x) ↔ ∀ k, R (a, Descriptive.Tree.initialSegment x k)) : IsPi 1 P := by
  obtain ⟨R, hR, heq⟩ := h
  obtain ⟨b, hb, hbeq⟩ := ComputablePred.computable_iff.1 hR
  have hpref : TypeTwo.UniformComputable
      (fun q : (α × ℕ) × (ℕ → ℕ) => Descriptive.Tree.initialSegment q.2 q.1.2) :=
    (TypeTwo.UniformComputable.range_map Computable.snd.uniformComputable).of_eq
      fun q => (Descriptive.Tree.initialSegment_eq_range_map q.2 q.1.2).symm
  have hpair : TypeTwo.UniformComputable
      (fun q : (α × ℕ) × (ℕ → ℕ) => (q.1.1, Descriptive.Tree.initialSegment q.2 q.1.2)) :=
    Computable.fst.uniformComputable.pair hpref
  refine ArithmeticalHierarchy.Uniform.isPi_succ_iff.2
    ⟨fun q => R (q.1.1, Descriptive.Tree.initialSegment q.2 q.1.2),
    ?_, fun p => heq p.1 p.2⟩
  exact ArithmeticalHierarchy.Uniform.isSigma_zero_iff.2
    ⟨fun q => b (q.1.1, Descriptive.Tree.initialSegment q.2 q.1.2),
    hb.comp_uniformComputable hpair, fun q => by dsimp only; rw [congrFun hbeq _]⟩

private theorem exists_computable_tree_of_isPi_one (h : IsPi 1 P) :
    ∃ T : α → Descriptive.tree ℕ,
      ComputablePred (fun p : α × List ℕ => p.2 ∈ T p.1) ∧
      ∀ (a : α) (x : ℕ → ℕ), P (a, x) ↔ x ∈ Descriptive.Tree.body (T a) := by
  obtain ⟨c, hc⟩ := isPi_one_iff_exists_code.1 h
  refine ⟨fun a => Code.haltingTree c (encode a), ?_, fun a x => ?_⟩
  · have hmap : Computable (fun p : α × List ℕ => ((c, encode p.1), p.2)) :=
      ((Computable.const c).pair (Computable.encode.comp Computable.fst)).pair Computable.snd
    exact ComputablePred.computable_of_manyOneReducible
      (ManyOneReducible.mk (fun p : (Code × ℕ) × List ℕ => p.2 ∈ Code.haltingTree p.1.1 p.1.2) hmap)
      Code.computablePred_mem_haltingTree
  · rw [hc a x, Code.mem_body_haltingTree_iff]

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
  rw [IsSigma, ← ArithmeticalHierarchy.Uniform.isPi_not_iff,
    ← IsPi, isPi_one_iff_exists_computablePred]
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
