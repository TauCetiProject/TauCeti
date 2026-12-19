/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Jump.Basic
public import TauCeti.SetTheory.Descriptive.Tree.LeftmostBranch
import Mathlib.Data.Set.Finite.List
import TauCeti.Computability.Hierarchy.Post
import TauCeti.Computability.Primrec.List
import TauCeti.Data.List.Sections

/-!
# Kleene's basis theorem for binary descriptive trees

For any binary descriptive tree `T : Descriptive.tree Bool`, testing whether the residual subtree
`Descriptive.Tree.subAt T σ` is infinite is `Π⁰₁` relative to the encoded node set
`Encodable.encode '' (T : Set (List Bool))` (`Descriptive.Tree.isPi_one_infinite_subAt`).
Consequently, by Post's theorem, the infiniteness test admits a Boolean decider computable in
`(Encodable.encode '' T).jump` (`Descriptive.Tree.exists_computableIn_infinite_subAt_jump`), and
the greedy leftmost sequence `Descriptive.Tree.leftmostBranch T` is computable in
`(Encodable.encode '' T).jump` (`Descriptive.Tree.turingReducible_leftmostBranch_jump`) and hence
in `X.jump` whenever `T` is `X`-computable
(`Descriptive.Tree.turingReducible_leftmostBranch_jump_of_turingReducible`). When `T` is infinite,
`leftmostBranch T` is an infinite branch of `T` (`Descriptive.Tree.isBranch_leftmostBranch`),
yielding Kleene's basis theorem for infinite binary trees.

## Main results

* `Descriptive.Tree.isPi_one_infinite_subAt`: infiniteness of `Descriptive.Tree.subAt T σ` is `Π⁰₁`
  in `Encodable.encode '' (T : Set (List Bool))`.
* `Descriptive.Tree.exists_computableIn_infinite_subAt_jump`: infiniteness of
  `Descriptive.Tree.subAt T σ` admits a Boolean decider computable in
  `(Encodable.encode '' (T : Set (List Bool))).jump`.
* `Descriptive.Tree.computableIn_leftmostPrefix_jump` and
  `Descriptive.Tree.computableIn_leftmostBranch_jump`: the greedy leftmost sequence
  `Descriptive.Tree.leftmostPrefix T` and `Descriptive.Tree.leftmostBranch T` are computable in
  `(Encodable.encode '' (T : Set (List Bool))).jump`.
* `Descriptive.Tree.turingReducible_leftmostBranch_jump`: the coded greedy leftmost sequence
  `{n | Descriptive.Tree.leftmostBranch T n = true}` reduces to `(Encodable.encode '' T).jump`.
* `Descriptive.Tree.turingReducible_leftmostBranch_jump_of_turingReducible`: **Kleene's basis
  theorem**: if `Encodable.encode '' (T : Set (List Bool))` reduces to `X`, then the coded greedy
  leftmost sequence reduces to `X.jump` (and is a coded infinite branch when `T` is infinite).

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §2.8.17.
* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §VIII.2.
-/

public section

open Encodable TauCeti

namespace Descriptive.Tree

/-- Infiniteness of the residual binary tree `subAt T σ` holds iff for every length `n`, some
binary list in `(List.replicate n [false, true]).sections` extends `σ` inside `T`. -/
private theorem infinite_subAt_iff_forall_exists_getD (T : tree Bool) (σ : List Bool) :
    (subAt T σ : Set (List Bool)).Infinite ↔
      ∀ n : ℕ, ∃ k < ((List.replicate n [false, true]).sections).length,
        encode (σ ++ ((List.replicate n [false, true]).sections).getD k []) ∈
          encode '' (T : Set (List Bool)) := by
  have hsec {n : ℕ} {τ : List Bool} :
      τ ∈ (List.replicate n [false, true]).sections ↔ τ.length = n := by
    rw [List.mem_sections_replicate]
    simp
  constructor
  · intro hinf n
    have hnot : ¬(subAt T σ : Set (List Bool)) ⊆ {τ | τ.length < n} :=
      fun hsub => hinf ((List.finite_length_lt Bool n).subset hsub)
    obtain ⟨τ, hτ, hlen⟩ := Set.not_subset.1 hnot
    have htake : τ.take n ∈ subAt T σ :=
      mem_of_prefix (τ.take_prefix n) hτ
    have hlen_take : (τ.take n).length = n :=
      List.length_take_of_le (Nat.le_of_not_lt (by simpa using hlen))
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 (hsec.2 hlen_take)
    refine ⟨k, hk, σ ++ τ.take n, (mem_subAt T σ _).1 htake, ?_⟩
    simp [List.getD_eq_getElem?_getD, hk, hget]
  · intro h
    let τ (n : ℕ) : List Bool :=
      ((List.replicate n [false, true]).sections).getD (h n).choose []
    have hτ_len (n : ℕ) : (τ n).length = n := by
      have hk := (h n).choose_spec.1
      dsimp [τ]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact hsec.1 (List.getElem_mem hk)
    refine Set.infinite_of_injective_forall_mem (f := τ) (fun m n hmn => ?_) fun n => ?_
    · simpa [hτ_len m, hτ_len n] using congrArg List.length hmn
    · exact (mem_subAt T σ _).2
        (encode_injective.mem_set_image.1 (h n).choose_spec.2)

/-- Testing whether the residual subtree `Descriptive.Tree.subAt T σ` is infinite is `Π⁰₁`
relative to `Encodable.encode '' (T : Set (List Bool))`. -/
theorem isPi_one_infinite_subAt (T : tree Bool) :
    ArithmeticalHierarchy.IsPi (encode '' (T : Set (List Bool))) 1 fun σ : List Bool =>
      (subAt T σ : Set (List Bool)).Infinite := by
  let binLists : ℕ → List (List Bool) := fun n => (List.replicate n [false, true]).sections
  have hbin : Primrec binLists :=
    Primrec.list_sections.comp
      (Primrec.list_replicate.comp Primrec.id (Primrec.const [false, true]))
  have hgetD : Primrec₂ fun n k : ℕ => (binLists n).getD k [] :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp (hbin.comp Primrec.fst) Primrec.snd)
      (Primrec.const [])).to₂.of_eq fun n k => List.getD_eq_getElem?_getD
  have hmem : ArithmeticalHierarchy.IsSigma (encode '' (T : Set (List Bool))) 0
      fun p : (List Bool × ℕ) × ℕ =>
        encode (p.1.1 ++ (binLists p.1.2).getD p.2 []) ∈ encode '' (T : Set (List Bool)) := by
    refine (ArithmeticalHierarchy.isSigma_zero_mem_iff_turingReducible.2 .rfl).preimage ?_
    exact (Primrec.encode.comp (Primrec.list_append.comp
      (Primrec.fst.comp Primrec.fst)
      (hgetD.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).computableIn
  have hex : ArithmeticalHierarchy.IsSigma (encode '' (T : Set (List Bool))) 0
      fun p : List Bool × ℕ =>
        ∃ k < (binLists p.2).length,
          encode (p.1 ++ (binLists p.2).getD k []) ∈ encode '' (T : Set (List Bool)) :=
    hmem.exists_lt ((Primrec.list_length.comp (hbin.comp Primrec.snd)).computableIn)
  refine (ArithmeticalHierarchy.isPi_succ_iff.2 ⟨_, hex, ?_⟩).of_eq fun σ =>
    (infinite_subAt_iff_forall_exists_getD T σ).symm
  intro σ
  rfl

/-- Infiniteness of residual subtrees of a binary tree `T` admits a Boolean decider computable in
`(Encodable.encode '' (T : Set (List Bool))).jump`. -/
theorem exists_computableIn_infinite_subAt_jump (T : tree Bool) :
    ∃ dec : List Bool → Bool,
      ComputableIn {(encode '' (T : Set (List Bool))).jump.oracle} dec ∧
        ∀ σ, dec σ = true ↔ (subAt T σ : Set (List Bool)).Infinite :=
  (ArithmeticalHierarchy.isDelta_succ_iff_exists_computableIn (n := 1)).1
    (isPi_one_infinite_subAt T).delta_succ

/-- The greedy leftmost prefix sequence `Descriptive.Tree.leftmostPrefix T` is computable in
`(Encodable.encode '' (T : Set (List Bool))).jump`. -/
theorem computableIn_leftmostPrefix_jump (T : tree Bool) :
    ComputableIn {(encode '' (T : Set (List Bool))).jump.oracle}
      (leftmostPrefix T) := by
  obtain ⟨dec, hdec_comp, hdec⟩ := exists_computableIn_infinite_subAt_jump T
  have hcond : Primrec fun q : Bool × List Bool × List Bool => cond q.1 q.2.1 q.2.2 :=
    Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hstep : ComputableIn₂ {(encode '' (T : Set (List Bool))).jump.oracle}
      (fun (_ : ℕ) (p : ℕ × List Bool) =>
        cond (dec (p.2 ++ [false])) (p.2 ++ [false]) (p.2 ++ [true])) := by
    have hσ : ComputableIn {(encode '' (T : Set (List Bool))).jump.oracle}
        (fun q : ℕ × (ℕ × List Bool) => q.2.2) :=
      ComputableIn.snd.comp ComputableIn.snd
    have hfalse : ComputableIn {(encode '' (T : Set (List Bool))).jump.oracle}
        (fun q : ℕ × (ℕ × List Bool) => q.2.2 ++ [false]) :=
      Primrec.list_append.computableIn.comp (hσ.pair (ComputableIn.const [false]))
    have htrue : ComputableIn {(encode '' (T : Set (List Bool))).jump.oracle}
        (fun q : ℕ × (ℕ × List Bool) => q.2.2 ++ [true]) :=
      Primrec.list_append.computableIn.comp (hσ.pair (ComputableIn.const [true]))
    exact hcond.computableIn.comp ((hdec_comp.comp hfalse).pair (hfalse.pair htrue))
  exact (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const ([] : List Bool))
    hstep).of_eq fun n => congrArg Part.some
      (leftmostPrefix_eq_natRec hdec n).symm

/-- The greedy leftmost sequence `Descriptive.Tree.leftmostBranch T` is computable in
`(Encodable.encode '' (T : Set (List Bool))).jump` (and is the leftmost infinite branch when `T` is
infinite, by `isBranch_leftmostBranch`). -/
theorem computableIn_leftmostBranch_jump (T : tree Bool) :
    ComputableIn {(encode '' (T : Set (List Bool))).jump.oracle}
      (leftmostBranch T) := by
  obtain ⟨dec, hdec_comp, hdec⟩ := exists_computableIn_infinite_subAt_jump T
  have hcomp : ComputableIn {(encode '' (T : Set (List Bool))).jump.oracle}
      (fun n => !dec (leftmostPrefix T n ++ [false])) :=
    Primrec.not.computableIn.comp (hdec_comp.comp
      (Primrec.list_append.computableIn.comp
        ((computableIn_leftmostPrefix_jump T).pair (ComputableIn.const [false]))))
  exact hcomp.of_eq fun n => congrArg Part.some
    (leftmostBranch_eq_not_dec hdec n).symm

/-- The coded greedy leftmost sequence `{n | Descriptive.Tree.leftmostBranch T n = true}` is
Turing reducible to `(Encodable.encode '' (T : Set (List Bool))).jump` (and is a coded infinite
branch when `T` is infinite, by `isBranch_leftmostBranch`). -/
theorem turingReducible_leftmostBranch_jump (T : tree Bool) :
    TuringReducible {n | leftmostBranch T n = true}.oracle
      (encode '' (T : Set (List Bool))).jump.oracle :=
  ArithmeticalHierarchy.isSigma_zero_mem_iff_turingReducible.1
    (ArithmeticalHierarchy.isSigma_zero_iff.2
      ⟨leftmostBranch T, computableIn_leftmostBranch_jump T, fun _ => Iff.rfl⟩)

/-- **Kleene's basis theorem** for binary trees: if `Encodable.encode '' (T : Set (List Bool))` is
Turing reducible to `X`, then `{n | Descriptive.Tree.leftmostBranch T n = true}` is Turing
reducible to `X.jump` [DM, 2.8.17]. When `T` is infinite, `leftmostBranch T` is an infinite branch
of `T` (`isBranch_leftmostBranch`). -/
theorem turingReducible_leftmostBranch_jump_of_turingReducible {T : tree Bool}
    {X : Set ℕ} (hTX : TuringReducible (encode '' (T : Set (List Bool))).oracle X.oracle) :
    TuringReducible {n | leftmostBranch T n = true}.oracle X.jump.oracle :=
  (turingReducible_leftmostBranch_jump T).trans (Set.turingReducible_jump_jump hTX)

end Descriptive.Tree
