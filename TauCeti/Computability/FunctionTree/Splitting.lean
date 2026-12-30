/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.FunctionTree.Basic
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Staged.Search
import TauCeti.Computability.SingleOracle.Universal
import TauCeti.Data.PFun.Basic

/-!
# Splitting subtrees and density

For a binary oracle program `c` and a base oracle `C : Set ℕ`, two binary strings `ρ₀` and `ρ₁`
`c`-*split* relative to `C` (`ESplits C c ρ₀ ρ₁`) when `c` halts on some common input `x` with
distinct outputs against `oracleJoinBits C ρ₀` and `oracleJoinBits C ρ₁` (placing `C` on even
indices and the binary string on odd indices, matching `C ⊕ G`). A binary function tree `S` is a
*splitting tree* for `c` relative to `C` (`IsSplittingTree C c S`) when sibling extensions
`σ ++ [false]` and `σ ++ [true]` converge together and their outputs `c`-split.

This file defines `c`-splitting strings and trees, constructs the `C`-recursive `c`-splitting
subtree `Sp(T, c)` with a primitive recursive index compiler `splitTreeCode`, and proves the
density of splitting and non-splitting subtrees among total `C`-recursive binary function trees.

## Main definitions

* `TauCeti.FunctionTree.oracleJoinBits`: finite binary string interleaving `C` at even indices
  with a binary string at odd indices.
* `TauCeti.FunctionTree.ESplits`: `c`-splitting binary strings relative to `C`.
* `TauCeti.FunctionTree.NoSplits`: no two outputs of a tree `c`-split.
* `TauCeti.FunctionTree.HasSplitAbove`: a node admits two extending outputs that `c`-split.
* `TauCeti.FunctionTree.IsSplittingTree`: `c`-splitting binary function trees.
* `TauCeti.FunctionTree.findSplit`: `C`-recursive search for a `c`-splitting pair above a node.
* `TauCeti.FunctionTree.splitIdx`: input indices of the splitting subtree `Sp(T, c)`.
* `TauCeti.FunctionTree.splitTree`: the `c`-splitting subtree `Sp(T, c)`.
* `TauCeti.FunctionTree.splitTreeCode`: primitive recursive index compiler for `Sp(T, c)`.

## Main results

* `TauCeti.FunctionTree.isSplittingTree_splitTree`,
  `TauCeti.FunctionTree.isFunctionTree_splitTree`,
  `TauCeti.FunctionTree.isTotalTree_splitTree`,
  `TauCeti.FunctionTree.evalTree_splitTreeCode`,
  `TauCeti.FunctionTree.primrec₂_splitTreeCode`: Proposition 9.2.18 of Shore.
* `TauCeti.FunctionTree.exists_total_code_noSplits_or_isSplittingTree`,
  `TauCeti.FunctionTree.exists_total_subtree_noSplits_or_isSplittingTree`: Lemma 9.2.20 of Shore.
* `TauCeti.FunctionTree.isSplittingTree_some_oracle`,
  `TauCeti.FunctionTree.noSplits_some_zero`: sanity checks on the identity tree.

## References

* R. A. Shore, *The Turing Degrees: Global and Local Structure*, draft, 2015, §9.2
  (Definitions 5.2.10 and 9.2.17, Lemma 9.2.20, Proposition 9.2.18, pp. 117–121).
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single

namespace TauCeti.FunctionTree

/-! ### Finite oracle-path join strings -/

/-- The finite binary string of length `2 * w.length` interleaving the characteristic bits of `C`
at even indices with `w` at odd indices, matching the parity join `C.join G` when `G` extends
`w`. -/
noncomputable def oracleJoinBits (C : Set ℕ) (w : List Bool) : List Bool :=
  (List.range (2 * w.length)).map fun z =>
    if z % 2 = 0 then C.indicator 1 (z / 2) == 1 else w.getD (z / 2) false

/-- The length of `oracleJoinBits C w` is `2 * w.length`. -/
@[simp]
theorem length_oracleJoinBits (C : Set ℕ) (w : List Bool) :
    (oracleJoinBits C w).length = 2 * w.length := by
  simp [oracleJoinBits]

/-- Coordinatewise characterization of `oracleJoinBits`. -/
theorem getElem_oracleJoinBits {C : Set ℕ} {w : List Bool} {z : ℕ}
    (hz : z < (oracleJoinBits C w).length) :
    (oracleJoinBits C w)[z] =
      if z % 2 = 0 then C.indicator 1 (z / 2) == 1
      else w[z / 2]'(by rw [length_oracleJoinBits] at hz; omega) := by
  have hw : z / 2 < w.length := by rw [length_oracleJoinBits] at hz; omega
  simp only [oracleJoinBits, List.getElem_map, List.getElem_range]
  split_ifs
  · rfl
  · simp [List.getD, hw]

/-- Even entries of `oracleJoinBits C w` record membership in `C`. -/
@[simp]
theorem getElem_oracleJoinBits_two_mul_eq_true_iff {C : Set ℕ} {w : List Bool} {i : ℕ}
    (hi : 2 * i < (oracleJoinBits C w).length) :
    (oracleJoinBits C w)[2 * i] = true ↔ i ∈ C := by
  rw [getElem_oracleJoinBits hi]
  by_cases hC : i ∈ C <;> simp [hC]

/-- Odd entries of `oracleJoinBits C w` recover the bits of `w`. -/
@[simp]
theorem getElem_oracleJoinBits_two_mul_add_one {C : Set ℕ} {w : List Bool} {i : ℕ}
    (hi : 2 * i + 1 < (oracleJoinBits C w).length) :
    (oracleJoinBits C w)[2 * i + 1] = w[i]'(by rw [length_oracleJoinBits] at hi; omega) := by
  rw [getElem_oracleJoinBits hi]
  have hdiv : (2 * i + 1) / 2 = i := by omega
  simp [hdiv]

/-- If `G` extends `w`, then the parity join `C.join G` extends `oracleJoinBits C w`. -/
theorem extendsBits_join_oracleJoinBits {C G : Set ℕ} {w : List Bool} (hG : G.ExtendsBits w) :
    (C.join G).ExtendsBits (oracleJoinBits C w) := by
  rw [Set.extendsBits_iff_getElem]
  intro z hz
  rw [getElem_oracleJoinBits hz, Set.mem_join]
  split_ifs with h
  · by_cases hC : z / 2 ∈ C <;> simp [h, hC]
  · have hhalf : z / 2 < w.length := by rw [length_oracleJoinBits] at hz; omega
    have hodd : z % 2 = 1 := by omega
    simp [hodd, hG.mem_iff_getElem hhalf]

/-- `oracleJoinBits` preserves prefixes. -/
theorem oracleJoinBits_prefix_oracleJoinBits {C : Set ℕ} {u v : List Bool} (huv : u <+: v) :
    oracleJoinBits C u <+: oracleJoinBits C v := by
  have hv : {z : ℕ | v[z]? = some true}.ExtendsBits v :=
    Set.extendsBits_setOf_getElem?_eq_some_true
  exact (extendsBits_join_oracleJoinBits (hv.of_prefix huv)).prefix_of_length_le
    (extendsBits_join_oracleJoinBits hv) (by simpa using huv.length_le)

/-- `oracleJoinBits C` is computable relative to `{C.oracle}`. -/
theorem computableIn_oracleJoinBits (C : Set ℕ) : ComputableIn {C.oracle} (oracleJoinBits C) := by
  have heven : ComputableIn {C.oracle} fun p : List Bool × ℕ => C.indicator 1 (p.2 / 2) == 1 :=
    (Primrec.beq.comp Primrec.id (Primrec.const 1)).computableIn.comp
      (C.computableIn_indicator.comp
        ((Primrec.nat_div.comp Primrec.id (Primrec.const 2)).computableIn.comp ComputableIn.snd))
  have hodd : ComputableIn {C.oracle} fun p : List Bool × ℕ => p.1.getD (p.2 / 2) false :=
    (Primrec.list_getD false).computableIn.comp
      (ComputableIn.fst.pair
        ((Primrec.nat_div.comp Primrec.id (Primrec.const 2)).computableIn.comp ComputableIn.snd))
  have hguard : ComputableIn {C.oracle} fun p : List Bool × ℕ => p.2 % 2 == 0 :=
    (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)).computableIn.comp ComputableIn.snd
  have hbit : ComputableIn₂ {C.oracle} fun (w : List Bool) (z : ℕ) =>
      if z % 2 = 0 then C.indicator 1 (z / 2) == 1 else w.getD (z / 2) false := by
    refine RecursiveIn.of_eq
      ((Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).computableIn.comp (hguard.pair (heven.pair hodd))) ?_
    intro p
    simp only [Part.some_inj]
    split_ifs with h <;> simp [h]
  have hlen : ComputableIn {C.oracle} fun w : List Bool => 2 * w.length :=
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.list_length).computableIn
  exact hbit.list_range_map.comp (ComputableIn.id.pair hlen)

/-! ### `c`-splitting strings and trees -/

/-- Two binary strings `ρ₀` and `ρ₁` `c`-*split* relative to `C` when `c` halts on some common
input `x` with different outputs against `oracleJoinBits C ρ₀` and `oracleJoinBits C ρ₁`
(Shore, Def. 5.2.10). -/
def ESplits (C : Set ℕ) (c : Code) (ρ₀ ρ₁ : List Bool) : Prop :=
  ∃ x k₀ k₁ d₀ d₁,
    Code.evaln (Code.bitAnswers (oracleJoinBits C ρ₀)) k₀ c x = some d₀ ∧
    Code.evaln (Code.bitAnswers (oracleJoinBits C ρ₁)) k₁ c x = some d₁ ∧
    d₀.output ≠ d₁.output

/-- Unfolding `ESplits`. -/
theorem eSplits_def (C : Set ℕ) (c : Code) (ρ₀ ρ₁ : List Bool) :
    ESplits C c ρ₀ ρ₁ ↔
      ∃ x k₀ k₁ d₀ d₁,
        Code.evaln (Code.bitAnswers (oracleJoinBits C ρ₀)) k₀ c x = some d₀ ∧
        Code.evaln (Code.bitAnswers (oracleJoinBits C ρ₁)) k₁ c x = some d₁ ∧
        d₀.output ≠ d₁.output :=
  Iff.rfl

/-- `ESplits` is symmetric. -/
theorem ESplits.symm {C : Set ℕ} {c : Code} {ρ₀ ρ₁ : List Bool}
    (h : ESplits C c ρ₀ ρ₁) : ESplits C c ρ₁ ρ₀ := by
  obtain ⟨x, k₀, k₁, d₀, d₁, h₀, h₁, hne⟩ := h
  exact ⟨x, k₁, k₀, d₁, d₀, h₁, h₀, hne.symm⟩

/-- Extending either string preserves `c`-splitting. -/
theorem ESplits.mono_prefix {C : Set ℕ} {c : Code} {ρ₀ ρ₁ τ₀ τ₁ : List Bool}
    (h : ESplits C c ρ₀ ρ₁) (h₀ : ρ₀ <+: τ₀) (h₁ : ρ₁ <+: τ₁) :
    ESplits C c τ₀ τ₁ := by
  obtain ⟨x, k₀, k₁, d₀, d₁, hd₀, hd₁, hne⟩ := h
  exact ⟨x, k₀, k₁, d₀, d₁,
    Code.evaln_bitAnswers_of_prefix (oracleJoinBits_prefix_oracleJoinBits h₀) hd₀,
    Code.evaln_bitAnswers_of_prefix (oracleJoinBits_prefix_oracleJoinBits h₁) hd₁, hne⟩

/-- A `c`-splitting witnesses a common fuel bound for both computations. -/
theorem ESplits.exists_same_fuel {C : Set ℕ} {c : Code} {ρ₀ ρ₁ : List Bool}
    (h : ESplits C c ρ₀ ρ₁) :
    ∃ x k d₀ d₁,
      Code.evaln (Code.bitAnswers (oracleJoinBits C ρ₀)) k c x = some d₀ ∧
      Code.evaln (Code.bitAnswers (oracleJoinBits C ρ₁)) k c x = some d₁ ∧
      d₀.output ≠ d₁.output := by
  obtain ⟨x, k₀, k₁, d₀, d₁, hd₀, hd₁, hne⟩ := h
  exact ⟨x, max k₀ k₁, d₀, d₁,
    Code.evaln_mono (le_max_left k₀ k₁) hd₀,
    Code.evaln_mono (le_max_right k₀ k₁) hd₁, hne⟩

/-- Any two `c`-splitting strings are prefix-incomparable. -/
theorem ESplits.incomparable {C : Set ℕ} {c : Code} {ρ₀ ρ₁ : List Bool}
    (h : ESplits C c ρ₀ ρ₁) : IncompRel (· <+: ·) ρ₀ ρ₁ := by
  obtain ⟨x, k₀, k₁, d₀, d₁, hd₀, hd₁, hne⟩ := h
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have hd₀' := Code.evaln_bitAnswers_of_prefix (oracleJoinBits_prefix_oracleJoinBits hp) hd₀
    have heq := Code.evaln_unique hd₀' hd₁
    exact hne (congrArg Code.Halt.output heq)
  · have hd₁' := Code.evaln_bitAnswers_of_prefix (oracleJoinBits_prefix_oracleJoinBits hp) hd₁
    have heq := Code.evaln_unique hd₀ hd₁'
    exact hne (congrArg Code.Halt.output heq)

/-- A tree `T` has **no `c`-splits** relative to `C` when no two outputs of `T` `c`-split. -/
def NoSplits (C : Set ℕ) (c : Code) (T : List Bool →. List Bool) : Prop :=
  ∀ ⦃σ₀ ρ₀ σ₁ ρ₁ : List Bool⦄, ρ₀ ∈ T σ₀ → ρ₁ ∈ T σ₁ → ¬ESplits C c ρ₀ ρ₁

/-- Unfolding `NoSplits`. -/
theorem noSplits_def (C : Set ℕ) (c : Code) (T : List Bool →. List Bool) :
    NoSplits C c T ↔
      ∀ ⦃σ₀ ρ₀ σ₁ ρ₁ : List Bool⦄, ρ₀ ∈ T σ₀ → ρ₁ ∈ T σ₁ → ¬ESplits C c ρ₀ ρ₁ :=
  Iff.rfl

/-- Passing to a subtree preserves `NoSplits`. -/
theorem NoSplits.of_isSubtree {C : Set ℕ} {c : Code} {S T : List Bool →. List Bool}
    (hST : IsSubtree S T) (hT : NoSplits C c T) : NoSplits C c S := by
  intro σ₀ ρ₀ σ₁ ρ₁ h₀ h₁
  obtain ⟨τ₀, hτ₀⟩ := (isSubtree_def S T).1 hST σ₀ ρ₀ h₀
  obtain ⟨τ₁, hτ₁⟩ := (isSubtree_def S T).1 hST σ₁ ρ₁ h₁
  exact hT hτ₀ hτ₁

/-- Node `α` admits a `c`-splitting pair of extensions on `T` relative to `C`. -/
def HasSplitAbove (C : Set ℕ) (c : Code) (T : List Bool →. List Bool) (α : List Bool) : Prop :=
  ∃ τ₀ τ₁ : List Bool, α <+: τ₀ ∧ α <+: τ₁ ∧
    ∃ ρ₀ ∈ T τ₀, ∃ ρ₁ ∈ T τ₁, ESplits C c ρ₀ ρ₁

/-- Unfolding `HasSplitAbove`. -/
theorem hasSplitAbove_def (C : Set ℕ) (c : Code) (T : List Bool →. List Bool) (α : List Bool) :
    HasSplitAbove C c T α ↔
      ∃ τ₀ τ₁ : List Bool, α <+: τ₀ ∧ α <+: τ₁ ∧
        ∃ ρ₀ ∈ T τ₀, ∃ ρ₁ ∈ T τ₁, ESplits C c ρ₀ ρ₁ :=
  Iff.rfl

/-- The full subtree above `α` has no `c`-splits iff `α` has no `c`-split above it. -/
theorem noSplits_fullSubtree_iff (C : Set ℕ) (c : Code) (T : List Bool →. List Bool)
    (α : List Bool) :
    NoSplits C c (fullSubtree T α) ↔ ¬HasSplitAbove C c T α := by
  constructor
  · rintro hno ⟨τ₀, τ₁, ⟨δ₀, rfl⟩, ⟨δ₁, rfl⟩, ρ₀, hρ₀, ρ₁, hρ₁, hsp⟩
    exact hno (by simpa only [fullSubtree_apply] using hρ₀)
      (by simpa only [fullSubtree_apply] using hρ₁) hsp
  · intro hno δ₀ ρ₀ δ₁ ρ₁ hρ₀ hρ₁ hsp
    exact hno ⟨α ++ δ₀, α ++ δ₁, List.prefix_append α δ₀, List.prefix_append α δ₁,
      ρ₀, by simpa only [fullSubtree_apply] using hρ₀,
      ρ₁, by simpa only [fullSubtree_apply] using hρ₁, hsp⟩

/-- A partial tree `S` is **`c`-splitting** relative to `C` when for every `σ`, the two sibling
extensions `σ ++ [false]` and `σ ++ [true]` converge together and their outputs `c`-split
(Shore, Def. 9.2.17). -/
def IsSplittingTree (C : Set ℕ) (c : Code) (S : List Bool →. List Bool) : Prop :=
  ∀ σ : List Bool,
    ((S (σ ++ [false])).Dom ↔ (S (σ ++ [true])).Dom) ∧
      ∀ ⦃ρ₀ ρ₁ : List Bool⦄, ρ₀ ∈ S (σ ++ [false]) → ρ₁ ∈ S (σ ++ [true]) →
        ESplits C c ρ₀ ρ₁

/-- Unfolding `IsSplittingTree`. -/
theorem isSplittingTree_def (C : Set ℕ) (c : Code) (S : List Bool →. List Bool) :
    IsSplittingTree C c S ↔
      ∀ σ : List Bool,
        ((S (σ ++ [false])).Dom ↔ (S (σ ++ [true])).Dom) ∧
          ∀ ⦃ρ₀ ρ₁ : List Bool⦄, ρ₀ ∈ S (σ ++ [false]) → ρ₁ ∈ S (σ ++ [true]) →
            ESplits C c ρ₀ ρ₁ :=
  Iff.rfl

/-- Every `c`-splitting tree is equiconvergent on sibling extensions. -/
theorem IsSplittingTree.equiconvergent {C : Set ℕ} {c : Code} {S : List Bool →. List Bool}
    (hS : IsSplittingTree C c S) (σ : List Bool) :
    (S (σ ++ [false])).Dom ↔ (S (σ ++ [true])).Dom :=
  (hS σ).1

/-- Every full subtree of a `c`-splitting tree is `c`-splitting. -/
theorem IsSplittingTree.fullSubtree {C : Set ℕ} {c : Code} {S : List Bool →. List Bool}
    (hS : IsSplittingTree C c S) (σ₀ : List Bool) :
    IsSplittingTree C c (FunctionTree.fullSubtree S σ₀) := by
  intro σ
  have h := hS (σ₀ ++ σ)
  constructor
  · simpa only [fullSubtree_apply, List.append_assoc] using h.1
  · intro ρ₀ ρ₁ h₀ h₁
    exact h.2 (by simpa only [fullSubtree_apply, List.append_assoc] using h₀)
      (by simpa only [fullSubtree_apply, List.append_assoc] using h₁)

/-! ### The `c`-splitting subtree `Sp(T, c)` (Shore, Prop. 9.2.18) -/

/-- Pure list version of `oracleJoinBits` reading oracle bits from `l : List ℕ`. -/
private def joinBitsList (l : List ℕ) (w : List Bool) : List Bool :=
  (List.range (2 * w.length)).map fun z =>
    if z % 2 = 0 then l.getD (z / 2) 0 == 1 else w.getD (z / 2) false

private theorem primrec₂_joinBitsList : Primrec₂ joinBitsList := by
  have hlen : Primrec fun p : List ℕ × List Bool => 2 * p.2.length :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp Primrec.snd)
  have hdiv : Primrec fun q : (List ℕ × List Bool) × ℕ => q.2 / 2 :=
    Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
  have heven : Primrec fun q : (List ℕ × List Bool) × ℕ => q.1.1.getD (q.2 / 2) 0 == 1 :=
    Primrec.beq.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) hdiv)
      (Primrec.const 1)
  have hodd : Primrec fun q : (List ℕ × List Bool) × ℕ => q.1.2.getD (q.2 / 2) false :=
    (Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst) hdiv
  have hguard : Primrec fun q : (List ℕ × List Bool) × ℕ => q.2 % 2 == 0 :=
    Primrec.beq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)
  have hbit : Primrec₂ fun (p : List ℕ × List Bool) (z : ℕ) =>
      if z % 2 = 0 then p.1.getD (z / 2) 0 == 1 else p.2.getD (z / 2) false :=
    (Primrec.cond hguard heven hodd).to₂.of_eq fun p z => by
      split_ifs with h <;> simp [h]
  exact Primrec.list_map (Primrec.list_range.comp hlen) hbit

private theorem joinBitsList_range_map_indicator {C : Set ℕ} {m : ℕ} {w : List Bool}
    (hw : w.length ≤ m) :
    joinBitsList ((List.range m).map (C.indicator 1)) w = oracleJoinBits C w := by
  refine List.ext_getElem (by simp [joinBitsList, length_oracleJoinBits]) fun z hz₁ hz₂ => ?_
  rw [getElem_oracleJoinBits hz₂]
  have hhalf : z / 2 < m := by
    rw [length_oracleJoinBits] at hz₂
    omega
  simp only [joinBitsList, List.getElem_map, List.getElem_range]
  split_ifs with h
  · simp [List.getD, hhalf]
  · have hlt : z / 2 < w.length := by rw [length_oracleJoinBits] at hz₂; omega
    simp [List.getD, hlt]

/-- Evaluate `t` against oracle prefix `l` with fuel `step` on `α ++ δ` and decode the output
as a binary string of length at most `step`. -/
private def evalTreeStep (l : List ℕ) (step : ℕ) (t : Code) (α δ : List Bool) :
    Option (List Bool) :=
  (Code.evaln (fun z => l[z]?) step t (encode (α ++ δ))).bind fun h =>
    (decode (α := List Bool) h.output).bind fun ρ =>
      if ρ.length ≤ step then some ρ else none

private theorem primrec_evalTreeStep :
    Primrec fun r : List ℕ × ℕ × Code × List Bool × List Bool =>
      evalTreeStep r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 := by
  have hev : Primrec fun r : List ℕ × ℕ × Code × List Bool × List Bool =>
      Code.evaln (fun z => r.1[z]?) r.2.1 r.2.2.1 (encode (r.2.2.2.1 ++ r.2.2.2.2)) :=
    Code.primrec_evaln_list.comp <| Primrec.fst.pair <| (Primrec.fst.comp Primrec.snd).pair <|
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair <|
        Primrec.encode.comp (Primrec.list_append.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hlen : Primrec fun q : (List ℕ × ℕ × Code × List Bool × List Bool) × List Bool =>
      if q.2.length ≤ q.1.2.1 then some q.2 else none :=
    Primrec.ite (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  have hdec : Primrec₂ fun (r : List ℕ × ℕ × Code × List Bool × List Bool) (h : Code.Halt) =>
      (decode (α := List Bool) h.output).bind fun ρ =>
        if ρ.length ≤ r.2.1 then some ρ else none :=
    (Primrec.option_bind
      ((Primrec.decode (α := List Bool)).comp (Code.Halt.primrec_output.comp Primrec.snd))
      (hlen.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂).to₂
  exact Primrec.option_bind hev hdec

/-- Check whether `ρ₀` and `ρ₁` `c`-split at input `x` with fuel `step` against oracle prefix
`l`. -/
private def checkSplitStep (l : List ℕ) (step : ℕ) (c : Code) (x : ℕ)
    (ρ₀ ρ₁ : List Bool) : Bool :=
  match Code.evaln (Code.bitAnswers (joinBitsList l ρ₀)) step c x,
        Code.evaln (Code.bitAnswers (joinBitsList l ρ₁)) step c x with
  | some d₀, some d₁ => decide (d₀.output ≠ d₁.output)
  | _, _ => false

private theorem primrec_checkSplitStep :
    Primrec fun r : List ℕ × ℕ × Code × ℕ × List Bool × List Bool =>
      checkSplitStep r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2 := by
  let R := List ℕ × ℕ × Code × ℕ × List Bool × List Bool
  have hrun {sel : R → List Bool} (hsel : Primrec sel) :
      Primrec fun r : R =>
        Code.evaln (Code.bitAnswers (joinBitsList r.1 (sel r))) r.2.1 r.2.2.1 r.2.2.2.1 :=
    Code.primrec_evaln_bitAnswers.comp <|
      (primrec₂_joinBitsList.comp Primrec.fst hsel).pair <|
        (Primrec.fst.comp Primrec.snd).pair <|
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have h0 := hrun
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have h1 := hrun
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hcmp : Primrec fun p : Option Code.Halt × Option Code.Halt =>
      match p.1, p.2 with
      | some d₀, some d₁ => decide (d₀.output ≠ d₁.output)
      | _, _ => false := by
    have hinner : Primrec₂ fun (p : Option Code.Halt × Option Code.Halt) (d₀ : Code.Halt) =>
        p.2.map fun d₁ => decide (d₀.output ≠ d₁.output) :=
      (Primrec.option_map (Primrec.snd.comp Primrec.fst)
        (Primrec.not.comp (Primrec.beq.comp
          (Code.Halt.primrec_output.comp (Primrec.snd.comp Primrec.fst))
          (Code.Halt.primrec_output.comp Primrec.snd))).to₂).to₂
    refine (Primrec.option_getD.comp (Primrec.option_bind Primrec.fst hinner)
      (Primrec.const false)).of_eq ?_
    rintro ⟨(_ | d₀), (_ | d₁)⟩ <;> simp
  exact hcmp.comp (h0.pair h1)

/-- Inner check of `splitSearchStep`: given `(q, α, w)` and decoded outputs `ρ₀, ρ₁`, test whether
they split. -/
private def splitSearchFinish (q : ℕ × ℕ × List ℕ) (α : List Bool)
    (w : List Bool × List Bool × ℕ) (ρ₀ ρ₁ : List Bool) : Option ℕ :=
  if checkSplitStep q.2.2 q.2.1 (ofNat Code q.1.unpair.1.unpair.2) w.2.2 ρ₀ ρ₁
  then some (encode (α ++ w.1, α ++ w.2.1))
  else none

private theorem primrec_splitSearchFinish :
    Primrec fun r : ((ℕ × ℕ × List ℕ) × List Bool × (List Bool × List Bool × ℕ)) ×
        List Bool × List Bool =>
      splitSearchFinish r.1.1 r.1.2.1 r.1.2.2 r.2.1 r.2.2 := by
  let R := ((ℕ × ℕ × List ℕ) × List Bool × (List Bool × List Bool × ℕ)) × List Bool × List Bool
  have hq : Primrec fun r : R => r.1.1 := Primrec.fst.comp Primrec.fst
  have hα : Primrec fun r : R => r.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hw : Primrec fun r : R => r.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hc : Primrec fun r : R => ofNat Code r.1.1.1.unpair.1.unpair.2 :=
    (Primrec.ofNat Code).comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp
        (Primrec.fst.comp hq)))))
  have hchk : Primrec fun r : R =>
      checkSplitStep r.1.1.2.2 r.1.1.2.1 (ofNat Code r.1.1.1.unpair.1.unpair.2)
        r.1.2.2.2.2 r.2.1 r.2.2 :=
    primrec_checkSplitStep.comp <| (Primrec.snd.comp (Primrec.snd.comp hq)).pair <|
      (Primrec.fst.comp (Primrec.snd.comp hq)).pair <| hc.pair <|
        (Primrec.snd.comp (Primrec.snd.comp hw)).pair Primrec.snd
  exact Primrec.ite (Primrec.eq.comp hchk (Primrec.const true))
    (Primrec.option_some.comp (Primrec.encode.comp <|
      (Primrec.list_append.comp hα (Primrec.fst.comp hw)).pair
      (Primrec.list_append.comp hα (Primrec.fst.comp (Primrec.snd.comp hw)))))
    (Primrec.const none)

/-- Middle step of `splitSearchStep`: run `evalTreeStep` on both extensions and check splitting. -/
private def splitSearchRun (q : ℕ × ℕ × List ℕ) (α : List Bool)
    (w : List Bool × List Bool × ℕ) : Option ℕ :=
  let t := ofNat Code q.1.unpair.1.unpair.1
  (evalTreeStep q.2.2 q.2.1 t α w.1).bind fun ρ₀ =>
    (evalTreeStep q.2.2 q.2.1 t α w.2.1).bind fun ρ₁ =>
      splitSearchFinish q α w ρ₀ ρ₁

private theorem primrec_splitSearchRun :
    Primrec fun s : (ℕ × ℕ × List ℕ) × List Bool × (List Bool × List Bool × ℕ) =>
      splitSearchRun s.1 s.2.1 s.2.2 := by
  let S := (ℕ × ℕ × List ℕ) × List Bool × (List Bool × List Bool × ℕ)
  have ht : Primrec fun s : S => ofNat Code s.1.1.unpair.1.unpair.1 :=
    (Primrec.ofNat Code).comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp
        (Primrec.fst.comp Primrec.fst)))))
  have hev₀ : Primrec fun s : S =>
      evalTreeStep s.1.2.2 s.1.2.1 (ofNat Code s.1.1.unpair.1.unpair.1) s.2.1 s.2.2.1 :=
    primrec_evalTreeStep.comp <| (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair <|
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair <| ht.pair <|
        (Primrec.fst.comp Primrec.snd).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hev₁ : Primrec fun s : S =>
      evalTreeStep s.1.2.2 s.1.2.1 (ofNat Code s.1.1.unpair.1.unpair.1) s.2.1 s.2.2.2.1 :=
    primrec_evalTreeStep.comp <| (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair <|
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair <| ht.pair <|
        (Primrec.fst.comp Primrec.snd).pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hinner : Primrec₂ fun (p : S × List Bool) (ρ₁ : List Bool) =>
      splitSearchFinish p.1.1 p.1.2.1 p.1.2.2 p.2 ρ₁ :=
    (primrec_splitSearchFinish.comp <|
      (Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to₂
  have hmid : Primrec₂ fun (s : S) (ρ₀ : List Bool) =>
      (evalTreeStep s.1.2.2 s.1.2.1 (ofNat Code s.1.1.unpair.1.unpair.1) s.2.1 s.2.2.2.1).bind
        fun ρ₁ => splitSearchFinish s.1 s.2.1 s.2.2 ρ₀ ρ₁ :=
    (Primrec.option_bind (hev₁.comp Primrec.fst) hinner).to₂
  exact Primrec.option_bind hev₀ hmid

/-- Single step of the search for a `c`-splitting pair above `α` on tree `t`. -/
private def splitSearchStep (q : ℕ × ℕ × List ℕ) : Option ℕ :=
  (decode (α := List Bool) q.1.unpair.2).bind fun α =>
    (decode (α := List Bool × List Bool × ℕ) q.2.1.unpair.1).bind fun w =>
      splitSearchRun q α w

private theorem primrec_splitSearchStep : Primrec splitSearchStep := by
  have hα : Primrec fun q : ℕ × ℕ × List ℕ => decode (α := List Bool) q.1.unpair.2 :=
    (Primrec.decode (α := List Bool)).comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
  have hw : Primrec fun p : (ℕ × ℕ × List ℕ) × List Bool =>
      decode (α := List Bool × List Bool × ℕ) p.1.2.1.unpair.1 :=
    (Primrec.decode (α := List Bool × List Bool × ℕ)).comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
  have hrun : Primrec₂ fun (p : (ℕ × ℕ × List ℕ) × List Bool) (w : List Bool × List Bool × ℕ) =>
      splitSearchRun p.1 p.2 w :=
    (primrec_splitSearchRun.comp <|
      (Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to₂
  exact Primrec.option_bind hα (Primrec.option_bind hw hrun).to₂

/-- Search for a pair of extensions `(α₀, α₁)` of `α` whose outputs on `evalTree C t` `c`-split
relative to `C`. -/
noncomputable def findSplit (C : Set ℕ) (t c : Code) (α : List Bool) :
    Part (List Bool × List Bool) :=
  (Nat.rfindOpt fun step =>
    splitSearchStep (Nat.pair (Nat.pair (encode t) (encode c)) (encode α),
      step, (List.range step).map (C.indicator 1))).bind
    fun m => (decode (α := List Bool × List Bool) m : Part (List Bool × List Bool))

/-- Specification of any pair returned by `findSplit`. -/
theorem mem_findSplit_spec {C : Set ℕ} {t c : Code} {α α₀ α₁ : List Bool}
    (h : (α₀, α₁) ∈ findSplit C t c α) :
    α <+: α₀ ∧ α <+: α₁ ∧
      ∃ ρ₀ ∈ evalTree C t α₀, ∃ ρ₁ ∈ evalTree C t α₁, ESplits C c ρ₀ ρ₁ := by
  obtain ⟨m, hm, hdec⟩ := Part.mem_bind_iff.1 h
  obtain ⟨step, hstep⟩ := Nat.rfindOpt_spec hm
  simp only [Option.mem_def, splitSearchStep, splitSearchRun, splitSearchFinish,
    Nat.unpair_pair, ofNat_encode, Encodable.encodek, Option.bind_some,
    Option.bind_eq_some_iff] at hstep
  obtain ⟨⟨δ₀, δ₁, x⟩, -, ρ₀, hρ₀, ρ₁, hρ₁, hchk⟩ := hstep
  split_ifs at hchk with hsp
  have hmeq : m = encode (α ++ δ₀, α ++ δ₁) := Option.some.inj hchk.symm
  subst hmeq
  have hp : (α₀, α₁) = (α ++ δ₀, α ++ δ₁) := by
    simpa only [Encodable.encodek, Part.mem_coe, Option.mem_def, Option.some.injEq,
      eq_comm] using hdec
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  simp only [evalTreeStep, Option.bind_eq_some_iff] at hρ₀ hρ₁
  obtain ⟨h₀, hh₀, ρ₀', hd₀, hlen₀⟩ := hρ₀
  obtain ⟨h₁, hh₁, ρ₁', hd₁, hlen₁⟩ := hρ₁
  split_ifs at hlen₀ with hl₀
  split_ifs at hlen₁ with hl₁
  have hr₀ : ρ₀' = ρ₀ := Option.some.inj hlen₀
  have hr₁ : ρ₁' = ρ₁ := Option.some.inj hlen₁
  subst hr₀ hr₁
  rw [Code.evaln_range_map] at hh₀ hh₁
  have ht₀ : ρ₀' ∈ evalTree C t (α ++ δ₀) :=
    mem_evalTree_of_evaln (k := step) (by rwa [funext (Code.setAnswers_apply C)]) hd₀
  have ht₁ : ρ₁' ∈ evalTree C t (α ++ δ₁) :=
    mem_evalTree_of_evaln (k := step) (by rwa [funext (Code.setAnswers_apply C)]) hd₁
  unfold checkSplitStep at hsp
  rw [joinBitsList_range_map_indicator hl₀, joinBitsList_range_map_indicator hl₁] at hsp
  cases he₀ : Code.evaln (Code.bitAnswers (oracleJoinBits C ρ₀')) step c x with
  | none => simp [he₀] at hsp
  | some d₀ =>
    cases he₁ : Code.evaln (Code.bitAnswers (oracleJoinBits C ρ₁')) step c x with
    | none => simp [he₀, he₁] at hsp
    | some d₁ =>
      simp only [he₀, he₁, decide_eq_true_eq] at hsp
      exact ⟨List.prefix_append α δ₀, List.prefix_append α δ₁, ρ₀', ht₀, ρ₁', ht₁,
        x, step, step, d₀, d₁, he₀, he₁, hsp⟩

/-- `findSplit C t c α` converges iff `α` has a `c`-splitting pair above it on `evalTree C t`. -/
@[simp]
theorem dom_findSplit_iff {C : Set ℕ} {t c : Code} {α : List Bool} :
    (findSplit C t c α).Dom ↔ HasSplitAbove C c (evalTree C t) α := by
  constructor
  · intro hdom
    obtain ⟨⟨α₀, α₁⟩, h⟩ := Part.dom_iff_mem.1 hdom
    obtain ⟨h₀, h₁, hrest⟩ := mem_findSplit_spec h
    exact ⟨α₀, α₁, h₀, h₁, hrest⟩
  · rintro ⟨_, _, ⟨δ₀, rfl⟩, ⟨δ₁, rfl⟩, ρ₀, hρ₀, ρ₁, hρ₁, hsp⟩
    obtain ⟨k₀, h₀, hh₀, hd₀⟩ := exists_evaln_of_mem_evalTree hρ₀
    obtain ⟨k₁, h₁, hh₁, hd₁⟩ := exists_evaln_of_mem_evalTree hρ₁
    obtain ⟨x, k, d₀, d₁, he₀, he₁, hne⟩ := hsp.exists_same_fuel
    let step := Nat.pair (encode (δ₀, δ₁, x)) (max (max k₀ k₁) (max k (max ρ₀.length ρ₁.length)))
    have hstep_ge : max (max k₀ k₁) (max k (max ρ₀.length ρ₁.length)) ≤ step :=
      Nat.right_le_pair _ _
    have hk₀ : k₀ ≤ step := by omega
    have hk₁ : k₁ ≤ step := by omega
    have hk : k ≤ step := by omega
    have hl₀ : ρ₀.length ≤ step := by omega
    have hl₁ : ρ₁.length ≤ step := by omega
    have hhit : splitSearchStep (Nat.pair (Nat.pair (encode t) (encode c)) (encode α),
        step, (List.range step).map (C.indicator 1)) = some (encode (α ++ δ₀, α ++ δ₁)) := by
      have ht₀ : evalTreeStep ((List.range step).map (C.indicator 1)) step t α δ₀ = some ρ₀ := by
        simp only [evalTreeStep, Code.evaln_range_map]
        rw [← funext (Code.setAnswers_apply C), Code.evaln_mono hk₀ hh₀]
        simp only [Option.bind_some, hd₀, hl₀, ↓reduceIte]
      have ht₁ : evalTreeStep ((List.range step).map (C.indicator 1)) step t α δ₁ = some ρ₁ := by
        simp only [evalTreeStep, Code.evaln_range_map]
        rw [← funext (Code.setAnswers_apply C), Code.evaln_mono hk₁ hh₁]
        simp only [Option.bind_some, hd₁, hl₁, ↓reduceIte]
      simp only [splitSearchStep, splitSearchRun, splitSearchFinish, Nat.unpair_pair,
        ofNat_encode, Encodable.encodek, Option.bind_some, step, ht₀, ht₁, checkSplitStep,
        joinBitsList_range_map_indicator hl₀, joinBitsList_range_map_indicator hl₁,
        Code.evaln_mono hk he₀, Code.evaln_mono hk he₁, decide_eq_true hne, ↓reduceIte]
    have hrdom : (Nat.rfindOpt fun s =>
        splitSearchStep (Nat.pair (Nat.pair (encode t) (encode c)) (encode α),
          s, (List.range s).map (C.indicator 1))).Dom :=
      Nat.rfindOpt_dom.2 ⟨step, encode (α ++ δ₀, α ++ δ₁), hhit⟩
    obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 hrdom
    have hdec_isSome : (decode (α := List Bool × List Bool) m).isSome := by
      obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hm
      simp only [Option.mem_def, splitSearchStep, splitSearchRun, splitSearchFinish,
        Nat.unpair_pair, Encodable.encodek, Option.bind_some, Option.bind_eq_some_iff] at hs
      obtain ⟨w, -, _, -, _, -, hchk⟩ := hs
      split_ifs at hchk
      have : m = encode (α ++ w.1, α ++ w.2.1) := Option.some.inj hchk.symm
      simp [this]
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hdec_isSome
    exact Part.dom_iff_mem.2 ⟨p, Part.mem_bind_iff.2 ⟨m, hm, by simp [hp]⟩⟩

/-- The input indices of the `c`-splitting subtree `Sp(T, c)` on `evalTree C t`. -/
noncomputable def splitIdx (C : Set ℕ) (t c : Code) (σ : List Bool) : Part (List Bool) :=
  List.reverseRecOn σ ((evalTree C t []).map fun _ => []) fun _ b ih =>
    ih.bind fun α => (findSplit C t c α).map fun p => if b then p.2 else p.1

/-- The root of `splitIdx` is `[]`, converging iff `evalTree C t []` converges. -/
@[simp]
theorem splitIdx_nil (C : Set ℕ) (t c : Code) :
    splitIdx C t c [] = (evalTree C t []).map fun _ => [] := by
  simp [splitIdx]

/-- Stepping `splitIdx` appends the chosen half of the splitting pair above the parent index. -/
@[simp]
theorem splitIdx_concat (C : Set ℕ) (t c : Code) (σ : List Bool) (b : Bool) :
    splitIdx C t c (σ ++ [b]) =
      (splitIdx C t c σ).bind fun α => (findSplit C t c α).map fun p => if b then p.2 else p.1 := by
  simp [splitIdx]

/-- Every index returned by `splitIdx` lies in the domain of `evalTree C t`. -/
theorem dom_evalTree_of_mem_splitIdx {C : Set ℕ} {t c : Code} {σ α : List Bool}
    (h : α ∈ splitIdx C t c σ) : (evalTree C t α).Dom := by
  induction σ using List.reverseRecOn generalizing α with
  | nil =>
    simp only [splitIdx_nil, Part.mem_map_iff] at h
    obtain ⟨ρ, hρ, rfl⟩ := h
    exact Part.dom_iff_mem.2 ⟨ρ, hρ⟩
  | append_singleton σ b _ =>
    rw [splitIdx_concat, Part.mem_bind_iff] at h
    obtain ⟨α', -, hp⟩ := h
    rw [Part.mem_map_iff] at hp
    obtain ⟨⟨α₀, α₁⟩, hsp, rfl⟩ := hp
    obtain ⟨-, -, ρ₀, hρ₀, ρ₁, hρ₁, -⟩ := mem_findSplit_spec hsp
    cases b <;> exact Part.dom_iff_mem.2 (by first | exact ⟨ρ₀, hρ₀⟩ | exact ⟨ρ₁, hρ₁⟩)

/-- One-step monotonicity of `splitIdx`. -/
theorem prefix_of_mem_splitIdx_concat {C : Set ℕ} {t c : Code} {σ α α' : List Bool} {b : Bool}
    (h : α ∈ splitIdx C t c σ) (h' : α' ∈ splitIdx C t c (σ ++ [b])) : α <+: α' := by
  rw [splitIdx_concat, Part.mem_bind_iff] at h'
  obtain ⟨α₀, hα₀, hp⟩ := h'
  obtain rfl : α₀ = α := Part.mem_unique hα₀ h
  rw [Part.mem_map_iff] at hp
  obtain ⟨⟨a₀, a₁⟩, hsp, rfl⟩ := hp
  obtain ⟨hp₀, hp₁, -⟩ := mem_findSplit_spec hsp
  cases b <;> assumption

/-- `splitIdx` preserves the prefix order. -/
theorem prefix_of_mem_splitIdx {C : Set ℕ} {t c : Code} {σ τ α β : List Bool}
    (hστ : σ <+: τ) (hα : α ∈ splitIdx C t c σ) (hβ : β ∈ splitIdx C t c τ) : α <+: β := by
  obtain ⟨δ, rfl⟩ := hστ
  induction δ using List.reverseRecOn generalizing β with
  | nil =>
    rw [List.append_nil] at hβ
    rw [Part.mem_unique hα hβ]
  | append_singleton δ b ih =>
    rw [← List.append_assoc] at hβ
    have hdom : (splitIdx C t c (σ ++ δ)).Dom := by
      rw [splitIdx_concat] at hβ
      exact (Part.mem_bind_iff.1 hβ).choose_spec.1 |> fun hm => Part.dom_iff_mem.2 ⟨_, hm⟩
    obtain ⟨γ, hγ⟩ := Part.dom_iff_mem.1 hdom
    exact (ih hγ).trans (prefix_of_mem_splitIdx_concat hγ hβ)

/-- The **`c`-splitting subtree** `Sp(T, c)` of `evalTree C t` relative to `C`
(Shore, Def. 9.2.17). -/
noncomputable def splitTree (C : Set ℕ) (t c : Code) : List Bool →. List Bool :=
  fun σ => (splitIdx C t c σ).bind (evalTree C t)

/-- Unfolding `splitTree`. -/
theorem splitTree_def (C : Set ℕ) (t c : Code) (σ : List Bool) :
    splitTree C t c σ = (splitIdx C t c σ).bind (evalTree C t) :=
  (rfl)

/-- The root output of `splitTree` equals the root output of `evalTree C t`. -/
@[simp]
theorem splitTree_nil (C : Set ℕ) (t c : Code) :
    splitTree C t c [] = evalTree C t [] := by
  ext ρ
  simp only [splitTree, splitIdx_nil, Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨_, ⟨_, _, rfl⟩, hρ⟩
    exact hρ
  · intro hρ
    exact ⟨[], ⟨ρ, hρ, rfl⟩, hρ⟩

/-- `splitTree` converges exactly where `splitIdx` does. -/
theorem dom_splitTree_iff_dom_splitIdx (C : Set ℕ) (t c : Code) (σ : List Bool) :
    (splitTree C t c σ).Dom ↔ (splitIdx C t c σ).Dom := by
  constructor
  · intro h
    obtain ⟨ρ, hρ⟩ := Part.dom_iff_mem.1 h
    exact Part.dom_iff_mem.2 ⟨_, (Part.mem_bind_iff.1 hρ).choose_spec.1⟩
  · intro h
    obtain ⟨α, hα⟩ := Part.dom_iff_mem.1 h
    obtain ⟨ρ, hρ⟩ := Part.dom_iff_mem.1 (dom_evalTree_of_mem_splitIdx hα)
    exact Part.dom_iff_mem.2 ⟨ρ, Part.mem_bind_iff.2 ⟨α, hα, hρ⟩⟩

/-- Convergence of `splitTree` at `σ ++ [b]` is independent of the bit `b`. -/
theorem dom_splitTree_concat_iff (C : Set ℕ) (t c : Code) (σ : List Bool) (b : Bool) :
    (splitTree C t c (σ ++ [b])).Dom ↔
      ∃ α ∈ splitIdx C t c σ, (findSplit C t c α).Dom := by
  rw [dom_splitTree_iff_dom_splitIdx, splitIdx_concat]
  constructor
  · intro h
    obtain ⟨α', hα'⟩ := Part.dom_iff_mem.1 h
    obtain ⟨α, hα, hp⟩ := Part.mem_bind_iff.1 hα'
    rw [Part.mem_map_iff] at hp
    obtain ⟨p, hp', -⟩ := hp
    exact ⟨α, hα, Part.dom_iff_mem.2 ⟨p, hp'⟩⟩
  · rintro ⟨α, hα, hdom⟩
    obtain ⟨p, hp⟩ := Part.dom_iff_mem.1 hdom
    exact Part.dom_iff_mem.2 ⟨if b then p.2 else p.1,
      Part.mem_bind_iff.2 ⟨α, hα, (Part.mem_map_iff _).2 ⟨p, hp, rfl⟩⟩⟩

/-- `splitTree C t c` is a subtree of `evalTree C t`. -/
theorem isSubtree_splitTree (C : Set ℕ) (t c : Code) :
    IsSubtree (splitTree C t c) (evalTree C t) := by
  refine (isSubtree_def (splitTree C t c) (evalTree C t)).2 ?_
  intro σ ρ hρ
  obtain ⟨α, -, hα⟩ := Part.mem_bind_iff.1 hρ
  exact ⟨α, hα⟩

/-- `splitTree C t c` is a `c`-splitting tree relative to `C` (Shore, Prop. 9.2.18). -/
theorem isSplittingTree_splitTree (C : Set ℕ) (t c : Code) :
    IsSplittingTree C c (splitTree C t c) := by
  intro σ
  constructor
  · rw [dom_splitTree_concat_iff, dom_splitTree_concat_iff]
  · intro ρ₀ ρ₁ h₀ h₁
    obtain ⟨α₀, hα₀, hρ₀⟩ := Part.mem_bind_iff.1 h₀
    obtain ⟨α₁, hα₁, hρ₁⟩ := Part.mem_bind_iff.1 h₁
    rw [splitIdx_concat, Part.mem_bind_iff] at hα₀ hα₁
    obtain ⟨γ₀, hγ₀, hp₀⟩ := hα₀
    obtain ⟨γ₁, hγ₁, hp₁⟩ := hα₁
    obtain rfl : γ₁ = γ₀ := Part.mem_unique hγ₁ hγ₀
    rw [Part.mem_map_iff] at hp₀ hp₁
    obtain ⟨⟨a₀, a₁⟩, hsp₀, rfl⟩ := hp₀
    obtain ⟨⟨b₀, b₁⟩, hsp₁, rfl⟩ := hp₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Part.mem_unique hsp₀ hsp₁)
    obtain ⟨-, -, r₀, hr₀, r₁, hr₁, hsplit⟩ := mem_findSplit_spec hsp₀
    obtain rfl : r₀ = ρ₀ := Part.mem_unique hr₀ hρ₀
    obtain rfl : r₁ = ρ₁ := Part.mem_unique hr₁ hρ₁
    exact hsplit

/-- The splitting subtree of a binary function tree is a binary function tree. -/
theorem isFunctionTree_splitTree {C : Set ℕ} {t c : Code}
    (ht : IsFunctionTree (evalTree C t)) :
    IsFunctionTree (splitTree C t c) where
  dom_of_prefix σ τ hστ hdom := by
    rw [dom_splitTree_iff_dom_splitIdx] at hdom ⊢
    obtain ⟨δ, rfl⟩ := hστ
    induction δ using List.reverseRecOn with
    | nil => rwa [List.append_nil] at hdom
    | append_singleton δ b ih =>
      rw [← List.append_assoc, splitIdx_concat] at hdom
      obtain ⟨β, hβ⟩ := Part.dom_iff_mem.1 hdom
      obtain ⟨α, hα, -⟩ := Part.mem_bind_iff.1 hβ
      exact ih (Part.dom_iff_mem.2 ⟨α, hα⟩)
  prefix_of_prefix σ τ ρ₁ ρ₂ hστ h₁ h₂ := by
    obtain ⟨α, hα, hρ₁⟩ := Part.mem_bind_iff.1 h₁
    obtain ⟨β, hβ, hρ₂⟩ := Part.mem_bind_iff.1 h₂
    exact ht.prefix_of_prefix (prefix_of_mem_splitIdx hστ hα hβ) hρ₁ hρ₂
  incomparable_concat σ ρ₀ ρ₁ h₀ h₁ :=
    ((isSplittingTree_splitTree C t c σ).2 h₀ h₁).incomparable

/-- If `evalTree C t []` converges and every node in its domain admits a `c`-split above it,
then `splitTree C t c` is a total tree. -/
theorem isTotalTree_splitTree {C : Set ℕ} {t c : Code}
    (h0 : (evalTree C t []).Dom)
    (hsp : ∀ α, (evalTree C t α).Dom → HasSplitAbove C c (evalTree C t) α) :
    IsTotalTree (splitTree C t c) := by
  rw [isTotalTree_def]
  intro σ
  rw [dom_splitTree_iff_dom_splitIdx]
  induction σ using List.reverseRecOn with
  | nil =>
    obtain ⟨ρ, hρ⟩ := Part.dom_iff_mem.1 h0
    rw [splitIdx_nil]
    exact Part.dom_iff_mem.2 ⟨[], (Part.mem_map_iff (fun _ => [])).2 ⟨ρ, hρ, rfl⟩⟩
  | append_singleton σ b ih =>
    obtain ⟨α, hα⟩ := Part.dom_iff_mem.1 ih
    have hdom := dom_findSplit_iff.2 (hsp α (dom_evalTree_of_mem_splitIdx hα))
    obtain ⟨p, hp⟩ := Part.dom_iff_mem.1 hdom
    exact Part.dom_iff_mem.2 ⟨if b then p.2 else p.1, by
      rw [splitIdx_concat]
      exact Part.mem_bind_iff.2 ⟨α, hα, (Part.mem_map_iff _).2 ⟨p, hp, rfl⟩⟩⟩

/-! ### Uniform index compiler for `splitTree` -/

private noncomputable def findSplitCode : Code :=
  (Code.exists_code_rfindOpt_answers primrec_splitSearchStep).choose

private theorem eval_findSplitCode (O : ℕ → ℕ) (n : ℕ) :
    Code.eval (O : ℕ →. ℕ) findSplitCode n =
      Nat.rfindOpt fun step => splitSearchStep (n, step, (List.range step).map O) :=
  (Code.exists_code_rfindOpt_answers primrec_splitSearchStep).choose_spec O n

private theorem exists_decodeBoolListGuard :
    ∃ c : Code, ∀ (O : ℕ →. ℕ) (n : ℕ),
      Code.eval O c n =
        ((decode (α := List Bool) n).map (fun _ => encode ([] : List Bool)) : Part ℕ) := by
  have hp : Nat.Partrec fun n : ℕ =>
      ((decode (α := List Bool) n).map (fun _ => encode ([] : List Bool)) : Part ℕ) :=
    Partrec.nat_iff.1 (Computable.ofOption
      (Primrec.option_map (Primrec.decode (α := List Bool))
        (Primrec.const (encode ([] : List Bool))).to₂).to_comp)
  obtain ⟨c, hc⟩ := Code.exists_forall_eval_eq_of_partrec hp
  exact ⟨c, fun O n => congrFun (hc O) n⟩

private noncomputable def decodeBoolListGuard : Code := exists_decodeBoolListGuard.choose

private theorem eval_decodeBoolListGuard (O : ℕ →. ℕ) (n : ℕ) :
    Code.eval O decodeBoolListGuard n =
      ((decode (α := List Bool) n).map (fun _ => encode ([] : List Bool)) : Part ℕ) :=
  exists_decodeBoolListGuard.choose_spec O n

private def splitSelectFn (m : ℕ) : ℕ :=
  let σ := (decode (α := List Bool) m.unpair.1).getD []
  let p := (decode (α := List Bool × List Bool) m.unpair.2.unpair.2).getD ([], [])
  encode (if σ.getD m.unpair.2.unpair.1 false then p.2 else p.1)

private theorem primrec_splitSelectFn : Primrec splitSelectFn := by
  have hσ : Primrec fun m : ℕ => (decode (α := List Bool) m.unpair.1).getD [] :=
    Primrec.option_getD.comp
      ((Primrec.decode (α := List Bool)).comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.const [])
  have hp : Primrec fun m : ℕ =>
      (decode (α := List Bool × List Bool) m.unpair.2.unpair.2).getD ([], []) :=
    Primrec.option_getD.comp
      ((Primrec.decode (α := List Bool × List Bool)).comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
      (Primrec.const ([], []))
  have hk : Primrec fun m : ℕ => m.unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  exact Primrec.encode.comp <|
    Primrec.ite (Primrec.eq.comp ((Primrec.list_getD false).comp hσ hk) (Primrec.const true))
      (Primrec.snd.comp hp) (Primrec.fst.comp hp)

private noncomputable def splitSelectCode : Code :=
  (Code.exists_code_of_computable primrec_splitSelectFn.to_comp).choose

private theorem eval_splitSelectCode (O : ℕ →. ℕ) (σ : List Bool) (k : ℕ)
    (p : List Bool × List Bool) :
    Code.eval O splitSelectCode (Nat.pair (encode σ) (Nat.pair k (encode p))) =
      Part.some (encode (if σ.getD k false then p.2 else p.1)) := by
  have h := (Code.exists_code_of_computable primrec_splitSelectFn.to_comp).choose_spec O
    (Nat.pair (encode σ) (Nat.pair k (encode p)))
  simpa only [splitSelectCode, splitSelectFn, Nat.unpair_pair, Encodable.encodek,
    Option.getD_some] using h

private def sigmaLenFn (m : ℕ) : ℕ :=
  Nat.pair m ((decode (α := List Bool) m.unpair.2).getD []).length

private theorem primrec_sigmaLenFn : Primrec sigmaLenFn :=
  Primrec₂.natPair.comp Primrec.id
    (Primrec.list_length.comp (Primrec.option_getD.comp
      ((Primrec.decode (α := List Bool)).comp (Primrec.snd.comp Primrec.unpair))
      (Primrec.const [])))

private noncomputable def sigmaLenCode : Code :=
  (Code.exists_code_of_computable primrec_sigmaLenFn.to_comp).choose

private theorem eval_sigmaLenCode (O : ℕ →. ℕ) (a : ℕ) (σ : List Bool) :
    Code.eval O sigmaLenCode (Nat.pair a (encode σ)) =
      Part.some (Nat.pair (Nat.pair a (encode σ)) σ.length) := by
  have h := (Code.exists_code_of_computable primrec_sigmaLenFn.to_comp).choose_spec O
    (Nat.pair a (encode σ))
  simpa only [sigmaLenCode, sigmaLenFn, Nat.unpair_pair, Encodable.encodek,
    Option.getD_some] using h

/-- Body of `splitInitCode`: on `Nat.pair (Nat.pair (encode t) (encode c)) (encode σ)`, checks
that `evalTree C t []` converges and returns `encode []`. -/
private noncomputable def splitInitCode : Code :=
  Code.comp decodeBoolListGuard <|
    Code.comp Code.universal <|
      Code.pair (Code.comp Code.left Code.left)
        (Nat.Partrec.Code.const (encode ([] : List Bool))).toSingleOracleCode

/-- Body of `splitStepCode`: on `Nat.pair (Nat.pair a (encode σ)) (Nat.pair k enc_α)`, finds a
splitting pair above `α` and selects the `σ[k]`-th component. -/
private noncomputable def splitStepCode : Code :=
  Code.comp splitSelectCode <|
    Code.pair (Code.comp Code.right Code.left) <|
      Code.pair (Code.comp Code.left Code.right) <|
        Code.comp findSplitCode <|
          Code.pair (Code.comp Code.left Code.left) (Code.comp Code.right Code.right)

/-- Body of `splitIdx`: runs `splitInitCode` / `splitStepCode` for `σ.length` steps. -/
private noncomputable def splitIdxBody : Code :=
  Code.comp (Code.prec splitInitCode splitStepCode) sigmaLenCode

/-- Body of `splitTreeCode`: evaluates `t` on the index computed by `splitIdxBody`. -/
private noncomputable def splitTreeBody : Code :=
  Code.comp Code.universal (Code.pair (Code.comp Code.left Code.left) splitIdxBody)

/-- Any value produced by `findSplitCode` decodes to a valid pair of strings and equals the
encoding of that pair. -/
private theorem eq_encode_of_mem_findSplitCode {C : Set ℕ} {t c : Code} {α : List Bool} {m : ℕ}
    (hm : m ∈ Code.eval C.oracle findSplitCode (Nat.pair (Nat.pair (encode t) (encode c))
      (encode α))) :
    ∃ p : List Bool × List Bool,
      decode (α := List Bool × List Bool) m = some p ∧ m = encode p := by
  rw [C.oracle_eq_indicator, eval_findSplitCode] at hm
  obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hm
  simp only [Option.mem_def, splitSearchStep, splitSearchRun, splitSearchFinish,
    Nat.unpair_pair, Encodable.encodek, Option.bind_some, Option.bind_eq_some_iff] at hs
  obtain ⟨w, -, _, -, _, -, hchk⟩ := hs
  split_ifs at hchk
  have hmeq : m = encode (α ++ w.1, α ++ w.2.1) := Option.some.inj hchk.symm
  exact ⟨(α ++ w.1, α ++ w.2.1), by simp [hmeq], hmeq⟩

private theorem eval_splitInitCode (C : Set ℕ) (t c : Code) (σ : List Bool) :
    Code.eval C.oracle splitInitCode (Nat.pair (Nat.pair (encode t) (encode c)) (encode σ)) =
      (evalTree C t []).map fun _ => encode ([] : List Bool) := by
  ext y
  have hleft : Code.eval C.oracle (Code.comp Code.left Code.left)
      (Nat.pair (Nat.pair (encode t) (encode c)) (encode σ)) = Part.some (encode t) := by
    simp [Code.eval_comp, Code.eval_left]
  have hconst : Code.eval C.oracle
      (Nat.Partrec.Code.const (encode ([] : List Bool))).toSingleOracleCode
      (Nat.pair (Nat.pair (encode t) (encode c)) (encode σ)) =
      Part.some (encode ([] : List Bool)) := by
    simp [Code.eval_toSingleOracleCode, Nat.Partrec.Code.eval_const]
  have huniv : Code.eval C.oracle Code.universal (Nat.pair (encode t) (encode ([] : List Bool))) =
      Code.eval C.oracle t (encode ([] : List Bool)) := by
    rw [C.oracle_eq_indicator, Code.eval_universal, ofNat_encode]
  have hmem_bind (p : Part ℕ) (f : ℕ →. ℕ) (z : ℕ) :
      z ∈ (p >>= f) ↔ ∃ a ∈ p, z ∈ f a := Part.mem_bind_iff
  have heq : Code.eval C.oracle splitInitCode
      (Nat.pair (Nat.pair (encode t) (encode c)) (encode σ)) =
      (Code.eval C.oracle t (encode ([] : List Bool)) >>=
        Code.eval C.oracle decodeBoolListGuard) := by
    rw [splitInitCode, Code.eval_comp, Code.eval_comp,
      Code.eval_pair_of_left_eq_some hleft, hconst, Part.map_some, PFun.some_bind, huniv]
  rw [heq, hmem_bind, Part.mem_map_iff]
  constructor
  · rintro ⟨m, hm, hy⟩
    rw [eval_decodeBoolListGuard, Part.mem_coe, Option.mem_def, Option.map_eq_some_iff] at hy
    obtain ⟨ρ, hdec, rfl⟩ := hy
    exact ⟨ρ, mem_evalTree_iff.2 ⟨m, hm, hdec⟩, rfl⟩
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨m, hm, hdec⟩ := mem_evalTree_iff.1 hρ
    refine ⟨m, hm, ?_⟩
    rw [eval_decodeBoolListGuard, Part.mem_coe, Option.mem_def, Option.map_eq_some_iff]
    exact ⟨ρ, hdec, rfl⟩

private theorem eval_splitStepCode (C : Set ℕ) (t c : Code) (σ α : List Bool) (k : ℕ) :
    Code.eval C.oracle splitStepCode
      (Nat.pair (Nat.pair (Nat.pair (encode t) (encode c)) (encode σ)) (Nat.pair k (encode α))) =
      Part.bind (Code.eval C.oracle findSplitCode
        (Nat.pair (Nat.pair (encode t) (encode c)) (encode α)))
        fun m => Code.eval C.oracle splitSelectCode (Nat.pair (encode σ) (Nat.pair k m)) := by
  have h1 : Code.eval C.oracle (Code.comp Code.right Code.left)
      (Nat.pair (Nat.pair (Nat.pair (encode t) (encode c)) (encode σ)) (Nat.pair k (encode α))) =
      Part.some (encode σ) := by simp [Code.eval_comp, Code.eval_left, Code.eval_right]
  have h2 : Code.eval C.oracle (Code.comp Code.left Code.right)
      (Nat.pair (Nat.pair (Nat.pair (encode t) (encode c)) (encode σ)) (Nat.pair k (encode α))) =
      Part.some k := by simp [Code.eval_comp, Code.eval_left, Code.eval_right]
  have h3 : Code.eval C.oracle (Code.comp Code.left Code.left)
      (Nat.pair (Nat.pair (Nat.pair (encode t) (encode c)) (encode σ)) (Nat.pair k (encode α))) =
      Part.some (Nat.pair (encode t) (encode c)) := by
    simp [Code.eval_comp, Code.eval_left]
  have h4 : Code.eval C.oracle (Code.comp Code.right Code.right)
      (Nat.pair (Nat.pair (Nat.pair (encode t) (encode c)) (encode σ)) (Nat.pair k (encode α))) =
      Part.some (encode α) := by simp [Code.eval_comp, Code.eval_right]
  rw [splitStepCode, Code.eval_comp, Code.eval_pair_of_left_eq_some h1,
    Code.eval_pair_of_left_eq_some h2, Code.eval_comp,
    Code.eval_pair_of_left_eq_some h3, h4, Part.map_some, PFun.some_bind]
  ext y
  have hmem_bind (p : Part ℕ) (f : ℕ →. ℕ) (z : ℕ) :
      z ∈ (p >>= f) ↔ ∃ a ∈ p, z ∈ f a := Part.mem_bind_iff
  rw [hmem_bind, Part.mem_bind_iff]
  constructor
  · rintro ⟨_, hpair, hy⟩
    rw [Part.mem_map_iff] at hpair
    obtain ⟨_, hkm, rfl⟩ := hpair
    rw [Part.mem_map_iff] at hkm
    obtain ⟨m, hm, rfl⟩ := hkm
    exact ⟨m, hm, hy⟩
  · rintro ⟨m, hm, hy⟩
    exact ⟨Nat.pair (encode σ) (Nat.pair k m),
      (Part.mem_map_iff _).2 ⟨Nat.pair k m, (Part.mem_map_iff _).2 ⟨m, hm, rfl⟩, rfl⟩, hy⟩

private theorem eval_splitPrec_eq (C : Set ℕ) (t c : Code) (σ : List Bool) (k : ℕ)
    (hk : k ≤ σ.length) :
    Code.eval C.oracle (Code.prec splitInitCode splitStepCode)
      (Nat.pair (Nat.pair (Nat.pair (encode t) (encode c)) (encode σ)) k) =
      (splitIdx C t c (σ.take k)).map encode := by
  set a := Nat.pair (encode t) (encode c)
  induction k with
  | zero =>
    simpa only [Code.eval_prec_zero, List.take_zero, splitIdx_nil, Part.map_map,
      Function.comp_def] using eval_splitInitCode C t c σ
  | succ k ih =>
    have hlt : k < σ.length := Nat.lt_of_succ_le hk
    have hget : σ.getD k false = σ[k] := by simp [List.getD, hlt]
    rw [Code.eval_prec_succ, ih hlt.le, List.take_succ_eq_append_getElem hlt, splitIdx_concat]
    ext y
    rw [Part.bind_eq_bind, Part.mem_bind_iff, Part.mem_map_iff]
    constructor
    · rintro ⟨_, hαm, hy⟩
      rw [Part.mem_map_iff] at hαm
      obtain ⟨α, hα, rfl⟩ := hαm
      rw [eval_splitStepCode, Part.mem_bind_iff] at hy
      obtain ⟨m, hm, hsel⟩ := hy
      obtain ⟨p, hdec, rfl⟩ := eq_encode_of_mem_findSplitCode hm
      rw [eval_splitSelectCode, hget, Part.mem_some_iff] at hsel
      have hpf : p ∈ findSplit C t c α := by
        rw [findSplit, Part.mem_bind_iff]
        exact ⟨encode p, by rwa [C.oracle_eq_indicator, eval_findSplitCode] at hm, by simp⟩
      exact ⟨if σ[k] then p.2 else p.1,
        Part.mem_bind_iff.2 ⟨α, hα, (Part.mem_map_iff _).2 ⟨p, hpf, rfl⟩⟩, hsel.symm⟩
    · rintro ⟨_, hmem, rfl⟩
      obtain ⟨α, hα, hp⟩ := Part.mem_bind_iff.1 hmem
      rw [Part.mem_map_iff] at hp
      obtain ⟨p, hp, rfl⟩ := hp
      obtain ⟨m, hm, hdec⟩ := Part.mem_bind_iff.1 hp
      have hm' : m ∈ Code.eval C.oracle findSplitCode (Nat.pair a (encode α)) := by
        rwa [C.oracle_eq_indicator, eval_findSplitCode]
      obtain ⟨p', hdec', rfl⟩ := eq_encode_of_mem_findSplitCode hm'
      have hdec_eq : decode (α := List Bool × List Bool) (encode p') = some p := by
        simpa only [Part.mem_coe, Option.mem_def] using hdec
      obtain rfl : p' = p := Option.some.inj (hdec'.symm.trans hdec_eq)
      refine ⟨encode α, (Part.mem_map_iff _).2 ⟨α, hα, rfl⟩, ?_⟩
      rw [eval_splitStepCode, Part.mem_bind_iff]
      refine ⟨encode p', hm', ?_⟩
      rw [eval_splitSelectCode, hget]
      exact Part.mem_some _

/-- Primitive recursive index compiler for the `c`-splitting subtree `Sp(T, c)`
(Shore, Prop. 9.2.18). -/
noncomputable def splitTreeCode (t c : Code) : Code :=
  splitTreeBody.curry (Nat.pair (encode t) (encode c))

/-- `splitTreeCode` is primitive recursive in the tree index and the splitting program. -/
theorem primrec₂_splitTreeCode : Primrec₂ splitTreeCode :=
  Code.primrec₂_curry.comp (Primrec.const splitTreeBody)
    (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd))

/-- `splitTreeCode t c` computes `splitTree C t c`, uniformly in `C`. -/
@[simp]
theorem evalTree_splitTreeCode (C : Set ℕ) (t c : Code) (σ : List Bool) :
    evalTree C (splitTreeCode t c) σ = splitTree C t c σ := by
  ext ρ
  have hleft : Code.eval C.oracle (Code.comp Code.left Code.left)
      (Nat.pair (Nat.pair (encode t) (encode c)) (encode σ)) = Part.some (encode t) := by
    simp [Code.eval_comp, Code.eval_left]
  have hidx : Code.eval C.oracle splitIdxBody
      (Nat.pair (Nat.pair (encode t) (encode c)) (encode σ)) = (splitIdx C t c σ).map encode := by
    rw [splitIdxBody, Code.eval_comp, eval_sigmaLenCode, PFun.some_bind,
      eval_splitPrec_eq C t c σ σ.length le_rfl, List.take_length]
  have hev : Code.eval C.oracle (splitTreeCode t c) (encode σ) =
      (splitIdx C t c σ).bind fun α => Code.eval C.oracle t (encode α) := by
    rw [splitTreeCode, Code.eval_curry, splitTreeBody, Code.eval_comp,
      Code.eval_pair_of_left_eq_some hleft, hidx]
    ext n
    have hmem_bind (p : Part ℕ) (f : ℕ →. ℕ) (z : ℕ) :
        z ∈ (p >>= f) ↔ ∃ a ∈ p, z ∈ f a := Part.mem_bind_iff
    rw [hmem_bind, Part.mem_bind_iff]
    constructor
    · rintro ⟨_, hpair, hn⟩
      rw [Part.mem_map_iff] at hpair
      obtain ⟨_, hαm, rfl⟩ := hpair
      rw [Part.mem_map_iff] at hαm
      obtain ⟨α, hα, rfl⟩ := hαm
      rw [C.oracle_eq_indicator, Code.eval_universal, ofNat_encode] at hn
      exact ⟨α, hα, by rwa [C.oracle_eq_indicator]⟩
    · rintro ⟨α, hα, hn⟩
      refine ⟨Nat.pair (encode t) (encode α),
        (Part.mem_map_iff _).2 ⟨encode α, (Part.mem_map_iff _).2 ⟨α, hα, rfl⟩, rfl⟩, ?_⟩
      rw [C.oracle_eq_indicator, Code.eval_universal, ofNat_encode]
      rwa [← C.oracle_eq_indicator]
  rw [mem_evalTree_iff, hev, splitTree, Part.mem_bind_iff]
  simp only [mem_evalTree_iff]
  constructor
  · rintro ⟨n, hmem, hd⟩
    obtain ⟨α, hα, hn⟩ := Part.mem_bind_iff.1 hmem
    exact ⟨α, hα, n, hn, hd⟩
  · rintro ⟨α, hα, n, hn, hd⟩
    exact ⟨n, Part.mem_bind_iff.2 ⟨α, hα, hn⟩, hd⟩

/-- `splitTree C t c` is recursive in `{C.oracle}`. -/
theorem recursiveIn_splitTree (C : Set ℕ) (t c : Code) :
    RecursiveIn {C.oracle} (splitTree C t c) := by
  have h := recursiveIn_evalTree C (splitTreeCode t c)
  rw [← funext (evalTree_splitTreeCode C t c)]
  exact h

/-! ### Density among total trees (Shore, Lemma 9.2.20) -/

/-- **Density (indexed form)** (Shore, Lemma 9.2.20): for every total `C`-recursive binary
function tree `evalTree C t` and every program `c`, there is an index `t'` of a total binary
function subtree that either has no `c`-splits or is `c`-splitting relative to `C`. -/
theorem exists_total_code_noSplits_or_isSplittingTree {C : Set ℕ} {t : Code}
    (ht : IsFunctionTree (evalTree C t)) (htot : IsTotalTree (evalTree C t)) (c : Code) :
    ∃ t' : Code,
      IsFunctionTree (evalTree C t') ∧
      IsTotalTree (evalTree C t') ∧
      IsSubtree (evalTree C t') (evalTree C t) ∧
      (NoSplits C c (evalTree C t') ∨ IsSplittingTree C c (evalTree C t')) := by
  by_cases h : ∃ α : List Bool, ¬HasSplitAbove C c (evalTree C t) α
  · obtain ⟨α, hα⟩ := h
    have heq : evalTree C (fullSubtreeCode t α) = fullSubtree (evalTree C t) α :=
      funext (evalTree_fullSubtreeCode C t α)
    refine ⟨fullSubtreeCode t α, ?_, ?_, ?_, Or.inl ?_⟩
    · rw [heq]; exact ht.fullSubtree α
    · rw [heq]; exact htot.fullSubtree α
    · rw [heq]; exact isSubtree_fullSubtree (evalTree C t) α
    · rw [heq]; exact (noSplits_fullSubtree_iff C c (evalTree C t) α).2 hα
  · push Not at h
    have heq : evalTree C (splitTreeCode t c) = splitTree C t c :=
      funext (evalTree_splitTreeCode C t c)
    refine ⟨splitTreeCode t c, ?_, ?_, ?_, Or.inr ?_⟩
    · rw [heq]; exact isFunctionTree_splitTree ht
    · rw [heq]; exact isTotalTree_splitTree ((isTotalTree_def _).1 htot []) fun α _ => h α
    · rw [heq]; exact isSubtree_splitTree C t c
    · rw [heq]; exact isSplittingTree_splitTree C t c

/-- **Density** (Shore, Lemma 9.2.20): every total `C`-recursive binary function tree has a
total `C`-recursive subtree that either has no `c`-splits or is `c`-splitting relative to `C`. -/
theorem exists_total_subtree_noSplits_or_isSplittingTree {C : Set ℕ}
    {T : List Bool →. List Bool} (hT : IsFunctionTree T)
    (hT_comp : RecursiveIn {C.oracle} T) (hT_tot : IsTotalTree T) (c : Code) :
    ∃ S : List Bool →. List Bool,
      IsFunctionTree S ∧
      RecursiveIn {C.oracle} S ∧
      IsTotalTree S ∧
      IsSubtree S T ∧
      (NoSplits C c S ∨ IsSplittingTree C c S) := by
  obtain ⟨t, rfl⟩ := exists_code_evalTree hT_comp
  obtain ⟨t', ht', htot', hsub', hor⟩ := exists_total_code_noSplits_or_isSplittingTree hT hT_tot c
  exact ⟨evalTree C t', ht', recursiveIn_evalTree C t', htot', hsub', hor⟩

/-! ### Sanity checks on the identity tree -/

/-- The identity tree `Part.some` is `Code.oracle`-splitting relative to every oracle `C`: at
input `2 * σ.length + 1`, `Code.oracle` reads bit `σ.length` from `oracleJoinBits C (σ ++ [b])`. -/
theorem isSplittingTree_some_oracle (C : Set ℕ) :
    IsSplittingTree C Code.oracle (Part.some : List Bool →. List Bool) := by
  intro σ
  refine ⟨⟨fun _ => trivial, fun _ => trivial⟩, fun ρ₀ ρ₁ h₀ h₁ => ?_⟩
  simp only [Part.mem_some_iff] at h₀ h₁
  subst h₀ h₁
  let x := 2 * σ.length + 1
  let k := x + 1
  have hl₀ : x < (oracleJoinBits C (σ ++ [false])).length := by
    rw [length_oracleJoinBits]; simp only [List.length_append, List.length_singleton]; omega
  have hl₁ : x < (oracleJoinBits C (σ ++ [true])).length := by
    rw [length_oracleJoinBits]; simp only [List.length_append, List.length_singleton]; omega
  have hbit₀ : (oracleJoinBits C (σ ++ [false]))[x] = false := by
    have h := getElem_oracleJoinBits_two_mul_add_one (C := C) (w := σ ++ [false])
      (i := σ.length) hl₀
    rw [h]
    simp
  have hbit₁ : (oracleJoinBits C (σ ++ [true]))[x] = true := by
    have h := getElem_oracleJoinBits_two_mul_add_one (C := C) (w := σ ++ [true])
      (i := σ.length) hl₁
    rw [h]
    simp
  refine ⟨x, k, k, ⟨0, k⟩, ⟨1, k⟩, ?_, ?_, Nat.zero_ne_one⟩
  · exact Code.evaln_succ_oracle_eq_some.2 ⟨le_rfl, 0, by
      rw [Code.bitAnswers_of_lt hl₀, hbit₀]; rfl, rfl⟩
  · exact Code.evaln_succ_oracle_eq_some.2 ⟨le_rfl, 1, by
      rw [Code.bitAnswers_of_lt hl₁, hbit₁]; rfl, rfl⟩

/-- The identity tree `Part.some` has no `Code.zero`-splits relative to any oracle `C`:
`Code.zero` ignores its oracle and always outputs `0`. -/
theorem noSplits_some_zero (C : Set ℕ) :
    NoSplits C Code.zero (Part.some : List Bool →. List Bool) := by
  rintro _ _ _ _ _ _ ⟨x, k₀, k₁, d₀, d₁, h₀, h₁, hne⟩
  cases k₀ with
  | zero => simp [Code.evaln_zero] at h₀
  | succ k₀ =>
    cases k₁ with
    | zero => simp [Code.evaln_zero] at h₁
    | succ k₁ =>
      obtain ⟨-, rfl⟩ := Code.evaln_succ_zero_eq_some.1 h₀
      obtain ⟨-, rfl⟩ := Code.evaln_succ_zero_eq_some.1 h₁
      exact hne rfl

end TauCeti.FunctionTree
