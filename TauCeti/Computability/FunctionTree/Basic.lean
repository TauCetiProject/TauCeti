/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Comparable
public import TauCeti.Computability.SingleOracle.BitString
public import TauCeti.Computability.SingleOracle.Code
import TauCeti.Computability.SingleOracle.Evaln
import TauCeti.Data.List.CommonPrefix
import TauCeti.Data.PFun.Basic

/-!
# Binary function trees

A *binary function tree* is a partial map `T : List Bool →. List Bool` whose domain is closed
under prefixes, that preserves the prefix order, and that sends the two one-step extensions
`σ ++ [false]` and `σ ++ [true]` to prefix-incomparable strings whenever both converge. Trees
are typically indexed by oracle programs `t : TauCeti.Oracle.Single.Code` relative to a set
oracle `C : Set ℕ` via `TauCeti.FunctionTree.evalTree`.

This file defines binary function trees, total trees, paths (sets whose membership characteristic
function extends arbitrarily long outputs of the tree), subtrees, and the full subtree
`fullSubtree T σ₀` above a node `σ₀`, together with the primitive recursive index compiler
`fullSubtreeCode`.

## Main definitions

* `TauCeti.FunctionTree.evalTree`: interpret an oracle program `t` relative to `C` as a partial
  map `List Bool →. List Bool`.
* `TauCeti.FunctionTree.IsFunctionTree`: predicate asserting that `T : List Bool →. List Bool`
  is a binary function tree.
* `TauCeti.FunctionTree.IsTotalTree`: predicate asserting that `T` converges on every string.
* `TauCeti.FunctionTree.IsPath`: predicate asserting that a set `G : Set ℕ` extends arbitrarily
  long outputs of `T`.
* `TauCeti.FunctionTree.IsSubtree`: predicate asserting that every output of `S` is an output of
  `T`.
* `TauCeti.FunctionTree.fullSubtree`: the subtree `τ ↦ T (σ₀ ++ τ)` above `σ₀`.
* `TauCeti.FunctionTree.fullSubtreeCode`: primitive recursive index compiler for `fullSubtree`.

## Main results

* `TauCeti.FunctionTree.exists_code_evalTree`: every `C`-recursive partial map
  `List Bool →. List Bool` is represented by a program.
* `TauCeti.FunctionTree.IsFunctionTree.incomparable_of_incomparable`: prefix-incomparable inputs
  yield prefix-incomparable outputs.
* `TauCeti.FunctionTree.IsFunctionTree.length_le_of_equiconvergent`: on an equiconvergent tree
  (in particular, any total tree), outputs are at least as long as their inputs.
* `TauCeti.FunctionTree.IsFunctionTree.isPath_iff_exists_branch_of_equiconvergent`: on an
  equiconvergent tree, paths are precisely the sets extending all outputs along an infinite
  binary branch.
* `TauCeti.FunctionTree.IsFunctionTree.isPath_fullSubtree_iff`: paths of `fullSubtree T σ₀` are
  the paths of `T` extending the output at `σ₀`.
* `TauCeti.FunctionTree.evalTree_fullSubtreeCode`: correctness of the index compiler for
  `fullSubtree`.

## References

* R. A. Shore, *The Turing Degrees: Global and Local Structure*, draft, 2015, §9.2
  (Definitions 9.2.1 and 9.2.10, pp. 117–119).
-/

public section

open Encodable TauCeti.Oracle.Single

namespace TauCeti.FunctionTree

/-! ### Prefix incomparability -/

/-- Two prefix-incomparable binary strings diverge after their longest common prefix. -/
theorem exists_commonPrefix_concat_of_incompRel {σ₁ σ₂ : List Bool}
    (h : IncompRel (· <+: ·) σ₁ σ₂) :
    ∃ η : List Bool,
      (η ++ [false] <+: σ₁ ∧ η ++ [true] <+: σ₂) ∨
        (η ++ [true] <+: σ₁ ∧ η ++ [false] <+: σ₂) := by
  let k := List.commonPrefixLength σ₁ σ₂
  have hle₁ : k ≤ σ₁.length := List.commonPrefixLength_le_length_left σ₁ σ₂
  have hle₂ : k ≤ σ₂.length := List.commonPrefixLength_le_length_right σ₁ σ₂
  have htake : σ₁.take k = σ₂.take k := List.take_commonPrefixLength_eq σ₁ σ₂
  have hlt₁ : k < σ₁.length := by
    by_contra hge
    have hk : k = σ₁.length := le_antisymm hle₁ (not_lt.1 hge)
    exact h.1 (List.prefix_iff_eq_take.2 (by rw [← hk, ← htake, List.take_of_length_le (by omega)]))
  have hlt₂ : k < σ₂.length := by
    by_contra hge
    have hk : k = σ₂.length := le_antisymm hle₂ (not_lt.1 hge)
    exact h.2 (List.prefix_iff_eq_take.2 (by rw [← hk, htake, List.take_of_length_le (by omega)]))
  have hne : σ₁[k] ≠ σ₂[k] := by
    intro heq
    have hsucc : k + 1 ≤ List.commonPrefixLength σ₁ σ₂ := by
      refine List.le_commonPrefixLength_iff.2 ⟨hlt₁, hlt₂, ?_⟩
      rw [List.take_succ_eq_append_getElem hlt₁, List.take_succ_eq_append_getElem hlt₂, htake, heq]
    omega
  have hp₁ : σ₁.take k ++ [σ₁[k]] <+: σ₁ := by
    rw [← List.take_succ_eq_append_getElem hlt₁]; exact List.take_prefix _ _
  have hp₂ : σ₁.take k ++ [σ₂[k]] <+: σ₂ := by
    rw [htake, ← List.take_succ_eq_append_getElem hlt₂]; exact List.take_prefix _ _
  refine ⟨σ₁.take k, ?_⟩
  cases h₁ : σ₁[k] <;> cases h₂ : σ₂[k]
  · exact absurd (h₁.trans h₂.symm) hne
  · exact Or.inl ⟨by simpa [h₁] using hp₁, by simpa [h₂] using hp₂⟩
  · exact Or.inr ⟨by simpa [h₁] using hp₁, by simpa [h₂] using hp₂⟩
  · exact absurd (h₁.trans h₂.symm) hne

/-- Prefix extensions of prefix-incomparable strings remain prefix-incomparable. -/
theorem incompRel_prefix_of_prefix {σ₁ σ₂ τ₁ τ₂ : List Bool}
    (h : IncompRel (· <+: ·) σ₁ σ₂) (h₁ : σ₁ <+: τ₁) (h₂ : σ₂ <+: τ₂) :
    IncompRel (· <+: ·) τ₁ τ₂ := by
  refine ⟨fun hτ => ?_, fun hτ => ?_⟩
  · rcases le_total σ₁.length σ₂.length with hl | hl
    · exact h.1 (List.prefix_of_prefix_length_le (h₁.trans hτ) h₂ hl)
    · exact h.2 (List.prefix_of_prefix_length_le h₂ (h₁.trans hτ) hl)
  · rcases le_total σ₁.length σ₂.length with hl | hl
    · exact h.1 (List.prefix_of_prefix_length_le h₁ (h₂.trans hτ) hl)
    · exact h.2 (List.prefix_of_prefix_length_le (h₂.trans hτ) h₁ hl)

/-- Two strings extended by the same set are never prefix-incomparable. -/
theorem not_incompRel_prefix_of_extendsBits {G : Set ℕ} {ρ₁ ρ₂ : List Bool}
    (h₁ : G.ExtendsBits ρ₁) (h₂ : G.ExtendsBits ρ₂) :
    ¬IncompRel (· <+: ·) ρ₁ ρ₂ := fun h => by
  rcases le_total ρ₁.length ρ₂.length with hl | hl
  · exact h.1 (h₁.prefix_of_length_le h₂ hl)
  · exact h.2 (h₂.prefix_of_length_le h₁ hl)

/-! ### Indexed partial maps on binary strings -/

/-- Interpret an oracle program `t` relative to a set oracle `C` as a partial map on binary
strings via `Encodable` coding of `List Bool`. -/
noncomputable def evalTree (C : Set ℕ) (t : Code) (σ : List Bool) : Part (List Bool) :=
  (Code.eval C.oracle t (encode σ)).bind fun n => (decode (α := List Bool) n : Part (List Bool))

/-- Unfolding `evalTree`. -/
theorem evalTree_def (C : Set ℕ) (t : Code) (σ : List Bool) :
    evalTree C t σ =
      (Code.eval C.oracle t (encode σ)).bind fun n =>
        (decode (α := List Bool) n : Part (List Bool)) :=
  (rfl)

/-- Membership in `evalTree C t σ`. -/
theorem mem_evalTree_iff {C : Set ℕ} {t : Code} {σ ρ : List Bool} :
    ρ ∈ evalTree C t σ ↔
      ∃ n : ℕ, n ∈ Code.eval C.oracle t (encode σ) ∧ decode (α := List Bool) n = some ρ := by
  simp [evalTree]

/-- Convergence of `evalTree C t σ`. -/
theorem dom_evalTree_iff {C : Set ℕ} {t : Code} {σ : List Bool} :
    (evalTree C t σ).Dom ↔
      ∃ n : ℕ, n ∈ Code.eval C.oracle t (encode σ) ∧ (decode (α := List Bool) n).isSome := by
  constructor
  · intro h
    obtain ⟨ρ, hρ⟩ := Part.dom_iff_mem.1 h
    obtain ⟨n, hn, hd⟩ := mem_evalTree_iff.1 hρ
    exact ⟨n, hn, by simp [hd]⟩
  · rintro ⟨n, hn, hs⟩
    obtain ⟨ρ, hd⟩ := Option.isSome_iff_exists.1 hs
    exact Part.dom_iff_mem.2 ⟨ρ, mem_evalTree_iff.2 ⟨n, hn, hd⟩⟩

/-- The identity program `pair left right` computes `Part.some` as a function tree. -/
@[simp]
theorem evalTree_idCode (C : Set ℕ) (σ : List Bool) :
    evalTree C (Code.pair Code.left Code.right) σ = Part.some σ := by
  ext ρ
  simp [mem_evalTree_iff, eq_comm]

/-- Every indexed partial map `evalTree C t` is recursive in `{C.oracle}`. -/
theorem recursiveIn_evalTree (C : Set ℕ) (t : Code) :
    RecursiveIn {C.oracle} (evalTree C t) := by
  unfold RecursiveIn
  have hdec : Nat.RecursiveIn {C.oracle} fun m : ℕ =>
      ((decode (α := List Bool) m).map encode : Part ℕ) :=
    (Partrec.nat_iff.1 (Computable.ofOption
      (Primrec.option_map (Primrec.decode (α := List Bool))
        (Primrec.encode.comp Primrec.snd).to₂).to_comp)).recursiveIn
  refine (Nat.RecursiveIn.comp hdec
    (Nat.RecursiveIn.comp (Code.recursiveIn_eval C.oracle t) hdec)).of_eq fun n => ?_
  cases h : decode (α := List Bool) n with
  | none =>
    have hnb : Part.none >>= Code.eval C.oracle t = Part.none := Part.bind_none _
    simp [hnb]
  | some σ =>
    ext y
    simp only [Option.map_some, Part.coe_some, PFun.some_bind, Part.bind_eq_bind,
      Part.mem_bind_iff, Part.mem_ofOption, Option.mem_def, Option.map_eq_some_iff,
      Part.bind_some, Part.mem_map_iff, mem_evalTree_iff]
    constructor
    · rintro ⟨m, hm, ρ, hd, rfl⟩
      exact ⟨ρ, ⟨m, hm, hd⟩, rfl⟩
    · rintro ⟨ρ, ⟨m, hm, hd⟩, rfl⟩
      exact ⟨m, hm, ρ, hd, rfl⟩

/-- Every `C`-recursive partial map `List Bool →. List Bool` is represented by an oracle
program. -/
theorem exists_code_evalTree {C : Set ℕ} {T : List Bool →. List Bool}
    (hT : RecursiveIn {C.oracle} T) : ∃ t : Code, evalTree C t = T := by
  obtain ⟨t, ht⟩ := Code.exists_code.1 hT
  refine ⟨t, funext fun σ => ?_⟩
  ext ρ
  rw [mem_evalTree_iff]
  have hσ := congrFun ht (encode σ)
  simp only [Encodable.encodek, Part.coe_some, Part.bind_some] at hσ
  constructor
  · rintro ⟨n, hn, hd⟩
    rw [hσ, Part.mem_map_iff] at hn
    obtain ⟨ρ', hρ', rfl⟩ := hn
    obtain rfl : ρ' = ρ := by simpa using hd
    exact hρ'
  · intro hρ
    refine ⟨encode ρ, ?_, Encodable.encodek ρ⟩
    rw [hσ]
    exact Part.mem_map encode hρ

/-- Soundness of bounded evaluation against `setAnswers C` for `evalTree`. -/
theorem mem_evalTree_of_evaln {C : Set ℕ} {t : Code} {σ ρ : List Bool} {k : ℕ} {h : Code.Halt}
    (hh : Code.evaln (Code.setAnswers C) k t (encode σ) = some h)
    (hdec : decode (α := List Bool) h.output = some ρ) :
    ρ ∈ evalTree C t σ :=
  mem_evalTree_iff.2 ⟨h.output, Code.evaln_sound hh (by simp), hdec⟩

/-- Completeness of bounded evaluation against `setAnswers C` for `evalTree`. -/
theorem exists_evaln_of_mem_evalTree {C : Set ℕ} {t : Code} {σ ρ : List Bool}
    (hρ : ρ ∈ evalTree C t σ) :
    ∃ k h, Code.evaln (Code.setAnswers C) k t (encode σ) = some h ∧
      decode (α := List Bool) h.output = some ρ := by
  obtain ⟨n, hn, hdec⟩ := mem_evalTree_iff.1 hρ
  obtain ⟨k, h, hh, rfl⟩ := Code.exists_evaln_eq_some_of_mem_eval (σ := Code.setAnswers C)
    (by simp) hn
  exact ⟨k, h, hh, hdec⟩

/-- Completeness of bounded evaluation against a finite prefix of `C.indicator 1` for
`evalTree`. -/
theorem exists_evaln_range_map_of_mem_evalTree {C : Set ℕ} {t : Code} {σ ρ : List Bool}
    (hρ : ρ ∈ evalTree C t σ) :
    ∃ k h,
      Code.evaln (fun z => ((List.range k).map (C.indicator 1))[z]?) k t (encode σ) = some h ∧
        decode (α := List Bool) h.output = some ρ := by
  obtain ⟨n, hn, hdec⟩ := mem_evalTree_iff.1 hρ
  rw [C.oracle_eq_indicator] at hn
  obtain ⟨k, h, hh, rfl⟩ := Code.mem_eval_iff_exists_evaln_range_map.1 hn
  exact ⟨k, h, hh, hdec⟩

/-! ### Binary function trees -/

/-- A partial map `T : List Bool →. List Bool` is a **binary function tree** when its domain is
prefix-closed, it is monotone for the prefix order, and it sends sibling extensions `σ ++ [false]`
and `σ ++ [true]` to prefix-incomparable strings whenever both converge (Shore, Def. 9.2.1). -/
structure IsFunctionTree (T : List Bool →. List Bool) : Prop where
  /-- The domain of `T` is closed under prefixes. -/
  dom_of_prefix : ∀ ⦃σ τ : List Bool⦄, σ <+: τ → (T τ).Dom → (T σ).Dom
  /-- `T` preserves the prefix order on its domain. -/
  prefix_of_prefix : ∀ ⦃σ τ ρ₁ ρ₂ : List Bool⦄, σ <+: τ → ρ₁ ∈ T σ → ρ₂ ∈ T τ → ρ₁ <+: ρ₂
  /-- Outputs at sibling extensions are prefix-incomparable. -/
  incomparable_concat : ∀ ⦃σ ρ₀ ρ₁ : List Bool⦄,
    ρ₀ ∈ T (σ ++ [false]) → ρ₁ ∈ T (σ ++ [true]) → IncompRel (· <+: ·) ρ₀ ρ₁

/-- The identity map `Part.some` is a binary function tree. -/
theorem isFunctionTree_some : IsFunctionTree (Part.some : List Bool →. List Bool) where
  dom_of_prefix _ _ _ _ := trivial
  prefix_of_prefix _ _ _ _ hστ h₁ h₂ := by
    simp only [Part.mem_some_iff] at h₁ h₂
    rwa [h₁, h₂]
  incomparable_concat σ ρ₀ ρ₁ h₀ h₁ := by
    simp only [Part.mem_some_iff] at h₀ h₁
    subst h₀ h₁
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      have := h.eq_of_length (by simp) <;>
      simp at this

namespace IsFunctionTree

variable {T : List Bool →. List Bool}

/-- Prefix-incomparable inputs to a binary function tree yield prefix-incomparable outputs. -/
theorem incomparable_of_incomparable (hT : IsFunctionTree T) {σ₁ σ₂ ρ₁ ρ₂ : List Bool}
    (hinc : IncompRel (· <+: ·) σ₁ σ₂) (h₁ : ρ₁ ∈ T σ₁) (h₂ : ρ₂ ∈ T σ₂) :
    IncompRel (· <+: ·) ρ₁ ρ₂ := by
  obtain ⟨η, ⟨hp₁, hp₂⟩ | ⟨hp₁, hp₂⟩⟩ := exists_commonPrefix_concat_of_incompRel hinc
  · obtain ⟨a₀, ha₀⟩ := Part.dom_iff_mem.1 (hT.dom_of_prefix hp₁ (Part.dom_iff_mem.2 ⟨ρ₁, h₁⟩))
    obtain ⟨a₁, ha₁⟩ := Part.dom_iff_mem.1 (hT.dom_of_prefix hp₂ (Part.dom_iff_mem.2 ⟨ρ₂, h₂⟩))
    exact incompRel_prefix_of_prefix (hT.incomparable_concat ha₀ ha₁)
      (hT.prefix_of_prefix hp₁ ha₀ h₁) (hT.prefix_of_prefix hp₂ ha₁ h₂)
  · obtain ⟨a₁, ha₁⟩ := Part.dom_iff_mem.1 (hT.dom_of_prefix hp₁ (Part.dom_iff_mem.2 ⟨ρ₁, h₁⟩))
    obtain ⟨a₀, ha₀⟩ := Part.dom_iff_mem.1 (hT.dom_of_prefix hp₂ (Part.dom_iff_mem.2 ⟨ρ₂, h₂⟩))
    exact incompRel_prefix_of_prefix (hT.incomparable_concat ha₀ ha₁).symm
      (hT.prefix_of_prefix hp₁ ha₁ h₁) (hT.prefix_of_prefix hp₂ ha₀ h₂)

/-- Outputs extended by the same set must come from prefix-comparable inputs. -/
theorem comparable_of_extendsBits (hT : IsFunctionTree T) {G : Set ℕ} {σ₁ σ₂ ρ₁ ρ₂ : List Bool}
    (h₁ : ρ₁ ∈ T σ₁) (h₂ : ρ₂ ∈ T σ₂) (he₁ : G.ExtendsBits ρ₁) (he₂ : G.ExtendsBits ρ₂) :
    σ₁ <+: σ₂ ∨ σ₂ <+: σ₁ := by
  by_contra h
  push Not at h
  exact not_incompRel_prefix_of_extendsBits he₁ he₂ (hT.incomparable_of_incomparable h h₁ h₂)

/-- If both sibling extensions `σ ++ [b]` and `σ ++ [!b]` lie in the domain of `T`, the output
at `σ ++ [b]` is strictly longer than the output at `σ`. -/
theorem length_lt_of_concat_dom_both (hT : IsFunctionTree T) {σ ρ ρ' : List Bool} {b : Bool}
    (hρ : ρ ∈ T σ) (hρ' : ρ' ∈ T (σ ++ [b])) (hother : (T (σ ++ [!b])).Dom) :
    ρ.length < ρ'.length := by
  obtain ⟨ρ'', hρ''⟩ := Part.dom_iff_mem.1 hother
  have hp₁ : ρ <+: ρ' := hT.prefix_of_prefix (List.prefix_append σ [b]) hρ hρ'
  have hp₂ : ρ <+: ρ'' := hT.prefix_of_prefix (List.prefix_append σ [!b]) hρ hρ''
  have hlt : ρ.length ≤ ρ'.length := hp₁.length_le
  refine lt_of_le_of_ne hlt fun heq => ?_
  have hr : ρ = ρ' := hp₁.eq_of_length heq
  rw [← hr] at hρ'
  cases b
  · exact (hT.incomparable_concat hρ' hρ'').1 hp₂
  · exact (hT.incomparable_concat hρ'' hρ').2 hp₂

/-- On an equiconvergent binary function tree, every output is at least as long as its input. -/
theorem length_le_of_equiconvergent (hT : IsFunctionTree T)
    (heq : ∀ σ, (T (σ ++ [false])).Dom ↔ (T (σ ++ [true])).Dom)
    {σ ρ : List Bool} (hρ : ρ ∈ T σ) : σ.length ≤ ρ.length := by
  induction σ using List.reverseRecOn generalizing ρ with
  | nil => simp
  | append_singleton σ b ih =>
    have hdomσ : (T σ).Dom := hT.dom_of_prefix (List.prefix_append σ [b])
      (Part.dom_iff_mem.2 ⟨ρ, hρ⟩)
    obtain ⟨ρ₀, hρ₀⟩ := Part.dom_iff_mem.1 hdomσ
    have hother : (T (σ ++ [!b])).Dom := by
      cases b
      · exact (heq σ).1 (Part.dom_iff_mem.2 ⟨ρ, hρ⟩)
      · exact (heq σ).2 (Part.dom_iff_mem.2 ⟨ρ, hρ⟩)
    have hlt := hT.length_lt_of_concat_dom_both hρ₀ hρ hother
    have hih := ih hρ₀
    simp only [List.length_append, List.length_singleton]
    omega

end IsFunctionTree

/-! ### Total trees, paths, subtrees, and full subtrees -/

/-- A partial map `T : List Bool →. List Bool` is a **total tree** when it converges on every
binary string. -/
def IsTotalTree (T : List Bool →. List Bool) : Prop :=
  ∀ σ : List Bool, (T σ).Dom

/-- Unfolding `IsTotalTree`. -/
theorem isTotalTree_def (T : List Bool →. List Bool) :
    IsTotalTree T ↔ ∀ σ : List Bool, (T σ).Dom :=
  Iff.rfl

/-- `Part.some` is a total tree. -/
theorem isTotalTree_some : IsTotalTree (Part.some : List Bool →. List Bool) :=
  fun _ => trivial

/-- On a total binary function tree, every output is at least as long as its input. -/
theorem IsFunctionTree.length_le_of_isTotalTree {T : List Bool →. List Bool}
    (hT : IsFunctionTree T) (htot : IsTotalTree T) {σ ρ : List Bool} (hρ : ρ ∈ T σ) :
    σ.length ≤ ρ.length :=
  hT.length_le_of_equiconvergent (fun _ => ⟨fun _ => htot _, fun _ => htot _⟩) hρ

/-- A set `G : Set ℕ` is a **path** through `T` when it extends arbitrarily long outputs of `T`. -/
def IsPath (T : List Bool →. List Bool) (G : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ σ : List Bool, ∃ ρ ∈ T σ, G.ExtendsBits ρ ∧ n ≤ ρ.length

/-- Unfolding `IsPath`. -/
theorem isPath_def (T : List Bool →. List Bool) (G : Set ℕ) :
    IsPath T G ↔ ∀ n : ℕ, ∃ σ : List Bool, ∃ ρ ∈ T σ, G.ExtendsBits ρ ∧ n ≤ ρ.length :=
  Iff.rfl

/-- Every set is a path through the identity tree `Part.some`. -/
theorem isPath_some (G : Set ℕ) : IsPath (Part.some : List Bool →. List Bool) G := by
  classical
  intro n
  exact ⟨(List.range n).map fun z => decide (z ∈ G),
    (List.range n).map fun z => decide (z ∈ G), Part.mem_some _, Set.extendsBits_map_range G n,
    by simp⟩

namespace IsFunctionTree

variable {T : List Bool →. List Bool} {G : Set ℕ}

/-- Any path through a binary function tree extends the tree's root output. -/
theorem exists_mem_nil_of_isPath (hT : IsFunctionTree T) (hG : IsPath T G) :
    ∃ ρ ∈ T [], G.ExtendsBits ρ := by
  obtain ⟨σ, ρ, hρ, he, -⟩ := hG 0
  obtain ⟨ρ₀, hρ₀⟩ := Part.dom_iff_mem.1 (hT.dom_of_prefix (List.nil_prefix)
    (Part.dom_iff_mem.2 ⟨ρ, hρ⟩))
  exact ⟨ρ₀, hρ₀, he.of_prefix (hT.prefix_of_prefix List.nil_prefix hρ₀ hρ)⟩

/-- Along a binary function tree, any node whose output is extended by a path `G` has a child
whose output is also extended by `G`. -/
theorem exists_concat_of_isPath (hT : IsFunctionTree T) (hG : IsPath T G)
    {σ ρ : List Bool} (hρ : ρ ∈ T σ) (he : G.ExtendsBits ρ) :
    ∃ b : Bool, ∃ ρ' ∈ T (σ ++ [b]), G.ExtendsBits ρ' := by
  obtain ⟨τ, ρτ, hρτ, heτ, hlen⟩ := hG (ρ.length + 1)
  have hne : τ ≠ σ := by
    intro h
    subst h
    have := Part.mem_unique hρ hρτ
    subst this
    omega
  rcases hT.comparable_of_extendsBits hρ hρτ he heτ with hp | hp
  · obtain ⟨δ, rfl⟩ := hp
    cases δ with
    | nil => simp at hne
    | cons b δ =>
      have hp' : σ ++ [b] <+: σ ++ b :: δ :=
        List.prefix_append_right_inj σ |>.2 (List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩)
      obtain ⟨ρ', hρ'⟩ := Part.dom_iff_mem.1
        (hT.dom_of_prefix hp' (Part.dom_iff_mem.2 ⟨ρτ, hρτ⟩))
      exact ⟨b, ρ', hρ', heτ.of_prefix (hT.prefix_of_prefix hp' hρ' hρτ)⟩
  · have hpref : ρτ <+: ρ := hT.prefix_of_prefix hp hρτ hρ
    have := hpref.length_le
    omega

/-- On an equiconvergent binary function tree, a set is a path iff it extends the outputs along
some infinite binary branch. -/
theorem isPath_iff_exists_branch_of_equiconvergent (hT : IsFunctionTree T)
    (heq : ∀ σ, (T (σ ++ [false])).Dom ↔ (T (σ ++ [true])).Dom) :
    IsPath T G ↔ ∃ f : ℕ → Bool, ∀ n, ∃ ρ ∈ T ((List.range n).map f), G.ExtendsBits ρ := by
  constructor
  · intro hG
    let step : {p : List Bool × List Bool // p.2 ∈ T p.1 ∧ G.ExtendsBits p.2} →
        {p : List Bool × List Bool // p.2 ∈ T p.1 ∧ G.ExtendsBits p.2} × Bool := fun s =>
      let ex := hT.exists_concat_of_isPath hG s.property.1 s.property.2
      let b := ex.choose
      let ρ' := ex.choose_spec.choose
      (⟨(s.val.1 ++ [b], ρ'), ex.choose_spec.choose_spec.1, ex.choose_spec.choose_spec.2⟩, b)
    have h0 := hT.exists_mem_nil_of_isPath hG
    let init : {p : List Bool × List Bool // p.2 ∈ T p.1 ∧ G.ExtendsBits p.2} :=
      ⟨([], h0.choose), h0.choose_spec.1, h0.choose_spec.2⟩
    let seq : ℕ → {p : List Bool × List Bool // p.2 ∈ T p.1 ∧ G.ExtendsBits p.2} :=
      Nat.rec init fun _ s => (step s).1
    let f : ℕ → Bool := fun n => (step (seq n)).2
    refine ⟨f, fun n => ?_⟩
    have hfst : (seq n).val.1 = (List.range n).map f := by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [seq, List.range_succ, List.map_append, List.map_singleton, ← ih]
        rfl
    exact ⟨(seq n).val.2, hfst ▸ (seq n).property.1, (seq n).property.2⟩
  · rintro ⟨f, hf⟩ n
    obtain ⟨ρ, hρ, he⟩ := hf n
    exact ⟨(List.range n).map f, ρ, hρ, he, by
      simpa using hT.length_le_of_equiconvergent heq hρ⟩

end IsFunctionTree

/-- `S` is a **subtree** of `T` when every output of `S` occurs as an output of `T`
(Shore, Def. 9.2.10). -/
def IsSubtree (S T : List Bool →. List Bool) : Prop :=
  ∀ σ ρ, ρ ∈ S σ → ∃ τ, ρ ∈ T τ

/-- Unfolding `IsSubtree`. -/
theorem isSubtree_def (S T : List Bool →. List Bool) :
    IsSubtree S T ↔ ∀ σ ρ, ρ ∈ S σ → ∃ τ, ρ ∈ T τ :=
  Iff.rfl

/-- `IsSubtree` is reflexive. -/
theorem IsSubtree.refl (T : List Bool →. List Bool) : IsSubtree T T :=
  fun σ _ h => ⟨σ, h⟩

/-- `IsSubtree` is transitive. -/
theorem IsSubtree.trans {R S T : List Bool →. List Bool} (hRS : IsSubtree R S)
    (hST : IsSubtree S T) : IsSubtree R T := by
  intro σ ρ hρ
  obtain ⟨τ, hτ⟩ := hRS σ ρ hρ
  exact hST τ ρ hτ

/-- Every path through a subtree is a path through the ambient tree. -/
theorem IsSubtree.isPath {S T : List Bool →. List Bool} {G : Set ℕ}
    (hST : IsSubtree S T) (hG : IsPath S G) : IsPath T G := by
  intro n
  obtain ⟨σ, ρ, hρ, he, hlen⟩ := hG n
  obtain ⟨τ, hτ⟩ := hST σ ρ hρ
  exact ⟨τ, ρ, hτ, he, hlen⟩

/-- The **full subtree** `Fu(T, σ₀)` of `T` above `σ₀`: `τ ↦ T (σ₀ ++ τ)`. -/
def fullSubtree (T : List Bool →. List Bool) (σ₀ : List Bool) : List Bool →. List Bool :=
  fun τ => T (σ₀ ++ τ)

/-- Applying `fullSubtree`. -/
@[simp]
theorem fullSubtree_apply (T : List Bool →. List Bool) (σ₀ τ : List Bool) :
    fullSubtree T σ₀ τ = T (σ₀ ++ τ) :=
  (rfl)

/-- The full subtree above `[]` is `T` itself. -/
@[simp]
theorem fullSubtree_nil (T : List Bool →. List Bool) : fullSubtree T [] = T := by
  funext τ
  simp [fullSubtree]

/-- Taking full subtrees composes by appending the base nodes. -/
theorem fullSubtree_append (T : List Bool →. List Bool) (σ₀ σ₁ : List Bool) :
    fullSubtree (fullSubtree T σ₀) σ₁ = fullSubtree T (σ₀ ++ σ₁) := by
  funext τ
  simp [fullSubtree, List.append_assoc]

/-- Every full subtree of a binary function tree is a binary function tree. -/
theorem IsFunctionTree.fullSubtree {T : List Bool →. List Bool} (hT : IsFunctionTree T)
    (σ₀ : List Bool) : IsFunctionTree (fullSubtree T σ₀) where
  dom_of_prefix _ _ hστ hdom :=
    hT.dom_of_prefix ((List.prefix_append_right_inj σ₀).2 hστ) hdom
  prefix_of_prefix _ _ _ _ hστ h₁ h₂ :=
    hT.prefix_of_prefix ((List.prefix_append_right_inj σ₀).2 hστ) h₁ h₂
  incomparable_concat σ ρ₀ ρ₁ h₀ h₁ := by
    have h₀' : ρ₀ ∈ T ((σ₀ ++ σ) ++ [false]) := by simpa [List.append_assoc] using h₀
    have h₁' : ρ₁ ∈ T ((σ₀ ++ σ) ++ [true]) := by simpa [List.append_assoc] using h₁
    exact hT.incomparable_concat h₀' h₁'

/-- Every full subtree of a total tree is a total tree. -/
theorem IsTotalTree.fullSubtree {T : List Bool →. List Bool} (htot : IsTotalTree T)
    (σ₀ : List Bool) : IsTotalTree (fullSubtree T σ₀) :=
  fun τ => htot (σ₀ ++ τ)

/-- Every full subtree of `T` is a subtree of `T`. -/
theorem isSubtree_fullSubtree (T : List Bool →. List Bool) (σ₀ : List Bool) :
    IsSubtree (fullSubtree T σ₀) T :=
  fun τ _ hρ => ⟨σ₀ ++ τ, hρ⟩

/-- A set is a path through `fullSubtree T σ₀` exactly when it is a path through `T` extending
the output of `T` at `σ₀`. -/
theorem IsFunctionTree.isPath_fullSubtree_iff {T : List Bool →. List Bool} {G : Set ℕ}
    {σ₀ ρ₀ : List Bool} (hT : IsFunctionTree T) (hρ₀ : ρ₀ ∈ T σ₀) :
    IsPath (FunctionTree.fullSubtree T σ₀) G ↔ IsPath T G ∧ G.ExtendsBits ρ₀ := by
  constructor
  · intro hG
    refine ⟨(isSubtree_fullSubtree T σ₀).isPath hG, ?_⟩
    obtain ⟨ρ, hρ, he⟩ := (IsFunctionTree.fullSubtree hT σ₀).exists_mem_nil_of_isPath hG
    simp only [fullSubtree_apply, List.append_nil] at hρ
    exact (Part.mem_unique hρ₀ hρ) ▸ he
  · rintro ⟨hG, he₀⟩ n
    obtain ⟨τ, ρ, hρ, he, hlen⟩ := hG (max n ρ₀.length)
    rcases hT.comparable_of_extendsBits hρ₀ hρ he₀ he with ⟨δ, rfl⟩ | hp
    · exact ⟨δ, ρ, hρ, he, (le_max_left _ _).trans hlen⟩
    · have hpref := hT.prefix_of_prefix hp hρ hρ₀
      have hlen_eq : ρ.length = ρ₀.length :=
        le_antisymm hpref.length_le ((le_max_right _ _).trans hlen)
      have hρeq : ρ = ρ₀ := hpref.eq_of_length hlen_eq
      exact ⟨[], ρ₀, by simpa using hρ₀, he₀, (le_max_left n ρ₀.length).trans (hρeq ▸ hlen)⟩

/-! ### Uniform index compiler for full subtrees -/

/-- Query-free program appending two encoded binary strings. -/
private noncomputable def appendListCode : Code :=
  (Code.exists_code_of_computable₂
    (f := fun a b : List Bool => a ++ b) Primrec.list_append.to_comp).choose

private theorem eval_appendListCode (O : ℕ →. ℕ) (a b : List Bool) :
    Code.eval O appendListCode (Nat.pair (encode a) (encode b)) = Part.some (encode (a ++ b)) :=
  (Code.exists_code_of_computable₂
    (f := fun a b : List Bool => a ++ b) Primrec.list_append.to_comp).choose_spec O a b

/-- Primitive recursive index compiler for the full subtree `Fu(T, σ₀)`. -/
noncomputable def fullSubtreeCode (t : Code) (σ₀ : List Bool) : Code :=
  Code.comp t (appendListCode.curry (encode σ₀))

/-- `fullSubtreeCode` is primitive recursive in both the tree index and the base string. -/
theorem primrec₂_fullSubtreeCode : Primrec₂ fullSubtreeCode :=
  Code.primrec₂_comp.comp Primrec.fst <|
    Code.primrec₂_curry.comp (Primrec.const appendListCode) (Primrec.encode.comp Primrec.snd)

/-- `fullSubtreeCode t σ₀` computes `fullSubtree (evalTree C t) σ₀`, uniformly in `C`. -/
@[simp]
theorem evalTree_fullSubtreeCode (C : Set ℕ) (t : Code) (σ₀ τ : List Bool) :
    evalTree C (fullSubtreeCode t σ₀) τ = fullSubtree (evalTree C t) σ₀ τ := by
  simp [evalTree, fullSubtreeCode, fullSubtree, Code.eval_comp, Code.eval_curry,
    eval_appendListCode, PFun.some_bind]

end TauCeti.FunctionTree
