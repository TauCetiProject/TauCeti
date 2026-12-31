/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.BitString
public import TauCeti.Computability.SingleOracle.Combinators
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Universal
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
* `TauCeti.FunctionTree.IsTotalTree`: predicate asserting that `T` is a total binary function
  tree.
* `TauCeti.FunctionTree.IsPath`: predicate asserting that a set `G : Set ℕ` extends arbitrarily
  long outputs of `T`.
* `TauCeti.FunctionTree.IsSubtree`: predicate asserting that every output of `S` is an output of
  `T`.
* `TauCeti.FunctionTree.fullSubtree`: the subtree `τ ↦ T (σ₀ ++ τ)` above `σ₀`.
* `TauCeti.FunctionTree.fullSubtreeCode`: primitive recursive index compiler for `fullSubtree`.

## Main results

* `TauCeti.FunctionTree.exists_code_evalTree`: every `C`-recursive partial map
  `List Bool →. List Bool` is represented by a program.
* `TauCeti.FunctionTree.IsFunctionTree.incompRel_of_incompRel`: prefix-incomparable inputs
  yield prefix-incomparable outputs.
* `TauCeti.FunctionTree.IsFunctionTree.length_le_of_equiconvergent`: on an equiconvergent tree
  (in particular, any total tree), outputs are at least as long as their inputs.
* `TauCeti.FunctionTree.IsFunctionTree.exists_branch_of_isPath`: every path through a binary
  function tree extends the outputs along an infinite binary branch.
* `TauCeti.FunctionTree.IsFunctionTree.isPath_iff_exists_branch_of_equiconvergent`: on an
  equiconvergent tree, paths are precisely the sets extending all outputs along an infinite
  binary branch.
* `TauCeti.FunctionTree.exists_mem_evaln_oracleJoinBits_of_isPath`: finite-witness completeness
  for oracle computations along a path through a tree.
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
  rw [evalTree_def]
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := Part.bind_dom.1 h
    exact ⟨_, Part.get_mem h₁, (Part.ofOption_dom _).1 h₂⟩
  · rintro ⟨n, hn, hs⟩
    rw [Part.bind_of_mem hn]
    exact (Part.ofOption_dom _).2 hs

/-- The identity program `pair left right` computes `Part.some` as a function tree. -/
@[simp]
theorem evalTree_pair_left_right (C : Set ℕ) :
    evalTree C (Code.pair Code.left Code.right) = Part.some := by
  funext σ; ext ρ
  simp [mem_evalTree_iff, eq_comm]

/-- `evalTree C` is uniformly `C`-recursive in the program index and input string. -/
theorem recursiveIn₂_evalTree (C : Set ℕ) :
    RecursiveIn₂ {C.oracle} (evalTree C) := by
  have hev : RecursiveIn₂ {C.oracle} (Code.eval C.oracle) := by
    rw [C.oracle_eq_indicator]
    exact Code.recursiveIn₂_eval (C.indicator 1)
  exact (hev.comp (Primrec.fst.pair (Primrec.encode.comp Primrec.snd)).computableIn).bind
    ((Computable.ofOption (Primrec.decode (α := List Bool)).to_comp).recursiveIn.comp
      ComputableIn.snd)

/-- Every indexed partial map `evalTree C t` is recursive in `{C.oracle}`. -/
theorem recursiveIn_evalTree (C : Set ℕ) (t : Code) :
    RecursiveIn {C.oracle} (evalTree C t) :=
  (recursiveIn₂_evalTree C).comp ((ComputableIn.const t).pair ComputableIn.id)

/-- Every `C`-recursive partial map `List Bool →. List Bool` is represented by an oracle
program. -/
theorem exists_code_evalTree {C : Set ℕ} {T : List Bool →. List Bool}
    (hT : RecursiveIn {C.oracle} T) : ∃ t : Code, evalTree C t = T := by
  obtain ⟨t, ht⟩ := Code.exists_code.1 hT
  refine ⟨t, funext fun σ => ?_⟩
  rw [evalTree_def, congrFun ht (encode σ)]
  simp only [Encodable.encodek, Part.coe_some, Part.bind_some, Part.bind_map,
    Part.bind_some_right]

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
  incompRel_concat : ∀ ⦃σ ρ₀ ρ₁ : List Bool⦄,
    ρ₀ ∈ T (σ ++ [false]) → ρ₁ ∈ T (σ ++ [true]) → IncompRel (· <+: ·) ρ₀ ρ₁

/-- The identity map `Part.some` is a binary function tree. -/
@[simp]
theorem isFunctionTree_some : IsFunctionTree (Part.some : List Bool →. List Bool) where
  dom_of_prefix _ _ _ _ := trivial
  prefix_of_prefix _ _ _ _ hστ h₁ h₂ := by
    simp only [Part.mem_some_iff] at h₁ h₂
    rwa [h₁, h₂]
  incompRel_concat σ ρ₀ ρ₁ h₀ h₁ := by
    simp only [Part.mem_some_iff] at h₀ h₁
    subst h₀ h₁
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      have := h.eq_of_length (by simp) <;>
      simp at this

namespace IsFunctionTree

variable {T : List Bool →. List Bool}

/-- Prefix-incomparable inputs to a binary function tree yield prefix-incomparable outputs. -/
theorem incompRel_of_incompRel (hT : IsFunctionTree T) {σ₁ σ₂ ρ₁ ρ₂ : List Bool}
    (hinc : IncompRel (· <+: ·) σ₁ σ₂) (h₁ : ρ₁ ∈ T σ₁) (h₂ : ρ₂ ∈ T σ₂) :
    IncompRel (· <+: ·) ρ₁ ρ₂ := by
  obtain ⟨η, a, b, hab, hp₁, hp₂⟩ := hinc.exists_commonPrefix_concat
  obtain ⟨a₁, ha₁⟩ := Part.dom_iff_mem.1 (hT.dom_of_prefix hp₁ (Part.dom_iff_mem.2 ⟨ρ₁, h₁⟩))
  obtain ⟨a₂, ha₂⟩ := Part.dom_iff_mem.1 (hT.dom_of_prefix hp₂ (Part.dom_iff_mem.2 ⟨ρ₂, h₂⟩))
  have hρ₁ : a₁ <+: ρ₁ := hT.prefix_of_prefix hp₁ ha₁ h₁
  have hρ₂ : a₂ <+: ρ₂ := hT.prefix_of_prefix hp₂ ha₂ h₂
  cases a <;> cases b
  · exact (hab rfl).elim
  · exact (hT.incompRel_concat ha₁ ha₂).of_prefix hρ₁ hρ₂
  · exact (hT.incompRel_concat ha₂ ha₁).symm.of_prefix hρ₁ hρ₂
  · exact (hab rfl).elim

/-- Outputs extended by the same set must come from prefix-comparable inputs. -/
theorem prefix_or_prefix_of_extendsBits (hT : IsFunctionTree T) {G : Set ℕ}
    {σ₁ σ₂ ρ₁ ρ₂ : List Bool}
    (h₁ : ρ₁ ∈ T σ₁) (h₂ : ρ₂ ∈ T σ₂) (he₁ : G.ExtendsBits ρ₁) (he₂ : G.ExtendsBits ρ₂) :
    σ₁ <+: σ₂ ∨ σ₂ <+: σ₁ := by
  by_contra h
  push Not at h
  exact he₁.not_incompRel_prefix he₂ (hT.incompRel_of_incompRel h h₁ h₂)

/-- If both sibling extensions `σ ++ [b]` and `σ ++ [!b]` lie in the domain of `T`, the output
at `σ ++ [b]` is strictly longer than the output at `σ`. -/
theorem length_lt_of_dom_concat_not (hT : IsFunctionTree T) {σ ρ ρ' : List Bool} {b : Bool}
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
  · exact (hT.incompRel_concat hρ' hρ'').1 hp₂
  · exact (hT.incompRel_concat hρ'' hρ').2 hp₂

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
    have hlt := hT.length_lt_of_dom_concat_not hρ₀ hρ hother
    have hih := ih hρ₀
    simp only [List.length_append, List.length_singleton]
    omega

end IsFunctionTree

/-! ### Total trees, paths, subtrees, and full subtrees -/

/-- A **total binary function tree** is a binary function tree that converges on every binary
string. -/
structure IsTotalTree (T : List Bool →. List Bool) : Prop extends IsFunctionTree T where
  /-- `T` converges on every binary string. -/
  dom : ∀ σ : List Bool, (T σ).Dom

/-- `Part.some` is a total binary function tree. -/
@[simp]
theorem isTotalTree_some : IsTotalTree (Part.some : List Bool →. List Bool) where
  toIsFunctionTree := isFunctionTree_some
  dom _ := trivial

/-- On a total binary function tree, every output is at least as long as its input. -/
theorem IsTotalTree.length_le {T : List Bool →. List Bool}
    (htot : IsTotalTree T) {σ ρ : List Bool} (hρ : ρ ∈ T σ) :
    σ.length ≤ ρ.length :=
  htot.length_le_of_equiconvergent (fun _ => ⟨fun _ => htot.dom _, fun _ => htot.dom _⟩) hρ

/-- A set `G : Set ℕ` is a **path** through `T` when it extends arbitrarily long outputs of `T`. -/
def IsPath (T : List Bool →. List Bool) (G : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ σ : List Bool, ∃ ρ ∈ T σ, G.ExtendsBits ρ ∧ n ≤ ρ.length

/-- Unfolding `IsPath`. -/
theorem isPath_def (T : List Bool →. List Bool) (G : Set ℕ) :
    IsPath T G ↔ ∀ n : ℕ, ∃ σ : List Bool, ∃ ρ ∈ T σ, G.ExtendsBits ρ ∧ n ≤ ρ.length :=
  Iff.rfl

/-- Every set is a path through the identity tree `Part.some`. -/
@[simp]
theorem isPath_some (G : Set ℕ) : IsPath (Part.some : List Bool →. List Bool) G := by
  classical
  intro n
  exact ⟨(List.range n).map fun z => decide (z ∈ G),
    (List.range n).map fun z => decide (z ∈ G), Part.mem_some _, Set.extendsBits_map_range G n,
    by simp⟩

/-- If `y ∈ eval (C.join G).oracle c x` and `G` is a path through `T`, some output of `T`
extended by `G` certifies `y` via bounded evaluation against `C.oracleJoinBits ρ`. -/
theorem exists_mem_evaln_oracleJoinBits_of_isPath {C G : Set ℕ} {c : Code}
    {T : List Bool →. List Bool} (hG : IsPath T G) {x y : ℕ}
    (hy : y ∈ Code.eval (C.join G).oracle c x) :
    ∃ (σ ρ : List Bool) (k : ℕ) (d : Code.Halt),
      ρ ∈ T σ ∧ G.ExtendsBits ρ ∧
        Code.evaln (Code.bitAnswers (C.oracleJoinBits ρ)) k c x = some d ∧ d.output = y := by
  obtain ⟨δ, k, d, hδ, hd, hout⟩ :=
    Code.exists_append_evaln_bitAnswers_of_mem_eval_oracle (A := C.join G) (σ := [])
      (Set.extendsBits_nil _) hy
  rw [List.nil_append] at hδ hd
  obtain ⟨σ, ρ, hρ, he, hlen⟩ := (isPath_def T G).1 hG δ.length
  have hpre : δ <+: C.oracleJoinBits ρ :=
    hδ.prefix_of_length_le he.join_oracleJoinBits (by rw [Set.length_oracleJoinBits]; omega)
  exact ⟨σ, ρ, k, d, hρ, he, Code.evaln_bitAnswers_of_prefix hpre hd, hout⟩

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
  rcases hT.prefix_or_prefix_of_extendsBits hρ hρτ he heτ with hp | hp
  · have hlt : σ.length < τ.length :=
      lt_of_le_of_ne hp.length_le fun hl => hne (hp.eq_of_length hl).symm
    have hp' : σ ++ [τ.get ⟨σ.length, hlt⟩] <+: τ := List.concat_get_prefix hp hlt
    obtain ⟨ρ', hρ'⟩ := Part.dom_iff_mem.1
      (hT.dom_of_prefix hp' (Part.dom_iff_mem.2 ⟨ρτ, hρτ⟩))
    exact ⟨τ.get ⟨σ.length, hlt⟩, ρ', hρ', heτ.of_prefix (hT.prefix_of_prefix hp' hρ' hρτ)⟩
  · have hpref : ρτ <+: ρ := hT.prefix_of_prefix hp hρτ hρ
    have := hpref.length_le
    omega

/-- Every path through a binary function tree extends the outputs along some infinite binary
branch. -/
theorem exists_branch_of_isPath (hT : IsFunctionTree T) (hG : IsPath T G) :
    ∃ f : ℕ → Bool, ∀ n, ∃ ρ ∈ T ((List.range n).map f), G.ExtendsBits ρ := by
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

/-- On an equiconvergent binary function tree, a set is a path iff it extends the outputs along
some infinite binary branch. -/
theorem isPath_iff_exists_branch_of_equiconvergent (hT : IsFunctionTree T)
    (heq : ∀ σ, (T (σ ++ [false])).Dom ↔ (T (σ ++ [true])).Dom) :
    IsPath T G ↔ ∃ f : ℕ → Bool, ∀ n, ∃ ρ ∈ T ((List.range n).map f), G.ExtendsBits ρ := by
  refine ⟨hT.exists_branch_of_isPath, fun ⟨f, hf⟩ n => ?_⟩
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
@[simp]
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
@[simp]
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
  incompRel_concat σ ρ₀ ρ₁ h₀ h₁ := by
    have h₀' : ρ₀ ∈ T ((σ₀ ++ σ) ++ [false]) := by simpa [List.append_assoc] using h₀
    have h₁' : ρ₁ ∈ T ((σ₀ ++ σ) ++ [true]) := by simpa [List.append_assoc] using h₁
    exact hT.incompRel_concat h₀' h₁'

/-- Every full subtree of a total binary function tree is a total binary function tree. -/
theorem IsTotalTree.fullSubtree {T : List Bool →. List Bool} (htot : IsTotalTree T)
    (σ₀ : List Bool) : IsTotalTree (fullSubtree T σ₀) where
  toIsFunctionTree := htot.toIsFunctionTree.fullSubtree σ₀
  dom τ := htot.dom (σ₀ ++ τ)

/-- Every full subtree of `T` is a subtree of `T`. -/
@[simp]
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
    rcases hT.prefix_or_prefix_of_extendsBits hρ₀ hρ he₀ he with ⟨δ, rfl⟩ | hp
    · exact ⟨δ, ρ, hρ, he, (le_max_left _ _).trans hlen⟩
    · have hpref := hT.prefix_of_prefix hp hρ hρ₀
      have hlen_eq : ρ.length = ρ₀.length :=
        le_antisymm hpref.length_le ((le_max_right _ _).trans hlen)
      have hρeq : ρ = ρ₀ := hpref.eq_of_length hlen_eq
      exact ⟨[], ρ₀, by simpa using hρ₀, he₀, (le_max_left n ρ₀.length).trans (hρeq ▸ hlen)⟩

/-! ### Uniform index compiler for full subtrees -/

/-- Primitive recursive index compiler for the full subtree `Fu(T, σ₀)`. -/
noncomputable def fullSubtreeCode (t : Code) (σ₀ : List Bool) : Code :=
  Code.comp t ((Code.appendListCode Bool).curry (encode σ₀))

/-- `fullSubtreeCode` is primitive recursive in both the tree index and the base string. -/
theorem primrec₂_fullSubtreeCode : Primrec₂ fullSubtreeCode :=
  Code.primrec₂_comp.comp Primrec.fst <|
    Code.primrec₂_curry.comp (Primrec.const (Code.appendListCode Bool))
      (Primrec.encode.comp Primrec.snd)

/-- `fullSubtreeCode t σ₀` computes `fullSubtree (evalTree C t) σ₀`, uniformly in `C`. -/
@[simp]
theorem evalTree_fullSubtreeCode (C : Set ℕ) (t : Code) (σ₀ : List Bool) :
    evalTree C (fullSubtreeCode t σ₀) = fullSubtree (evalTree C t) σ₀ := by
  funext τ
  simp [evalTree, fullSubtreeCode, fullSubtree, Code.eval_comp, Code.eval_curry,
    Code.eval_appendListCode]

end TauCeti.FunctionTree
