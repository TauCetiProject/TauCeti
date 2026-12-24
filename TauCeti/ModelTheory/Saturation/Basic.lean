/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Types
public import TauCeti.ModelTheory.LanguageMap

/-!
# Saturation of first-order structures

`FirstOrder.Language.IsSaturated` requires realization of Mathlib complete one-types over
small sets of parameters. It is monotone toward smaller cardinal bounds and invariant under
equivalence of structures.

Every complete type in finitely many variables over the complete theory of a nonempty
structure `M` is finitely realized in `M`
(`FirstOrder.Language.Theory.CompleteType.exists_forall_mem_typeOf`); saturation asks for the
whole type to be realized. Complete types are maximal
(`FirstOrder.Language.Theory.CompleteType.eq_of_subset`), so a complete type contained in the
type of a tuple is that type. The sentences of a type over parameters are read as formulas in
the parameters and the variables by
`FirstOrder.Language.Theory.CompleteType.mem_typeOf_iff_realize_constantsVarsEquiv`.
-/

public section

namespace FirstOrder.Language

universe w

/-- An `L`-structure is `κ`-saturated if every complete one-type over a family `a`
with fewer than `κ` indices is realized. Types are taken over the complete theory in
the language naming the parameters. -/
structure IsSaturated (L : Language) (κ : Cardinal.{w}) (M : Type*) [L.Structure M] : Prop where
  /-- Every complete one-type `p` over the parameters named by `a` belongs to
  `Theory.realizedTypes` when there are fewer than `κ` indices. The nonemptiness witness
  is supplied with the realization, so no nonemptiness assumption on `M` is needed. -/
  realize {ι : Type w} (a : ι → M) (ha : Cardinal.mk ι < κ) :
    letI : (constantsOn ι).Structure M := constantsOn.structure a
    ∀ p : (L[[ι]].completeTheory M).CompleteType Unit, ∃ hM : Nonempty M,
      letI := hM
      p ∈ (L[[ι]].completeTheory M).realizedTypes M Unit

namespace IsSaturated

variable {L : Language} {κ κ' : Cardinal.{w}} {M N : Type*} [L.Structure M] [L.Structure N]

/-- A `κ`-saturated structure is saturated at any smaller cardinal bound. -/
theorem mono (h : L.IsSaturated κ M) (hκ : κ' ≤ κ) : L.IsSaturated κ' M :=
  ⟨fun a ha => h.realize a (ha.trans_le hκ)⟩

/-- In a `κ`-saturated structure, each complete one-type over a set `A` of size less
than `κ` is the type of some element, with the constants interpreted by subtype inclusion. -/
theorem realize_set {M : Type w} [L.Structure M] [Nonempty M] (h : L.IsSaturated κ M)
    {A : Set M} (hA : Cardinal.mk A < κ) (p : (L[[A]].completeTheory M).CompleteType Unit) :
    ∃ x : M, (L[[A]].completeTheory M).typeOf (fun _ : Unit => x) = p := by
  obtain ⟨_, v, hv⟩ := h.realize (fun a : A => (a : M)) hA p
  have heq : (fun _ : Unit => v ()) = v := funext fun i => congrArg v (Subsingleton.elim () i)
  exact ⟨v (), heq ▸ hv⟩

/-- Saturation at `κ` is preserved by an equivalence of `L`-structures. -/
theorem of_equiv (h : L.IsSaturated κ M) (e : M ≃[L] N) : L.IsSaturated κ N := by
  refine ⟨fun {ι} a ha => ?_⟩
  let : (constantsOn ι).Structure N := constantsOn.structure a
  let : (constantsOn ι).Structure M := constantsOn.structure (e.symm ∘ a)
  let E : N ≃[L[[ι]]] M := e.symm.liftWithConstants a
  have hTheory : L[[ι]].completeTheory N = L[[ι]].completeTheory M :=
    (StrongHomClass.elementarilyEquivalent E).completeTheory_eq
  have hRealize : ∀ p : (L[[ι]].completeTheory N).CompleteType Unit,
      ∃ (hM : Nonempty M) (v : Unit → M), letI := hM
        ((L[[ι]].completeTheory M).typeOf v : L[[ι]][[Unit]].Theory) = p := by
    rw [hTheory]
    intro p
    obtain ⟨hM, v, hv⟩ := h.realize (e.symm ∘ a) ha p
    exact ⟨hM, v, congrArg Theory.CompleteType.toTheory hv⟩
  intro p
  obtain ⟨hM, v, hv⟩ := hRealize p
  let : Nonempty M := hM
  let : Nonempty N := hM.map e
  refine ⟨inferInstance, e ∘ v, SetLike.ext fun φ => ?_⟩
  have hComp : E ∘ (e ∘ v) = v := funext fun i =>
    (Equiv.liftWithConstants_apply e.symm a (e (v i))).trans (e.symm_apply_apply (v i))
  have hMem : φ ∈ (L[[ι]].completeTheory M).typeOf v ↔ φ ∈ p :=
    Set.ext_iff.mp hv φ
  rw [← hMem, Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
  simpa only [hComp] using
    (StrongHomClass.realize_formula E (Formula.equivSentence.symm φ) (v := e ∘ v)).symm

end IsSaturated

-- Not `@[simp]`: neither side of the iff determines the equivalence `e`.
/-- Equivalent `L`-structures are saturated at exactly the same cardinal bounds. -/
theorem Equiv.isSaturated_iff {L : Language} {κ : Cardinal.{w}} {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    L.IsSaturated κ M ↔ L.IsSaturated κ N :=
  ⟨(·.of_equiv e), (·.of_equiv e.symm)⟩

/-- Complete types are maximal: a complete type contained in another is equal to it. -/
theorem Theory.CompleteType.eq_of_subset.{u, v, w₁} {L : Language.{u, v}} {T : L.Theory}
    {α : Type w₁} {p q : T.CompleteType α} (h : (p : Set L[[α]].Sentence) ⊆ q) : p = q := by
  refine SetLike.ext fun σ => ⟨fun hσ => h hσ, fun hσ => ?_⟩
  by_contra hn
  exact (q.not_mem_iff σ).1 (h ((p.not_mem_iff σ).2 hn)) hσ

/-- Finitely many sentences of a complete type in finitely many variables, over the complete
theory of a nonempty structure `M`, are realized together in `M`: the type is realized in a model
of the theory, which is elementarily equivalent to `M`. -/
theorem Theory.CompleteType.exists_forall_mem_typeOf.{u, v, w₁, w₂}
    {L : Language.{u, v}} {M : Type w₁} [L.Structure M] [Nonempty M] {α : Type w₂} [Finite α]
    (p : (L.completeTheory M).CompleteType α) (s : Finset L[[α]].Sentence)
    (hs : (s : Set L[[α]].Sentence) ⊆ p) :
    ∃ x : α → M, ∀ σ ∈ s, σ ∈ (L.completeTheory M).typeOf x := by
  obtain ⟨N, v, hv⟩ := Theory.exists_modelType_is_realized_in _ p
  have hNM : N ≅[L] M := (completeTheory.isComplete L M).models_elementarily_equivalent N M
  -- The sentence "some tuple satisfies all the formulas of `s`".
  let θ : L.Sentence := ((Formula.iInf fun σ : s =>
    Formula.equivSentence.symm (σ : L[[α]].Sentence)).relabel (Sum.inr : α → Empty ⊕ α)).iExs α
  have hNθ : N ⊨ θ := by
    simp only [θ, Sentence.Realize, Formula.realize_iExs, Formula.realize_relabel,
      Sum.elim_comp_inr, Formula.realize_iInf]
    exact ⟨v, fun σ => Theory.CompleteType.mem_typeOf.1 (hv ▸ hs σ.property)⟩
  have hMθ := (hNM.realize_sentence θ).1 hNθ
  simp only [θ, Sentence.Realize, Formula.realize_iExs, Formula.realize_relabel,
    Sum.elim_comp_inr, Formula.realize_iInf] at hMθ
  obtain ⟨x, hx⟩ := hMθ
  exact ⟨x, fun σ hσ => Theory.CompleteType.mem_typeOf.2 (hx ⟨σ, hσ⟩)⟩

/-- A sentence over the parameters `a` and the variables `α` belongs to the type of a tuple `x`
exactly when the corresponding `L`-formula in the parameters and the variables holds at `a`
and `x`. -/
theorem Theory.CompleteType.mem_typeOf_iff_realize_constantsVarsEquiv {L : Language}
    {M : Type*} [L.Structure M] [Nonempty M] {ι α : Type*} (a : ι → M)
    (σ : L[[ι]][[α]].Sentence) (x : α → M) :
    letI : (constantsOn ι).Structure M := constantsOn.structure a
    σ ∈ (L[[ι]].completeTheory M).typeOf x ↔
      Formula.Realize (BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ))
        (Sum.elim a x) := by
  let : (constantsOn ι).Structure M := constantsOn.structure a
  -- The chosen expansion interprets the constant `i` as `a i`.
  have ha : (fun i => (L.con i : M)) = a := rfl
  rw [Theory.CompleteType.mem_typeOf]
  simpa only [Formula.Realize, ha] using
    (BoundedFormula.realize_constantsVarsEquiv (φ := Formula.equivSentence.symm σ) (v := x)
      (xs := default)).symm

end FirstOrder.Language
