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
small sets of parameters. It is monotone toward smaller cardinal bounds
(`FirstOrder.Language.IsSaturated.mono`), realizes types over small subsets
(`FirstOrder.Language.IsSaturated.realize_set`), and is invariant under equivalence of structures
(`FirstOrder.Language.IsSaturated.of_equiv`, `FirstOrder.Language.Equiv.isSaturated_iff`).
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

end FirstOrder.Language
