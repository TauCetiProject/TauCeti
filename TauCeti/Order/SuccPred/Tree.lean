/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SuccPred.Tree
public import Mathlib.Order.Sigma
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Decomposing a rooted tree at its root

A rooted tree is the disjoint sum of its immediate subtrees with one new least element.
`RootedTree.nonempty_orderIso_withBotSigma_iff` characterizes all such presentations,
including the case of a root without children. This makes it possible to classify finite
rooted trees recursively by matching their immediate subtrees.

The recursive classification uses `TauCeti.finiteRootedTreeSetoid`, which relates two finite
rooted trees in universe 0 exactly when their ancestry orders are isomorphic.
-/

public section

/-- A finite tree has only finitely many subtrees, each determined by its root. -/
instance SubRootedTree.instFinite {T : RootedTree} [Finite T] : Finite (SubRootedTree T) :=
  inferInstanceAs (Finite T)

namespace TauCeti

/-- Two finite rooted trees represent the same class when their ancestry orders are
isomorphic. -/
def finiteRootedTreeSetoid : Setoid {T : RootedTree.{0} // Finite T} where
  r T U := Nonempty (T.val ≃o U.val)
  iseqv := ⟨fun _ ↦ ⟨OrderIso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩

@[simp] theorem finiteRootedTreeSetoid_apply {T U : {T : RootedTree.{0} // Finite T}} :
    finiteRootedTreeSetoid T U ↔ Nonempty (T.val ≃o U.val) := (Iff.rfl)

end TauCeti

namespace RootedTree

variable {T : RootedTree}

/-- The root lies outside every immediate subtree. Thus on finite trees the number of
vertices decreases strictly on passing to any immediate subtree. -/
theorem card_subtree_lt [Finite T] (s : T.subtrees) :
    Nat.card (SubRootedTree.coeTree s.val) < Nat.card T :=
  Finite.card_subtype_lt (p := (· ∈ s.val)) (x := (⊥ : T))
    (s.val.bot_mem_iff.not.mpr (s.val.root_ne_bot_of_mem_subtrees s.property))

variable {ι : Type*} {α : ι → Type*} [∀ i, PartialOrder (α i)]

/-- Gluing order isomorphisms onto the immediate subtrees gives an order isomorphism
of the disjoint sum with a new root onto the entire tree. -/
theorem nonempty_orderIso_withBotSigma (r : ι ≃ T.subtrees)
    (e : ∀ i, α i ≃o SubRootedTree.coeTree (r i).val) :
    Nonempty (WithBot (Σ i, α i) ≃o T) := by
  let f : WithBot (Σ i, α i) → T := WithBot.recBotCoe ⊥ fun x ↦ (e x.1 x.2).val
  have hf (x y) : f x ≤ f y ↔ x ≤ y := by
    induction x using WithBot.recBotCoe with
    | bot => simp [f]
    | coe x =>
      obtain ⟨i, a⟩ := x
      induction y using WithBot.recBotCoe with
      | bot =>
        have h : (e i a).val ≠ ⊥ := fun h ↦
          (r i).val.root_ne_bot_of_mem_subtrees (r i).property
            (le_bot_iff.mp ((e i a).property.trans h.le))
        simp [f, h]
      | coe y =>
        obtain ⟨j, b⟩ := y
        by_cases h : i = j
        · subst j
          exact (e i).map_rel_iff.trans (WithBot.coe_le_coe.trans Sigma.mk_le_mk_iff).symm
        · refine iff_of_false (fun hab ↦ h ?_) (fun hab ↦ h ?_)
          · exact r.injective (Subtype.ext (subtrees_disjoint.elim_set (r i).property
              (r j).property (e j b).val ((e i a).property.trans hab) (e j b).property))
          · exact (Sigma.le_def.mp (WithBot.coe_le_coe.mp hab)).choose
  refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f hf) ?_⟩
  intro x
  obtain rfl | ⟨a, ha, hax⟩ := eq_bot_or_exists_atom_le x
  · exact ⟨⊥, rfl⟩
  obtain ⟨i, hi⟩ := r.surjective ⟨T.subtree a, ha⟩
  have hx : (r i).val.root ≤ x := by simpa [hi] using hax
  obtain ⟨b, hb⟩ := (e i).surjective ⟨x, hx⟩
  exact ⟨↑(Sigma.mk i b), congrArg Subtype.val hb⟩

variable [∀ i, OrderBot (α i)]

/-- Each order isomorphism from a disjoint sum with a new root matches the summands
bijectively with the immediate subtrees, respecting their orders. -/
theorem exists_equiv_subtrees_of_orderIso_withBotSigma (e : WithBot (Σ i, α i) ≃o T) :
    ∃ r : ι ≃ T.subtrees, ∀ i, Nonempty (α i ≃o SubRootedTree.coeTree (r i).val) := by
  let a (i : ι) : WithBot (Σ i, α i) := ↑(Sigma.mk i (⊥ : α i))
  have ha (i : ι) : IsAtom (e (a i)) := by
    rw [e.isAtom_iff]
    refine ⟨WithBot.coe_ne_bot, fun x hx ↦ ?_⟩
    induction x using WithBot.recBotCoe with
    | bot => rfl
    | coe x =>
      obtain ⟨_, _, _, h⟩ := WithBot.coe_lt_coe.mp hx
      exact (not_lt_bot h).elim
  let f (i : ι) : T.subtrees := ⟨T.subtree (e (a i)), ha i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      have h' : e (a i) = e (a j) := congrArg (fun s : T.subtrees ↦ s.val.root) h
      exact congrArg Sigma.fst (WithBot.coe_injective (e.injective h'))
    · intro s
      obtain ⟨x, hx⟩ := e.surjective s.val.root
      induction x using WithBot.recBotCoe with
      | bot => exact (s.val.root_ne_bot_of_mem_subtrees s.property (hx.symm.trans e.map_bot)).elim
      | coe x =>
        obtain ⟨i, b⟩ := x
        refine ⟨i, Subtype.ext (SubRootedTree.ext ?_)⟩
        apply (IsAtom.le_iff_eq s.property (ha i).1).mp
        rw [← hx, e.le_iff_le]
        simp [a]
  refine ⟨Equiv.ofBijective f hf, fun i ↦ ?_⟩
  let g : α i → Set.Ici (e (a i)) := fun b ↦
    ⟨e ↑(Sigma.mk i b), e.monotone (WithBot.coe_le_coe.mpr (Sigma.mk_le_mk_iff.mpr bot_le))⟩
  have hg (b c) : g b ≤ g c ↔ b ≤ c :=
    e.map_rel_iff.trans (WithBot.coe_le_coe.trans Sigma.mk_le_mk_iff)
  refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff g hg) ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨y, rfl, h⟩ := WithBot.coe_le_iff.mp (e.le_iff_le.mp hx)
  obtain ⟨_, _, b, _⟩ := h
  exact ⟨b, Subtype.ext rfl⟩

/-- A family presents a tree as a disjoint sum with an extra root exactly when it
enumerates the immediate subtrees up to order isomorphism, with multiplicity. -/
theorem nonempty_orderIso_withBotSigma_iff :
    Nonempty (WithBot (Σ i, α i) ≃o T) ↔
      ∃ r : ι ≃ T.subtrees, ∀ i, Nonempty (α i ≃o SubRootedTree.coeTree (r i).val) := by
  constructor
  · rintro ⟨e⟩
    exact exists_equiv_subtrees_of_orderIso_withBotSigma e
  · rintro ⟨r, h⟩
    exact nonempty_orderIso_withBotSigma r fun i ↦ (h i).some

end RootedTree
