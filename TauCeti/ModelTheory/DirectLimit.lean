/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.DirectLimit

/-!
# Stages of a direct limit of structures

General facts about Mathlib's direct limit `FirstOrder.Language.DirectLimit G f` of a directed
system of embeddings `f i j : G i ↪ G j`, relating it to its stages:

* `FirstOrder.Language.DirectLimit.of_comp_f`: the canonical maps of the stages commute with the
  transition maps, as an equation of embeddings;
* `FirstOrder.Language.DirectLimit.exists_of_comp_eq`: an embedding of a finitely generated
  structure into the direct limit factors through the canonical map of a stage;
* the direct limit of countably many countable stages is countable.

## Main results

* `FirstOrder.Language.DirectLimit.exists_of_comp_eq`: factorization through a stage.
-/

public section

universe w

namespace FirstOrder.Language

open Structure

variable {L : Language}

namespace DirectLimit

variable {ι : Type*} [Preorder ι] {G : ι → Type w} [∀ i, L.Structure (G i)]
  {f : ∀ i j, i ≤ j → G i ↪[L] G j} [IsDirectedOrder ι] [DirectedSystem G fun i j h => f i j h]
  [Nonempty ι]

/-- The canonical map of a stage, composed with a transition map into it, is the canonical map of
the earlier stage. This is `FirstOrder.Language.DirectLimit.of_f` as an equation of embeddings. -/
theorem of_comp_f {i j : ι} (hij : i ≤ j) : (of L ι G f j).comp (f i j hij) = of L ι G f i :=
  Embedding.ext fun _ => of_f

/-- **Factorization through a stage.** An embedding of a finitely generated structure into the
direct limit is the composite of an embedding into some stage with the canonical map of that
stage. -/
theorem exists_of_comp_eq {A : Type*} [L.Structure A] (hA : FG L A)
    (e : A ↪[L] DirectLimit G f) : ∃ i, ∃ g : A ↪[L] G i, (of L ι G f i).comp g = e := by
  obtain ⟨i, T, hT⟩ := exists_fg_substructure_in_Sigma _ (hA.range e.toHom)
  have hi : e.toHom.range ≤ (of L ι G f i).toHom.range := hT ▸ Hom.map_le_range
  refine ⟨i, (of L ι G f i).equivRange.symm.toEmbedding.comp
    (Embedding.codRestrict _ e fun x => hi ⟨x, rfl⟩), ?_⟩
  ext x
  rw [Embedding.comp_apply, Embedding.comp_apply, Language.Equiv.coe_toEmbedding,
    ← Embedding.equivRange_apply, Language.Equiv.apply_symm_apply, Embedding.codRestrict_apply]

/-- The direct limit of a countable system of countable structures is countable. -/
instance [Countable ι] [∀ i, Countable (G i)] : Countable (DirectLimit G f) :=
  Function.Surjective.countable (f := fun x : Σ i, G i => of L ι G f x.1 x.2) fun z =>
    let ⟨i, x, h⟩ := exists_of z
    ⟨⟨i, x⟩, h⟩

end DirectLimit

end FirstOrder.Language
