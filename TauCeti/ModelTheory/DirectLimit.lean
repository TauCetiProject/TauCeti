/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.DirectLimit
public import Mathlib.ModelTheory.ElementaryMaps

/-!
# Stages of a direct limit of structures

General facts about Mathlib's direct limit `FirstOrder.Language.DirectLimit G f` of a directed
system of embeddings `f i j : G i ↪ G j`, relating it to its stages:

* `FirstOrder.Language.DirectLimit.of_comp_f`: the canonical maps of the stages commute with the
  transition maps, as an equation of embeddings;
* `FirstOrder.Language.DirectLimit.exists_of_comp_eq`: an embedding of a finitely generated
  structure into the direct limit factors through the canonical map of a stage;
* the direct limit of countably many countable stages is countable.

For a chain of embeddings indexed by `ℕ`, the composites
`FirstOrder.Language.DirectedSystem.natLERec` are computed one step at a time
(`FirstOrder.Language.DirectedSystem.natLERec_succ`), and they are elementary when every step is
(`FirstOrder.Language.DirectedSystem.realize_natLERec`).

## Main results

* `FirstOrder.Language.DirectLimit.exists_of_comp_eq`: factorization through a stage.
-/

public section

universe w

namespace FirstOrder.Language

open Structure

variable {L : Language}

namespace DirectedSystem

variable {G' : ℕ → Type w} [∀ n, L.Structure (G' n)] (f' : ∀ n, G' n ↪[L] G' (n + 1))

/-- The composite of a chain of embeddings from a stage to itself is the identity. -/
@[simp]
theorem natLERec_self (n : ℕ) (h : n ≤ n) : natLERec f' n n h = Embedding.refl L (G' n) :=
  Nat.leRecOn_self _

/-- The composite of a chain of embeddings up to the stage after `n` is the step at `n` after the
composite up to `n`. -/
theorem natLERec_succ {m n : ℕ} (h : m ≤ n) (h' : m ≤ n + 1) :
    natLERec f' m (n + 1) h' = (f' n).comp (natLERec f' m n h) :=
  Nat.leRecOn_succ h _

/-- The composite of a chain of embeddings from a stage to the next one is the step at that
stage. -/
@[simp]
theorem natLERec_self_succ (n : ℕ) (h : n ≤ n + 1) : natLERec f' n (n + 1) h = f' n := by
  rw [natLERec_succ f' le_rfl, natLERec_self, Embedding.comp_refl]

/-- The composites of a chain of elementary embeddings indexed by `ℕ` are elementary. -/
theorem realize_natLERec (e : ∀ n, G' n ↪ₑ[L] G' (n + 1)) {m n : ℕ} (h : m ≤ n) {α : Type*}
    (φ : L.Formula α) (x : α → G' m) :
    φ.Realize (natLERec (fun k => (e k).toEmbedding) m n h ∘ x) ↔ φ.Realize x := by
  induction n, h using Nat.le_induction with
  | base => simp [Function.comp_def]
  | succ n h ih =>
    have hcomp : ⇑(natLERec (fun k => (e k).toEmbedding) m (n + 1) (h.trans n.le_succ)) ∘ x =
        e n ∘ (natLERec (fun k => (e k).toEmbedding) m n h ∘ x) :=
      funext fun _ => by simp [natLERec_succ _ h]
    rw [hcomp, ElementaryEmbedding.map_formula, ih]

end DirectedSystem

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
