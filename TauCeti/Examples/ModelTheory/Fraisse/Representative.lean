/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.Fraisse.Representative
import Mathlib.ModelTheory.Graph

/-!
# Regression examples: isomorphism closures of representative families

In the language of graphs, with `K₁` the one-vertex graph and `K₂` the complete graph on two
vertices:

* the isomorphism closure of the empty family is empty;
* the family of two copies of `K₁` has the same closure as the family of one copy: duplicate
  representatives change nothing (`representativeClass_comp`);
* `K₂` is not in that closure, since it has two vertices.

The two membership simp rules are exercised too: `simp` puts each representative in its closure, and
unfolds membership in the closure to an isomorphism with some representative.

When the age of `M` lies in the closure, finite tuples factor through representatives. A tuple with
a repeated coordinate factors through a tuple with the same repetition, since the embedding is
injective. The empty tuple factors too, and in a language with a constant the representative's
image contains the constant.
-/

open FirstOrder FirstOrder.Language CategoryTheory

-- The isomorphism closure of the empty family is empty.
example {L : Language} (F : Empty → Bundled L.Structure) : representativeClass F = ∅ :=
  representativeClass_eq_empty_iff.2 inferInstance

-- Two copies of `K₁` generate the same class as one copy, by surjective reindexing.
example :
    let K₁ : Bundled Language.graph.Structure :=
      @Bundled.of _ (Fin 1) (⊥ : SimpleGraph (Fin 1)).structure
    representativeClass (fun _ : Fin 2 => K₁) = representativeClass (fun _ : Unit => K₁) :=
  representativeClass_comp (F := fun _ : Unit => _) (g := fun _ : Fin 2 => ()) fun _ => ⟨0, rfl⟩

-- Each representative is in the closure, by `simp`.
example {L : Language} (F : Fin 2 → Bundled L.Structure) : F 1 ∈ representativeClass F := by
  simp

-- `K₂` is not in the closure of `K₁`: an isomorphism would biject two vertices with one.
example :
    let K₁ : Bundled Language.graph.Structure :=
      @Bundled.of _ (Fin 1) (⊥ : SimpleGraph (Fin 1)).structure
    let K₂ : Bundled Language.graph.Structure :=
      @Bundled.of _ (Fin 2) (⊤ : SimpleGraph (Fin 2)).structure
    K₂ ∉ representativeClass (fun _ : Fin 2 => K₁) := by
  intro K₁ K₂
  simp only [mem_representativeClass_iff, not_exists, not_nonempty_iff]
  exact fun _ => ⟨fun e => by
    simpa using Fintype.card_congr (α := Fin 2) (β := Fin 1) e.toEquiv⟩

-- A tuple with a repeated coordinate factors through a tuple with the same repetition.
example {L : Language} {I : Type*} {F : I → Bundled L.Structure} {M : Type} [L.Structure M]
    (h : L.age M ⊆ representativeClass F) (m : M) :
    ∃ (i : I) (e : F i ↪[L] M) (b : Fin 2 → F i), e ∘ b = ![m, m] ∧ b 0 = b 1 := by
  obtain ⟨i, e, b, hb⟩ := exists_factor_tuple_of_age_subset h ![m, m]
  refine ⟨i, e, b, hb, e.injective ?_⟩
  have h0 := congrFun hb 0
  have h1 := congrFun hb 1
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [h0, h1]

-- The empty tuple factors through a representative, whose image contains every constant.
example {L : Language} {I : Type*} {F : I → Bundled L.Structure} {M : Type} [L.Structure M]
    (h : L.age M ⊆ representativeClass F) (c : L.Constants) :
    ∃ (i : I) (e : F i ↪[L] M), (c : M) ∈ Set.range e := by
  obtain ⟨i, e, -, -⟩ := exists_factor_tuple_of_age_subset h (Empty.elim : Empty → M)
  exact ⟨i, e, c, e.map_constants c⟩
