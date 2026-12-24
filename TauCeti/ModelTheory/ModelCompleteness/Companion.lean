/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.ModelCompleteness

/-!
# Uniqueness of model companions

A model companion of a theory is model complete and has the same class of substructures of
models. Two model companions have the same nonempty models and hence the same consequences,
even when presented by different sets of axioms.

We apply the extension argument of Robinson's test to the family of models of all companions
of a fixed theory. An embedding between two such models can be continued, via a model of the
original theory, to a model of the source theory. Model completeness makes the composite
elementary.

See Tent and Ziegler, *A Course in Model Theory*, Definition 3.2.8 and Theorem 3.2.9.
-/

public section

namespace FirstOrder.Language.Theory

universe u v

variable {L : Language.{u, v}}

/-- A model companion `S` of `T` is model complete, and every nonempty model of either
theory embeds into a nonempty model of the other. As in `IsModelComplete`, the models in
the definition are taken in the universe of the language. -/
structure IsModelCompanion (S T : L.Theory) : Prop where
  /-- Embeddings between models of the companion are elementary. -/
  isModelComplete : S.IsModelComplete
  /-- Every model of the original theory embeds into a model of the companion. -/
  exists_embedding_companion (M : ModelType.{u, v, max u v} T) :
    ∃ N : ModelType.{u, v, max u v} S, Nonempty (M ↪[L] N)
  /-- Every model of the companion embeds into a model of the original theory. -/
  exists_embedding_original (M : ModelType.{u, v, max u v} S) :
    ∃ N : ModelType.{u, v, max u v} T, Nonempty (M ↪[L] N)

namespace IsModelCompanion

variable {S T U : L.Theory}

/-- A model of one companion embeds into a model of any other companion of the same theory. -/
private theorem exists_embedding (hS : S.IsModelCompanion T) (hU : U.IsModelCompanion T)
    (M : ModelType.{u, v, max u v} S) :
    ∃ N : ModelType.{u, v, max u v} U, Nonempty (M ↪[L] N) := by
  obtain ⟨A, ⟨f⟩⟩ := hS.exists_embedding_original M
  obtain ⟨N, ⟨g⟩⟩ := hU.exists_embedding_companion A
  exact ⟨N, ⟨g.comp f⟩⟩

/-- Each axiom of a model companion holds in every model of any other companion. -/
private theorem models_of_mem (hS : S.IsModelCompanion T) (hU : U.IsModelCompanion T)
    {σ : L.Sentence} (hσ : σ ∈ U) : S ⊨ᵇ σ := by
  let I := Σ V : {V : L.Theory // V.IsModelCompanion T}, ModelType.{u, v, max u v} V.val
  let X : I → Type (max u v) := fun i => i.2.Carrier
  let : ∀ i, L.Structure (X i) := fun i => inferInstanceAs (L.Structure i.2)
  have hext {i j : I} (f : X i ↪[L] X j) :
      ∃ (k : I) (g : X j ↪[L] X k), ∀ χ : L.Formula (X i),
        χ.Realize id → χ.Realize (g ∘ f) := by
    obtain ⟨K, ⟨g⟩⟩ := j.1.property.exists_embedding i.1.property j.2
    refine ⟨⟨i.1, K⟩, g, fun χ hχ => ?_⟩
    exact (i.1.property.isModelComplete.realize_embedding
      (M := i.2) (N := K) (g.comp f) χ id).2 hχ
  refine models_sentence_iff.2 fun M => ?_
  obtain ⟨N, ⟨f⟩⟩ := hS.exists_embedding hU M
  have h : BoundedFormula.Realize σ (f ∘ default) (f ∘ default) ↔
      BoundedFormula.Realize σ (default : Empty → M) default :=
    σ.realize_embedding_of_exists_comp (X := X) @hext
      (i := ⟨⟨S, hS⟩, M⟩) (j := ⟨⟨U, hU⟩, N⟩) f default default
  rw [Unique.eq_default (f ∘ (default : Empty → M)),
    Unique.eq_default (f ∘ (default : Fin 0 → M))] at h
  exact h.mp (U.realize_sentence_of_mem hσ)

/-- Model companions of the same theory have the same bounded-formula consequences in every
variable context (Tent and Ziegler, Theorem 3.2.9). -/
theorem models_iff (hS : S.IsModelCompanion T) (hU : U.IsModelCompanion T)
    {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n} : S ⊨ᵇ φ ↔ U ⊨ᵇ φ := by
  rw [← models_toFormula_iff, ← models_toFormula_iff (φ := φ)]
  exact ⟨models_of_models_theory (fun _ => hU.models_of_mem hS),
    models_of_models_theory (fun _ => hS.models_of_mem hU)⟩

/-- Model companions have the same nonempty models in every universe. -/
theorem model_iff (hS : S.IsModelCompanion T) (hU : U.IsModelCompanion T)
    (M : Type*) [L.Structure M] [Nonempty M] : M ⊨ S ↔ M ⊨ U := by
  constructor
  · intro h
    exact U.model_iff.2 fun _ hσ => (hS.models_of_mem hU hσ).realize_sentence M
  · intro h
    exact S.model_iff.2 fun _ hσ => (hU.models_of_mem hS hσ).realize_sentence M

end IsModelCompanion

end FirstOrder.Language.Theory
