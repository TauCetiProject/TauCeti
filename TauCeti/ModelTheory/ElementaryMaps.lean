/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.ElementaryMaps

/-!
# Elementary embeddings and equivalences

Additions to Mathlib's `Mathlib.ModelTheory.ElementaryMaps`.

## Main declarations

* `FirstOrder.Language.Equiv.exists_elementaryEmbedding_forall_eq_iff`: existence of an elementary
  embedding commuting with maps to a common codomain transports across a target isomorphism.
-/

public section

namespace FirstOrder.Language.Equiv

/-- Existence of an elementary embedding commuting with maps to a common codomain transports across
an isomorphism of target structures that commutes with those maps. -/
theorem exists_elementaryEmbedding_forall_eq_iff {L : Language} {M N P α : Type*}
    [L.Structure M] [L.Structure N] [L.Structure P]
    {vM : M → α} {vN : N → α} {vP : P → α}
    (e : N ≃[L] P) (he : ∀ y, vP (e y) = vN y) :
    (∃ f : M ↪ₑ[L] N, ∀ x, vN (f x) = vM x) ↔
      ∃ f : M ↪ₑ[L] P, ∀ x, vP (f x) = vM x := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨e.toElementaryEmbedding.comp f, fun x ↦ ?_⟩
    rw [ElementaryEmbedding.comp_apply, coe_toElementaryEmbedding]
    exact (he (f x)).trans (hf x)
  · rintro ⟨f, hf⟩
    refine ⟨e.symm.toElementaryEmbedding.comp f, fun x ↦ ?_⟩
    rw [ElementaryEmbedding.comp_apply, coe_toElementaryEmbedding]
    have h := he (e.symm (f x))
    rw [e.apply_symm_apply] at h
    exact h.symm.trans (hf x)

end FirstOrder.Language.Equiv
