/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.ElementaryMaps
public import TauCeti.ModelTheory.LanguageMap

/-!
# Elementary embeddings and equivalences

Additions to Mathlib's `Mathlib.ModelTheory.ElementaryMaps`.

## Main declarations

* `FirstOrder.Language.Equiv.exists_elementaryEmbedding_forall_eq_iff`: existence of an elementary
  embedding commuting with maps to a common codomain transports across a target isomorphism.
* `FirstOrder.Language.ElementaryEmbedding.toWithConstants`: an elementary `L`-embedding between
  compatible `L[[γ]]`-expansions that preserves the interpretations of the added constants is
  elementary in `L[[γ]]`, generalizing Mathlib's
  `FirstOrder.Language.ElementaryEmbedding.liftWithConstants`.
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

namespace FirstOrder.Language

/-- An elementary `L`-embedding between `L[[γ]]`-expansions that preserves the interpretations of
the added constants is elementary in `L[[γ]]`. Generalizes Mathlib's
`FirstOrder.Language.ElementaryEmbedding.liftWithConstants` from `Embedding.withConstants` to
arbitrary compatible `L[[γ]]`-expansions. -/
def ElementaryEmbedding.toWithConstants {L : Language} {M N γ : Type*} [L.Structure M]
    [L.Structure N] [L[[γ]].Structure M] [L[[γ]].Structure N]
    [(L.lhomWithConstants γ).IsExpansionOn M] [(L.lhomWithConstants γ).IsExpansionOn N]
    (f : M ↪ₑ[L] N) (hf : ∀ c : γ, f (L.con c : M) = (L.con c : N)) :
    M ↪ₑ[L[[γ]]] N where
  toFun := f
  map_formula' _ φ x := by
    have hcomp : f ∘ Sum.elim (fun c : γ => (L.con c : M)) x =
        Sum.elim (fun c : γ => (L.con c : N)) (f ∘ x) := by
      rw [Sum.comp_elim]
      congr 1
      exact funext hf
    simpa only [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, hcomp] using
      f.map_formula (BoundedFormula.constantsVarsEquiv φ)
        (Sum.elim (fun c : γ => (L.con c : M)) x)

/-- Lifting an elementary embedding to a language with added constants does not change its
underlying function. -/
@[simp]
theorem ElementaryEmbedding.coe_toWithConstants {L : Language} {M N γ : Type*} [L.Structure M]
    [L.Structure N] [L[[γ]].Structure M] [L[[γ]].Structure N]
    [(L.lhomWithConstants γ).IsExpansionOn M] [(L.lhomWithConstants γ).IsExpansionOn N]
    (f : M ↪ₑ[L] N) (hf : ∀ c : γ, f (L.con c : M) = (L.con c : N)) :
    ⇑(f.toWithConstants hf) = f :=
  (rfl)

/-- Lifting an elementary embedding to a language with added constants does not change its
values. -/
@[simp]
theorem ElementaryEmbedding.toWithConstants_apply {L : Language} {M N γ : Type*} [L.Structure M]
    [L.Structure N] [L[[γ]].Structure M] [L[[γ]].Structure N]
    [(L.lhomWithConstants γ).IsExpansionOn M] [(L.lhomWithConstants γ).IsExpansionOn N]
    (f : M ↪ₑ[L] N) (hf : ∀ c : γ, f (L.con c : M) = (L.con c : N)) (x : M) :
    f.toWithConstants hf x = f x :=
  (rfl)

/-- The underlying embedding of `ElementaryEmbedding.toWithConstants` is
`Embedding.toWithConstants`. -/
@[simp]
theorem ElementaryEmbedding.toWithConstants_toEmbedding {L : Language} {M N γ : Type*}
    [L.Structure M] [L.Structure N] [L[[γ]].Structure M] [L[[γ]].Structure N]
    [(L.lhomWithConstants γ).IsExpansionOn M] [(L.lhomWithConstants γ).IsExpansionOn N]
    (f : M ↪ₑ[L] N) (hf : ∀ c : γ, f (L.con c : M) = (L.con c : N)) :
    (f.toWithConstants hf).toEmbedding = f.toEmbedding.toWithConstants hf :=
  Embedding.ext fun x =>
    (ElementaryEmbedding.toWithConstants_apply f hf x).trans
      (Embedding.toWithConstants_apply f.toEmbedding hf x).symm

end FirstOrder.Language
