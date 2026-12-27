/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Fraisse

/-!
# Fraïssé limits under isomorphism, and infinite limits

Two basic facts about Mathlib's `FirstOrder.Language.IsUltrahomogeneous` and
`FirstOrder.Language.IsFraisseLimit`, used to move a Fraïssé limit to another carrier and to know
when it is infinite:

* ultrahomogeneity and being a Fraïssé limit of a class are invariant under isomorphism
  (`FirstOrder.Language.Equiv.isUltrahomogeneous_iff`,
  `FirstOrder.Language.Equiv.isFraisseLimit_iff`),
  just as the age is (Mathlib's `FirstOrder.Language.Equiv.age_eq_age`);
* a structure whose age contains structures with arbitrarily large finite subsets is infinite
  (`FirstOrder.Language.infinite_of_forall_exists_mem_age`), so a Fraïssé limit of such a class is
  infinite (`FirstOrder.Language.IsFraisseLimit.infinite`).

## Main results

* `FirstOrder.Language.Equiv.isUltrahomogeneous_iff`: ultrahomogeneity is invariant under
  isomorphism.
* `FirstOrder.Language.Equiv.isFraisseLimit_iff`: so is being a Fraïssé limit of a class.
* `FirstOrder.Language.IsFraisseLimit.infinite`: a Fraïssé limit of a class with arbitrarily large
  finite members is infinite.
-/

public section

universe u v w

namespace FirstOrder.Language

open Structure CategoryTheory

variable {L : Language.{u, v}}

section Equiv

variable {M N : Type*} [L.Structure M] [L.Structure N]

/-- **Ultrahomogeneity is invariant under isomorphism.** An isomorphic copy of an ultrahomogeneous
structure is ultrahomogeneous. -/
theorem Equiv.isUltrahomogeneous (e : M ≃[L] N) (hM : L.IsUltrahomogeneous M) :
    L.IsUltrahomogeneous N := by
  intro S hS f
  -- pull `S` and `f` back to `M` along `e`, extend there, and push the automorphism forward
  let φ := e.symm.toEmbedding.substructureEquivMap S
  obtain ⟨g, hg⟩ := hM _ (hS.map _) (e.symm.toEmbedding.comp (f.comp φ.symm.toEmbedding))
  refine ⟨e.comp (g.comp e.symm), ?_⟩
  ext x
  have hx := DFunLike.congr_fun hg (φ x)
  simp only [Embedding.comp_apply, Language.Equiv.coe_toEmbedding, Language.Equiv.symm_apply_apply,
    Substructure.coe_subtype] at hx
  rw [Embedding.substructureEquivMap_apply, Language.Equiv.coe_toEmbedding] at hx
  simp only [Embedding.comp_apply, Language.Equiv.coe_toEmbedding, Language.Equiv.comp_apply,
    Substructure.coe_subtype, ← hx, Language.Equiv.apply_symm_apply]

/-- **Ultrahomogeneity is invariant under isomorphism.** Of two isomorphic structures, both or
neither are ultrahomogeneous. -/
theorem Equiv.isUltrahomogeneous_iff (e : M ≃[L] N) :
    L.IsUltrahomogeneous M ↔ L.IsUltrahomogeneous N :=
  ⟨e.isUltrahomogeneous, e.symm.isUltrahomogeneous⟩

end Equiv

section Limit

variable {M N : Type w} [L.Structure M] [L.Structure N]

/-- A structure whose age contains structures with arbitrarily large finite subsets is
infinite. -/
theorem infinite_of_forall_exists_mem_age
    (h : ∀ n : ℕ, ∃ P ∈ L.age M, ∃ s : Finset P, n ≤ s.card) : Infinite M := by
  refine not_finite_iff_infinite.1 fun _ => ?_
  have := Fintype.ofFinite M
  obtain ⟨P, ⟨-, ⟨e⟩⟩, s, hs⟩ := h (Fintype.card M + 1)
  have := (s.map e.toEmbedding).card_le_univ
  rw [Finset.card_map] at this
  omega

variable [Countable (Σ l, L.Functions l)] [Countable M] [Countable N]
  {K : Set (Bundled.{w} L.Structure)}

/-- **Fraïssé limits are invariant under isomorphism.** An isomorphic copy of a Fraïssé limit of a
class is a Fraïssé limit of the same class. -/
theorem Equiv.isFraisseLimit (e : M ≃[L] N) (hM : IsFraisseLimit K M) : IsFraisseLimit K N where
  ultrahomogeneous := e.isUltrahomogeneous hM.ultrahomogeneous
  age := e.age_eq_age ▸ hM.age

/-- **Fraïssé limits are invariant under isomorphism.** Of two isomorphic countable structures,
both or neither are Fraïssé limits of a given class. -/
theorem Equiv.isFraisseLimit_iff (e : M ≃[L] N) : IsFraisseLimit K M ↔ IsFraisseLimit K N :=
  ⟨e.isFraisseLimit, e.symm.isFraisseLimit⟩

/-- **Infinite Fraïssé limits.** A Fraïssé limit of a class containing structures with arbitrarily
large finite subsets is infinite. -/
theorem IsFraisseLimit.infinite (hM : IsFraisseLimit K M)
    (hK : ∀ n : ℕ, ∃ P ∈ K, ∃ s : Finset P, n ≤ s.card) : Infinite M :=
  infinite_of_forall_exists_mem_age (hM.age ▸ hK)

end Limit

end FirstOrder.Language
