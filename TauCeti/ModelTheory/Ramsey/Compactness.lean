/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Ramsey.Basic
import Mathlib.Topology.Clopen
import Mathlib.Topology.Compactness.Compact
import TauCeti.ModelTheory.FinitelyGenerated

/-!
# The infinite form of the embedding Ramsey property

The embedding Ramsey property of the age of a structure `M` asks, for `A` and `B` in the age and
every number `k` of colours, for a member `C` of the age such that every colouring of the embeddings
`A ↪ C` with `k` colours is constant on the embeddings that factor through some `B ↪ C`. The
infinite form replaces `C` by `M` itself: every finite colouring of the embeddings `A ↪ M` is
constant on the embeddings that factor through some `B ↪ M`.

The finite form implies the infinite one by restricting a colouring to a copy of `C` in `M`.
Conversely, suppose that there are only finitely many embeddings between any two members of the age,
as is the case when the members of the age are finite, and that for some `A`, `B` and `k` no `C` in
the age works. Every finitely generated substructure of `M` then has a bad colouring with `k`
colours, and a bad colouring of `A ↪ M` is obtained from these by compactness of the space of
colourings of `A ↪ M` with `k` colours.

## Main results

* `TauCeti.EmbeddingRamsey.exists_forall_comp_eq`: the finite form implies the infinite form.
* `TauCeti.embeddingRamsey_age_iff`: if there are only finitely many embeddings between any two
  members of the age, for example if the finitely generated substructures of `M` are finite, the two
  forms are equivalent.

## References

* L. Nguyen Van Thé, *More on the Kechris–Pestov–Todorčević correspondence: precompact
  expansions*, Fund. Math. 222 (2013), Proposition 3.
-/

public section

universe u v w

open FirstOrder Language CategoryTheory

namespace TauCeti

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- If the age of `M` has the embedding Ramsey property, then for `A` and `B` in the age every
finite colouring of the embeddings `A ↪ M` is constant on the embeddings that factor through some
`f : B ↪ M`. -/
theorem EmbeddingRamsey.exists_forall_comp_eq (h : EmbeddingRamsey (L.age M))
    {A B : Bundled.{w} L.Structure} (hA : A ∈ L.age M) (hB : B ∈ L.age M) {κ : Type*} [Finite κ]
    (c : (A ↪[L] M) → κ) : ∃ f : B ↪[L] M, ∀ e₁ e₂ : A ↪[L] B, c (f.comp e₁) = c (f.comp e₂) := by
  obtain ⟨k, ⟨φ⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨C, ⟨-, ⟨i⟩⟩, hC⟩ := embeddingRamsey_iff_forall.1 h A hA B hB k
  obtain ⟨f, hf⟩ := hC fun e => φ (c (i.comp e))
  exact ⟨i.comp f, fun e₁ e₂ => φ.injective (hf e₁ e₂)⟩

/-- **Compactness for the embedding Ramsey property** (Nguyen Van Thé). Let `M` be a structure with
only finitely many embeddings between any two members of its age. This holds if the finitely
generated substructures of `M` are finite, for example in a relational language. The age of `M` has
the embedding Ramsey property if and only if, for all `A` and `B` in the age, every finite colouring
of the embeddings `A ↪ M` is constant on the embeddings that factor through some `f : B ↪ M`. -/
theorem embeddingRamsey_age_iff (hfin : ∀ A ∈ L.age M, ∀ B ∈ L.age M, Finite (A ↪[L] B)) :
    EmbeddingRamsey (L.age M) ↔ ∀ A ∈ L.age M, ∀ B ∈ L.age M, ∀ (k : ℕ) (c : (A ↪[L] M) → Fin k),
      ∃ f : B ↪[L] M, ∀ e₁ e₂ : A ↪[L] B, c (f.comp e₁) = c (f.comp e₂) := by
  classical
  refine ⟨fun h A hA B hB k c => h.exists_forall_comp_eq hA hB c,
    fun h => embeddingRamsey_iff_forall.2 fun A hA B hB k => ?_⟩
  by_contra! hbad
  have := hfin A hA B hB
  -- `k` is positive, as there is a colouring of the embeddings of `A` into itself
  obtain ⟨c₀, -⟩ := hbad A hA
  have : Nonempty (Fin k) := ⟨c₀ (Embedding.refl L A)⟩
  -- the colourings that are not constant along a given `f : B ↪ M` form a closed set
  let Z : (B ↪[L] M) → Set ((A ↪[L] M) → Fin k) := fun f =>
    ⋃ (e₁ : A ↪[L] B) (e₂ : A ↪[L] B), {c | c (f.comp e₁) ≠ c (f.comp e₂)}
  have hD : IsClosed {p : Fin k × Fin k | p.1 ≠ p.2} := (isClopen_discrete _).isClosed
  have hZ : ∀ f, IsClosed (Z f) := fun f => isClosed_iUnion_of_finite fun e₁ =>
    isClosed_iUnion_of_finite fun e₂ => by
      have hc : Continuous fun c : (A ↪[L] M) → Fin k => (c (f.comp e₁), c (f.comp e₂)) := by
        fun_prop
      simpa using hD.preimage hc
  -- finitely many `f` have their ranges in a finitely generated substructure `S` of `M`, and a bad
  -- colouring for `S` extends to a colouring for `M` that is not constant along any of these `f`
  have hfinite : ∀ s : Finset (B ↪[L] M), (⋂ f ∈ s, Z f).Nonempty := fun s => by
    obtain ⟨S, hS, hsS⟩ := hB.1.exists_fg_forall_mem s Embedding.toHom
    simp only [Embedding.coe_toHom] at hsS
    obtain ⟨c, hc⟩ := hbad (.of S) ⟨(Substructure.fg_iff_structure_fg S).1 hS, ⟨S.subtype⟩⟩
    let c' : (A ↪[L] M) → Fin k := fun e =>
      if he : ∀ a, e a ∈ S then c (e.codRestrict S he) else Classical.arbitrary _
    have hc' (f : B ↪[L] M) (hf : ∀ b, f b ∈ S) (e : A ↪[L] B) :
        c' (f.comp e) = c ((f.codRestrict S hf).comp e) := by
      rw [Embedding.comp_codRestrict]
      exact dite_eq_left fun a => hf (e a)
    refine ⟨c', Set.mem_iInter₂.2 fun f hf => ?_⟩
    obtain ⟨e₁, e₂, he⟩ := hc (f.codRestrict S (hsS f hf))
    refine Set.mem_iUnion₂.2 ⟨e₁, e₂, ?_⟩
    rwa [Set.mem_ofPred_eq, hc' f (hsS f hf), hc' f (hsS f hf)]
  obtain ⟨c, hc⟩ := CompactSpace.iInter_nonempty hZ hfinite
  obtain ⟨f, hf⟩ := h A hA B hB k c
  obtain ⟨e₁, e₂, he⟩ := Set.mem_iUnion₂.1 (Set.mem_iInter.1 hc f)
  exact he (hf e₁ e₂)

end TauCeti
