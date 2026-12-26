/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Fraisse
import TauCeti.GroupTheory.Perm.Cycle.ProperColouring
import TauCeti.ModelTheory.Substructures

/-!
# Ramsey properties of classes of structures

A class `K` of first-order structures has the *embedding Ramsey property* when for all `A`, `B`
in `K` and every number `k` of colours there is `C` in `K` such that every colouring of the
embeddings `A ↪ C` with `k` colours is constant on the embeddings `A ↪ B ↪ C` through some
embedding `B ↪ C`. The *copy Ramsey property* colours the copies of `A` in `C`, the ranges of
the embeddings, instead of the embeddings themselves. These are the Ramsey classes of structural
Ramsey theory; the embedding form is the one that the Kechris–Pestov–Todorčević correspondence
matches with extreme amenability of automorphism groups.

The two forms differ exactly by rigidity: the embedding form is the copy form together with the
triviality of the automorphism group of every member of `K`. A nontrivial automorphism `α` of
`A` rules out the embedding form, because the embeddings of `A` into any `C` can be coloured with
three colours so that `f` and `f ∘ α` always get different colours
(`Equiv.Perm.exists_fin_three_apply_ne`). Conversely, embeddings of a rigid structure are
determined by their ranges.

A class with the embedding Ramsey property and the joint embedding property also has the
amalgamation property: colour each embedding of the base by whether it extends along the first
of the two embeddings to be amalgamated.

## Main definitions

* `TauCeti.EmbeddingRamsey K`: the embedding Ramsey property of `K`.
* `TauCeti.CopyRamsey K`: the copy Ramsey property of `K`.

## Main results

* `TauCeti.embeddingRamsey_iff`: the embedding Ramsey property is the copy Ramsey property
  together with rigidity of every member of the class.
* `TauCeti.EmbeddingRamsey.amalgamation`: the embedding Ramsey property and the joint embedding
  property give the amalgamation property.
* `TauCeti.embeddingRamsey_singleton`: a class consisting of one structure whose only
  self-embedding is the identity has the embedding Ramsey property;
  `TauCeti.embeddingRamsey_singleton_of_finite` is the case of a finite rigid structure.
* `TauCeti.not_embeddingRamsey_finite_empty`: the finite sets, as structures in the empty
  language, do not have the embedding Ramsey property.

## References

* A. S. Kechris, V. G. Pestov and S. Todorčević, *Fraïssé limits, Ramsey theory, and topological
  dynamics of automorphism groups*, GAFA 15 (2005).
* L. Nguyen Van Thé, *More on the Kechris–Pestov–Todorčević correspondence: precompact
  expansions*, Fund. Math. 222 (2013).
* M. Bodirsky, *Ramsey classes: examples and constructions*, Surveys in Combinatorics 2015,
  Theorem 2.13.
-/

public section

universe u v w

open FirstOrder Language CategoryTheory

namespace TauCeti

variable {L : Language.{u, v}}

/-- The *embedding Ramsey property* of a class `K` of structures: for all `A` and `B` in `K` and
every number `k` of colours there is `C` in `K` such that for every colouring of the embeddings
`A ↪ C` with `k` colours, some embedding `f : B ↪ C` makes all the embeddings `f ∘ e`, for
`e : A ↪ B`, the same colour. -/
def EmbeddingRamsey (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ A ∈ K, ∀ B ∈ K, ∀ k : ℕ, ∃ C ∈ K, ∀ c : (A ↪[L] C) → Fin k,
    ∃ f : B ↪[L] C, ∀ e₁ e₂ : A ↪[L] B, c (f.comp e₁) = c (f.comp e₂)

/-- The *copy Ramsey property* of a class `K` of structures: for all `A` and `B` in `K` and every
number `k` of colours there is `C` in `K` such that for every colouring of the subsets of `C` with
`k` colours, some embedding `f : B ↪ C` makes all the copies `f (e A)` of `A`, for `e : A ↪ B`,
the same colour. Only the colours of copies of `A` matter. -/
def CopyRamsey (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ A ∈ K, ∀ B ∈ K, ∀ k : ℕ, ∃ C ∈ K, ∀ c : Set C → Fin k,
    ∃ f : B ↪[L] C, ∀ e₁ e₂ : A ↪[L] B,
      c (Set.range (f.comp e₁)) = c (Set.range (f.comp e₂))

variable {K : Set (Bundled.{w} L.Structure)}

/-- The defining condition of the embedding Ramsey property. -/
theorem embeddingRamsey_iff_forall : EmbeddingRamsey K ↔
    ∀ A ∈ K, ∀ B ∈ K, ∀ k : ℕ, ∃ C ∈ K, ∀ c : (A ↪[L] C) → Fin k,
      ∃ f : B ↪[L] C, ∀ e₁ e₂ : A ↪[L] B, c (f.comp e₁) = c (f.comp e₂) :=
  Iff.rfl

/-- The defining condition of the copy Ramsey property. -/
theorem copyRamsey_iff_forall : CopyRamsey K ↔
    ∀ A ∈ K, ∀ B ∈ K, ∀ k : ℕ, ∃ C ∈ K, ∀ c : Set C → Fin k,
      ∃ f : B ↪[L] C, ∀ e₁ e₂ : A ↪[L] B,
        c (Set.range (f.comp e₁)) = c (Set.range (f.comp e₂)) :=
  Iff.rfl

namespace EmbeddingRamsey

/-- The embedding Ramsey property implies the copy Ramsey property. -/
theorem copyRamsey (hK : EmbeddingRamsey K) : CopyRamsey K := by
  intro A hA B hB k
  obtain ⟨C, hC, hc⟩ := hK A hA B hB k
  -- Colour each embedding by the colour of its range.
  exact ⟨C, hC, fun c => hc fun e => c (Set.range e)⟩

/-- **Members of a class with the embedding Ramsey property are rigid**: their only automorphism
is the identity. -/
theorem subsingleton_equiv (hK : EmbeddingRamsey K) {A : Bundled.{w} L.Structure} (hA : A ∈ K) :
    Subsingleton (A ≃[L] A) := by
  suffices h : ∀ α : A ≃[L] A, α = Language.Equiv.refl L A from
    ⟨fun α β => (h α).trans (h β).symm⟩
  intro α
  by_contra hα
  obtain ⟨C, -, hC⟩ := hK A hA A hA 3
  -- Precomposition with `α` permutes the embeddings `A ↪ C` without fixed points, so they can be
  -- coloured with three colours so that `f` and `f ∘ α` always get different colours. Then no
  -- `f : A ↪ C` makes `f ∘ e` the same colour for all `e : A ↪ A`.
  let σ : Equiv.Perm (A ↪[L] C) :=
    { toFun := fun f => f.comp α.toEmbedding
      invFun := fun f => f.comp α.symm.toEmbedding
      left_inv := fun f => Embedding.ext fun x => by simp
      right_inv := fun f => Embedding.ext fun x => by simp }
  have hσ : ∀ f, σ f ≠ f := fun f hf =>
    hα (Language.Equiv.ext fun x => f.injective (Embedding.ext_iff.1 hf x))
  obtain ⟨c, hc⟩ := σ.exists_fin_three_apply_ne hσ
  obtain ⟨f, hf⟩ := hC c
  refine hc f ?_
  simpa [σ, Embedding.comp_refl] using hf α.toEmbedding (Embedding.refl L A)

end EmbeddingRamsey

/-- For a class of rigid structures, the copy Ramsey property implies the embedding Ramsey
property. -/
theorem CopyRamsey.embeddingRamsey (hK : CopyRamsey K)
    (hrigid : ∀ A ∈ K, Subsingleton (A ≃[L] A)) : EmbeddingRamsey K := by
  classical
  intro A hA B hB k
  have := hrigid A hA
  cases k with
  | zero =>
    -- With no colours, `C = A` works vacuously: there is no colouring of `A ↪ A`.
    exact ⟨A, hA, fun c => (c (Embedding.refl L A)).elim0⟩
  | succ k =>
    obtain ⟨C, hC, hc⟩ := hK A hA B hB (k + 1)
    refine ⟨C, hC, fun c => ?_⟩
    -- Colour a copy of `A` by the colour of an embedding onto it. An embedding of the rigid
    -- structure `A` is determined by its range, so this recovers the colour of every embedding.
    let c' : Set C → Fin (k + 1) := fun s =>
      if h : ∃ e : A ↪[L] C, Set.range e = s then c h.choose else 0
    have key : ∀ e : A ↪[L] C, c' (Set.range e) = c e := fun e => by
      have h : ∃ e' : A ↪[L] C, Set.range e' = Set.range e := ⟨e, rfl⟩
      simp only [c', dite_eq_left h]
      exact congrArg c (Embedding.eq_of_range_eq h.choose_spec)
    obtain ⟨f, hf⟩ := hc c'
    exact ⟨f, fun e₁ e₂ => by simpa only [key] using hf e₁ e₂⟩

/-- **Ramsey classes are rigid.** The embedding Ramsey property is the copy Ramsey property
together with the triviality of the automorphism group of every member of the class. -/
theorem embeddingRamsey_iff :
    EmbeddingRamsey K ↔ CopyRamsey K ∧ ∀ A ∈ K, Subsingleton (A ≃[L] A) :=
  ⟨fun hK => ⟨hK.copyRamsey, fun _ hA => hK.subsingleton_equiv hA⟩,
    fun h => h.1.embeddingRamsey h.2⟩

/-- **Ramsey classes with joint embedding have amalgamation** (Nešetřil; Bodirsky, Theorem 2.13):
a class with the embedding Ramsey property and the joint embedding property has the amalgamation
property. -/
theorem EmbeddingRamsey.amalgamation (hK : EmbeddingRamsey K) (hJ : JointEmbedding K) :
    Amalgamation K := by
  classical
  intro M N P MN MP hM hN hP
  -- Embed `N` and `P` jointly into `D`, and colour an embedding `M ↪ C` by whether it extends
  -- along `MN`. In a monochromatic copy `f` of `D`, the composite through `N` extends, hence so
  -- does the composite through `P`, and that extension amalgamates `MN` and `MP`.
  obtain ⟨D, hD, ⟨ND⟩, ⟨PD⟩⟩ := hJ N hN P hP
  obtain ⟨C, hC, hc⟩ := hK M hM D hD 2
  obtain ⟨f, hf⟩ := hc fun e => if ∃ g : N ↪[L] C, g.comp MN = e then 0 else 1
  have hext : ∃ g : N ↪[L] C, g.comp MN = f.comp (PD.comp MP) := by
    have h := hf (ND.comp MN) (PD.comp MP)
    have h₁ : ∃ g : N ↪[L] C, g.comp MN = f.comp (ND.comp MN) :=
      ⟨f.comp ND, Embedding.comp_assoc _ _ _⟩
    simp only [h₁, ↓reduceIte] at h
    split_ifs at h with h₂
    exacts [h₂, absurd h (by decide)]
  obtain ⟨g, hg⟩ := hext
  exact ⟨C, g, f.comp PD, hC, by rw [hg, Embedding.comp_assoc]⟩

/-- **A single structure without nontrivial self-embeddings is a Ramsey class**: the class `{A}`
has the embedding Ramsey property when the identity is the only embedding of `A` into itself,
with `C = A`. -/
theorem embeddingRamsey_singleton (A : Bundled.{w} L.Structure) [Subsingleton (A ↪[L] A)] :
    EmbeddingRamsey ({A} : Set (Bundled.{w} L.Structure)) := by
  rintro _ rfl _ rfl k
  exact ⟨_, rfl, fun c => ⟨Embedding.refl L _, fun e₁ e₂ => by rw [Subsingleton.elim e₁ e₂]⟩⟩

/-- **A single finite rigid structure is a Ramsey class**: the class `{A}` has the embedding
Ramsey property when `A` is finite and its only automorphism is the identity. -/
theorem embeddingRamsey_singleton_of_finite (A : Bundled.{w} L.Structure) [Finite A]
    [Subsingleton (A ≃[L] A)] : EmbeddingRamsey ({A} : Set (Bundled.{w} L.Structure)) := by
  -- A self-embedding of the finite structure `A` is onto, so it has the range of the identity.
  have hemb : ∀ e : A ↪[L] A, e = Embedding.refl L A := fun e =>
    Embedding.eq_of_range_eq (by
      rw [(Finite.injective_iff_surjective.1 e.injective).range_eq]
      exact (Set.range_eq_univ.2 fun x => ⟨x, Embedding.refl_apply x⟩).symm)
  have : Subsingleton (A ↪[L] A) := ⟨fun e₁ e₂ => (hemb e₁).trans (hemb e₂).symm⟩
  exact embeddingRamsey_singleton A

/-- **The finite sets do not form a Ramsey class** for embeddings, because the two-element set has
a nontrivial automorphism. Here a set is a structure in the empty language, so its embeddings are
the injective maps. -/
theorem not_embeddingRamsey_finite_empty :
    ¬ EmbeddingRamsey {A : Bundled.{0} Language.empty.Structure | Finite A} := by
  intro h
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  have hrigid : Subsingleton (Fin 2 ≃[Language.empty] Fin 2) :=
    h.subsingleton_equiv (A := Bundled.of (Fin 2)) (Finite.of_fintype (Fin 2))
  -- The transposition of the two points is an automorphism, as every bijection is.
  have h01 := DFunLike.congr_fun (Subsingleton.elim
    (StrongHomClass.toEquiv (L := Language.empty) (Equiv.swap (0 : Fin 2) 1))
    (Language.Equiv.refl _ _)) 0
  simp at h01

end TauCeti
