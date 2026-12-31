/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Complexity
import TauCeti.ModelTheory.Complexity
import TauCeti.ModelTheory.LanguageMap
import TauCeti.ModelTheory.Term.Constants

/-!
# Atomic diagrams of first-order structures

The atomic diagram `FirstOrder.Language.atomicDiagram L M` of an `L`-structure `M` is the set of
all atomic and negated atomic sentences of `L[[M]]` that hold in `M`, with each element of `M`
naming itself. It is the quantifier-free counterpart of Mathlib's
`FirstOrder.Language.elementaryDiagram`.

## Main results

* `FirstOrder.Language.Embedding.ofModelsAtomicDiagram`: the canonical embedding of `M` into any
  model of its atomic diagram, sending each `m : M` to the interpretation of the constant `L.con m`.
* `FirstOrder.Language.model_atomicDiagram_iff_exists_embedding` (the Diagram Lemma): an
  `L[[M]]`-expansion `N` models `L.atomicDiagram M` if and only if there is an `L`-embedding
  `f : M ↪[L] N` sending each `m : M` to the interpretation of `L.con m`.
* `FirstOrder.Language.model_atomicDiagram_iff_isQF_realize_iff` and
  `FirstOrder.Language.model_atomicDiagram_iff_isQF_realize`: modeling the atomic diagram is
  equivalent to preserving and reflecting (or simply preserving) all quantifier-free sentences
  of `L[[M]]`.

## References

* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer, 2002,
  Definition 2.3.2 and Lemma 2.3.3.
-/

public section

universe u v w w'

namespace FirstOrder.Language

open Structure BoundedFormula

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- The atomic diagram of an `L`-structure `M`: the set of all atomic and negated atomic
sentences of `L[[M]]` that hold in `M`, where each element of `M` is named by itself. -/
def atomicDiagram : L[[M]].Theory :=
  {φ : L[[M]].Sentence | (φ.IsAtomic ∨ ∃ ψ : L[[M]].Sentence, ψ.IsAtomic ∧ φ = ψ.not) ∧ M ⊨ φ}

/-- Membership in the atomic diagram. -/
@[simp]
theorem mem_atomicDiagram_iff {φ : L[[M]].Sentence} :
    φ ∈ L.atomicDiagram M ↔ (φ.IsAtomic ∨ ∃ ψ : L[[M]].Sentence, ψ.IsAtomic ∧ φ = ψ.not) ∧ M ⊨ φ :=
  Iff.rfl

/-- Every atomic sentence of `L[[M]]` true in `M` belongs to the atomic diagram of `M`. -/
theorem mem_atomicDiagram_of_isAtomic {φ : L[[M]].Sentence} (hφ : φ.IsAtomic) (hM : M ⊨ φ) :
    φ ∈ L.atomicDiagram M :=
  ⟨Or.inl hφ, hM⟩

/-- The negation of every atomic sentence of `L[[M]]` false in `M` belongs to the atomic diagram
of `M`. -/
theorem mem_atomicDiagram_not_of_isAtomic {φ : L[[M]].Sentence} (hφ : φ.IsAtomic) (hM : ¬ M ⊨ φ) :
    φ.not ∈ L.atomicDiagram M :=
  ⟨Or.inr ⟨φ, hφ, rfl⟩, (Sentence.realize_not M).2 hM⟩

/-- Every sentence in the atomic diagram of `M` is quantifier-free. -/
theorem isQF_of_mem_atomicDiagram {φ : L[[M]].Sentence} (hφ : φ ∈ L.atomicDiagram M) : φ.IsQF := by
  rcases hφ.1 with h | ⟨ψ, hψ, rfl⟩
  · exact h.isQF
  · exact hψ.isQF.not

/-- The atomic diagram of `M` is contained in its elementary diagram. -/
theorem atomicDiagram_subset_elementaryDiagram : L.atomicDiagram M ⊆ L.elementaryDiagram M :=
  fun _ hφ => hφ.2

/-- Every structure models its own atomic diagram. -/
instance model_atomicDiagram_self : M ⊨ L.atomicDiagram M :=
  Theory.model_iff_subset_completeTheory.2 (L.atomicDiagram_subset_elementaryDiagram M)

/-- Every model `M` of a theory `T` models
`(L.lhomWithConstants M).onTheory T ∪ L.atomicDiagram M` in its canonical `L[[M]]`-expansion. -/
instance model_onTheory_union_atomicDiagram_self (T : L.Theory) [M ⊨ T] :
    M ⊨ (L.lhomWithConstants M).onTheory T ∪ L.atomicDiagram M :=
  ((LHom.onTheory_model (L.lhomWithConstants M) T).2 inferInstance).union
    (L.model_atomicDiagram_self M)

/-- An `L[[M]]`-expansion `N` models the atomic diagram of `M` if and only if `N` and `M` satisfy
the same quantifier-free sentences of `L[[M]]`. -/
theorem model_atomicDiagram_iff_isQF_realize_iff {N : Type w'} [L[[M]].Structure N] :
    N ⊨ L.atomicDiagram M ↔ ∀ φ : L[[M]].Sentence, φ.IsQF → (N ⊨ φ ↔ M ⊨ φ) := by
  refine ⟨fun hN φ hφ => ?_, fun h => Theory.model_iff _ |>.2 fun φ hφ =>
    (h φ (isQF_of_mem_atomicDiagram L M hφ)).2 hφ.2⟩
  unfold Sentence.Realize Formula.Realize
  induction hφ with
  | falsum => exact Iff.rfl
  | of_isAtomic h =>
    refine ⟨fun hN' => by_contra fun hM' => ?_, fun hM' =>
      Theory.realize_sentence_of_mem _ (mem_atomicDiagram_of_isAtomic L M h hM')⟩
    exact (Sentence.realize_not N).1
      (Theory.realize_sentence_of_mem _ (mem_atomicDiagram_not_of_isAtomic L M h hM')) hN'
  | imp _ _ ih₁ ih₂ => exact imp_congr ih₁ ih₂

/-- An `L[[M]]`-expansion `N` models the atomic diagram of `M` if and only if every
quantifier-free sentence of `L[[M]]` true in `M` holds in `N`. -/
theorem model_atomicDiagram_iff_isQF_realize {N : Type w'} [L[[M]].Structure N] :
    N ⊨ L.atomicDiagram M ↔ ∀ φ : L[[M]].Sentence, φ.IsQF → M ⊨ φ → N ⊨ φ := by
  rw [model_atomicDiagram_iff_isQF_realize_iff]
  exact ⟨fun h φ hφ => (h φ hφ).2, fun h φ hφ =>
    ⟨fun hN => by_contra fun hM => (Sentence.realize_not N).1
      (h φ.not hφ.not ((Sentence.realize_not M).2 hM)) hN, h φ hφ⟩⟩

private theorem exists_embedding_ofModelsAtomicDiagram {N : Type w'} [L.Structure N]
    [L[[M]].Structure N] [(L.lhomWithConstants M).IsExpansionOn N] [hN : N ⊨ L.atomicDiagram M] :
    ∃ g : M ↪[L] N, ⇑g = fun m => (L.con m : N) := by
  refine exists_embedding_eq_of_isQF_realize fun ψ hψ hM => ?_
  have hM' : M ⊨ Formula.equivSentence ψ := by
    rw [Formula.realize_equivSentence]
    simpa only [coe_con_constantsOn_structure (L := L) id] using hM
  exact (Formula.realize_equivSentence N ψ).1
    (((model_atomicDiagram_iff_isQF_realize_iff L M).1 hN _
      (Formula.isQF_equivSentence_iff.2 hψ)).2 hM')

/-- The canonical `L`-embedding of `M` into any model of its atomic diagram, sending each element
`m : M` to the interpretation of the constant `L.con m` in `N`. -/
def Embedding.ofModelsAtomicDiagram (N : Type w') [L.Structure N] [L[[M]].Structure N]
    [(L.lhomWithConstants M).IsExpansionOn N] [N ⊨ L.atomicDiagram M] : M ↪[L] N :=
  have hex := exists_embedding_ofModelsAtomicDiagram L M (N := N)
  { toFun m := (L.con m : N)
    inj' := by
      obtain ⟨g, hg⟩ := hex
      simpa only [hg] using g.injective
    map_fun' {n} f x := by
      obtain ⟨g, hg⟩ := hex
      simpa only [hg] using g.map_fun f x
    map_rel' {n} R x := by
      obtain ⟨g, hg⟩ := hex
      simpa only [hg] using g.map_rel R x }

section DiagramLemma

variable {N : Type w'} [L.Structure N] [L[[M]].Structure N]
  [(L.lhomWithConstants M).IsExpansionOn N]

/-- The underlying function of `Embedding.ofModelsAtomicDiagram` interprets each constant. -/
@[simp]
theorem Embedding.coe_ofModelsAtomicDiagram [N ⊨ L.atomicDiagram M] :
    ⇑(Embedding.ofModelsAtomicDiagram L M N) = fun m => (L.con m : N) :=
  (rfl)

/-- For a model of the elementary diagram, the canonical embedding from the atomic diagram agrees
with the underlying embedding of `ElementaryEmbedding.ofModelsElementaryDiagram`. -/
theorem Embedding.ofModelsAtomicDiagram_eq_ofModelsElementaryDiagram
    [hN : N ⊨ L.elementaryDiagram M] :
    letI : N ⊨ L.atomicDiagram M := hN.mono (L.atomicDiagram_subset_elementaryDiagram M)
    Embedding.ofModelsAtomicDiagram L M N =
      (ElementaryEmbedding.ofModelsElementaryDiagram L M N).toEmbedding := by
  let : N ⊨ L.atomicDiagram M := hN.mono (L.atomicDiagram_subset_elementaryDiagram M)
  ext m
  rw [Embedding.coe_ofModelsAtomicDiagram, ElementaryEmbedding.coe_toEmbedding,
    ElementaryEmbedding.ofModelsElementaryDiagram_toFun]
  -- `L.con m` is `Sum.inr m` by definition, and the coercion `Constants → N` is `constantMap`.
  rfl

/-- If an `L`-embedding `f : M ↪[L] N` sends each element `m : M` to the interpretation of the
constant `L.con m`, then `N` models the atomic diagram of `M`. -/
theorem model_atomicDiagram_of_embedding (f : M ↪[L] N)
    (hf : ∀ m : M, f m = (L.con m : N)) : N ⊨ L.atomicDiagram M :=
  Theory.model_iff _ |>.2 fun _ hφ =>
    (isQF_of_mem_atomicDiagram L M hφ).isExistential.realize_sentence_of_embedding
      (f.toWithConstants hf) hφ.2

/-- The target of any `L`-embedding `f : M ↪[L] N` models the atomic diagram of `M` when each
constant `L.con m` is interpreted as `f m`. -/
theorem Embedding.model_atomicDiagram {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) :
    letI : (constantsOn M).Structure N := constantsOn.structure f
    N ⊨ L.atomicDiagram M := by
  let : (constantsOn M).Structure N := constantsOn.structure f
  exact model_atomicDiagram_of_embedding L M f fun m =>
    (coe_con_constantsOn_structure (L := L) f m).symm

/-- If `f : M ↪[L] N` is an `L`-embedding into a model of `T`, then `N` models
`(L.lhomWithConstants M).onTheory T ∪ L.atomicDiagram M` when each constant `L.con m` is
interpreted as `f m`. -/
theorem Embedding.model_onTheory_union_atomicDiagram {L : Language.{u, v}} {M : Type w}
    {N : Type w'} [L.Structure M] [L.Structure N] (T : L.Theory) [N ⊨ T] (f : M ↪[L] N) :
    letI : (constantsOn M).Structure N := constantsOn.structure f
    N ⊨ (L.lhomWithConstants M).onTheory T ∪ L.atomicDiagram M := by
  let : (constantsOn M).Structure N := constantsOn.structure f
  exact ((LHom.onTheory_model (L.lhomWithConstants M) T).2 inferInstance).union
    f.model_atomicDiagram

/-- **Diagram Lemma.** An `L[[M]]`-expansion `N` of an `L`-structure models the atomic diagram of
`M` if and only if there is an `L`-embedding `M ↪[L] N` interpreting every constant `L.con m`. -/
theorem model_atomicDiagram_iff_exists_embedding :
    N ⊨ L.atomicDiagram M ↔ ∃ f : M ↪[L] N, ∀ m : M, f m = (L.con m : N) :=
  ⟨fun _ => ⟨Embedding.ofModelsAtomicDiagram L M N, fun _ => rfl⟩,
    fun ⟨f, hf⟩ => model_atomicDiagram_of_embedding L M f hf⟩

end DiagramLemma

/-- The atomic diagram of any structure is satisfiable. -/
theorem isSatisfiable_atomicDiagram : (L.atomicDiagram M).IsSatisfiable := by
  by_cases hM : Nonempty M
  · exact Theory.Model.isSatisfiable M
  · have : IsEmpty M := not_nonempty_iff.1 hM
    let : L.Structure Unit :=
      { funMap := fun _ _ => ()
        RelMap := fun R _ => ∃ y : Fin _ → M, Structure.RelMap R y }
    let f : M ↪[L] Unit :=
      { toEmbedding := Function.Embedding.ofIsEmpty
        map_fun' := fun g x => isEmptyElim (Structure.funMap g x)
        map_rel' := fun R x =>
          ⟨fun ⟨y, hy⟩ => Subsingleton.elim y x ▸ hy, fun hx => ⟨x, hx⟩⟩ }
    let : (constantsOn M).Structure Unit := constantsOn.structure f
    have : Unit ⊨ L.atomicDiagram M := f.model_atomicDiagram
    exact Theory.Model.isSatisfiable Unit

end FirstOrder.Language
