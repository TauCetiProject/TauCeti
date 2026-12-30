/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.AtomicDiagram
public import TauCeti.ModelTheory.ModelCompleteness
import TauCeti.ModelTheory.ElementaryMaps
import TauCeti.ModelTheory.Term.Constants

/-!
# The atomic diagram criterion for model completeness

A theory `T` is model complete if and only if `T ∪ diag(M)` is complete for every nonempty model
`M` of `T`, where `diag(M)` is the atomic diagram `FirstOrder.Language.atomicDiagram L M` and `T`
is read in `L[[M]]` along `L.lhomWithConstants M`.

## Main results

* `FirstOrder.Language.Theory.IsModelComplete.elementarilyEquivalent_withConstants`: over a model
  complete theory, for every nonempty model `M` of `T`, every model of `T ∪ diag(M)` is
  elementarily equivalent to `M` in `L[[M]]`.
* `FirstOrder.Language.Theory.IsModelComplete.model_elementaryDiagram`: for every nonempty model
  `M` of `T`, every model of `T ∪ diag(M)` models the elementary diagram of `M`.
* `FirstOrder.Language.Theory.IsModelComplete.isComplete_union_atomicDiagram`: `T ∪ diag(M)` is
  complete for every nonempty model `M` of `T`, in any universe.
* `FirstOrder.Language.Theory.IsModelComplete.models_sentence_union_atomicDiagram_iff`: for every
  nonempty model `M` of `T`, the sentences entailed by `T ∪ diag(M)` are exactly those true in `M`.
* `FirstOrder.Language.Theory.IsComplete.realize_embedding_of_union_atomicDiagram`: for a nonempty
  model `M` of `T`, if `T ∪ diag(M)` is complete, then every embedding from `M` into a model of `T`
  preserves and reflects every formula.
* `FirstOrder.Language.Theory.isModelComplete_iff_forall_isComplete_union_atomicDiagram`: `T` is
  model complete if and only if `T ∪ diag(M)` is complete for every nonempty model `M` of `T`.

## References

* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer, 2002,
  Proposition 3.1.11 and Exercise 3.4.12.
* C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., North-Holland, 1990, Proposition 3.5.1.
-/

public section

universe u v w w'

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}} {T : L.Theory}

/-- Over a model complete theory, every `L[[M]]`-model of `T ∪ diag(M)` is elementarily equivalent
to `M` in `L[[M]]`, for every nonempty model `M` of `T` in any universe. -/
theorem IsModelComplete.elementarilyEquivalent_withConstants (h : T.IsModelComplete)
    {M : Type w} [L.Structure M] [M ⊨ T] [Nonempty M]
    {N : Type w'} [L[[M]].Structure N]
    [hN : N ⊨ (L.lhomWithConstants M).onTheory T ∪ L.atomicDiagram M] :
    M ≅[L[[M]]] N := by
  let : L.Structure N := (L.lhomWithConstants M).reduct N
  obtain ⟨hNT, hND⟩ := (model_union_iff (M := N)).1 hN
  have : N ⊨ T := (LHom.onTheory_model (L.lhomWithConstants M) T).1 hNT
  have : N ⊨ L.atomicDiagram M := hND
  exact ((h.toElementaryEmbedding (Embedding.ofModelsAtomicDiagram L M N)).toWithConstants
    fun _ => by simp).elementarilyEquivalent

/-- Over a model complete theory, every `L[[M]]`-model of `T ∪ diag(M)` models the elementary
diagram of `M`, for every nonempty model `M` of `T` in any universe. -/
theorem IsModelComplete.model_elementaryDiagram (h : T.IsModelComplete)
    {M : Type w} [L.Structure M] [M ⊨ T] [Nonempty M]
    {N : Type w'} [L[[M]].Structure N]
    [N ⊨ (L.lhomWithConstants M).onTheory T ∪ L.atomicDiagram M] :
    N ⊨ L.elementaryDiagram M :=
  (h.elementarilyEquivalent_withConstants (M := M) (N := N)).theory_model

private theorem model_onTheory_union_atomicDiagram_self (M : Type w) [L.Structure M] [M ⊨ T] :
    M ⊨ (L.lhomWithConstants M).onTheory T ∪ L.atomicDiagram M :=
  ((LHom.onTheory_model (L.lhomWithConstants M) T).2 inferInstance).union
    (L.model_atomicDiagram_self M)

/-- If `T` is model complete, then `T ∪ diag(M)` is complete for every nonempty model `M` of `T`,
in any universe. -/
theorem IsModelComplete.isComplete_union_atomicDiagram (h : T.IsModelComplete)
    (M : Type w) [L.Structure M] [M ⊨ T] [Nonempty M] :
    ((L.lhomWithConstants M).onTheory T ∪ L.atomicDiagram M).IsComplete := by
  have : M ⊨ (L.lhomWithConstants M).onTheory T ∪ L.atomicDiagram M :=
    model_onTheory_union_atomicDiagram_self M
  refine IsComplete.isComplete_iff_models_elementarily_equivalent.2
    ⟨Model.isSatisfiable M, fun N₁ N₂ => ?_⟩
  exact (h.elementarilyEquivalent_withConstants (M := M) (N := N₁)).symm.trans
    (h.elementarilyEquivalent_withConstants (M := M) (N := N₂))

/-- Over a model complete theory, a sentence of `L[[M]]` is entailed by `T ∪ diag(M)` if and only
if it holds in `M`, for every nonempty model `M` of `T` in any universe. -/
theorem IsModelComplete.models_sentence_union_atomicDiagram_iff (h : T.IsModelComplete)
    {M : Type w} [L.Structure M] [M ⊨ T] [Nonempty M] {φ : L[[M]].Sentence} :
    ((L.lhomWithConstants M).onTheory T ∪ L.atomicDiagram M) ⊨ᵇ φ ↔ M ⊨ φ := by
  have : M ⊨ (L.lhomWithConstants M).onTheory T ∪ L.atomicDiagram M :=
    model_onTheory_union_atomicDiagram_self M
  exact ((h.isComplete_union_atomicDiagram M).realize_sentence_iff φ M).symm

/-- If `M` is a nonempty model of `T` and `T ∪ diag(M)` is complete, then every `L`-embedding
from `M` into a model of `T` preserves and reflects every formula. -/
theorem IsComplete.realize_embedding_of_union_atomicDiagram
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty M]
    (h : ((L.lhomWithConstants M).onTheory T ∪ L.atomicDiagram M).IsComplete)
    (f : M ↪[L] N) {α : Type*} (φ : L.Formula α) (x : α → M) :
    φ.Realize (f ∘ x) ↔ φ.Realize x := by
  have : Nonempty N := .map f ‹_›
  let : (constantsOn M).Structure N := constantsOn.structure f
  have : M ⊨ (L.lhomWithConstants M).onTheory T ∪ L.atomicDiagram M :=
    model_onTheory_union_atomicDiagram_self M
  have : N ⊨ (L.lhomWithConstants M).onTheory T ∪ L.atomicDiagram M :=
    f.model_onTheory_union_atomicDiagram T
  have hMN : M ≅[L[[M]]] N := h.models_elementarily_equivalent M N
  have : N ⊨ L.elementaryDiagram M := hMN.theory_model
  have hcoe : ⇑(ElementaryEmbedding.ofModelsElementaryDiagram L M N) = f := by
    have hdiag := congrArg DFunLike.coe
      (Embedding.ofModelsAtomicDiagram_eq_ofModelsElementaryDiagram L M (N := N))
    rw [Embedding.coe_ofModelsAtomicDiagram, ElementaryEmbedding.coe_toEmbedding] at hdiag
    exact hdiag.symm.trans (funext fun m => coe_con_constantsOn_structure (L := L) f m)
  rw [← hcoe]
  exact (ElementaryEmbedding.ofModelsElementaryDiagram L M N).map_formula φ x

/-- **The atomic diagram criterion for model completeness.** A theory `T` is model complete if and
only if `T ∪ diag(M)` is complete for every nonempty model `M` of `T`. -/
theorem isModelComplete_iff_forall_isComplete_union_atomicDiagram :
    T.IsModelComplete ↔
      ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] [Nonempty M],
        ((L.lhomWithConstants M).onTheory T ∪ L.atomicDiagram M).IsComplete := by
  refine ⟨fun h M _ _ _ => h.isComplete_union_atomicDiagram M, fun h => ?_⟩
  rw [isModelComplete_iff]
  intro M N _ _ _ _ _ _ f n φ x
  exact (h M).realize_embedding_of_union_atomicDiagram f φ x

end FirstOrder.Language.Theory
