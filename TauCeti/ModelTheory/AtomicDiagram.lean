/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.ElementaryMaps
public import TauCeti.ModelTheory.LanguageMap
import TauCeti.ModelTheory.Complexity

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
* `FirstOrder.Language.ElementaryEmbedding.toWithConstants`: an elementary `L`-embedding between
  `L[[γ]]`-expansions preserving the interpretations of the added constants is elementary in
  `L[[γ]]`.

## References

* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer, 2002,
  Definition 2.4.1.
* K. Tent and M. Ziegler, *A Course in Model Theory*, Lecture Notes in Logic 40, Cambridge, 2012,
  §2.3.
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
  Theory.model_iff _ |>.2 fun _ hφ => hφ.2

/-- The atomic diagram of a nonempty structure is satisfiable. -/
theorem isSatisfiable_atomicDiagram [Nonempty M] : (L.atomicDiagram M).IsSatisfiable :=
  Theory.Model.isSatisfiable M

private theorem ofModelsAtomicDiagram_injective {N : Type w'} [L[[M]].Structure N]
    [N ⊨ L.atomicDiagram M] :
    Function.Injective fun m : M => (L.con m : N) := by
  intro m₁ m₂ hm
  by_contra hne
  let φ : L[[M]].Sentence := (Constants.term (L.con m₁)).equal (Constants.term (L.con m₂))
  have hM : ¬ M ⊨ φ := by
    rw [Sentence.Realize, Formula.realize_equal, Term.realize_constants, Term.realize_constants,
      coe_con_self, coe_con_self]
    exact hne
  have hN' : ¬ N ⊨ φ := (Sentence.realize_not N).1 <|
    Theory.realize_sentence_of_mem _ (mem_atomicDiagram_not_of_isAtomic L M
      (Formula.isAtomic_equal _ _) hM)
  rw [Sentence.Realize, Formula.realize_equal, Term.realize_constants, Term.realize_constants]
    at hN'
  exact hN' hm

private theorem ofModelsAtomicDiagram_map_fun {N : Type w'} [L.Structure N] [L[[M]].Structure N]
    [(L.lhomWithConstants M).IsExpansionOn N] [N ⊨ L.atomicDiagram M]
    {n : ℕ} (g : L.Functions n) (x : Fin n → M) :
    (L.con (funMap g x) : N) = funMap g fun i => (L.con (x i) : N) := by
  let t₁ : L[[M]].Term Empty :=
    Term.func ((L.lhomWithConstants M).onFunction g) fun i => Constants.term (L.con (x i))
  let t₂ : L[[M]].Term Empty := Constants.term (L.con (funMap g x))
  have hM : M ⊨ t₁.equal t₂ := by
    rw [Sentence.Realize, Formula.realize_equal, Term.realize_func,
      (L.lhomWithConstants M).map_onFunction, Term.realize_constants, coe_con_self]
    exact congrArg (funMap g) (funext fun i => (Term.realize_constants).trans (coe_con_self _))
  have hN' : N ⊨ t₁.equal t₂ := Theory.realize_sentence_of_mem _
    (mem_atomicDiagram_of_isAtomic L M (Formula.isAtomic_equal t₁ t₂) hM)
  rw [Sentence.Realize, Formula.realize_equal, Term.realize_func,
    (L.lhomWithConstants M).map_onFunction, Term.realize_constants] at hN'
  exact hN'.symm.trans (congrArg (funMap g) (funext fun _ => Term.realize_constants))

private theorem ofModelsAtomicDiagram_map_rel {N : Type w'} [L.Structure N] [L[[M]].Structure N]
    [(L.lhomWithConstants M).IsExpansionOn N] [N ⊨ L.atomicDiagram M]
    {n : ℕ} (R : L.Relations n) (x : Fin n → M) :
    RelMap R (fun i => (L.con (x i) : N)) ↔ RelMap R x := by
  let φ : L[[M]].Sentence :=
    ((L.lhomWithConstants M).onRelation R).formula fun i => Constants.term (L.con (x i))
  have hRM : M ⊨ φ ↔ RelMap R x := by
    rw [Sentence.Realize, Formula.realize_rel, (L.lhomWithConstants M).map_onRelation]
    exact iff_of_eq <| congrArg (RelMap R) <|
      funext fun _ => Term.realize_constants.trans (coe_con_self _)
  have hRN : N ⊨ φ ↔ RelMap R (fun i => (L.con (x i) : N)) := by
    rw [Sentence.Realize, Formula.realize_rel, (L.lhomWithConstants M).map_onRelation]
    exact iff_of_eq (congrArg (RelMap R) (funext fun _ => Term.realize_constants))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hM
    exact (Sentence.realize_not N).1
      (Theory.realize_sentence_of_mem _ (mem_atomicDiagram_not_of_isAtomic L M
        (IsAtomic.rel _ _) (fun h' => hM (hRM.1 h')))) (hRN.2 h)
  · exact hRN.1 (Theory.realize_sentence_of_mem _
      (mem_atomicDiagram_of_isAtomic L M (IsAtomic.rel _ _) (hRM.2 h)))

/-- The canonical `L`-embedding of `M` into any model of its atomic diagram, sending each element
`m : M` to the interpretation of the constant `L.con m` in `N`. -/
def Embedding.ofModelsAtomicDiagram (N : Type w') [L.Structure N] [L[[M]].Structure N]
    [(L.lhomWithConstants M).IsExpansionOn N] [N ⊨ L.atomicDiagram M] : M ↪[L] N where
  toFun m := (L.con m : N)
  inj' := ofModelsAtomicDiagram_injective L M
  map_fun' := ofModelsAtomicDiagram_map_fun L M
  map_rel' := ofModelsAtomicDiagram_map_rel L M

section DiagramLemma

variable {N : Type w'} [L.Structure N] [L[[M]].Structure N]
  [(L.lhomWithConstants M).IsExpansionOn N]

/-- The underlying function of `Embedding.ofModelsAtomicDiagram` interprets each constant. -/
@[simp]
theorem Embedding.coe_ofModelsAtomicDiagram [N ⊨ L.atomicDiagram M] :
    ⇑(Embedding.ofModelsAtomicDiagram L M N) = fun m => (L.con m : N) :=
  (rfl)

/-- `Embedding.ofModelsAtomicDiagram` sends each `m : M` to the interpretation of `L.con m`. -/
@[simp]
theorem Embedding.ofModelsAtomicDiagram_apply [N ⊨ L.atomicDiagram M] (m : M) :
    Embedding.ofModelsAtomicDiagram L M N m = (L.con m : N) :=
  (rfl)

/-- For a model of the elementary diagram, the canonical embedding from the atomic diagram agrees
with the underlying embedding of `ElementaryEmbedding.ofModelsElementaryDiagram`. -/
theorem Embedding.ofModelsAtomicDiagram_eq_ofModelsElementaryDiagram
    [hN : N ⊨ L.elementaryDiagram M] :
    letI : N ⊨ L.atomicDiagram M := hN.mono (L.atomicDiagram_subset_elementaryDiagram M)
    Embedding.ofModelsAtomicDiagram L M N =
      (ElementaryEmbedding.ofModelsElementaryDiagram L M N).toEmbedding := by
  ext m
  rfl

/-- If an `L`-embedding `f : M ↪[L] N` sends each element `m : M` to the interpretation of the
constant `L.con m`, then `N` models the atomic diagram of `M`. -/
theorem model_atomicDiagram_of_embedding (f : M ↪[L] N)
    (hf : ∀ m : M, f m = (L.con m : N)) : N ⊨ L.atomicDiagram M :=
  Theory.model_iff _ |>.2 fun _ hφ => by
    have hqf := isQF_of_mem_atomicDiagram L M hφ
    have := (hqf.realize_formula_embedding (f.toWithConstants hf) (v := default)).2 hφ.2
    rwa [Subsingleton.elim ((f.toWithConstants hf) ∘ default) default] at this

/-- The target of any `L`-embedding `f : M ↪[L] N` models the atomic diagram of `M` when each
constant `L.con m` is interpreted as `f m`. -/
theorem Embedding.model_atomicDiagram {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) :
    letI : (constantsOn M).Structure N := constantsOn.structure f
    N ⊨ L.atomicDiagram M := by
  let : (constantsOn M).Structure N := constantsOn.structure f
  exact model_atomicDiagram_of_embedding L M f fun _ => rfl

/-- **Diagram Lemma.** An `L[[M]]`-expansion `N` of an `L`-structure models the atomic diagram of
`M` if and only if there is an `L`-embedding `M ↪[L] N` interpreting every constant `L.con m`. -/
theorem model_atomicDiagram_iff_exists_embedding :
    N ⊨ L.atomicDiagram M ↔ ∃ f : M ↪[L] N, ∀ m : M, f m = (L.con m : N) :=
  ⟨fun _ => ⟨Embedding.ofModelsAtomicDiagram L M N, fun _ => rfl⟩,
    fun ⟨f, hf⟩ => model_atomicDiagram_of_embedding L M f hf⟩

/-- An `L[[M]]`-expansion `N` models the atomic diagram of `M` if and only if `N` and `M` satisfy
the same quantifier-free sentences of `L[[M]]`. -/
theorem model_atomicDiagram_iff_isQF_realize_iff :
    N ⊨ L.atomicDiagram M ↔ ∀ φ : L[[M]].Sentence, φ.IsQF → (N ⊨ φ ↔ M ⊨ φ) := by
  refine ⟨fun _ φ hφ => ?_, fun h => Theory.model_iff _ |>.2 fun φ hφ =>
    (h φ (isQF_of_mem_atomicDiagram L M hφ)).2 hφ.2⟩
  let g := (Embedding.ofModelsAtomicDiagram L M N).toWithConstants fun _ => rfl
  have := hφ.realize_formula_embedding g (v := default)
  rwa [Subsingleton.elim (g ∘ default) default] at this

/-- An `L[[M]]`-expansion `N` models the atomic diagram of `M` if and only if every
quantifier-free sentence of `L[[M]]` true in `M` holds in `N`. -/
theorem model_atomicDiagram_iff_isQF_realize :
    N ⊨ L.atomicDiagram M ↔ ∀ φ : L[[M]].Sentence, φ.IsQF → M ⊨ φ → N ⊨ φ := by
  rw [model_atomicDiagram_iff_isQF_realize_iff]
  exact ⟨fun h φ hφ => (h φ hφ).2, fun h φ hφ =>
    ⟨fun hN => by_contra fun hM => (Sentence.realize_not N).1
      (h φ.not hφ.not ((Sentence.realize_not M).2 hM)) hN, h φ hφ⟩⟩

end DiagramLemma

/-- An elementary `L`-embedding between `L[[γ]]`-expansions that preserves the interpretations of
the added constants is elementary in `L[[γ]]`. -/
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
