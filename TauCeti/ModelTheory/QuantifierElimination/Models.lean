/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.ElementaryMaps
public import TauCeti.ModelTheory.QuantifierElimination

/-!
# Models of a theory with quantifier elimination

Over a theory `T` with quantifier elimination, the truth of a formula at a tuple depends only on
the substructure the tuple generates, since quantifier-free formulas are preserved by embeddings
(Mathlib's `FirstOrder.Language.BoundedFormula.IsQF.realize_embedding`). This file draws the
standard consequences.

* Two models of `T` into which one structure embeds agree on every formula at tuples from that
  structure (`FirstOrder.Language.Theory.HasQuantifierElimination.realize_comp_iff_realize_comp`).
  In particular every embedding between models of `T` is elementary
  (`FirstOrder.Language.Theory.HasQuantifierElimination.realize_embedding`, bundled as
  `FirstOrder.Language.Theory.HasQuantifierElimination.toElementaryEmbedding`), and models of `T`
  with a common substructure are elementarily equivalent.
* Completeness test (Tent–Ziegler, *A Course in Model Theory*, Lemma 3.2.2): a satisfiable theory
  with quantifier elimination is complete as soon as any two of its models contain isomorphic
  substructures, for instance when one structure embeds into every model
  (`FirstOrder.Language.Theory.HasQuantifierElimination.isComplete`,
  `FirstOrder.Language.Theory.HasQuantifierElimination.isComplete_of_embedding`).
* Parameters: quantifier elimination persists after naming constants
  (`FirstOrder.Language.Theory.HasQuantifierElimination.onTheory_lhomWithConstants`), so in a model
  of `T` every formula with parameters is equivalent to a quantifier-free formula with the same
  parameters (`FirstOrder.Language.Theory.HasQuantifierElimination.exists_isQF_realize_iff`).
  Parameters from a set `A ⊆ M` are the case of the constants `L[[A]]` naming themselves.

That embeddings between models are elementary is the statement that a theory with quantifier
elimination is model complete (Marker, *Model Theory: An Introduction*, Proposition 3.1.14).
-/

public section

universe u v w

namespace FirstOrder.Language.Theory.HasQuantifierElimination

open Structure

variable {L : Language.{u, v}} {T : L.Theory}
variable {M N A : Type*} [L.Structure M] [L.Structure N] [L.Structure A]

section Embedding

variable [M ⊨ T] [N ⊨ T] [Nonempty M] [Nonempty N]

/-- Over a theory with quantifier elimination, two models into which a structure `A` embeds
satisfy the same formulas at every tuple from `A`. -/
theorem realize_comp_iff_realize_comp (h : HasQuantifierElimination.{w} T) (f : A ↪[L] M)
    (g : A ↪[L] N) {α : Type*} (φ : L.Formula α) (v : α → A) :
    φ.Realize (f ∘ v) ↔ φ.Realize (g ∘ v) := by
  obtain ⟨ψ, hψ, hφψ⟩ :=
    ((hasQuantifierElimination_univ_iff.1 h).isQFEquivalent φ).exists_representative
  rw [hφψ.realize_iff, hφψ.realize_iff, Formula.Realize, Formula.Realize,
    Subsingleton.elim (default : Fin 0 → M) (f ∘ default),
    Subsingleton.elim (default : Fin 0 → N) (g ∘ default), hψ.realize_embedding,
    hψ.realize_embedding]

/-- Every embedding between models of a theory with quantifier elimination preserves and reflects
every formula. -/
theorem realize_embedding (h : HasQuantifierElimination.{w} T) (f : M ↪[L] N) {α : Type*}
    (φ : L.Formula α) (v : α → M) : φ.Realize (f ∘ v) ↔ φ.Realize v :=
  (h.realize_comp_iff_realize_comp (Embedding.refl L M) f φ v).symm

/-- An embedding between models of a theory with quantifier elimination, as an elementary
embedding. -/
def toElementaryEmbedding (h : HasQuantifierElimination.{w} T) (f : M ↪[L] N) : M ↪ₑ[L] N :=
  ⟨f, fun _ φ x => h.realize_embedding f φ x⟩

@[simp]
theorem coe_toElementaryEmbedding (h : HasQuantifierElimination.{w} T) (f : M ↪[L] N) :
    ⇑(h.toElementaryEmbedding f) = f :=
  (rfl)

@[simp]
theorem toElementaryEmbedding_toEmbedding (h : HasQuantifierElimination.{w} T) (f : M ↪[L] N) :
    (h.toElementaryEmbedding f).toEmbedding = f :=
  (rfl)

/-- Models of a theory with quantifier elimination that contain a common substructure, given as
a structure `A` embedding into both, are elementarily equivalent. -/
theorem elementarilyEquivalent (h : HasQuantifierElimination.{w} T) (f : A ↪[L] M)
    (g : A ↪[L] N) : M ≅[L] N := by
  refine elementarilyEquivalent_iff.2 fun φ => ?_
  have := h.realize_comp_iff_realize_comp f g φ default
  rwa [Subsingleton.elim (f ∘ default) default, Subsingleton.elim (g ∘ default) default] at this

end Embedding

/-- **Completeness from quantifier elimination** (Tent–Ziegler, Lemma 3.2.2). A satisfiable theory
with quantifier elimination is complete if any two of its models contain isomorphic substructures,
given as a structure `A` embedding into both. -/
theorem isComplete (h : HasQuantifierElimination.{w} T) (hsat : T.IsSatisfiable)
    (hcommon : ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T]
      [Nonempty M] [Nonempty N],
      ∃ (A : Type (max u v)) (_ : L.Structure A), Nonempty (A ↪[L] M) ∧ Nonempty (A ↪[L] N)) :
    T.IsComplete := by
  refine IsComplete.isComplete_iff_models_elementarily_equivalent.2 ⟨hsat, fun M N => ?_⟩
  obtain ⟨A, _, ⟨f⟩, ⟨g⟩⟩ := hcommon M N
  exact h.elementarilyEquivalent f g

/-- A satisfiable theory with quantifier elimination is complete if one structure embeds into
every model, as the substructure generated by the constants does when it is the same in all
models. -/
theorem isComplete_of_embedding (h : HasQuantifierElimination.{w} T) (hsat : T.IsSatisfiable)
    (A : Type*) [L.Structure A]
    (hA : ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] [Nonempty M], Nonempty (A ↪[L] M)) :
    T.IsComplete := by
  refine IsComplete.isComplete_iff_models_elementarily_equivalent.2 ⟨hsat, fun M N => ?_⟩
  obtain ⟨f⟩ := hA M
  obtain ⟨g⟩ := hA N
  exact h.elementarilyEquivalent f g

/-- Quantifier elimination persists after naming constants: if `T` eliminates quantifiers, so does
its image in the language `L[[γ]]`. -/
theorem onTheory_lhomWithConstants (h : HasQuantifierElimination.{w} T) (γ : Type*) :
    HasQuantifierElimination.{w} ((L.lhomWithConstants γ).onTheory T) := by
  refine (hasQuantifierElimination_iff _).2 fun {α} φ => ?_
  obtain ⟨ψ, hψ, hφψ⟩ := ((hasQuantifierElimination_univ_iff.1 h).isQFEquivalent
    (BoundedFormula.constantsVarsEquiv φ)).exists_representative
  refine .of_isQF (BoundedFormula.isQF_constantsVarsEquiv_symm_iff.2 hψ) fun M v xs => ?_
  -- `M` is an `L[[γ]]`-structure; its reduct to `L` is a model of `T`, and the constants of `γ`
  -- are read off as the extra free variables of `constantsVarsEquiv φ`.
  let : L.Structure M := (L.lhomWithConstants γ).reduct M
  have : M ⊨ T := (LHom.onTheory_model _ _).1 M.is_model
  rw [BoundedFormula.realize_iff, ← BoundedFormula.realize_constantsVarsEquiv,
    ← BoundedFormula.realize_constantsVarsEquiv (φ := BoundedFormula.constantsVarsEquiv.symm ψ),
    BoundedFormula.constantsVarsEquiv.apply_symm_apply]
  exact hφψ.realize_bd_iff

/-- In a model of a theory with quantifier elimination, every formula with parameters, named by
the constants of `L[[γ]]`, is equivalent to a quantifier-free formula with the same
parameters. -/
theorem exists_isQF_realize_iff (h : HasQuantifierElimination.{w} T) [M ⊨ T] [Nonempty M]
    {γ : Type*} [L[[γ]].Structure M] [(L.lhomWithConstants γ).IsExpansionOn M] {α : Type*}
    (φ : L[[γ]].Formula α) :
    ∃ ψ : L[[γ]].Formula α, ψ.IsQF ∧ ∀ v : α → M, φ.Realize v ↔ ψ.Realize v := by
  obtain ⟨ψ, hψ, hφψ⟩ :=
    ((hasQuantifierElimination_univ_iff.1 (h.onTheory_lhomWithConstants γ)).isQFEquivalent
      φ).exists_representative
  have : M ⊨ (L.lhomWithConstants γ).onTheory T := (LHom.onTheory_model _ _).2 inferInstance
  exact ⟨ψ, hψ, fun v => hφψ.realize_iff⟩

end FirstOrder.Language.Theory.HasQuantifierElimination
