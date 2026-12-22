/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Saturation.Basic
public import Mathlib.ModelTheory.ElementaryMaps
import TauCeti.ModelTheory.Satisfiability

/-!
# Elementary extensions realizing all types

Every nonempty structure `M` has an elementary extension in which every complete one-type over
all of `M` is realized
(`FirstOrder.Language.exists_modelType_elementaryDiagram_forall_typeOf_eq`). The extension is a
model of the elementary diagram `L.elementaryDiagram M`, so `M` embeds elementarily into it by
`FirstOrder.Language.ElementaryEmbedding.ofModelsElementaryDiagram`.

This is the step of the construction of saturated elementary extensions by an elementary chain
(Tent–Ziegler, *A Course in Model Theory*, Corollary 2.2.9). The proof gives each type its own
variable and realizes all the types together by compactness: finitely many formulas of finitely
many types are realized in `M` itself, one type at a time.

The same extension realizes every set of formulas with parameters from `M` that is finitely
satisfiable in `M` (`FirstOrder.Language.exists_elementaryEmbedding_forall_realize`): such a set
extends to a complete type over `M`, which is realized. For empty `M` no such set exists. With
parameters from a small part of `M`, this is the form each step of the chain uses.
-/

public section

namespace FirstOrder.Language

universe u v w

/-- Every nonempty structure `M` has a model of its elementary diagram, hence an elementary
extension, in which every complete one-type over all of `M` is realized. -/
theorem exists_modelType_elementaryDiagram_forall_typeOf_eq {L : Language.{u, v}} (M : Type w)
    [L.Structure M] [Nonempty M] :
    ∃ N : Theory.ModelType.{max u w, v, max u v w} (L.elementaryDiagram M),
      ∀ p : (L.elementaryDiagram M).CompleteType Unit,
        ∃ y : N, (L.elementaryDiagram M).typeOf (fun _ : Unit => y) = p := by
  classical
  let T := L.elementaryDiagram M
  -- The type `p` speaks about the variable `p`.
  let Φ : Set (L[[M]].Formula (T.CompleteType Unit)) :=
    {ψ | ∃ p : T.CompleteType Unit, ∃ σ ∈ p,
      ψ = (Formula.equivSentence.symm σ).relabel fun _ => p}
  obtain ⟨N, x, hx⟩ := T.exists_modelType_forall_realize_of_finset Φ fun s hs => by
    choose q σ hσ hq using fun ψ : s => hs ψ.property
    -- The formulas of `s` coming from `p`, as sentences of `p`.
    let t (p : T.CompleteType Unit) : Finset L[[M]][[Unit]].Sentence :=
      (Finset.univ.filter fun ψ : s => q ψ = p).image σ
    have ht (p : T.CompleteType Unit) : (t p : Set L[[M]][[Unit]].Sentence) ⊆ p := by
      intro φ hφ
      obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hφ
      exact (Finset.mem_filter.1 hψ).2 ▸ hσ ψ
    choose v hv using fun p =>
      Theory.CompleteType.exists_forall_mem_typeOf p (t p) (ht p)
    refine ⟨Theory.ModelType.of T M, fun p => v p (), fun ψ hψ => ?_⟩
    -- The carrier of `Theory.ModelType.of T M` is `M` by definition.
    change ψ.Realize (fun p => v p () : T.CompleteType Unit → M)
    obtain e := hq ⟨ψ, hψ⟩
    dsimp only at e
    rw [e, Formula.realize_relabel]
    -- A valuation of the single variable is determined by its value at `()`.
    have hv' : ((fun p => v p ()) ∘ fun _ : Unit => q ⟨ψ, hψ⟩) = v (q ⟨ψ, hψ⟩) :=
      funext fun _ => rfl
    rw [hv']
    exact Theory.CompleteType.mem_typeOf.1 (hv (q ⟨ψ, hψ⟩) (σ ⟨ψ, hψ⟩)
      (Finset.mem_image_of_mem _ (by simp)))
  exact ⟨N, fun p => ⟨x p, (Theory.CompleteType.eq_of_subset fun σ hσ =>
    Theory.CompleteType.mem_typeOf.2
      (Formula.realize_relabel.1 (hx _ ⟨p, σ, hσ, rfl⟩))).symm⟩⟩

/-- Every structure `M` has an elementary extension `f : M ↪ₑ[L] N` in which every set of formulas
in one variable with parameters from `M` that is finitely satisfiable in `M` is realized. -/
theorem exists_elementaryEmbedding_forall_realize {L : Language.{u, v}} (M : Type w)
    [L.Structure M] :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (f : M ↪ₑ[L] N),
      ∀ Φ : Set (L.Formula (M ⊕ Unit)),
        (∀ s : Finset (L.Formula (M ⊕ Unit)), ↑s ⊆ Φ →
          ∃ x : M, ∀ φ ∈ s, φ.Realize (Sum.elim id fun _ => x)) →
        ∃ y : N, ∀ φ ∈ Φ, φ.Realize (Sum.elim f fun _ => y) := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · -- An empty `M` satisfies no finite set of formulas in one variable, not even the empty one.
    let e : M ≃ ULift.{max u v} M := Equiv.ulift.symm
    let := e.inducedStructure (L := L)
    exact ⟨ULift.{max u v} M, inferInstance,
      (e.inducedStructureEquiv (L := L)).toElementaryEmbedding,
      fun Φ hΦ => (IsEmpty.false (hΦ ∅ (by simp)).choose).elim⟩
  let T := L.elementaryDiagram M
  obtain ⟨N, hN⟩ := exists_modelType_elementaryDiagram_forall_typeOf_eq (L := L) M
  let := (L.lhomWithConstants M).reduct N
  refine ⟨N, inferInstance, ElementaryEmbedding.ofModelsElementaryDiagram L M N, fun Φ hΦ => ?_⟩
  -- The formulas of `Φ`, with the parameters named by constants.
  let Ψ : Set (L[[M]].Formula Unit) := BoundedFormula.constantsVarsEquiv.symm '' Φ
  obtain ⟨K, z, hz⟩ := T.exists_modelType_forall_realize_of_finset Ψ fun s hs => by
    obtain ⟨x, hx⟩ := hΦ (s.image BoundedFormula.constantsVarsEquiv) fun φ' hφ' => by
      obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hφ'
      obtain ⟨φ, hφ, rfl⟩ := hs hψ
      simpa using hφ
    refine ⟨Theory.ModelType.of T M, fun _ => x, fun ψ hψ => ?_⟩
    -- The carrier of `Theory.ModelType.of T M` is `M`, where each constant names itself.
    have : Formula.Realize (M := M) ψ fun _ => x :=
      BoundedFormula.realize_constantsVarsEquiv.1 (hx _ (Finset.mem_image_of_mem _ hψ))
    exact this
  obtain ⟨y, hy⟩ := hN (T.typeOf z)
  refine ⟨y, fun φ hφ => ?_⟩
  have hzφ := hz _ ⟨φ, hφ, rfl⟩
  have hyφ : Formula.Realize (BoundedFormula.constantsVarsEquiv.symm φ : L[[M]].Formula Unit)
      fun _ => y := by
    rw [← Theory.CompleteType.formula_mem_typeOf (T := T), hy,
      Theory.CompleteType.formula_mem_typeOf]
    exact hzφ
  have := BoundedFormula.realize_constantsVarsEquiv.2 hyφ
  rw [BoundedFormula.constantsVarsEquiv.apply_symm_apply φ] at this
  -- `f` sends `m` to the interpretation of the constant `m` in `N`.
  exact this

end FirstOrder.Language
