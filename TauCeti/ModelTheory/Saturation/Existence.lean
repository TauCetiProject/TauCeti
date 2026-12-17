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
-/

public section

namespace FirstOrder.Language

universe u v w w₁

/-- Complete types are maximal: a complete type contained in another is equal to it. -/
theorem Theory.CompleteType.eq_of_subset {L : Language.{u, v}} {T : L.Theory} {α : Type w₁}
    {p q : T.CompleteType α} (h : (p : Set L[[α]].Sentence) ⊆ q) : p = q := by
  refine SetLike.ext fun σ => ⟨fun hσ => h hσ, fun hσ => ?_⟩
  by_contra hn
  exact (q.not_mem_iff σ).1 (h ((p.not_mem_iff σ).2 hn)) hσ

/-- A formula in one variable, relabeled to the variable `p`, holds at `v` when it holds at
`v p`. -/
private theorem realize_relabel_const {L : Language} {α N : Type*} [L.Structure N] (p : α)
    (φ : L.Formula Unit) (v : α → N) :
    (φ.relabel fun _ => p).Realize v ↔ φ.Realize fun _ : Unit => v p := by
  rw [Formula.realize_relabel]
  rfl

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
    change ψ.Realize (fun p => v p () : T.CompleteType Unit → M)
    obtain e := hq ⟨ψ, hψ⟩
    dsimp only at e
    rw [e, realize_relabel_const]
    have := Theory.CompleteType.mem_typeOf.1 (hv (q ⟨ψ, hψ⟩) (σ ⟨ψ, hψ⟩)
      (Finset.mem_image_of_mem _ (by simp)))
    convert this using 2
  exact ⟨N, fun p => ⟨x p, (Theory.CompleteType.eq_of_subset fun σ hσ =>
    Theory.CompleteType.mem_typeOf.2
      ((realize_relabel_const p _ x).1 (hx _ ⟨p, σ, hσ, rfl⟩))).symm⟩⟩

end FirstOrder.Language
