/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Saturation.Basic
public import Mathlib.ModelTheory.ElementaryMaps
import TauCeti.ModelTheory.Satisfiability
import TauCeti.ModelTheory.DirectLimit
import TauCeti.ModelTheory.ModelExistence.ElementaryEmbedding
import TauCeti.ModelTheory.Saturation.FiniteTypes
import TauCeti.ModelTheory.Semantics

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

Iterating this step along `ℕ` and taking the direct limit, which is an elementary extension of
each stage by Tarski's elementary chain lemma (`FirstOrder.Language.DirectLimit.elementaryOf`),
gives an `ℵ₀`-saturated elementary extension of every nonempty structure
(`FirstOrder.Language.exists_elementaryEmbedding_isSaturated_aleph0`): finitely many parameters of
the limit come from one stage, and the next stage realizes every partial type over it. This is the
saturated model used by the test for quantifier elimination by extending embeddings into
`ℵ₀`-saturated models.
-/

public section

open scoped Cardinal

namespace FirstOrder.Language

universe u v w w'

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

/-! ### An `ℵ₀`-saturated elementary extension -/

section Chain

variable {L : Language.{u, v}}

/-- One step of the chain: an elementary extension of `K` in which every set of formulas in one
variable with parameters from `K` that is finitely satisfiable in `K` is realized. -/
private structure Step (K : Type w) [L.Structure K] where
  /-- The carrier of the extension. -/
  carrier : Type (max u v w)
  /-- The structure on the extension. -/
  str : L.Structure carrier
  /-- The elementary embedding of `K`. -/
  emb : K ↪ₑ[L] carrier
  /-- Finitely satisfiable sets of formulas over `K` are realized. -/
  realize : ∀ Φ : Set (L.Formula (K ⊕ Unit)),
    (∀ s : Finset (L.Formula (K ⊕ Unit)), ↑s ⊆ Φ →
      ∃ x : K, ∀ φ ∈ s, φ.Realize (Sum.elim id fun _ => x)) →
    ∃ y : carrier, ∀ φ ∈ Φ, φ.Realize (Sum.elim emb fun _ => y)

attribute [local instance] Step.str

/-- A chosen step of the chain. -/
private noncomputable def step (K : Type w) [L.Structure K] : Step (L := L) K :=
  let h := exists_elementaryEmbedding_forall_realize (L := L) K
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec⟩

/-- The stages of the chain over `M`, each with its structure. -/
private noncomputable def stage (M : Type w) [L.Structure M] :
    ℕ → Σ N : Type (max u v w), L.Structure N
  | 0 => ⟨(step (L := L) M).carrier, inferInstance⟩
  | n + 1 =>
    letI := (stage M n).2
    ⟨(step (L := L) (stage M n).1).carrier, inferInstance⟩

private noncomputable instance (M : Type w) [L.Structure M] (n : ℕ) :
    L.Structure (stage (L := L) M n).1 :=
  (stage M n).2

/-- The elementary embedding of `M` into the first stage. -/
private noncomputable def baseEmb (M : Type w) [L.Structure M] : M ↪ₑ[L] (stage (L := L) M 0).1 :=
  -- `stage M 0` unfolds by definition to the step over `M`.
  (step M).emb

/-- The elementary embedding of a stage into the next one. -/
private noncomputable def stageEmb (M : Type w) [L.Structure M] (n : ℕ) :
    (stage (L := L) M n).1 ↪ₑ[L] (stage (L := L) M (n + 1)).1 :=
  -- `stage M (n + 1)` unfolds by definition to the step over `stage M n`.
  (step (stage M n).1).emb

/-- The next stage realizes every set of formulas in one variable with parameters from a stage
that is finitely satisfiable in that stage. -/
private theorem stageEmb_exists_realize (M : Type w) [L.Structure M] (n : ℕ)
    (Φ : Set (L.Formula ((stage (L := L) M n).1 ⊕ Unit)))
    (hΦ : ∀ s : Finset (L.Formula ((stage (L := L) M n).1 ⊕ Unit)), ↑s ⊆ Φ →
      ∃ x : (stage (L := L) M n).1, ∀ φ ∈ s, φ.Realize (Sum.elim id fun _ => x)) :
    ∃ y : (stage (L := L) M (n + 1)).1, ∀ φ ∈ Φ, φ.Realize (Sum.elim (stageEmb M n) fun _ => y) :=
  -- `stage M (n + 1)` and `stageEmb M n` unfold by definition to the step over `stage M n`.
  (step (stage M n).1).realize Φ hΦ

/-- The transition embeddings between the stages. -/
private noncomputable abbrev stageMap (M : Type w) [L.Structure M] :
    ∀ i j, i ≤ j → (stage (L := L) M i).1 ↪[L] (stage (L := L) M j).1 :=
  DirectedSystem.natLERec fun n => (stageEmb M n).toEmbedding

/-- The direct limit of the chain over `M`. -/
private abbrev Limit (M : Type w) [L.Structure M] : Type (max u v w) :=
  DirectLimit (fun n => (stage (L := L) M n).1) (stageMap M)

/-- The elementary embedding of a stage into the limit. -/
private noncomputable def limitEmb (M : Type w) [L.Structure M] (n : ℕ) :
    (stage (L := L) M n).1 ↪ₑ[L] Limit (L := L) M :=
  DirectLimit.elementaryOf (G := fun n => (stage (L := L) M n).1) (f := stageMap M)
    (fun _ _ hij _ φ x => DirectedSystem.realize_natLERec (stageEmb M) hij φ x) n

/-- The embeddings of the stages into the limit commute with the steps of the chain. -/
private theorem limitEmb_succ_stageEmb (M : Type w) [L.Structure M] (n : ℕ)
    (x : (stage (L := L) M n).1) : limitEmb M (n + 1) (stageEmb M n x) = limitEmb M n x := by
  simpa [limitEmb, stageMap] using DirectLimit.of_f (L := L) (G := fun n => (stage (L := L) M n).1)
    (f := stageMap M) (hij := n.le_succ) (x := x)

/-- The limit of the chain is `ℵ₀`-saturated: finitely many parameters come from one stage, a
partial type over them is finitely satisfiable in that stage, and the next stage realizes it. -/
private theorem isSaturated_limit (M : Type w) [L.Structure M] [Nonempty (Limit (L := L) M)] :
    L.IsSaturated (ℵ₀ : Cardinal.{w'}) (Limit (L := L) M) := by
  refine IsSaturated.of_forall_exists_realize fun {ι} a hι Φ hΦ => ?_
  have : Finite ι := Cardinal.mk_lt_aleph0_iff.1 hι
  -- The parameters come from one stage `n`.
  obtain ⟨n, b, rfl⟩ := DirectLimit.exists_quotient_mk'_sigma_mk'_eq _ _ a
  have hb : (fun i => ⟦Structure.Sigma.mk (stageMap M) n (b i)⟧ : ι → Limit (L := L) M) =
      limitEmb M n ∘ b :=
    funext fun i => by simp [limitEmb, DirectLimit.of_apply]
  rw [hb] at hΦ ⊢
  -- The partial type, with its parameters read in stage `n`.
  let r : L.Formula (ι ⊕ Unit) → L.Formula ((stage (L := L) M n).1 ⊕ Unit) :=
    fun φ => φ.relabel (Sum.map b id)
  obtain ⟨z, hz⟩ := stageEmb_exists_realize M n (r '' Φ) fun s hs => by
    classical
    obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
    obtain ⟨y, hy⟩ := Formula.exists_forall_realize_of_forall_realize_imp
      (fun φ => ((limitEmb M n).map_formula φ b).1) t (by
        obtain ⟨x, hx⟩ := hΦ t ht
        exact ⟨fun _ => x, hx⟩)
    refine ⟨y (), fun φ hφ => ?_⟩
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hφ
    simpa [r, Formula.realize_relabel, Sum.elim_comp_map] using hy ψ hψ
  refine ⟨limitEmb M (n + 1) z, fun φ hφ => ?_⟩
  have h := ((limitEmb M (n + 1)).map_formula (r φ) _).2 (hz _ ⟨φ, hφ, rfl⟩)
  rw [Formula.realize_relabel] at h
  convert h using 2
  ext (i | i)
  · exact (limitEmb_succ_stageEmb M n (b i)).symm
  · rfl

/-- **Existence of `ℵ₀`-saturated elementary extensions.** Every nonempty structure has an
`ℵ₀`-saturated elementary extension. -/
theorem exists_elementaryEmbedding_isSaturated_aleph0 (M : Type w) [L.Structure M]
    [Nonempty M] :
    ∃ (N : Type (max u v w)) (_ : L.Structure N),
      L.IsSaturated (ℵ₀ : Cardinal.{w'}) N ∧ Nonempty (M ↪ₑ[L] N) := by
  let e : M ↪ₑ[L] Limit (L := L) M := (limitEmb M 0).comp (baseEmb M)
  have : Nonempty (Limit (L := L) M) := ⟨e (Classical.arbitrary M)⟩
  exact ⟨Limit M, inferInstance, isSaturated_limit M, ⟨e⟩⟩

end Chain

end FirstOrder.Language
