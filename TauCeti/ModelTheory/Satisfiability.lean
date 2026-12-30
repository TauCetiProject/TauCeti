/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Equivalence
public import Mathlib.ModelTheory.Types
public import TauCeti.ModelTheory.LanguageMap
import Mathlib.ModelTheory.Skolem
import TauCeti.ModelTheory.Semantics

/-!
# Entailment and completeness of first-order theories along language maps

Additions to Mathlib's `Mathlib.ModelTheory.Satisfiability` describing how semantic entailment
(`Theory.ModelsBoundedFormula`, written `T ⊨ᵇ φ`) and theory completeness (`Theory.IsComplete`)
behave under language homomorphisms and language equivalences across arbitrary universes.

Any language homomorphism `g : L →ᴸ L'` pushes semantic entailment forward
(`FirstOrder.Language.Theory.ModelsBoundedFormula.onTheory`): any model of `g.onTheory T` restricts
along `g.reduct` to a model of `T`. When `g` is injective, `g.defaultExpansion` expands every
nonempty model of `T` to a model of `g.onTheory T`, so `g` also reflects entailment
(`FirstOrder.Language.Theory.modelsBoundedFormula_onTheory_iff`,
`FirstOrder.Language.Theory.models_onSentence_onTheory_iff`) and reflects completeness
(`FirstOrder.Language.Theory.IsComplete.of_onTheory`). Along a language equivalence `e : L ≃ᴸ L'`,
`e.onSentence` is surjective on sentences as well, so satisfiability, entailment and completeness
are preserved and reflected (`FirstOrder.Language.LEquiv.isSatisfiable_onTheory_iff`,
`FirstOrder.Language.LEquiv.modelsBoundedFormula_onTheory_iff`,
`FirstOrder.Language.LEquiv.isComplete_onTheory_iff`).

The file also states the compactness theorem for formulas with free variables
(`FirstOrder.Language.Theory.exists_modelType_forall_realize_of_finset`): a set of formulas of
which every finite subset is realized at some assignment in a model of `T` is realized, as a
whole, at a single assignment in a single model of `T`. Its corollary
`FirstOrder.Language.Theory.exists_modelType_forall_realize_insert` adds one formula to a set
given through the finite conjunctions of its subsets, and
`FirstOrder.Language.Theory.exists_realize_and_not_realize_of_not_imp` produces a countermodel to
a failed implication modulo `T`.

## Main results

* `FirstOrder.Language.Theory.ModelsBoundedFormula.onTheory` and
  `FirstOrder.Language.Theory.modelsBoundedFormula_onTheory_iff`: entailment is preserved by every
  language map and reflected by injective ones, across arbitrary universes.
* `FirstOrder.Language.Theory.IsComplete.of_onTheory` and
  `FirstOrder.Language.LEquiv.isComplete_onTheory_iff`: completeness is reflected by injective
  language maps and invariant under language equivalences.
* `FirstOrder.Language.Theory.exists_modelType_forall_realize_of_finset` and
  `FirstOrder.Language.Theory.exists_modelType_forall_realize_insert`: compactness for sets of
  formulas with free variables.
* `FirstOrder.Language.Theory.exists_realize_and_not_realize_of_not_imp`: a failed implication
  modulo `T` has a countermodel.
* `FirstOrder.Language.exists_completeType_of_forall_finset` and
  `FirstOrder.Language.exists_completeType_of_forall_finset_of_injective`: every finitely
  satisfiable set of formulas in a nonempty family of variables over parameters extends to a
  complete type over the same parameters or over an enlarged parameter family along an injection.
* `FirstOrder.Language.ElementaryEmbedding.exists_shrink_card_le` and
  `FirstOrder.Language.exists_elementaryEmbedding_card_le_of_subset`: universe-shrinking and
  range-preserving downward Löwenheim–Skolem embeddings.
-/

public section

universe u v u' v' w w'

namespace FirstOrder.Language

namespace Theory

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {T : L.Theory} {α : Type w} {n : ℕ}

/-- **Language maps preserve semantic entailment.** If `T ⊨ᵇ φ`, then `g.onTheory T` models
`g.onBoundedFormula φ` for every language map `g : L →ᴸ L'`, across arbitrary universes. -/
theorem ModelsBoundedFormula.onTheory {φ : L.BoundedFormula α n} (h : T ⊨ᵇ φ) (g : L →ᴸ L') :
    g.onTheory T ⊨ᵇ g.onBoundedFormula φ := by
  intro M v xs
  let : L.Structure M := g.reduct M
  have : M ⊨ T := (g.onTheory_model T).1 M.is_model
  exact (g.realize_onBoundedFormula φ).2 (h.realize_boundedFormula M)

/-- **Language maps preserve sentence entailment.** If `T ⊨ᵇ φ` for a sentence `φ`, then
`g.onTheory T ⊨ᵇ g.onSentence φ`. -/
theorem ModelsBoundedFormula.onSentence {φ : L.Sentence} (h : T ⊨ᵇ φ) (g : L →ᴸ L') :
    g.onTheory T ⊨ᵇ g.onSentence φ :=
  h.onTheory g

/-- **Injective language maps preserve and reflect semantic entailment.** For an injective language
map `g : L →ᴸ L'`, `g.onTheory T` models `g.onBoundedFormula φ` if and only if `T` models `φ`. -/
theorem modelsBoundedFormula_onTheory_iff {g : L →ᴸ L'} (hg : g.Injective)
    {φ : L.BoundedFormula α n} :
    g.onTheory T ⊨ᵇ g.onBoundedFormula φ ↔ T ⊨ᵇ φ := by
  classical
  refine ⟨fun h M v xs => ?_, fun h => h.onTheory g⟩
  have : Inhabited M := Classical.inhabited_of_nonempty'
  let : L'.Structure M := g.defaultExpansion M
  have : g.IsExpansionOn M := hg.isExpansionOn_default M
  have : M ⊨ g.onTheory T := (g.onTheory_model T).2 M.is_model
  exact (g.realize_onBoundedFormula φ).1 (h.realize_boundedFormula M)

/-- **Injective language maps preserve and reflect sentence entailment.** -/
theorem models_onSentence_onTheory_iff {g : L →ᴸ L'} (hg : g.Injective) {φ : L.Sentence} :
    g.onTheory T ⊨ᵇ g.onSentence φ ↔ T ⊨ᵇ φ :=
  modelsBoundedFormula_onTheory_iff hg

/-- **Injective language maps reflect completeness.** If `g : L →ᴸ L'` is injective and
`g.onTheory T` is complete, then `T` is complete. -/
theorem IsComplete.of_onTheory {g : L →ᴸ L'} (hg : g.Injective) (h : (g.onTheory T).IsComplete) :
    T.IsComplete := by
  refine ⟨isSatisfiable_of_isSatisfiable_onTheory g h.1, fun φ => ?_⟩
  rcases h.2 (g.onSentence φ) with hφ | hφ
  · exact .inl ((models_onSentence_onTheory_iff hg).1 hφ)
  · rw [← LHom.onSentence_not] at hφ
    exact .inr ((models_onSentence_onTheory_iff hg).1 hφ)

/-- **Compactness for formulas with free variables.** If every finite subset of a set `Φ` of
formulas is realized at some assignment in some model of `T`, then all of `Φ` is realized at a
single assignment in a single model of `T`. -/
theorem exists_modelType_forall_realize_of_finset (Φ : Set (L.Formula α))
    (h : ∀ s : Finset (L.Formula α), ↑s ⊆ Φ →
      ∃ (M : ModelType.{u, v, w'} T) (x : α → M), ∀ φ ∈ s, φ.Realize x) :
    ∃ (M : ModelType.{u, v, max u v w} T) (x : α → M), ∀ φ ∈ Φ, φ.Realize x := by
  classical
  -- Name the variables by constants: `Φ` becomes a set of `L[[α]]`-sentences, and an assignment
  -- realizing `Φ` in a model of `T` is a complete type over `T` containing those sentences.
  let S : L[[α]].Theory := Formula.equivSentence '' Φ
  have hS : ((L.lhomWithConstants α).onTheory T ∪ S).IsSatisfiable := by
    refine isSatisfiable_iff_isFinitelySatisfiable.2 fun T₀ hT₀ => ?_
    obtain ⟨M, x, hx⟩ := h ((T₀.image Formula.equivSentence.symm).filter (· ∈ Φ)) fun φ hφ =>
      (Finset.mem_filter.1 hφ).2
    refine (T.typeOf x).isMaximal.1.mono fun σ hσ => ?_
    rcases hT₀ hσ with hσT | ⟨φ, hφ, rfl⟩
    · exact (T.typeOf x).subset hσT
    · refine CompleteType.formula_mem_typeOf.2 (hx φ (Finset.mem_filter.2 ⟨?_, hφ⟩))
      exact Finset.mem_image.2 ⟨_, hσ, Formula.equivSentence.symm_apply_apply φ⟩
  obtain ⟨p, hp⟩ : {p : T.CompleteType α | S ⊆ ↑p}.Nonempty :=
    Set.ne_empty_iff_nonempty.1 fun h => (CompleteType.setOfPred_subset_eq_empty_iff S).1 h hS
  obtain ⟨M, x, hx⟩ := exists_modelType_is_realized_in T p
  exact ⟨M, x, fun φ hφ => CompleteType.formula_mem_typeOf.1 (hx ▸ hp ⟨φ, hφ, rfl⟩)⟩

/-- If `φ` does not imply `ψ` over `T`, then some tuple in a model of `T` satisfies `φ` but not
`ψ`. -/
theorem exists_realize_and_not_realize_of_not_imp {φ ψ : L.Formula α} (h : ¬φ ⟹[T] ψ) :
    ∃ (M : ModelType.{u, v, max u v w} T) (x : α → M), φ.Realize x ∧ ¬ψ.Realize x := by
  simpa [Theory.Imp, models_formula_iff, Formula.realize_imp] using h

/-- **Compactness for `insert χ Γ`.** If `χ` is realized in a model of `T` together with the
conjunction of each finite subset of `Γ`, then `χ` and all of `Γ` are realized at one tuple in one
model of `T`. -/
theorem exists_modelType_forall_realize_insert (χ : L.Formula α) (Γ : Set (L.Formula α))
    (h : ∀ s : Finset (L.Formula α), ↑s ⊆ Γ → ∃ (M : ModelType.{u, v, w'} T) (x : α → M),
      χ.Realize x ∧ (Formula.iInf fun ψ : s => (ψ : L.Formula α)).Realize x) :
    ∃ (M : ModelType.{u, v, max u v w} T) (x : α → M), ∀ ψ ∈ insert χ Γ, ψ.Realize x := by
  classical
  refine exists_modelType_forall_realize_of_finset (insert χ Γ) fun s hs => ?_
  obtain ⟨M, x, hχ, hΓ⟩ := h (s.filter (· ∈ Γ)) fun ψ hψ => (Finset.mem_filter.1 hψ).2
  refine ⟨M, x, fun ψ hψ => ?_⟩
  rcases hs hψ with rfl | hψΓ
  · exact hχ
  · exact Formula.realize_iInf.1 hΓ ⟨ψ, Finset.mem_filter.2 ⟨hψ, hψΓ⟩⟩

end Theory

/-- Every finitely satisfiable set of formulas in a nonempty family of variables over parameters
`a : ι → M` extends to a complete type over the complete theory of `M` expanded by constants for
the parameters. -/
theorem exists_completeType_of_forall_finset {L : Language} {M : Type*} [L.Structure M]
    {ι γ : Type*} [Nonempty γ] (a : ι → M) (Φ : Set (L.Formula (ι ⊕ γ)))
    (hΦ : ∀ s : Finset (L.Formula (ι ⊕ γ)), ↑s ⊆ Φ →
      ∃ x : γ → M, ∀ φ ∈ s, φ.Realize (Sum.elim a x)) :
    letI : (constantsOn ι).Structure M := constantsOn.structure a
    ∃ p : (L[[ι]].completeTheory M).CompleteType γ,
      ∀ φ ∈ Φ, Formula.equivSentence
        (BoundedFormula.constantsVarsEquiv.symm φ : L[[ι]].Formula γ) ∈ p := by
  classical
  let : (constantsOn ι).Structure M := constantsOn.structure a
  obtain ⟨x₀, -⟩ := hΦ ∅ (by simp)
  let : Nonempty M := ⟨x₀ (Classical.arbitrary γ)⟩
  let T := L[[ι]].completeTheory M
  let toF : L.Formula (ι ⊕ γ) → L[[ι]].Formula γ := BoundedFormula.constantsVarsEquiv.symm
  obtain ⟨N, z, hz⟩ := Theory.exists_modelType_forall_realize_of_finset (T := T) (toF '' Φ)
    fun s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
      obtain ⟨x, hx⟩ := hΦ t ht
      refine ⟨Theory.ModelType.of T M, x, fun ψ hψ => ?_⟩
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hψ
      exact (BoundedFormula.realize_constantsVarsEquiv_symm_withConstants a).2 (hx φ hφ)
  exact ⟨T.typeOf z, fun φ hφ => Theory.CompleteType.formula_mem_typeOf.2 (hz _ ⟨φ, hφ, rfl⟩)⟩

/-- Every finitely satisfiable set of formulas in a nonempty family of variables over parameters
`a : ι → M` extends to a complete type over an enlarged parameter family `a' : ι' → M` extending
`a` along an injection `j : ι → ι'`. -/
theorem exists_completeType_of_forall_finset_of_injective {L : Language} {M : Type*}
    [L.Structure M] {ι ι' γ : Type*} [Nonempty γ] (a : ι → M) {j : ι → ι'}
    (hj : Function.Injective j) (Φ : Set (L.Formula (ι ⊕ γ)))
    (hΦ : ∀ s : Finset (L.Formula (ι ⊕ γ)), ↑s ⊆ Φ →
      ∃ x : γ → M, ∀ φ ∈ s, φ.Realize (Sum.elim a x)) :
    ∃ a' : ι' → M, (∀ i, a' (j i) = a i) ∧
      letI : (constantsOn ι').Structure M := constantsOn.structure a'
      ∃ p : (L[[ι']].completeTheory M).CompleteType γ,
        ∀ φ ∈ Φ, Formula.equivSentence (BoundedFormula.constantsVarsEquiv.symm
          (Formula.relabel (Sum.map j id) φ) : L[[ι']].Formula γ) ∈ p := by
  classical
  obtain ⟨x₀, -⟩ := hΦ ∅ (by simp)
  let a' : ι' → M := Function.extend j a fun _ => x₀ (Classical.arbitrary γ)
  have ha' (i : ι) : a' (j i) = a i := hj.extend_apply a _ i
  let : (constantsOn ι').Structure M := constantsOn.structure a'
  obtain ⟨p, hp⟩ := exists_completeType_of_forall_finset (γ := γ) a'
    (Formula.relabel (Sum.map j id) '' Φ) fun _ hs =>
      Formula.exists_forall_realize_relabel_image (funext ha') hΦ hs
  exact ⟨a', ha', p, fun φ hφ => hp _ ⟨φ, hφ, rfl⟩⟩

namespace LEquiv

variable {L : Language.{u, v}} {L' : Language.{u', v'}} (e : L ≃ᴸ L')
  {T : L.Theory} {α : Type w} {n : ℕ}

/-- A language equivalence preserves and reflects satisfiability of first-order theories. -/
@[simp]
theorem isSatisfiable_onTheory_iff : (e.toLHom.onTheory T).IsSatisfiable ↔ T.IsSatisfiable :=
  Theory.isSatisfiable_onTheory_iff e.toLHom_injective

/-- A language equivalence preserves and reflects semantic entailment of bounded formulas. -/
@[simp]
theorem modelsBoundedFormula_onTheory_iff {φ : L.BoundedFormula α n} :
    e.toLHom.onTheory T ⊨ᵇ e.toLHom.onBoundedFormula φ ↔ T ⊨ᵇ φ :=
  Theory.modelsBoundedFormula_onTheory_iff e.toLHom_injective

/-- A language equivalence preserves and reflects semantic entailment of sentences. -/
@[simp]
theorem models_onSentence_onTheory_iff {φ : L.Sentence} :
    e.toLHom.onTheory T ⊨ᵇ e.toLHom.onSentence φ ↔ T ⊨ᵇ φ :=
  Theory.models_onSentence_onTheory_iff e.toLHom_injective

/-- **Completeness along a language equivalence.** The image of a first-order theory along a
language equivalence is complete if and only if the theory is complete. -/
@[simp]
theorem isComplete_onTheory_iff : (e.toLHom.onTheory T).IsComplete ↔ T.IsComplete := by
  refine ⟨fun h => h.of_onTheory e.toLHom_injective, fun ⟨hsat, hdec⟩ => ?_⟩
  refine ⟨e.isSatisfiable_onTheory_iff.2 hsat, fun ψ => ?_⟩
  obtain ⟨φ, rfl⟩ := e.onSentence.surjective ψ
  exact (hdec φ).imp e.models_onSentence_onTheory_iff.2 e.models_onSentence_onTheory_iff.2

end LEquiv

/-- Shrink the domain of an elementary embedding `f : K ↪ₑ[L] N` to universe `w` when its lifted
cardinality is bounded by a cardinal `θ : Cardinal.{w}`. -/
theorem ElementaryEmbedding.exists_shrink_card_le.{u₁, v₁, w₀, w₁, w₂}
    {L : Language.{u₁, v₁}} {K : Type w₁} {N : Type w₂} [L.Structure K] [L.Structure N]
    (f : K ↪ₑ[L] N) {θ : Cardinal.{w₀}}
    (hK : Cardinal.lift.{w₀} (Cardinal.mk K) ≤ Cardinal.lift.{w₁} θ) :
    ∃ (A : Type w₀) (_ : L.Structure A) (g : A ↪ₑ[L] N),
      Cardinal.mk A ≤ θ ∧ Set.range g = Set.range f := by
  have : Small.{w₀} K := Cardinal.small_of_lift_mk_le_lift hK
  let e : K ≃ Shrink.{w₀} K := equivShrink K
  let := e.inducedStructure (L := L)
  let g : Shrink.{w₀} K ↪ₑ[L] N :=
    f.comp (e.inducedStructureEquiv (L := L)).symm.toElementaryEmbedding
  have hg : (g : Shrink.{w₀} K → N) = f ∘ e.symm := funext fun x => by
    simp only [g, ElementaryEmbedding.comp_apply, Equiv.coe_toElementaryEmbedding,
      _root_.Equiv.toFun_inducedStructureEquiv_Symm, Function.comp_apply]
  refine ⟨Shrink.{w₀} K, inferInstance, g, ?_, ?_⟩
  · rw [← Cardinal.lift_le.{w₁}, Cardinal.lift_mk_shrink' K]
    exact hK
  · rw [hg]
    exact e.symm.surjective.range_comp f

/-- **Downward Löwenheim–Skolem with prescribed subset.** Given a subset `S` of `N` and an
infinite cardinal `θ : Cardinal.{w₀}` at least `Cardinal.mk S` and `L.card`, there is an elementary
embedding into `N` from a structure in universe `w₀` of cardinality at most `θ` whose range
contains `S`. -/
theorem exists_elementaryEmbedding_card_le_of_subset.{u₁, v₁, w₀, w₁}
    (L : Language.{u₁, v₁}) {N : Type w₁} [L.Structure N] (S : Set N) (θ : Cardinal.{w₀})
    (hθ : Cardinal.aleph0 ≤ θ)
    (hS : Cardinal.lift.{w₀} (Cardinal.mk S) ≤ Cardinal.lift.{w₁} θ)
    (hL : Cardinal.lift.{w₀} L.card ≤ Cardinal.lift.{max u₁ v₁} θ) :
    ∃ (A : Type w₀) (_ : L.Structure A) (g : A ↪ₑ[L] N),
      Cardinal.mk A ≤ θ ∧ S ⊆ Set.range g := by
  cases le_or_gt (Cardinal.lift.{w₁} θ) (Cardinal.lift.{w₀} (Cardinal.mk N)) with
  | inl hle =>
    obtain ⟨K, hSK, hKcard⟩ := exists_elementarySubstructure_card_eq L S θ hθ hS hL hle
    obtain ⟨A, _, g, hAcard, hrange⟩ := K.subtype.exists_shrink_card_le hKcard.le
    exact ⟨A, inferInstance, g, hAcard, fun z hz => hrange ▸ ⟨⟨z, hSK hz⟩, rfl⟩⟩
  | inr hgt =>
    obtain ⟨A, _, g, hAcard, hrange⟩ :=
      (ElementaryEmbedding.refl L N).exists_shrink_card_le hgt.le
    exact ⟨A, inferInstance, g, hAcard, fun z _ => hrange ▸ ⟨z, rfl⟩⟩

open Cardinal in
/-- **Downward Löwenheim–Skolem** for countable languages. In any universe there is a
countable structure embedding elementarily into `M`, even when `M` is finite. -/
theorem exists_countable_elementaryEmbedding (L : Language.{u, v}) [Countable L.Symbols]
    (M : Type w) [L.Structure M] :
    ∃ (A : Type w') (_ : L.Structure A), Countable A ∧ Nonempty (A ↪ₑ[L] M) := by
  obtain ⟨A, _, g, hA, -⟩ := exists_elementaryEmbedding_card_le_of_subset L (∅ : Set M)
    (ℵ₀ : Cardinal.{w'}) le_rfl (by simp)
    (by simpa [Language.card] using
      lift_le.{w'}.mpr (mk_le_aleph0_iff.mpr (inferInstance : Countable L.Symbols)))
  exact ⟨A, inferInstance, mk_le_aleph0_iff.mp hA, ⟨g⟩⟩

end FirstOrder.Language
