/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.ElementaryMaps
public import TauCeti.ModelTheory.BackAndForth.PotentialIso

/-!
# Back-and-forth families

A back-and-forth family between `L`-structures `M` and `N` is a nonempty set `F` of partial
isomorphisms `M ≃ₚ[L] N` in which every member extends, inside `F`, to a member whose domain
contains any prescribed element of `M` (forth) and to one whose codomain contains any prescribed
element of `N` (back). No condition is put on the size of the domains, and the language is
arbitrary: function and constant symbols are allowed.

Every member of a back-and-forth family preserves all first-order formulas with parameters in its
domain. Consequently `M` and `N` are elementarily equivalent, a member defined on all of `M` is an
elementary embedding, and a member that sends the interpretations of a family of new constants in
`M` to their interpretations in `N` makes `M` and `N` elementarily equivalent in the expanded
language. This is the form in which back-and-forth arguments prove elementary equivalence from
saturation: one builds a family of partial isomorphisms between small substructures of saturated
models and checks its extension property.

Unlike `TauCeti.PotentialIso`, whose members have finitely generated domains and which is tied to
relational languages through Karp's theorem, the families here may contain partial isomorphisms
between arbitrary substructures, and preservation of first-order formulas is proved directly for
every language.

## Main definitions

* `TauCeti.IsBackAndForth`: a nonempty set of partial isomorphisms with the back and forth
  extension properties.
* `TauCeti.IsBackAndForth.toElementaryEmbedding`: a member of a back-and-forth family defined on
  all of `M`, as an elementary embedding.

## Main results

* `TauCeti.IsBackAndForth.realize_boundedFormula`, `TauCeti.IsBackAndForth.realize_iff`:
  every member of a back-and-forth family preserves all formulas with parameters in its domain.
* `TauCeti.IsBackAndForth.potentialIso`: finitely generated restrictions of a back-and-forth
  family witness `TauCeti.PotentialIso`.
* `TauCeti.IsBackAndForth.elementarilyEquivalent`: structures linked by a back-and-forth family
  are elementarily equivalent.
* `TauCeti.IsBackAndForth.elementarilyEquivalent_withConstants`: the relative form, for the
  language `L[[α]]` with constants interpreted compatibly with a member of the family.
* `TauCeti.isBackAndForth_setOf_fg`: if `(M, N)` and `(N, M)` are extension pairs, the finitely
  generated partial isomorphisms form a back-and-forth family. The case of dense linear orders
  without endpoints is `TauCeti.isBackAndForth_setOf_fg_of_dlo` in
  `TauCeti.ModelTheory.BackAndForth.LinearOrder`.

## References

* D. Marker, *Model Theory: An Introduction*, GTM 217, Springer, 2002, §2.4 and Lemma 4.3.17.
* K. Tent and M. Ziegler, *A Course in Model Theory*, Lecture Notes in Logic 40, Cambridge, 2012,
  §1.3 (partial isomorphisms and the back-and-forth method).
-/

public section

universe u v w w'

namespace TauCeti

open FirstOrder FirstOrder.Language

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- A back-and-forth family between `M` and `N`: a nonempty set of partial isomorphisms in which
every member extends, inside the family, to a member whose domain contains any given element of
`M` (forth) and to one whose codomain contains any given element of `N` (back). -/
structure IsBackAndForth (F : Set (M ≃ₚ[L] N)) : Prop where
  /-- A back-and-forth family has a member. -/
  nonempty : F.Nonempty
  /-- Every member extends inside the family to cover any element of `M`. -/
  forth : ∀ f ∈ F, ∀ m : M, ∃ g ∈ F, f ≤ g ∧ m ∈ g.dom
  /-- Every member extends inside the family to reach any element of `N`. -/
  back : ∀ f ∈ F, ∀ n : N, ∃ g ∈ F, f ≤ g ∧ n ∈ g.cod

namespace IsBackAndForth

variable {F : Set (M ≃ₚ[L] N)}

/-- Inverting every member of a back-and-forth family gives a back-and-forth family in the other
direction. -/
theorem symm (hF : IsBackAndForth F) : IsBackAndForth (PartialEquiv.symm ⁻¹' F) where
  nonempty := let ⟨f, hf⟩ := hF.nonempty; ⟨f.symm, by simpa using hf⟩
  forth f hf n :=
    let ⟨g, hg, hfg, hn⟩ := hF.back _ hf n
    ⟨g.symm, by simpa using hg, PartialEquiv.symm_le_iff.1 hfg, hn⟩
  back f hf m :=
    let ⟨g, hg, hfg, hm⟩ := hF.forth _ hf m
    ⟨g.symm, by simpa using hg, PartialEquiv.symm_le_iff.1 hfg, hm⟩

/-- Inverting the members of a family gives a back-and-forth family exactly when the family is
one. -/
@[simp]
theorem symm_iff : IsBackAndForth (PartialEquiv.symm ⁻¹' F) ↔ IsBackAndForth F := by
  refine ⟨fun h => ?_, symm⟩
  simpa [Set.preimage_preimage] using h.symm

/-- Restricting the members of a back-and-forth family to finitely generated substructures
witnesses potential isomorphism. -/
theorem potentialIso (hF : IsBackAndForth F) : PotentialIso (L := L) M N := by
  refine potentialIso_def.mpr ⟨{f | ∃ e ∈ F, f.val ≤ e}, ?_, ?_, ?_⟩
  · obtain ⟨e, he⟩ := hF.nonempty
    exact ⟨⟨e.domRestrict bot_le, Substructure.fg_bot⟩, e, he, e.domRestrict_le bot_le⟩
  · rintro f ⟨e, he, hfe⟩ m
    obtain ⟨e', he', hee', hm⟩ := hF.forth e he m
    have hfe' : f.val ≤ e' := hfe.trans hee'
    have hA : Substructure.closure L {m} ⊔ f.val.dom ≤ e'.dom :=
      sup_le (Substructure.closure_le.2 (Set.singleton_subset_iff.2 hm))
        (PartialEquiv.dom_le_dom hfe')
    let g : L.FGEquiv M N :=
      ⟨e'.domRestrict hA, (Substructure.fg_closure_singleton m).sup f.property⟩
    refine ⟨g, ⟨e', he', e'.domRestrict_le hA⟩, ?_,
      PartialEquiv.le_domRestrict f.val e' le_sup_right hA hfe'⟩
    exact mem_of_le_of_mem le_sup_left (Substructure.subset_closure (Set.mem_singleton m))
  · rintro f ⟨e, he, hfe⟩ n
    obtain ⟨e', he', hee', hn⟩ := hF.back e he n
    have hfe' : f.val ≤ e' := hfe.trans hee'
    have hA : Substructure.closure L {n} ⊔ f.val.cod ≤ e'.cod :=
      sup_le (Substructure.closure_le.2 (Set.singleton_subset_iff.2 hn))
        (PartialEquiv.cod_le_cod hfe')
    let g : L.FGEquiv M N :=
      ⟨e'.codRestrict hA, (e'.codRestrict hA).dom_fg_iff_cod_fg.mpr
        ((Substructure.fg_closure_singleton n).sup (f.val.dom_fg_iff_cod_fg.mp f.property))⟩
    refine ⟨g, ⟨e', he', e'.codRestrict_le hA⟩, ?_,
      PartialEquiv.le_codRestrict f.val e' le_sup_right hA hfe'⟩
    exact mem_of_le_of_mem le_sup_left (Substructure.subset_closure (Set.mem_singleton n))

/-- **Preservation of formulas.** Every member `f` of a back-and-forth family preserves every
bounded formula: for parameters and bound values taken in the domain of `f`, the formula holds in
`M` exactly when it holds in `N` at their images under `f`. -/
theorem realize_boundedFormula (hF : IsBackAndForth F) {f : M ≃ₚ[L] N} (hf : f ∈ F) {α : Type*}
    {n : ℕ} (φ : L.BoundedFormula α n) (v : α → f.dom) (xs : Fin n → f.dom) :
    φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) ↔
      φ.Realize (f.toEmbedding ∘ v) (f.toEmbedding ∘ xs) := by
  induction φ generalizing f with
  | falsum => rfl
  | equal t₁ t₂ => exact f.realize_boundedFormula_of_isQF (.of_isAtomic (.equal t₁ t₂)) v xs
  | rel R ts => exact f.realize_boundedFormula_of_isQF (.of_isAtomic (.rel R ts)) v xs
  | imp φ ψ ihφ ihψ => simp only [BoundedFormula.realize_imp, ihφ hf, ihψ hf]
  | all φ ih =>
    -- Extending `f` to `g` inside the family and adding one bound value `c` from the domain of
    -- `g` reduces the quantifier step to the induction hypothesis for `g`.
    have key : ∀ g ∈ F, f ≤ g → ∀ c : g.dom,
        φ.Realize (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ xs) (c : M)) ↔
          φ.Realize (f.toEmbedding ∘ v) (Fin.snoc (f.toEmbedding ∘ xs) (g.toEmbedding c)) := by
      intro g hg hfg c
      -- Transport `v` and `xs` along the inclusion of `f.dom` into `g.dom`, where `g` agrees
      -- with `f`, and apply the induction hypothesis for `g`.
      have hle := PartialEquiv.dom_le_dom hfg
      have hi : Subtype.val ∘ Substructure.inclusion hle = Subtype.val := by
        rw [Substructure.coe_inclusion]
        exact Set.val_comp_inclusion hle
      -- `toEmbedding` is by definition `subtype _` composed with `toEquiv.toEmbedding`, so
      -- Mathlib's `subtype_toEquiv_inclusion` says `g` restricts to `f` along the inclusion.
      have hfg' : g.toEmbedding ∘ Substructure.inclusion hle = f.toEmbedding :=
        congrArg DFunLike.coe (PartialEquiv.subtype_toEquiv_inclusion hfg)
      simpa only [Fin.comp_snoc, ← Function.comp_assoc, hfg', hi] using
        ih hg (Substructure.inclusion hle ∘ v) (Fin.snoc (Substructure.inclusion hle ∘ xs) c)
    simp only [BoundedFormula.realize_all]
    constructor
    · intro h n
      obtain ⟨g, hg, hfg, hn⟩ := hF.back f hf n
      have hc : g.toEmbedding (g.toEquiv.symm ⟨n, hn⟩) = n := by simp
      simpa only [hc] using (key g hg hfg (g.toEquiv.symm ⟨n, hn⟩)).1 (h _)
    · intro h m
      obtain ⟨g, hg, hfg, hm⟩ := hF.forth f hf m
      exact (key g hg hfg ⟨m, hm⟩).2 (h _)

/-- **Preservation of formulas.** Every member `f` of a back-and-forth family is partial
elementary: a formula with parameters in the domain of `f` holds in `M` exactly when it holds in
`N` at their images. -/
theorem realize_iff (hF : IsBackAndForth F) {f : M ≃ₚ[L] N} (hf : f ∈ F) {α : Type*}
    (φ : L.Formula α) (v : α → f.dom) :
    φ.Realize (fun i => (v i : M)) ↔ φ.Realize (fun i => (f.toEquiv (v i) : N)) := by
  simpa only [Formula.Realize, Function.comp_def, PartialEquiv.toEmbedding_apply,
    Unique.eq_default] using hF.realize_boundedFormula hf φ v default

/-- Structures linked by a back-and-forth family are elementarily equivalent. -/
theorem elementarilyEquivalent (hF : IsBackAndForth F) : M ≅[L] N := by
  obtain ⟨f, hf⟩ := hF.nonempty
  refine (elementarilyEquivalent_iff (L := L)).2 fun φ => ?_
  simpa only [Sentence.Realize, Unique.eq_default] using
    hF.realize_iff hf φ (default : Empty → f.dom)

/-- **The relative form.** Let `M` and `N` interpret constants indexed by `α`. If a member of a
back-and-forth family sends the interpretation of each constant in `M` to its interpretation in
`N`, then `M` and `N` are elementarily equivalent in the language `L[[α]]`. With `α` a common
substructure `A` of `M` and `N`, each constant naming itself, this says that `M` and `N` satisfy
the same sentences with parameters from `A`. -/
theorem elementarilyEquivalent_withConstants (hF : IsBackAndForth F) {f : M ≃ₚ[L] N} (hf : f ∈ F)
    {α : Type*} [L[[α]].Structure M] [L[[α]].Structure N]
    [(L.lhomWithConstants α).IsExpansionOn M] [(L.lhomWithConstants α).IsExpansionOn N]
    (hcon : ∀ a : α, ∃ h : (L.con a : M) ∈ f.dom, f.toEquiv ⟨_, h⟩ = (L.con a : N)) :
    L[[α]].ElementarilyEquivalent M N := by
  choose hmem hval using hcon
  refine (elementarilyEquivalent_iff (L := L[[α]])).2 fun φ => ?_
  rw [← Formula.realize_equivSentence_symm_con M φ, ← Formula.realize_equivSentence_symm_con N φ]
  simpa only [hval] using hF.realize_iff hf (Formula.equivSentence.symm φ) fun a => ⟨_, hmem a⟩

/-- A member of a back-and-forth family that is defined on all of `M` preserves every formula. -/
theorem realize_toEmbeddingOfEqTop (hF : IsBackAndForth F) {f : M ≃ₚ[L] N} (hf : f ∈ F)
    (h : f.dom = ⊤) {α : Type*} (φ : L.Formula α) (v : α → M) :
    φ.Realize (PartialEquiv.toEmbeddingOfEqTop h ∘ v) ↔ φ.Realize v := by
  have := hF.realize_iff hf φ fun a => ⟨v a, h.symm ▸ Substructure.mem_top (v a)⟩
  simpa only [Function.comp_def, PartialEquiv.toEmbeddingOfEqTop_apply] using this.symm

/-- A member of a back-and-forth family that is defined on all of `M`, as an elementary
embedding. -/
def toElementaryEmbedding (hF : IsBackAndForth F) {f : M ≃ₚ[L] N} (hf : f ∈ F) (h : f.dom = ⊤) :
    M ↪ₑ[L] N where
  toFun := PartialEquiv.toEmbeddingOfEqTop h
  map_formula' _ φ x := hF.realize_toEmbeddingOfEqTop hf h φ x

/-- The elementary embedding given by a member defined on all of `M` is that member, as an
embedding. -/
@[simp]
theorem coe_toElementaryEmbedding (hF : IsBackAndForth F) {f : M ≃ₚ[L] N} (hf : f ∈ F)
    (h : f.dom = ⊤) : ⇑(hF.toElementaryEmbedding hf h) = PartialEquiv.toEmbeddingOfEqTop h :=
  (rfl)

end IsBackAndForth

/-- An isomorphism, as a partial isomorphism defined everywhere, forms a back-and-forth family on
its own. -/
theorem _root_.FirstOrder.Language.Equiv.isBackAndForth_singleton (e : M ≃[L] N) :
    IsBackAndForth {e.toEmbedding.toPartialEquiv} where
  nonempty := Set.singleton_nonempty _
  forth f hf m := ⟨f, hf, le_rfl, by
    rw [Set.mem_singleton_iff.1 hf, Embedding.toPartialEquiv_dom]
    exact Substructure.mem_top m⟩
  back f hf n := ⟨f, hf, le_rfl, by
    rw [Set.mem_singleton_iff.1 hf, Embedding.toPartialEquiv_cod,
      Hom.range_eq_top.mpr e.surjective]
    exact Substructure.mem_top n⟩

/-- If some finitely generated partial isomorphism from `M` to `N` exists, and every finitely
generated partial isomorphism from `M` to `N`, and every one from `N` to `M`, extends to cover any
further element of its source, then the finitely generated partial isomorphisms from `M` to `N`
form a back-and-forth family. -/
theorem isBackAndForth_setOf_fg [Nonempty (L.FGEquiv M N)] (hMN : L.IsExtensionPair M N)
    (hNM : L.IsExtensionPair N M) : IsBackAndForth {f : M ≃ₚ[L] N | f.dom.FG} where
  nonempty := let f : L.FGEquiv M N := Classical.arbitrary _; ⟨f.val, f.property⟩
  forth f hf m := let ⟨g, hm, hfg⟩ := hMN ⟨f, hf⟩ m; ⟨g.val, g.property, hfg, hm⟩
  back f hf n := let ⟨g, hn, hfg⟩ := isExtensionPair_iff_cod.1 hNM ⟨f, hf⟩ n
    ⟨g.val, g.property, hfg, hn⟩

end TauCeti
