/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.BackAndForth.Family

/-!
# Potential isomorphisms

Two structures are potentially isomorphic when some nonempty family of equivalences between
finitely generated substructures has the back-and-forth extension property. Crucially, extensions
must remain inside the chosen family. Mathlib's `Language.IsExtensionPair` instead requires every
finitely generated partial equivalence to extend; holding in both directions, together with an
initial finitely generated partial equivalence, it implies potential isomorphism
(`FirstOrder.Language.IsExtensionPair.potentialIso`).

`TauCeti.IsBackAndForth.potentialIso` restricts the members of an arbitrary back-and-forth family
to finitely generated substructures. Both existence results use this bridge.
`FirstOrder.Language.FGEquiv.exists_le_le_of_mem_dom` and
`FirstOrder.Language.FGEquiv.exists_le_le_of_mem_cod` construct finitely generated extensions
within a specified partial equivalence.

In any language, potential isomorphism is reflexive, since an isomorphism gives one
(`FirstOrder.Language.Equiv.potentialIso`), symmetric (`TauCeti.PotentialIso.symm`), and
transitive (`TauCeti.PotentialIso.trans`), by composing members of the two families.

The definition is the finitely-generated-partial-equivalence presentation of the back-and-forth
systems used by Carol Karp, *Finite-quantifier equivalence* (1965). Cameron Freer's
`cameronfreer/infinitary-logic`, `InfinitaryLogic/Karp/PotentialIso.lean` at checkpoint
`9f82bd572af2d79a043c6bc3f1b745f14e0bcaa4`, instead uses finite tuples; the two presentations
agree for relational languages.
-/

public section

universe u v w w'

namespace TauCeti

open FirstOrder FirstOrder.Language

variable {L : Language.{u, v}} {M : Type w} {N : Type w'}
variable [L.Structure M] [L.Structure N]

/-- Two structures are potentially isomorphic if a nonempty set of finitely generated partial
equivalences admits extensions containing every element on either side. -/
def PotentialIso (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] : Prop :=
  ∃ S : Set (L.FGEquiv M N), S.Nonempty ∧
    (∀ f ∈ S, ∀ m : M, ∃ g ∈ S, m ∈ g.val.dom ∧ f ≤ g) ∧
    (∀ f ∈ S, ∀ n : N, ∃ g ∈ S, n ∈ g.val.cod ∧ f ≤ g)

/-- Potential isomorphism is witnessed by a nonempty family closed under extensions on both
sides. -/
theorem potentialIso_def : PotentialIso (L := L) M N ↔
    ∃ S : Set (L.FGEquiv M N), S.Nonempty ∧
      (∀ f ∈ S, ∀ m : M, ∃ g ∈ S, m ∈ g.val.dom ∧ f ≤ g) ∧
      (∀ f ∈ S, ∀ n : N, ∃ g ∈ S, n ∈ g.val.cod ∧ f ≤ g) :=
  Iff.rfl

/-- A finitely generated partial equivalence below `e` extends within `e` to cover any
element in the domain of `e`. -/
theorem _root_.FirstOrder.Language.FGEquiv.exists_le_le_of_mem_dom (f : L.FGEquiv M N)
    {e : M ≃ₚ[L] N} (h : f.val ≤ e) {m : M} (hm : m ∈ e.dom) :
    ∃ g : L.FGEquiv M N, m ∈ g.val.dom ∧ f ≤ g ∧ g.val ≤ e := by
  have hA : Substructure.closure L {m} ⊔ f.val.dom ≤ e.dom :=
    sup_le (Substructure.closure_le.2 (Set.singleton_subset_iff.2 hm))
      (PartialEquiv.dom_le_dom h)
  have hfg : (e.domRestrict hA).dom.FG := by
    rw [PartialEquiv.domRestrict_dom]
    exact (Substructure.fg_closure_singleton m).sup f.property
  have hm' : m ∈ (e.domRestrict hA).dom := by
    rw [PartialEquiv.domRestrict_dom]
    exact mem_of_le_of_mem le_sup_left (Substructure.subset_closure (Set.mem_singleton m))
  exact ⟨⟨e.domRestrict hA, hfg⟩, hm', PartialEquiv.le_domRestrict f.val e le_sup_right hA h,
    e.domRestrict_le hA⟩

/-- A finitely generated partial equivalence below `e` extends within `e` to cover any
element in the codomain of `e`. -/
theorem _root_.FirstOrder.Language.FGEquiv.exists_le_le_of_mem_cod (f : L.FGEquiv M N)
    {e : M ≃ₚ[L] N} (h : f.val ≤ e) {n : N} (hn : n ∈ e.cod) :
    ∃ g : L.FGEquiv M N, n ∈ g.val.cod ∧ f ≤ g ∧ g.val ≤ e := by
  have hs : f.symm.val ≤ e.symm := PartialEquiv.monotone_symm h
  obtain ⟨g, hng, hfg, hge⟩ := f.symm.exists_le_le_of_mem_dom hs hn
  have hg : g.symm.val ≤ e := PartialEquiv.symm_le_iff.2 hge
  exact ⟨g.symm, hng, PartialEquiv.symm_le_iff.1 hfg, hg⟩

/-- Restricting the members of a back-and-forth family to finitely generated substructures
witnesses potential isomorphism. The proof generalizes the original restriction construction
for `FirstOrder.Language.Equiv.potentialIso` from a single isomorphism to a family. -/
theorem IsBackAndForth.potentialIso {F : Set (M ≃ₚ[L] N)} (hF : IsBackAndForth F) :
    PotentialIso (L := L) M N := by
  refine potentialIso_def.mpr ⟨{f | ∃ e ∈ F, f.val ≤ e}, ?_, ?_, ?_⟩
  · obtain ⟨e, he⟩ := hF.nonempty
    have hbot : (⊥ : L.Substructure M) ≤ e.dom := bot_le
    have hfg : (e.domRestrict hbot).dom.FG := by
      rw [PartialEquiv.domRestrict_dom]
      exact Substructure.fg_bot
    exact ⟨⟨e.domRestrict hbot, hfg⟩, e, he, e.domRestrict_le hbot⟩
  · rintro f ⟨e, he, hfe⟩ m
    obtain ⟨e', he', hee', hm⟩ := hF.forth e he m
    obtain ⟨g, hmg, hfg, hge⟩ := f.exists_le_le_of_mem_dom (hfe.trans hee') hm
    exact ⟨g, ⟨e', he', hge⟩, hmg, hfg⟩
  · rintro f ⟨e, he, hfe⟩ n
    obtain ⟨e', he', hee', hn⟩ := hF.back e he n
    obtain ⟨g, hng, hfg, hge⟩ := f.exists_le_le_of_mem_cod (hfe.trans hee') hn
    exact ⟨g, ⟨e', he', hge⟩, hng, hfg⟩

/-- An isomorphism gives a potential isomorphism by restricting it to finitely generated
substructures. -/
theorem _root_.FirstOrder.Language.Equiv.potentialIso (e : M ≃[L] N) : PotentialIso (L := L) M N :=
  e.isBackAndForth_singleton.potentialIso

/-- Inverting a finitely generated partial equivalence twice gives it back. -/
@[simp]
theorem _root_.FirstOrder.Language.FGEquiv.symm_symm (f : L.FGEquiv M N) : f.symm.symm = f :=
  Subtype.ext f.val.symm_symm

/-- Potential isomorphism is symmetric. -/
theorem PotentialIso.symm (h : PotentialIso (L := L) M N) :
    PotentialIso (L := L) N M := by
  obtain ⟨S, ⟨f, hf⟩, hforth, hback⟩ := potentialIso_def.mp h
  refine potentialIso_def.mpr ⟨{g | g.symm ∈ S}, ⟨f.symm, ?_⟩, ?_, ?_⟩
  · rwa [Set.mem_ofPred_eq, FGEquiv.symm_symm]
  · intro g hg n
    obtain ⟨k, hk, hn, hgk⟩ := hback g.symm hg n
    refine ⟨k.symm, ?_, hn, ?_⟩
    · rwa [Set.mem_ofPred_eq, FGEquiv.symm_symm]
    · exact PartialEquiv.monotone_symm hgk
  · intro g hg m
    obtain ⟨k, hk, hm, hgk⟩ := hforth g.symm hg m
    refine ⟨k.symm, ?_, hm, ?_⟩
    · rwa [Set.mem_ofPred_eq, FGEquiv.symm_symm]
    · exact PartialEquiv.monotone_symm hgk

/-- Potential isomorphism is transitive. -/
theorem PotentialIso.trans {P : Type*} [L.Structure P] (h₁ : PotentialIso (L := L) M N)
    (h₂ : PotentialIso (L := L) N P) : PotentialIso (L := L) M P := by
  obtain ⟨S, ⟨f₀, hf₀⟩, hSf, hSb⟩ := potentialIso_def.mp h₁
  obtain ⟨T, ⟨g₀, hg₀⟩, hTf, hTb⟩ := potentialIso_def.mp h₂
  -- The composites of compatible members of `S` and `T` form the required family.
  let comp (f : L.FGEquiv M N) (g : L.FGEquiv N P) (h : f.val.cod ≤ g.val.dom) : L.FGEquiv M P :=
    ⟨g.val.comp f.val h, by rw [PartialEquiv.dom_comp]; exact f.property⟩
  refine potentialIso_def.mpr ⟨{k | ∃ f ∈ S, ∃ g ∈ T, ∃ h, k = comp f g h}, ?_, ?_, ?_⟩
  · obtain ⟨g, hg, h, -⟩ :=
      FGEquiv.exists_le_and_le_dom_of_fg hTf hg₀ (f₀.val.dom_fg_iff_cod_fg.1 f₀.property)
    exact ⟨_, f₀, hf₀, g, hg, h, rfl⟩
  · rintro _ ⟨f, hf, g, hg, h, rfl⟩ m
    obtain ⟨f', hf', hm, hff'⟩ := hSf f hf m
    obtain ⟨g', hg', h', hgg'⟩ :=
      FGEquiv.exists_le_and_le_dom_of_fg hTf hg (f'.val.dom_fg_iff_cod_fg.1 f'.property)
    exact ⟨_, ⟨f', hf', g', hg', h', rfl⟩, by rwa [PartialEquiv.dom_comp],
      PartialEquiv.comp_le_comp hff' hgg' h h'⟩
  · rintro _ ⟨f, hf, g, hg, h, rfl⟩ p
    -- Extend `g` to reach `p`, extend `f` to reach the preimage `y` of `p`, then extend the first
    -- extension of `g` over the codomain of the extension of `f`.
    obtain ⟨g₁, hg₁, hp, hgg₁⟩ := hTb g hg p
    let y := g₁.val.toEquiv.symm ⟨p, hp⟩
    obtain ⟨f', hf', hy, hff'⟩ := hSb f hf y
    obtain ⟨g', hg', h', hg₁g'⟩ :=
      FGEquiv.exists_le_and_le_dom_of_fg hTf hg₁ (f'.val.dom_fg_iff_cod_fg.1 f'.property)
    refine ⟨_, ⟨f', hf', g', hg', h', rfl⟩, (PartialEquiv.mem_cod_comp _ _ h').2 ⟨⟨y, hy⟩, ?_⟩,
      PartialEquiv.comp_le_comp hff' (hgg₁.trans hg₁g') h h'⟩
    -- The extension `g'` agrees with `g₁` at `y`, which `g₁` sends to `p`.
    exact (PartialEquiv.toEquiv_apply_of_le hg₁g' y.property).trans (by simp [y])

/-- Mathlib's global two-sided extension property gives a potential isomorphism when there is an
initial finitely generated partial equivalence. -/
theorem _root_.FirstOrder.Language.IsExtensionPair.potentialIso (hMN : L.IsExtensionPair M N)
    (hNM : L.IsExtensionPair N M) (hne : Nonempty (L.FGEquiv M N)) :
    PotentialIso (L := L) M N := by
  have : Nonempty (L.FGEquiv M N) := hne
  exact (isBackAndForth_setOf_fg hMN hNM).potentialIso

end TauCeti
