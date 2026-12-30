/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.ElementaryMaps
public import TauCeti.ModelTheory.PartialEquiv

/-!
# Elementary extension pairs

A pair `(M, N)` of `L`-structures is an elementary extension pair when every partial
isomorphism from `M` to `N` extends, after passing to an elementary extension `N ↪ₑ[L] N'`, to
contain any prescribed element of `M` in its domain. Restricting the partial isomorphisms to
finitely generated or `< κ`-generated ones yields `IsElementaryExtensionPairFG` and
`IsElementaryExtensionPairCardinalLTGenerated`.

This is the elementary counterpart of Mathlib's `FirstOrder.Language.IsExtensionPair` (which
keeps `N` fixed and uses finitely generated partial isomorphisms): every extension pair is a
finitely generated elementary extension pair (`IsExtensionPair.isElementaryExtensionPairFG`).
Elementary extension pairs provide the standard back-and-forth-style criteria for quantifier
elimination (van den Dries and Henson, *Model Theory*, Theorem 7.11).

The definitions and implications here follow leanprover-community/mathlib4#41115 (Yagiz Kaan
Aydogdu, Yusuf Demir, Salih Erdem Kocak; advised by Ayhan Günaydın and Metin Ersin Arıcan).
-/

public section

universe u v w

namespace FirstOrder.Language

open PartialEquiv

variable {L : Language.{u, v}}

/-- A pair `(M, N)` of `L`-structures has the elementary extension-pair property for a family `E`
of partial equivalences if every `f : E M N` extends, after passing to an elementary extension
`e : N ↪ₑ[L] N'`, to some `g : E M N'` with any prescribed element `a : M` in its domain. -/
def IsElementaryExtensionPairFor (L : Language.{u, v})
    (E : (M N : Type (max u v)) → [L.Structure M] → [L.Structure N] → Type (max u v))
    (toPartialEquiv :
      ∀ {M N : Type (max u v)} [L.Structure M] [L.Structure N], E M N → M ≃ₚ[L] N)
    (M N : Type (max u v)) [L.Structure M] [L.Structure N] : Prop :=
  ∀ (f : E M N) (a : M),
    ∃ (N' : Type (max u v)) (_ : L.Structure N') (e : N ↪ₑ[L] N') (g : E M N'),
      a ∈ (toPartialEquiv g).dom ∧
        (toPartialEquiv f).ExtendsAlong e.toEmbedding (toPartialEquiv g)

/-- Definitional characterization of `IsElementaryExtensionPairFor`. -/
theorem isElementaryExtensionPairFor_iff
    {E : (M N : Type (max u v)) → [L.Structure M] → [L.Structure N] → Type (max u v)}
    {toPartialEquiv :
      ∀ {M N : Type (max u v)} [L.Structure M] [L.Structure N], E M N → M ≃ₚ[L] N}
    {M N : Type (max u v)} [L.Structure M] [L.Structure N] :
    L.IsElementaryExtensionPairFor E toPartialEquiv M N ↔
      ∀ (f : E M N) (a : M),
        ∃ (N' : Type (max u v)) (_ : L.Structure N') (e : N ↪ₑ[L] N') (g : E M N'),
          a ∈ (toPartialEquiv g).dom ∧
            (toPartialEquiv f).ExtendsAlong e.toEmbedding (toPartialEquiv g) :=
  Iff.rfl

/-- A pair `(M, N)` of `L`-structures is an elementary extension pair if every partial
isomorphism from `M` to `N` extends, after passing to an elementary extension of `N`, to contain
any prescribed element of `M` in its domain. -/
def IsElementaryExtensionPair (L : Language.{u, v}) (M N : Type (max u v))
    [L.Structure M] [L.Structure N] : Prop :=
  L.IsElementaryExtensionPairFor (fun M N _ _ => M ≃ₚ[L] N) (fun f => f) M N

/-- Definitional characterization of `IsElementaryExtensionPair`. -/
theorem isElementaryExtensionPair_iff {M N : Type (max u v)} [L.Structure M] [L.Structure N] :
    L.IsElementaryExtensionPair M N ↔
      ∀ (f : M ≃ₚ[L] N) (a : M),
        ∃ (N' : Type (max u v)) (_ : L.Structure N') (e : N ↪ₑ[L] N') (g : M ≃ₚ[L] N'),
          a ∈ g.dom ∧ f.ExtendsAlong e.toEmbedding g :=
  Iff.rfl

/-- A pair `(M, N)` of `L`-structures is a finitely generated elementary extension pair if every
partial isomorphism between finitely generated substructures of `M` and `N` extends, after passing
to an elementary extension of `N`, to contain any prescribed element of `M` in its domain. -/
def IsElementaryExtensionPairFG (L : Language.{u, v}) (M N : Type (max u v))
    [L.Structure M] [L.Structure N] : Prop :=
  L.IsElementaryExtensionPairFor (fun M N _ _ => L.FGEquiv M N) (fun f => f.val) M N

/-- Definitional characterization of `IsElementaryExtensionPairFG`. -/
theorem isElementaryExtensionPairFG_iff {M N : Type (max u v)} [L.Structure M] [L.Structure N] :
    L.IsElementaryExtensionPairFG M N ↔
      ∀ (f : L.FGEquiv M N) (a : M),
        ∃ (N' : Type (max u v)) (_ : L.Structure N') (e : N ↪ₑ[L] N') (g : L.FGEquiv M N'),
          a ∈ g.val.dom ∧ f.val.ExtendsAlong e.toEmbedding g.val :=
  Iff.rfl

/-- A pair `(M, N)` of `L`-structures is a `< κ`-generated elementary extension pair if every
partial isomorphism between `< κ`-generated substructures of `M` and `N` extends, after passing to
an elementary extension of `N`, to contain any prescribed element of `M` in its domain. -/
def IsElementaryExtensionPairCardinalLTGenerated (L : Language.{u, v}) (κ : Cardinal.{w})
    (M N : Type (max u v)) [L.Structure M] [L.Structure N] : Prop :=
  L.IsElementaryExtensionPairFor (fun M N _ _ => L.CardinalLTEquiv M N κ) (fun f => f.val) M N

/-- Definitional characterization of `IsElementaryExtensionPairCardinalLTGenerated`. -/
theorem isElementaryExtensionPairCardinalLTGenerated_iff {κ : Cardinal.{w}}
    {M N : Type (max u v)} [L.Structure M] [L.Structure N] :
    L.IsElementaryExtensionPairCardinalLTGenerated κ M N ↔
      ∀ (f : L.CardinalLTEquiv M N κ) (a : M),
        ∃ (N' : Type (max u v)) (_ : L.Structure N') (e : N ↪ₑ[L] N')
          (g : L.CardinalLTEquiv M N' κ),
          a ∈ g.val.dom ∧ f.val.ExtendsAlong e.toEmbedding g.val :=
  Iff.rfl

/-- Restrict a partial equivalence `g : M ≃ₚ[L] N'` extending a `< κ`-generated `f : M ≃ₚ[L] N`
along `e : N ↪ₑ[L] N'` and covering `a : M` to a `< κ`-generated partial equivalence. -/
private theorem exists_cardinalLTEquiv_extendsAlong {κ : Cardinal.{w}}
    {M N N' : Type (max u v)} [L.Structure M] [L.Structure N] [L.Structure N']
    (hκ : Cardinal.aleph0 ≤ κ) {f : L.CardinalLTEquiv M N κ} {a : M}
    {e : N ↪ₑ[L] N'} {g : M ≃ₚ[L] N'} (hg_dom : a ∈ g.dom)
    (hg_ext : f.val.ExtendsAlong e.toEmbedding g) :
    ∃ g' : L.CardinalLTEquiv M N' κ, a ∈ g'.val.dom ∧ f.val.ExtendsAlong e.toEmbedding g'.val := by
  let S : L.Substructure M := f.val.dom ⊔ Substructure.closure L {a}
  have hS : S.CardinalLTGenerated κ :=
    f.property.sup
      (Substructure.cardinalLTGenerated_closure_singleton a (Cardinal.one_lt_aleph0.trans_le hκ))
      hκ
  have hS_le : S ≤ g.dom :=
    sup_le hg_ext.dom_le_dom (Substructure.closure_le.mpr (Set.singleton_subset_iff.mpr hg_dom))
  refine ⟨⟨g.domRestrict hS_le, by simpa using hS⟩, ?_, hg_ext.domRestrict le_sup_left hS_le⟩
  rw [PartialEquiv.domRestrict_dom]
  exact _root_.mem_of_le_of_mem le_sup_right (Substructure.subset_closure rfl)

/-- The full elementary extension-pair property implies the `< κ`-generated variant for every
infinite cardinal `κ`. -/
theorem IsElementaryExtensionPair.cardinalLTGenerated {κ : Cardinal.{w}}
    {M N : Type (max u v)} [L.Structure M] [L.Structure N]
    (hκ : Cardinal.aleph0 ≤ κ) (h : L.IsElementaryExtensionPair M N) :
    L.IsElementaryExtensionPairCardinalLTGenerated κ M N := by
  intro f a
  obtain ⟨N', hN', e, g, hg_dom, hg_ext⟩ := h f.val a
  let : L.Structure N' := hN'
  obtain ⟨g', hg'_dom, hg'_ext⟩ := exists_cardinalLTEquiv_extendsAlong hκ hg_dom hg_ext
  exact ⟨N', inferInstance, e, g', hg'_dom, hg'_ext⟩

/-- For infinite cardinals `κ ≤ κ'`, the `< κ'`-generated elementary extension-pair property
implies the `< κ`-generated one. -/
theorem IsElementaryExtensionPairCardinalLTGenerated.of_le {κ κ' : Cardinal.{w}}
    {M N : Type (max u v)} [L.Structure M] [L.Structure N]
    (h : L.IsElementaryExtensionPairCardinalLTGenerated κ' M N)
    (hκ₀ : Cardinal.aleph0 ≤ κ) (hκ : κ ≤ κ') :
    L.IsElementaryExtensionPairCardinalLTGenerated κ M N := by
  intro f a
  obtain ⟨N', hN', e, g, hg_dom, hg_ext⟩ := h ⟨f.val, f.property.mono hκ⟩ a
  let : L.Structure N' := hN'
  obtain ⟨g', hg'_dom, hg'_ext⟩ := exists_cardinalLTEquiv_extendsAlong hκ₀ hg_dom hg_ext
  exact ⟨N', inferInstance, e, g', hg'_dom, hg'_ext⟩

/-- The `< ℵ₀`-generated elementary extension-pair property is equivalent to the finitely
generated one. -/
@[simp]
theorem isElementaryExtensionPairCardinalLTGenerated_aleph0_iff
    {M N : Type (max u v)} [L.Structure M] [L.Structure N] :
    L.IsElementaryExtensionPairCardinalLTGenerated Cardinal.aleph0.{w} M N ↔
      L.IsElementaryExtensionPairFG M N := by
  constructor
  · intro h f a
    obtain ⟨N', hN', e, g, hg_dom, hg_ext⟩ := h ⟨f.val, f.property.cardinalLTGenerated le_rfl⟩ a
    exact ⟨N', hN', e, ⟨g.val, Substructure.cardinalLTGenerated_aleph0_iff.1 g.property⟩,
      hg_dom, hg_ext⟩
  · intro h f a
    obtain ⟨N', hN', e, g, hg_dom, hg_ext⟩ :=
      h ⟨f.val, Substructure.cardinalLTGenerated_aleph0_iff.1 f.property⟩ a
    exact ⟨N', hN', e, ⟨g.val, g.property.cardinalLTGenerated le_rfl⟩, hg_dom, hg_ext⟩

/-- The full elementary extension-pair property implies the finitely generated variant. -/
theorem IsElementaryExtensionPair.fg {M N : Type (max u v)} [L.Structure M] [L.Structure N]
    (h : L.IsElementaryExtensionPair M N) : L.IsElementaryExtensionPairFG M N :=
  isElementaryExtensionPairCardinalLTGenerated_aleph0_iff.1
    (h.cardinalLTGenerated (κ := Cardinal.aleph0.{0}) le_rfl)

/-- Every extension pair in the sense of `IsExtensionPair` is a finitely generated elementary
extension pair, witnessed by the identity elementary embedding. -/
theorem IsExtensionPair.isElementaryExtensionPairFG {M N : Type (max u v)}
    [L.Structure M] [L.Structure N] (h : L.IsExtensionPair M N) :
    L.IsElementaryExtensionPairFG M N := by
  intro f a
  obtain ⟨g, ha, hfg⟩ := h f a
  exact ⟨N, inferInstance, ElementaryEmbedding.refl L N, g, ha, extendsAlong_refl_iff.2 hfg⟩

end FirstOrder.Language
