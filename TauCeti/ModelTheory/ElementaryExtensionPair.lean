/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
finitely generated elementary extension pair (`IsExtensionPair.isElementaryExtensionPairFG`),
and more generally any pair `(M, N)` with an elementary embedding `N ↪ₑ[L] N'` into an
extension pair `(M, N')` is a finitely generated elementary extension pair
(`IsExtensionPair.isElementaryExtensionPairFG_of_elementaryEmbedding`).
Elementary extension pairs provide the standard back-and-forth-style criteria for quantifier
elimination (van den Dries and Henson, *Model Theory*, Theorem 7.11).

The definitions and implications here follow leanprover-community/mathlib4#41115 (Yagiz Kaan
Aydogdu, Yusuf Demir, Salih Erdem Kocak; advised by Ayhan Günaydın and Metin Ersin Arıcan).
-/

public section

universe u v w m n r

namespace FirstOrder.Language

open PartialEquiv

variable {L : Language.{u, v}}

/-- A pair `(M, N)` of `L`-structures has the elementary extension-pair property for a type
family `E` equipped with underlying partial equivalences `toPartialEquiv` if, for every
`f : E M N` and every `a : M`, there exist an elementary extension `e : N ↪ₑ[L] N'` and
`g : E M N'` whose underlying partial equivalence `toPartialEquiv g` has `a` in its domain and
extends `toPartialEquiv f` along `e`. -/
def IsElementaryExtensionPairFor (L : Language.{u, v})
    (E : (M : Type m) → (N : Type n) → [L.Structure M] → [L.Structure N] → Type r)
    (toPartialEquiv :
      ∀ {M : Type m} {N : Type n} [L.Structure M] [L.Structure N], E M N → M ≃ₚ[L] N)
    (M : Type m) (N : Type n) [L.Structure M] [L.Structure N] : Prop :=
  ∀ (f : E M N) (a : M),
    ∃ (N' : Type n) (_ : L.Structure N') (e : N ↪ₑ[L] N') (g : E M N'),
      a ∈ (toPartialEquiv g).dom ∧
        (toPartialEquiv f).ExtendsAlong e.toEmbedding (toPartialEquiv g)

/-- Definitional characterization of `IsElementaryExtensionPairFor`. -/
theorem isElementaryExtensionPairFor_iff
    {E : (M : Type m) → (N : Type n) → [L.Structure M] → [L.Structure N] → Type r}
    {toPartialEquiv :
      ∀ {M : Type m} {N : Type n} [L.Structure M] [L.Structure N], E M N → M ≃ₚ[L] N}
    {M : Type m} {N : Type n} [L.Structure M] [L.Structure N] :
    L.IsElementaryExtensionPairFor E toPartialEquiv M N ↔
      ∀ (f : E M N) (a : M),
        ∃ (N' : Type n) (_ : L.Structure N') (e : N ↪ₑ[L] N') (g : E M N'),
          a ∈ (toPartialEquiv g).dom ∧
            (toPartialEquiv f).ExtendsAlong e.toEmbedding (toPartialEquiv g) :=
  Iff.rfl

/-- A pair `(M, N)` of `L`-structures is an elementary extension pair if every partial
isomorphism from `M` to `N` extends, after passing to an elementary extension of `N`, to contain
any prescribed element of `M` in its domain. -/
def IsElementaryExtensionPair (L : Language.{u, v}) (M : Type m) (N : Type n)
    [L.Structure M] [L.Structure N] : Prop :=
  L.IsElementaryExtensionPairFor (fun M N _ _ => M ≃ₚ[L] N) (fun f => f) M N

/-- Definitional characterization of `IsElementaryExtensionPair`. -/
theorem isElementaryExtensionPair_iff {M : Type m} {N : Type n} [L.Structure M] [L.Structure N] :
    L.IsElementaryExtensionPair M N ↔
      ∀ (f : M ≃ₚ[L] N) (a : M),
        ∃ (N' : Type n) (_ : L.Structure N') (e : N ↪ₑ[L] N') (g : M ≃ₚ[L] N'),
          a ∈ g.dom ∧ f.ExtendsAlong e.toEmbedding g :=
  Iff.rfl

/-- A pair `(M, N)` of `L`-structures is a finitely generated elementary extension pair if every
partial isomorphism between finitely generated substructures of `M` and `N` extends, after passing
to an elementary extension of `N`, to a finitely generated partial isomorphism containing any
prescribed element of `M` in its domain. -/
def IsElementaryExtensionPairFG (L : Language.{u, v}) (M : Type m) (N : Type n)
    [L.Structure M] [L.Structure N] : Prop :=
  L.IsElementaryExtensionPairFor (fun M N _ _ => L.FGEquiv M N) (fun f => f.val) M N

/-- Definitional characterization of `IsElementaryExtensionPairFG`. -/
theorem isElementaryExtensionPairFG_iff {M : Type m} {N : Type n}
    [L.Structure M] [L.Structure N] :
    L.IsElementaryExtensionPairFG M N ↔
      ∀ (f : L.FGEquiv M N) (a : M),
        ∃ (N' : Type n) (_ : L.Structure N') (e : N ↪ₑ[L] N') (g : L.FGEquiv M N'),
          a ∈ g.val.dom ∧ f.val.ExtendsAlong e.toEmbedding g.val :=
  Iff.rfl

/-- A pair `(M, N)` of `L`-structures is a `< κ`-generated elementary extension pair if every
partial isomorphism between `< κ`-generated substructures of `M` and `N` extends, after passing to
an elementary extension of `N`, to a `< κ`-generated partial isomorphism containing any prescribed
element of `M` in its domain. -/
def IsElementaryExtensionPairCardinalLTGenerated (L : Language.{u, v}) (κ : Cardinal.{w})
    (M : Type m) (N : Type n) [L.Structure M] [L.Structure N] : Prop :=
  L.IsElementaryExtensionPairFor (fun M N _ _ => L.CardinalLTEquiv M N κ) (fun f => f.val) M N

/-- Definitional characterization of `IsElementaryExtensionPairCardinalLTGenerated`. -/
theorem isElementaryExtensionPairCardinalLTGenerated_iff {κ : Cardinal.{w}}
    {M : Type m} {N : Type n} [L.Structure M] [L.Structure N] :
    L.IsElementaryExtensionPairCardinalLTGenerated κ M N ↔
      ∀ (f : L.CardinalLTEquiv M N κ) (a : M),
        ∃ (N' : Type n) (_ : L.Structure N') (e : N ↪ₑ[L] N')
          (g : L.CardinalLTEquiv M N' κ),
          a ∈ g.val.dom ∧ f.val.ExtendsAlong e.toEmbedding g.val :=
  Iff.rfl

/-- The full elementary extension-pair property implies the `< κ`-generated variant for every
infinite cardinal `κ`. -/
theorem IsElementaryExtensionPair.cardinalLTGenerated {κ : Cardinal.{w}}
    {M : Type m} {N : Type n} [L.Structure M] [L.Structure N]
    (hκ : Cardinal.aleph0 ≤ κ) (h : L.IsElementaryExtensionPair M N) :
    L.IsElementaryExtensionPairCardinalLTGenerated κ M N := by
  intro f a
  obtain ⟨N', hN', e, g, hg_dom, hg_ext⟩ := h f.val a
  let : L.Structure N' := hN'
  obtain ⟨g', hg'_dom, hg'_ext, _⟩ :=
    CardinalLTEquiv.exists_extendsAlong_le_of_mem_dom hκ f hg_ext hg_dom
  exact ⟨N', inferInstance, e, g', hg'_dom, hg'_ext⟩

/-- For infinite cardinals `κ ≤ κ'`, the `< κ'`-generated elementary extension-pair property
implies the `< κ`-generated one. -/
theorem IsElementaryExtensionPairCardinalLTGenerated.of_le {κ κ' : Cardinal.{w}}
    {M : Type m} {N : Type n} [L.Structure M] [L.Structure N]
    (h : L.IsElementaryExtensionPairCardinalLTGenerated κ' M N)
    (hκ₀ : Cardinal.aleph0 ≤ κ) (hκ : κ ≤ κ') :
    L.IsElementaryExtensionPairCardinalLTGenerated κ M N := by
  intro f a
  obtain ⟨N', hN', e, g, hg_dom, hg_ext⟩ := h ⟨f.val, f.property.mono hκ⟩ a
  let : L.Structure N' := hN'
  obtain ⟨g', hg'_dom, hg'_ext, _⟩ :=
    CardinalLTEquiv.exists_extendsAlong_le_of_mem_dom hκ₀ f hg_ext hg_dom
  exact ⟨N', inferInstance, e, g', hg'_dom, hg'_ext⟩

/-- The `< ℵ₀`-generated elementary extension-pair property is equivalent to the finitely
generated one. -/
@[simp]
theorem isElementaryExtensionPairCardinalLTGenerated_aleph0_iff
    {M : Type m} {N : Type n} [L.Structure M] [L.Structure N] :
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
theorem IsElementaryExtensionPair.fg {M : Type m} {N : Type n} [L.Structure M] [L.Structure N]
    (h : L.IsElementaryExtensionPair M N) : L.IsElementaryExtensionPairFG M N :=
  isElementaryExtensionPairCardinalLTGenerated_aleph0_iff.1
    (h.cardinalLTGenerated (κ := Cardinal.aleph0.{0}) le_rfl)

/-- If `(M, N')` is an extension pair in the sense of `IsExtensionPair` and `e : N ↪ₑ[L] N'` is an
elementary embedding, then `(M, N)` is a finitely generated elementary extension pair. -/
theorem IsExtensionPair.isElementaryExtensionPairFG_of_elementaryEmbedding
    {M : Type m} {N N' : Type n} [L.Structure M] [L.Structure N] [L.Structure N']
    (h : L.IsExtensionPair M N') (e : N ↪ₑ[L] N') :
    L.IsElementaryExtensionPairFG M N := by
  intro f a
  obtain ⟨g, ha, hfg⟩ := h ⟨f.val.codMap e.toEmbedding, by rw [dom_codMap]; exact f.property⟩ a
  exact ⟨N', inferInstance, e, g, ha, extendsAlong_iff.2 hfg⟩

/-- Every extension pair in the sense of `IsExtensionPair` is a finitely generated elementary
extension pair, witnessed by the identity elementary embedding. -/
theorem IsExtensionPair.isElementaryExtensionPairFG {M : Type m} {N : Type n}
    [L.Structure M] [L.Structure N] (h : L.IsExtensionPair M N) :
    L.IsElementaryExtensionPairFG M N :=
  h.isElementaryExtensionPairFG_of_elementaryEmbedding (ElementaryEmbedding.refl L N)

end FirstOrder.Language
