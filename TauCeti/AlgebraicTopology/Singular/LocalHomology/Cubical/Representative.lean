/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

/-!
# Cubical chains representing local homology classes

Let `S` be a subset of a space `M`. A normalized cubical chain `c` of `M` **represents** a class of
`Hₙ(M, M ∖ S; ℤ)` (`TauCeti.IsLocalCubicalRepresentative`) when it represents the corresponding
class of relative cubical homology (`TopPair.IsCubicalRepresentative`). Every class has a
representing chain (`TauCeti.exists_isLocalCubicalRepresentative`), and a chain represents at most
one class (`TauCeti.IsLocalCubicalRepresentative.unique`), so an identity between local homology
classes can be checked on chains.

The operations on local homology are computed on representing chains: the map induced by a
continuous map is the push-forward of chains (`TauCeti.IsLocalCubicalRepresentative.map`),
restriction to a smaller subset keeps the chain
(`TauCeti.IsLocalCubicalRepresentative.restriction`), and reindexing the degree is the cast of
chains (`TauCeti.IsLocalCubicalRepresentative.cast`).
-/

public section

noncomputable section

open CategoryTheory Set TopPair HomologicalComplex

namespace TauCeti

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- The normalized cubical chain `c` of `M` represents the local homology class `a` along `S`. -/
def IsLocalCubicalRepresentative (S : Set M) {n : ℕ} (c : NormalizedCubicalChain M ℤ n)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S n) : Prop :=
  (ofSubset (Sᶜ : Set (TopCat.of M))).IsCubicalRepresentative ℤ c
    ((TopPair.singularCubicalHomologyIso ℤ _ n).hom ((uliftIntSingularHomologyIso _ n).hom a))

/-- A normalized cubical chain represents a local homology class when it represents its image in the
relative cubical homology of `(M, M ∖ S)`. -/
theorem isLocalCubicalRepresentative_iff {S : Set M} {n : ℕ} {c : NormalizedCubicalChain M ℤ n}
    {a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S n} :
    IsLocalCubicalRepresentative S c a ↔
      (ofSubset (Sᶜ : Set (TopCat.of M))).IsCubicalRepresentative ℤ c
        ((TopPair.singularCubicalHomologyIso ℤ _ n).hom
          ((uliftIntSingularHomologyIso _ n).hom a)) :=
  Iff.rfl

/-- Every local homology class is represented by a normalized cubical chain. -/
theorem exists_isLocalCubicalRepresentative (S : Set M) {n : ℕ}
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S n) :
    ∃ c, IsLocalCubicalRepresentative S c a :=
  exists_isCubicalRepresentative ℤ (ofSubset (Sᶜ : Set (TopCat.of M))) _

/-- A normalized cubical chain represents at most one local homology class. -/
theorem IsLocalCubicalRepresentative.unique {S : Set M} {n : ℕ}
    {c : NormalizedCubicalChain M ℤ n}
    {a a' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S n}
    (h : IsLocalCubicalRepresentative S c a) (h' : IsLocalCubicalRepresentative S c a') : a = a' :=
  (uliftIntSingularHomologyIso _ n).toLinearEquiv.injective
    ((TopPair.singularCubicalHomologyIso ℤ _ n).toLinearEquiv.injective
      (IsCubicalRepresentative.unique h h'))

/-- The image of a representing chain represents the image of the class. -/
theorem IsLocalCubicalRepresentative.map {S : Set M} {T : Set N} (f : C(M, N))
    (hf : f ⁻¹' T ⊆ S) {n : ℕ} {c : NormalizedCubicalChain M ℤ n}
    {a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S n}
    (h : IsLocalCubicalRepresentative S c a) :
    IsLocalCubicalRepresentative T (NormalizedCubicalChain.map ℤ f n c)
      (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f hf n a) := by
  have hm : MapsTo (TopCat.ofHom f) (Sᶜ : Set (TopCat.of M)) (Tᶜ : Set (TopCat.of N)) :=
    (mapsTo_preimage _ _).mono_left (compl_subset_compl.2 hf)
  have h₁ := IsCubicalRepresentative.map (ofSubsetMap (TopCat.ofHom f) hm) h
  have h₂ := ConcreteCategory.congr_hom (singularHomologyMap_comp_uliftIntSingularHomologyIso_hom
    (ofSubsetMap (TopCat.ofHom f) hm) n =≫
      (TopPair.singularCubicalHomologyIso ℤ (ofSubset (Tᶜ : Set (TopCat.of N))) n).hom) a
  rw [Category.assoc, Category.assoc, ← TopPair.singularCubicalHomologyIso_hom_naturality] at h₂
  simp only [ConcreteCategory.comp_apply] at h₂
  rw [IsLocalCubicalRepresentative, localHomologyMap_def, h₂]
  rw [ofSubsetMap_fst] at h₁
  exact h₁

/-- Restriction to a smaller subset does not change the representing chain. -/
theorem IsLocalCubicalRepresentative.restriction {S S' : Set M} (hS : S' ⊆ S) {n : ℕ}
    {c : NormalizedCubicalChain M ℤ n}
    {a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S n}
    (h : IsLocalCubicalRepresentative S c a) :
    IsLocalCubicalRepresentative S' c
      (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) hS n a) := by
  have hid : ContinuousMap.id M ⁻¹' S' ⊆ S := hS
  have := h.map _ hid
  rwa [localHomologyMap_id, NormalizedCubicalChain.map_id, LinearMap.id_apply] at this

/-- Reindexing a representing chain along an equality of degrees represents the same class, read in
the other degree. -/
theorem IsLocalCubicalRepresentative.cast {S : Set M} {n n' : ℕ} (hn : n = n')
    {c : NormalizedCubicalChain M ℤ n}
    {a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S n}
    (h : IsLocalCubicalRepresentative S c a) :
    IsLocalCubicalRepresentative S (NormalizedCubicalChain.cast ℤ hn c)
      (eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) S) hn) a) := by
  subst hn
  simpa using h

end TauCeti
