/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross.Left

/-!
# Cubical chains representing local homology classes

Let `S` be a subset of a space `M`. A normalized cubical chain `c` of `M` **represents** a class of
`Hₙ(M, M ∖ S; ℤ)` (`TauCeti.IsLocalCubicalRepresentative`) when it represents the corresponding
class of relative cubical homology (`TopPair.IsCubicalRepresentative`). Every class has a
representing chain (`TauCeti.exists_isLocalCubicalRepresentative`), and a chain represents at most
one class (`TauCeti.IsLocalCubicalRepresentative.unique`), so an identity between local homology
classes can be checked on chains.

The operations on local homology are computed on representing chains:

* the map induced by a continuous map is the push-forward of chains
  (`TauCeti.IsLocalCubicalRepresentative.map`), and restriction to a smaller subset keeps the chain
  (`TauCeti.IsLocalCubicalRepresentative.restriction`);
* the local cross product is the cross product of normalized cubical chains
  (`TauCeti.IsLocalCubicalRepresentative.localHomologyCross`,
  `TauCeti.IsLocalCubicalRepresentative.localHomologyCrossLeft`).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Set TopPair HomologicalComplex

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

/-- The cross product of representing chains represents the local cross product of the classes. -/
theorem IsLocalCubicalRepresentative.localHomologyCross {S : Set M} {T : Set N} {m n : ℕ}
    {c : NormalizedCubicalChain M ℤ m} {d : NormalizedCubicalChain N ℤ n}
    {a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S m}
    {b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) T n}
    (h : IsLocalCubicalRepresentative S c a) (h' : IsLocalCubicalRepresentative T d b) :
    IsLocalCubicalRepresentative (S ×ˢ T) (NormalizedCubicalChain.crossProduct M N ℤ m n c d)
      (TauCeti.localHomologyCross S T m n (a ⊗ₜ b)) := by
  have hf : MapsTo (TopCat.ofHom (X := ↑(TopCat.of M ⊗ TopCat.of N)) (ContinuousMap.id (M × N)))
      (CartesianMonoidalCategory.fst (TopCat.of M) (TopCat.of N) ⁻¹' Sᶜ ∪
        CartesianMonoidalCategory.snd (TopCat.of M) (TopCat.of N) ⁻¹' Tᶜ) (S ×ˢ T)ᶜ :=
    fun _ hp hST ↦ hp.elim (· hST.1) (· hST.2)
  have h₁ := IsCubicalRepresentative.map (ofSubsetMap
      (TopCat.ofHom (X := ↑((ofSubset (Sᶜ : Set (TopCat.of M))).fst ⊗
        (ofSubset (Tᶜ : Set (TopCat.of N))).fst)) (ContinuousMap.id (M × N)))
      (hf.mono_left (union_subset_union (preimage_mono range_ofSubset_map.subset)
        (preimage_mono range_ofSubset_map.subset))))
    (IsCubicalRepresentative.crossProduct rfl h h')
  have h₂ := congrArg (homologyMap · (m + n))
    (cubicalChainComplexProdComparison_comp_cubicalToSingularRel ℤ (A := (Sᶜ : Set (TopCat.of M)))
      (B := (Tᶜ : Set (TopCat.of N))) (ContinuousMap.id (M × N)) hf)
  simp only [homologyMap_comp] at h₂
  have h₃ := ConcreteCategory.congr_hom
    (localHomologyCross_comp_uliftIntSingularHomologyIso_hom S T m n) (a ⊗ₜ b)
  rw [ι_singularHomologyKunnethPair_assoc] at h₃
  -- The identification of the product pair is the map of pairs given by the identity of `M × N`.
  have hid : (prodPairIso S T).hom = ofSubsetMap (X := TopCat.of M ⊗ TopCat.of N) _ hf :=
    hom_ext_of_fst _ ((prodPairIso_hom_fst S T).trans (ofSubsetMap_fst _ _).symm)
  rw [ι_cubicalHomologyKunnethPair] at h₁
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₁
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, hid] at h₃
  rw [IsLocalCubicalRepresentative, h₃]
  set w := (homologyMap (cubicalCrossProductPair ℤ (ofSubset (Sᶜ : Set (TopCat.of M)))
    (ofSubset (Tᶜ : Set (TopCat.of N)))) (m + n)).hom _
  have h₄ := ConcreteCategory.congr_hom h₂ w
  rw [← TopPair.singularCubicalHomologyIso_inv] at h₄
  simp only [ConcreteCategory.comp_apply] at h₄
  have h₅ := congrArg (TopPair.singularCubicalHomologyIso ℤ
    (ofSubset ((S ×ˢ T)ᶜ : Set (TopCat.of (M × N)))) (m + n)).hom h₄
  rw [Iso.inv_hom_id_apply] at h₅
  -- The ambient map is the identity, and reindexing along `rfl` changes nothing.
  have hc : NormalizedCubicalChain.map ℤ (ContinuousMap.id (M × N)) (m + n)
      (NormalizedCubicalChain.cast ℤ rfl (NormalizedCubicalChain.crossProduct M N ℤ m n c d)) =
        NormalizedCubicalChain.crossProduct M N ℤ m n c d := by
    rw [NormalizedCubicalChain.cast_rfl, NormalizedCubicalChain.map_id, LinearMap.id_apply]
  exact (congrArg₂ (IsCubicalRepresentative ℤ (ofSubset ((S ×ˢ T)ᶜ : Set (TopCat.of (M × N)))))
    ((congrArg (fun φ ↦ NormalizedCubicalChain.map ℤ (TopCat.Hom.hom φ) (m + n) _)
      (ofSubsetMap_fst _ _)).trans hc) h₅).mp h₁

/-- At points, the cross product of representing chains represents the cross product with a fixed
class. -/
theorem IsLocalCubicalRepresentative.localHomologyCrossLeft {x : M} {y : N} {m n : ℕ}
    {c : NormalizedCubicalChain M ℤ m} {d : NormalizedCubicalChain N ℤ n}
    {a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m}
    {b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) n}
    (h : IsLocalCubicalRepresentative {x} c a) (h' : IsLocalCubicalRepresentative {y} d b) :
    IsLocalCubicalRepresentative {(x, y)} (NormalizedCubicalChain.crossProduct M N ℤ m n c d)
      (TauCeti.localHomologyCrossLeft x a n y b) := by
  rw [localHomologyCrossLeft_apply]
  exact (h.localHomologyCross h').restriction _

end TauCeti
