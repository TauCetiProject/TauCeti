/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross.Left
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical.Representative

/-!
# The local cross product on representing cubical chains

A normalized cubical chain of `M` represents a local homology class along `S ⊆ M`
(`TauCeti.IsLocalCubicalRepresentative`) when it represents the corresponding class of relative
cubical homology. The local cross product is the cross product of normalized cubical chains: the
cross product of representing chains represents the local cross product of the classes
(`TauCeti.IsLocalCubicalRepresentative.localHomologyCross`), and at points the cross product with a
fixed class (`TauCeti.IsLocalCubicalRepresentative.localHomologyCrossLeft`).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Set TopPair HomologicalComplex

namespace TauCeti

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- On homology, the comparison isomorphism of `(M × N, C)` carries the singular image of a class
`w` of the cubical chains of the product of `(M, A)` and `(N, B)` to its cubical image, when the
identity of `M × N` carries `A × N ∪ M × B` into `C`. This is
`cubicalChainComplexProdComparison_comp_cubicalToSingularRel` read on homology, with the comparison
from cubical to singular homology inverted. -/
private theorem singularCubicalHomologyIso_hom_cubicalChainComplexProdToSingular
    {A : Set (TopCat.of M)} {B : Set (TopCat.of N)} {C : Set (TopCat.of (M × N))}
    (hf : MapsTo (TopCat.ofHom (X := ↑(TopCat.of M ⊗ TopCat.of N)) (ContinuousMap.id (M × N)))
      (CartesianMonoidalCategory.fst (TopCat.of M) (TopCat.of N) ⁻¹' A ∪
        CartesianMonoidalCategory.snd (TopCat.of M) (TopCat.of N) ⁻¹' B) C) {n : ℕ}
    (w : ((ofSubset A).cubicalChainComplexProd ℤ (ofSubset B)).homology n) :
    (TopPair.singularCubicalHomologyIso ℤ (ofSubset C) n).hom
        (homologyMap (TopPair.singularChainComplexMap
          (ofSubsetMap (X := TopCat.of M ⊗ TopCat.of N) _ hf) (ModuleCat.of ℤ ℤ)) n
          (homologyMap (cubicalChainComplexProdToSingular ℤ A B) n w)) =
      homologyMap (cubicalChainComplexMap ℤ (ofSubsetMap
          (TopCat.ofHom (X := ↑((ofSubset A).fst ⊗ (ofSubset B).fst)) (ContinuousMap.id (M × N)))
          (hf.mono_left (union_subset_union (preimage_mono range_ofSubset_map.subset)
            (preimage_mono range_ofSubset_map.subset))))) n
        (homologyMap ((ofSubset A).cubicalChainComplexProdComparison ℤ (ofSubset B)) n w) := by
  have h := congrArg (homologyMap · n)
    (cubicalChainComplexProdComparison_comp_cubicalToSingularRel ℤ (A := A) (B := B)
      (ContinuousMap.id (M × N)) hf)
  simp only [homologyMap_comp, ← TopPair.singularCubicalHomologyIso_inv] at h
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Category.assoc, ← h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ConcreteCategory.comp_apply]

/-- The cross product of representing chains represents the local cross product of the classes. -/
theorem IsLocalCubicalRepresentative.localHomologyCross {S : Set M} {T : Set N} {m n : ℕ}
    {c : NormalizedCubicalChain M ℤ m} {d : NormalizedCubicalChain N ℤ n}
    {a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S m}
    {b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) T n}
    (h : IsLocalCubicalRepresentative S c a) (h' : IsLocalCubicalRepresentative T d b) :
    IsLocalCubicalRepresentative (S ×ˢ T) (NormalizedCubicalChain.crossProduct M N ℤ m n c d)
      (TauCeti.localHomologyCross S T m n (a ⊗ₜ b)) := by
  -- Outline. Let `ι` be the map from the product pair `(M × N, (M ∖ S) × N ∪ M × (N ∖ T))` to
  -- `Q = (M × N, M × N ∖ (S × T))` given by the identity of `M × N` (`hf`), and let `w` be the
  -- cubical cross product of the cubical classes of `a` and `b`. By `h₁`, `c × d` represents the
  -- cubical image of `w` in `Q` (`IsCubicalRepresentative.crossProduct`, then `.map`). By `h₂`, the
  -- local cross product of `a ⊗ b` is the singular image of `w` in `Q`
  -- (`localHomologyCross_comp_uliftIntSingularHomologyIso_hom`, with `hid` identifying
  -- `prodPairIso S T` with `ι`). By `h₃`, the comparison isomorphism of `Q` carries the second
  -- image to the first (`singularCubicalHomologyIso_hom_cubicalChainComplexProdToSingular`).
  have hf : MapsTo (TopCat.ofHom (X := ↑(TopCat.of M ⊗ TopCat.of N)) (ContinuousMap.id (M × N)))
      (CartesianMonoidalCategory.fst (TopCat.of M) (TopCat.of N) ⁻¹' Sᶜ ∪
        CartesianMonoidalCategory.snd (TopCat.of M) (TopCat.of N) ⁻¹' Tᶜ) (S ×ˢ T)ᶜ :=
    fun _ hp hST ↦ hp.elim (· hST.1) (· hST.2)
  have h₁ := IsCubicalRepresentative.map (ofSubsetMap
      (TopCat.ofHom (X := ↑((ofSubset (Sᶜ : Set (TopCat.of M))).fst ⊗
        (ofSubset (Tᶜ : Set (TopCat.of N))).fst)) (ContinuousMap.id (M × N)))
      (hf.mono_left (union_subset_union (preimage_mono range_ofSubset_map.subset)
        (preimage_mono range_ofSubset_map.subset))))
    (IsCubicalRepresentative.crossProduct rfl (isLocalCubicalRepresentative_iff.1 h)
      (isLocalCubicalRepresentative_iff.1 h'))
  have h₂ := ConcreteCategory.congr_hom
    (localHomologyCross_comp_uliftIntSingularHomologyIso_hom S T m n) (a ⊗ₜ b)
  rw [ι_singularHomologyKunnethPair_assoc] at h₂
  -- The identification of the product pair is the map of pairs given by the identity of `M × N`.
  have hid : (prodPairIso S T).hom = ofSubsetMap (X := TopCat.of M ⊗ TopCat.of N) _ hf :=
    hom_ext_of_fst _ ((prodPairIso_hom_fst S T).trans (ofSubsetMap_fst _ _).symm)
  -- Unfold the Künneth maps of `h₁` and `h₂` to homology cross products, so that both are stated
  -- in terms of the same cubical class `w`.
  rw [ι_cubicalHomologyKunnethPair] at h₁
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₁
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, hid] at h₂
  rw [isLocalCubicalRepresentative_iff, h₂]
  set w := (homologyMap (cubicalCrossProductPair ℤ (ofSubset (Sᶜ : Set (TopCat.of M)))
    (ofSubset (Tᶜ : Set (TopCat.of N)))) (m + n)).hom _
  have h₃ := (singularCubicalHomologyIso_hom_cubicalChainComplexProdToSingular hf w).symm
  -- The ambient map is the identity, and reindexing along `rfl` changes nothing.
  have hc : NormalizedCubicalChain.map ℤ (ContinuousMap.id (M × N)) (m + n)
      (NormalizedCubicalChain.cast ℤ rfl (NormalizedCubicalChain.crossProduct M N ℤ m n c d)) =
        NormalizedCubicalChain.crossProduct M N ℤ m n c d := by
    rw [NormalizedCubicalChain.cast_rfl, NormalizedCubicalChain.map_id, LinearMap.id_apply]
  exact (congrArg₂ (IsCubicalRepresentative ℤ (ofSubset ((S ×ˢ T)ᶜ : Set (TopCat.of (M × N)))))
    ((congrArg (fun φ ↦ NormalizedCubicalChain.map ℤ (TopCat.Hom.hom φ) (m + n) _)
      (ofSubsetMap_fst _ _)).trans hc) h₃).mp h₁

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
