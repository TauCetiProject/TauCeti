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

/-- The cross product of representing chains represents the local cross product of the classes. -/
theorem IsLocalCubicalRepresentative.localHomologyCross {S : Set M} {T : Set N} {m n : ℕ}
    {c : NormalizedCubicalChain M ℤ m} {d : NormalizedCubicalChain N ℤ n}
    {a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S m}
    {b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) T n}
    (h : IsLocalCubicalRepresentative S c a) (h' : IsLocalCubicalRepresentative T d b) :
    IsLocalCubicalRepresentative (S ×ˢ T) (NormalizedCubicalChain.crossProduct M N ℤ m n c d)
      (TauCeti.localHomologyCross S T m n (a ⊗ₜ b)) := by
  -- Outline. Let `P` be the product pair `(M × N, (M ∖ S) × N ∪ M × (N ∖ T))`, let
  -- `Q = (M × N, M × N ∖ (S × T))`, and let `ι : P ⟶ Q` be the map of pairs given by the identity
  -- of `M × N` (`hf`). Let `w` be the cubical cross product of the cubical classes of `a` and `b`,
  -- a cubical class of the pair product. We chase `w` around the square
  --   cubical homology of the pair product --(comparison, then ι)--> cubical homology of `Q`
  --              | (to singular)                                  | (to singular)
  --   singular homology of `P` ---------------(ι)---------------> singular homology of `Q`.
  -- * `h₁`: `c × d` represents the image of `w` along the top row
  --   (`IsCubicalRepresentative.crossProduct`, then `IsCubicalRepresentative.map`).
  -- * `h₂`: the square commutes on homology
  --   (`cubicalChainComplexProdComparison_comp_cubicalToSingularRel`).
  -- * `h₃`: the local cross product of `a ⊗ b` is the image of `w` along the left column and the
  --   bottom row (`localHomologyCross_comp_uliftIntSingularHomologyIso_hom`, where `hid` identifies
  --   `prodPairIso S T` with `ι`).
  -- * `h₄`, `h₅`: evaluating `h₂` at `w` and inverting the comparison isomorphism of `Q` (the right
  --   column) turns the class of `h₃` into the class of `h₁`.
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
  -- Unfold the Künneth maps of `h₁` and `h₃` to homology cross products, so that both are stated
  -- in terms of the same cubical class `w`.
  rw [ι_cubicalHomologyKunnethPair] at h₁
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₁
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, hid] at h₃
  rw [isLocalCubicalRepresentative_iff, h₃]
  set w := (homologyMap (cubicalCrossProductPair ℤ (ofSubset (Sᶜ : Set (TopCat.of M)))
    (ofSubset (Tᶜ : Set (TopCat.of N)))) (m + n)).hom _
  -- Going around the square from `w` both ways gives the same singular class of `Q`; reading the
  -- right column as the inverse of the comparison isomorphism, `h₅` says that the cubical class of
  -- `h₁` is the comparison image of the singular class of `h₃`.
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
