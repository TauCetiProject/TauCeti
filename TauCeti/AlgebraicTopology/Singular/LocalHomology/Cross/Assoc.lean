/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross.Left
public import TauCeti.Topology.Homeomorph.Action
import TauCeti.AlgebraicTopology.Singular.Cubical.CrossProduct.Assoc

/-!
# Associativity of the local cross product

For subsets `S`, `T` and `U` of spaces `M`, `N` and `P`, the two ways of multiplying local homology
classes `a`, `b` and `c` along `S`, `T` and `U` agree: the homeomorphism
`(M × N) × P ≃ₜ M × (N × P)` carries `(a × b) × c` to `a × (b × c)`
(`TauCeti.localHomologyMap_prodAssoc_localHomologyCross_tmul`). The degrees `(p + q) + r` and
`p + (q + r)` of the two sides are equal but not definitionally so, and an `eqToHom` compares them.

At points, crossing with a class `b` at `y` and then with a class `a` at `x` is crossing with
`a × b` at `(x, y)` (`TauCeti.localHomologyCrossLeft_comp_localHomologyCrossLeft`). In this form
associativity composes the coordinate changes of an implicit atlas, each of which is a cross product
with a class in the directions normal to a zero set.

The proof represents the classes by normalized cubical chains, on which the cross product is
associative on the nose (`TauCeti.NormalizedCubicalChain.crossProduct_assoc`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (local
  orientations) and Section 3.B (the cross product).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Set TopPair HomologicalComplex

namespace TauCeti

variable {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- The normalized cubical chain `c` of `M` represents the local homology class `a` along `S`. -/
private def IsLocalRepresentative (S : Set M) {n : ℕ} (c : NormalizedCubicalChain M ℤ n)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S n) : Prop :=
  (ofSubset (Sᶜ : Set (TopCat.of M))).IsCubicalRepresentative ℤ c
    ((TopPair.singularCubicalHomologyIso ℤ _ n).hom ((uliftIntSingularHomologyIso _ n).hom a))

private theorem exists_isLocalRepresentative (S : Set M) {n : ℕ}
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S n) :
    ∃ c, IsLocalRepresentative S c a :=
  exists_isCubicalRepresentative ℤ (ofSubset (Sᶜ : Set (TopCat.of M))) _

private theorem IsLocalRepresentative.unique {S : Set M} {n : ℕ}
    {c : NormalizedCubicalChain M ℤ n}
    {a a' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S n}
    (h : IsLocalRepresentative S c a) (h' : IsLocalRepresentative S c a') : a = a' :=
  (uliftIntSingularHomologyIso _ n).toLinearEquiv.injective
    ((TopPair.singularCubicalHomologyIso ℤ _ n).toLinearEquiv.injective
      (IsCubicalRepresentative.unique h h'))

private theorem IsLocalRepresentative.map {S : Set M} {T : Set N} (f : C(M, N))
    (hf : f ⁻¹' T ⊆ S) {n : ℕ} {c : NormalizedCubicalChain M ℤ n}
    {a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S n}
    (h : IsLocalRepresentative S c a) :
    IsLocalRepresentative T (NormalizedCubicalChain.map ℤ f n c)
      (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f hf n a) := by
  have hm : MapsTo (TopCat.ofHom f) (Sᶜ : Set (TopCat.of M)) (Tᶜ : Set (TopCat.of N)) :=
    (mapsTo_preimage _ _).mono_left (compl_subset_compl.2 hf)
  have h₁ := IsCubicalRepresentative.map (ofSubsetMap (TopCat.ofHom f) hm) h
  have h₂ := ConcreteCategory.congr_hom (singularHomologyMap_comp_uliftIntSingularHomologyIso_hom
    (ofSubsetMap (TopCat.ofHom f) hm) n =≫
      (TopPair.singularCubicalHomologyIso ℤ (ofSubset (Tᶜ : Set (TopCat.of N))) n).hom) a
  rw [Category.assoc, Category.assoc, ← TopPair.singularCubicalHomologyIso_hom_naturality] at h₂
  simp only [ConcreteCategory.comp_apply] at h₂
  rw [IsLocalRepresentative, localHomologyMap_def, h₂]
  rw [ofSubsetMap_fst] at h₁
  exact h₁

/-- Restriction to a smaller subset does not change the representing chain. -/
private theorem IsLocalRepresentative.restriction {S S' : Set M} (hS : S' ⊆ S) {n : ℕ}
    {c : NormalizedCubicalChain M ℤ n}
    {a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S n}
    (h : IsLocalRepresentative S c a) :
    IsLocalRepresentative S' c
      (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) hS n a) := by
  have hid : ContinuousMap.id M ⁻¹' S' ⊆ S := hS
  have := h.map _ hid
  rwa [localHomologyMap_id, NormalizedCubicalChain.map_id, LinearMap.id_apply] at this

private theorem IsLocalRepresentative.cast {S : Set M} {n n' : ℕ} (hn : n = n')
    {c : NormalizedCubicalChain M ℤ n}
    {a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S n}
    (h : IsLocalRepresentative S c a) :
    IsLocalRepresentative S (NormalizedCubicalChain.cast ℤ hn c)
      (eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) S) hn) a) := by
  subst hn
  simpa using h

private theorem IsLocalRepresentative.cross {S : Set M} {T : Set N} {m n : ℕ}
    {c : NormalizedCubicalChain M ℤ m} {d : NormalizedCubicalChain N ℤ n}
    {a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S m}
    {b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) T n}
    (h : IsLocalRepresentative S c a) (h' : IsLocalRepresentative T d b) :
    IsLocalRepresentative (S ×ˢ T) (NormalizedCubicalChain.crossProduct M N ℤ m n c d)
      (localHomologyCross S T m n (a ⊗ₜ b)) := by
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
  rw [IsLocalRepresentative, h₃]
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

/-- **Associativity of the local cross product.** The homeomorphism `(M × N) × P ≃ₜ M × (N × P)`
carries `(a × b) × c` to `a × (b × c)`, read in degree `p + q + r`. -/
theorem localHomologyMap_prodAssoc_localHomologyCross_tmul {S : Set M} {T : Set N} {U : Set P}
    {p q r : ℕ}
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S p)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) T q)
    (c : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) U r)
    (h : (Homeomorph.prodAssoc M N P).toContinuousMap ⁻¹' (S ×ˢ T ×ˢ U) ⊆ (S ×ˢ T) ×ˢ U :=
      fun _ hw ↦ ⟨⟨hw.1, hw.2.1⟩, hw.2.2⟩) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (Homeomorph.prodAssoc M N P).toContinuousMap h
        (p + q + r)
        (localHomologyCross (S ×ˢ T) U (p + q) r (localHomologyCross S T p q (a ⊗ₜ b) ⊗ₜ c)) =
      eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) (S ×ˢ T ×ˢ U))
          (Nat.add_assoc p q r).symm)
        (localHomologyCross S (T ×ˢ U) p (q + r)
          (a ⊗ₜ localHomologyCross T U q r (b ⊗ₜ c))) := by
  obtain ⟨ca, ha⟩ := exists_isLocalRepresentative S a
  obtain ⟨cb, hb⟩ := exists_isLocalRepresentative T b
  obtain ⟨cc, hc⟩ := exists_isLocalRepresentative U c
  refine (((ha.cross hb).cross hc).map _ h).unique ?_
  rw [NormalizedCubicalChain.crossProduct_assoc]
  exact (ha.cross (hb.cross hc)).cast _

private theorem IsLocalRepresentative.crossLeft {x : M} {y : N} {m n : ℕ}
    {c : NormalizedCubicalChain M ℤ m} {d : NormalizedCubicalChain N ℤ n}
    {a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m}
    {b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) n}
    (h : IsLocalRepresentative {x} c a) (h' : IsLocalRepresentative {y} d b) :
    IsLocalRepresentative {(x, y)} (NormalizedCubicalChain.crossProduct M N ℤ m n c d)
      (localHomologyCrossLeft x a n y b) := by
  rw [localHomologyCrossLeft_apply]
  exact (h.cross h').restriction _

/-- **Associativity of the local cross product with fixed classes.** Crossing with `b` at `y` and
then with `a` at `x` is crossing with `a × b` at `(x, y)`, followed by the homeomorphism
`(M × N) × P ≃ₜ M × (N × P)`. -/
@[reassoc]
theorem localHomologyCrossLeft_comp_localHomologyCrossLeft {x : M} {y : N} {p q : ℕ}
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) p)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) q)
    (k : ℕ) (z : P)
    (h : (Homeomorph.prodAssoc M N P).toContinuousMap ⁻¹' {(x, y, z)} ⊆ {((x, y), z)} :=
      Homeomorph.preimage_singleton_subset_of_apply_eq rfl) :
    localHomologyCrossLeft y b k z ≫ localHomologyCrossLeft x a (q + k) (y, z) =
      localHomologyCrossLeft (x, y) (localHomologyCrossLeft x a q y b) k z ≫
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (Homeomorph.prodAssoc M N P).toContinuousMap
          h (p + q + k) ≫
        eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {(x, y, z)})
          (Nat.add_assoc p q k)) := by
  ext c
  obtain ⟨ca, ha⟩ := exists_isLocalRepresentative {x} a
  obtain ⟨cb, hb⟩ := exists_isLocalRepresentative {y} b
  obtain ⟨cc, hc⟩ := exists_isLocalRepresentative {z} c
  simp only [ConcreteCategory.comp_apply]
  refine (ha.crossLeft (hb.crossLeft hc)).unique ?_
  have := (((ha.crossLeft hb).crossLeft hc).map _ h).cast (Nat.add_assoc p q k)
  rwa [NormalizedCubicalChain.crossProduct_assoc, NormalizedCubicalChain.cast_cast,
    NormalizedCubicalChain.cast_rfl] at this

end TauCeti
