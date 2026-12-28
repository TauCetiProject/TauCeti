/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
public import TauCeti.CategoryTheory.Sites.VTopology
public import TauCeti.RingTheory.Huber.Pair.Category
public import TauCeti.RingTheory.Huber.TensorProduct.Pair
public import TauCeti.Topology.Spectral.ProConstructible
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Generalizing
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Points
import TauCeti.RingTheory.Huber.Perfect
import TauCeti.RingTheory.Huber.TensorProduct.Perfect
import TauCeti.RingTheory.Perfect.Basic

/-!
# Images of affinoid tests in a sub-v-sheaf

For a prime `p`, use the opposite of the full subcategory of perfect complete Hausdorff Tate
pairs in characteristic `p` defined by `isPerfectTate` as the affinoid test category.
These are the affinoid perfectoid tests in characteristic `p` (Scholze, Proposition 3.5).
The zero ring gives the empty test.
The functor `spaToTopCat` assigns the adic spectrum to every Huber pair. Its restriction
`perfectTateSpa` equips the test category with the v-topology of adic spectra.

* `isPerfectTate_completedTensor`: the completed tensor product of two such pairs over a
  topological ring with surjective `p`-th power along adic maps is again a test object.
* `exists_vCover_of_range_perfectTateSpa_map_subset`: image inclusion for two affinoid tests
  gives a factorization after a singleton v-cover.
* `range_perfectTateSpa_map_of_mem`: for an arrow in a v-closed sieve, its image is
  pro-constructible and stable under generalization. Every test mapping into this image
  belongs to the sieve. This gives the image step in Scholze, Proposition 10.5, before
  representing the image by a subspace of a totally disconnected space.

## References

* P. Scholze, *Étale cohomology of diamonds*, Propositions 3.5 and 10.5.
-/

public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace TauCeti.HuberPairCat

open Huber ValuationSpectrum

/-- Taking the adic spectrum is contravariant on all Huber pairs. -/
-- Expose the object to type the dependent formula for the map of spectra.
@[expose]
def spaToTopCat : HuberPairCat.{u}ᵒᵖ ⥤ TopCat.{u} where
  obj X := TopCat.of (spa X.unop.pair.plus)
  map f := TopCat.ofHom ⟨f.unop.hom.spaComap, f.unop.hom.continuous_spaComap⟩
  map_id X := by
    ext x : 1
    exact congrFun (Pair.Hom.spaComap_id X.unop.pair) x
  map_comp f g := by
    ext x : 1
    exact congrFun (Pair.Hom.spaComap_comp f.unop.hom g.unop.hom) x

/-- The space attached to a Huber pair is its adic spectrum. -/
@[simp]
theorem spaToTopCat_obj (X : HuberPairCat.{u}ᵒᵖ) :
    spaToTopCat.obj X = TopCat.of (spa X.unop.pair.plus) := rfl

/-- The map of spectra of a morphism of Huber pairs is pullback of valuations. -/
@[simp]
theorem spaToTopCat_map {X Y : HuberPairCat.{u}ᵒᵖ} (f : Y ⟶ X) :
    spaToTopCat.map f = TopCat.ofHom ⟨f.unop.hom.spaComap, f.unop.hom.continuous_spaComap⟩ := rfl

/-- Perfect complete Hausdorff Tate pairs in characteristic `p`, including the zero pair.
The zero ring is allowed separately since it does not have prime characteristic in Lean. -/
-- An abbreviation lets the full subcategory expose the four properties of a test pair.
abbrev isPerfectTate (p : ℕ) : ObjectProperty HuberPairCat.{u} :=
  fun X ↦ isCompleteSeparated X ∧ IsTateRing X ∧ PerfectRing X p ∧ (CharP X p ∨ Subsingleton X)

/-- The restriction of the adic spectrum to perfect complete Hausdorff Tate pairs in
characteristic `p`. -/
-- The source and target of the map formula must reduce to the corresponding adic spectra.
@[expose]
def perfectTateSpa (p : ℕ) : (isPerfectTate.{u} p).FullSubcategoryᵒᵖ ⥤ TopCat.{u} :=
  (isPerfectTate p).ι.op ⋙ spaToTopCat

variable {p : ℕ} {X Y Z : (isPerfectTate.{u} p).FullSubcategoryᵒᵖ}

/-- The space of a test pair is its adic spectrum. -/
@[simp]
theorem perfectTateSpa_obj (p : ℕ) (X : (isPerfectTate.{u} p).FullSubcategoryᵒᵖ) :
    (perfectTateSpa p).obj X = TopCat.of (spa X.unop.obj.pair.plus) := rfl

/-- A map of tests acts by pulling back valuations. -/
@[simp]
theorem perfectTateSpa_map (f : Y ⟶ X) :
    (perfectTateSpa p).map f =
      TopCat.ofHom ⟨f.unop.hom.hom.spaComap, f.unop.hom.hom.continuous_spaComap⟩ := rfl

variable [Fact p.Prime]

/-- Over a topological ring with surjective `p`-th power, the completed tensor product along
adic maps of two perfect complete Hausdorff Tate pairs in characteristic `p` (possibly zero)
has the same properties. -/
theorem isPerfectTate_completedTensor {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] {B C : HuberPairCat.{u}} [Algebra A B] [Algebra A C]
    [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)]
    (hA : Function.Surjective fun a : A ↦ a ^ p)
    (hB : isPerfectTate p B) (hC : isPerfectTate p C) :
    isPerfectTate p (of (Pair.completedTensor A B.pair C.pair)) := by
  obtain ⟨hB, htB, hpB, hcB⟩ := hB
  obtain ⟨hC, htC, hpC, hcC⟩ := hC
  have := completeSpace_of_isCompleteSeparated hB
  have := completeSpace_of_isCompleteSeparated hC
  have := t0Space_of_isCompleteSeparated hB
  have := t0Space_of_isCompleteSeparated hC
  refine ⟨(CompleteSeparatedHuberPairCat.of (Pair.completedTensor A B.pair C.pair)).property,
    IsTateRing.of_continuous (CompletedTensor.continuous_inl A B C), ?_⟩
  rcases subsingleton_or_nontrivial (CompletedTensor A B C) with h | h
  · exact ⟨PerfectRing.of_subsingleton (CompletedTensor A B C) p, .inr h⟩
  have : Nontrivial B := (CompletedTensor.inl A B C).domain_nontrivial
  have : Nontrivial C := (CompletedTensor.inr A B C).domain_nontrivial
  have : CharP B p := hcB.resolve_right (not_subsingleton B)
  have : CharP C p := hcC.resolve_right (not_subsingleton C)
  exact ⟨CompletedTensor.perfectRing_of_continuous (B := B) (C := C) hA
      (by simpa using continuous_iterateFrobeniusEquiv_symm (R := B) p 1)
      (by simpa using continuous_iterateFrobeniusEquiv_symm (R := C) p 1),
    .inl (charP_of_ringHom_of_prime (CompletedTensor.inl A B C) p)⟩

/-- For two affinoid tests over the same base, if the image of the second is contained in the
image of the first, the second factors through the first after a single v-cover. -/
theorem exists_vCover_of_range_perfectTateSpa_map_subset (f : Y ⟶ X) (g : Z ⟶ X)
    (h : Set.range ((perfectTateSpa p).map g) ⊆ Set.range ((perfectTateSpa p).map f)) :
    ∃ (W : (isPerfectTate.{u} p).FullSubcategoryᵒᵖ) (i : W ⟶ Y) (j : W ⟶ Z),
      i ≫ f = j ≫ g ∧ Presieve.singleton j ∈ (perfectTateSpa p).vPrecoverage Z := by
  have : IsTateRing X.unop.obj := X.unop.property.2.1
  have : PerfectRing X.unop.obj p := X.unop.property.2.2.1
  have : IsTateRing Z.unop.obj := Z.unop.property.2.1
  let a := f.unop.hom.hom
  let b := g.unop.hom.hom
  let := a.toRingHom.toAlgebra
  let := b.toRingHom.toAlgebra
  have ha : IsAdicHom (algebraMap X.unop.obj Y.unop.obj) :=
    .of_isTateRing a.continuous_toRingHom
  have hb : IsAdicHom (algebraMap X.unop.obj Z.unop.obj) :=
    .of_isTateRing b.continuous_toRingHom
  -- Keep the two projections and their common completed tensor product in one local context.
  let W : (isPerfectTate.{u} p).FullSubcategory :=
    ⟨_, isPerfectTate_completedTensor
      (PerfectRing.bijective_frobenius (R := X.unop.obj) (p := p)).surjective
      Y.unop.property Z.unop.property⟩
  let l := Pair.completedTensor.inl X.unop.obj Y.unop.obj.pair Z.unop.obj.pair
  let r := Pair.completedTensor.inr X.unop.obj Y.unop.obj.pair Z.unop.obj.pair
  let i : Y.unop ⟶ W := ObjectProperty.homMk (ofHom l)
  let j : Z.unop ⟶ W := ObjectProperty.homMk (ofHom r)
  have sq := Pair.completedTensor.isCompletedPushout a b
    (RingHom.algebraMap_toAlgebra _) (RingHom.algebraMap_toAlgebra _)
  refine ⟨op W, i.op, j.op, ?_, Functor.singleton_mem_vPrecoverage (F := perfectTateSpa p)
    (f := j.op) r.isSpectralMap_spaComap_of_isTateRing ?_⟩
  · apply Quiver.Hom.unop_inj
    apply (isPerfectTate p).hom_ext
    apply HuberPairCat.hom_ext
    exact congrArg Pair.Hom.toRingHom sq.condition
  · intro z
    obtain ⟨y, hy⟩ := h (Set.mem_range_self z)
    obtain ⟨w, _, hw⟩ := exists_spaPoint_of_isCompletedPushout sq ha hb y z hy
    exact ⟨w, hw⟩

/-- The image of an affinoid test in a v-closed sieve is pro-constructible and generalizing.
All tests with image inside it belong to the sieve (Scholze, Proposition 10.5). -/
theorem range_perfectTateSpa_map_of_mem {S : Sieve X}
    (hS : (perfectTateSpa p).vTopology.IsClosed S) {f : Y ⟶ X} (hf : S f) :
    IsProConstructible (Set.range ((perfectTateSpa p).map f)) ∧
      StableUnderGeneralization (Set.range ((perfectTateSpa p).map f)) ∧
      ∀ {T : (isPerfectTate.{u} p).FullSubcategoryᵒᵖ} (g : T ⟶ X),
        Set.range ((perfectTateSpa p).map g) ⊆ Set.range ((perfectTateSpa p).map f) → S g := by
  have := X.unop.property.2.1
  refine ⟨?_, f.unop.hom.hom.generalizingMap_spaComap_of_isTateRing.stableUnderGeneralization_range,
    fun g hg ↦ ?_⟩
  · simpa only [Set.image_univ] using!
      isProConstructible_univ.image f.unop.hom.hom.isSpectralMap_spaComap_of_isTateRing
  · obtain ⟨W, i, j, heq, hj⟩ := exists_vCover_of_range_perfectTateSpa_map_subset f g hg
    apply hS g
    rw [GrothendieckTopology.covers_iff]
    refine GrothendieckTopology.superset_covering _ ?_ (Precoverage.generate_mem_toGrothendieck hj)
    rw [Sieve.generate_le_iff, Presieve.singleton_le_iff]
    rw [Sieve.pullback_apply, ← heq]
    exact S.downward_closed hf i

end TauCeti.HuberPairCat

end
