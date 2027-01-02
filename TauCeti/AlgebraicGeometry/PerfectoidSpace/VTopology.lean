/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
public import TauCeti.CategoryTheory.Sites.VTopology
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
`perfectTateSpa` restricts `spaToTopCat` to the test category. Its v-topology defines
the closed sieves considered here.

* `isPerfectTate_completedTensor`: the completed tensor product of two such pairs over a
  topological ring with surjective `p`-th power along adic maps is again a test object.
* `exists_vCover_of_range_perfectTateSpa_map_subset`: image inclusion for two affinoid tests
  gives a factorization after a singleton v-cover.
* `isProConstructible_range_perfectTateSpa_map` and
  `stableUnderGeneralization_range_perfectTateSpa_map`: every test has a pro-constructible
  image stable under generalization.
* `mem_of_range_perfectTateSpa_map_subset`: if a v-closed sieve contains a test, it contains
  every test with image inside that of the first. Together these results give the image step
  in Scholze, Proposition 10.5.

* `mem_of_range_perfectTateSpa_map_subset_iUnion`: for a prime `p`, a v-closed sieve contains
  every test with image in a finite union of images of its tests.
* `perfectTateSpaRangeSieve`: tests with image inside a given subset, ordered by inclusion.
* `perfectTateSpaFiniteImage`: finite unions of images of tests of a sieve, ordered by inclusion.
  They are pro-constructible and stable under generalization.
* `iSup_close_perfectTateSpaRangeSieve`: for a prime `p`, a v-closed sieve is the directed union
  of the v-closures of the range sieves for these finite unions.

## References

* P. Scholze, *Étale cohomology of diamonds*, Propositions 3.5 and 10.5.
-/

public section

noncomputable section

open CategoryTheory Opposite

universe u v

namespace TauCeti.HuberPairCat

open Huber ValuationSpectrum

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

/-- The image of an affinoid test is pro-constructible. -/
theorem isProConstructible_range_perfectTateSpa_map (f : Y ⟶ X) :
    IsProConstructible (Set.range ((perfectTateSpa p).map f)) := by
  have := X.unop.property.2.1
  simpa only [Set.image_univ] using!
    isProConstructible_univ.image f.unop.hom.hom.isSpectralMap_spaComap_of_isTateRing

/-- The image of an affinoid test is stable under generalization. -/
theorem stableUnderGeneralization_range_perfectTateSpa_map (f : Y ⟶ X) :
    StableUnderGeneralization (Set.range ((perfectTateSpa p).map f)) := by
  have := X.unop.property.2.1
  exact f.unop.hom.hom.generalizingMap_spaComap_of_isTateRing.stableUnderGeneralization_range

section

variable [Fact p.Prime]

/-- Over a topological ring with surjective `p`-th power, the completed tensor product along
adic maps of two perfect complete Hausdorff Tate pairs in characteristic `p` (possibly zero)
has the same properties. -/
theorem isPerfectTate_completedTensor {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] {B : HuberPairCat.{u}} {C : HuberPairCat.{v}} [Algebra A B] [Algebra A C]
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

/-- Two affinoid tests over a common base admit a commuting square whose second projection
is spectral and hits every point mapping into the image of the first test. -/
private theorem exists_perfectTateSpa_square (f : Y ⟶ X) (g : Z ⟶ X) :
    ∃ (W : (isPerfectTate.{u} p).FullSubcategoryᵒᵖ) (i : W ⟶ Y) (j : W ⟶ Z),
      i ≫ f = j ≫ g ∧ IsSpectralMap ((perfectTateSpa p).map j) ∧
      ∀ z, (perfectTateSpa p).map g z ∈ Set.range ((perfectTateSpa p).map f) →
        z ∈ Set.range ((perfectTateSpa p).map j) := by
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
  refine ⟨op W, i.op, j.op, ?_, r.isSpectralMap_spaComap_of_isTateRing, ?_⟩
  · apply Quiver.Hom.unop_inj
    apply (isPerfectTate p).hom_ext
    apply HuberPairCat.hom_ext
    exact congrArg Pair.Hom.toRingHom sq.condition
  · rintro z ⟨y, hy⟩
    obtain ⟨w, _, hw⟩ := exists_spaPoint_of_isCompletedPushout sq ha hb y z hy
    exact ⟨w, hw⟩

/-- For two affinoid tests over the same base, if the image of the second is contained in the
image of the first, the second factors through the first after a single v-cover. -/
theorem exists_vCover_of_range_perfectTateSpa_map_subset (f : Y ⟶ X) (g : Z ⟶ X)
    (h : Set.range ((perfectTateSpa p).map g) ⊆ Set.range ((perfectTateSpa p).map f)) :
    ∃ (W : (isPerfectTate.{u} p).FullSubcategoryᵒᵖ) (i : W ⟶ Y) (j : W ⟶ Z),
      i ≫ f = j ≫ g ∧ Presieve.singleton j ∈ (perfectTateSpa p).vPrecoverage Z := by
  obtain ⟨W, i, j, heq, hj, hlift⟩ := exists_perfectTateSpa_square f g
  exact ⟨W, i, j, heq, Functor.singleton_mem_vPrecoverage hj
    (fun z ↦ hlift z (h (Set.mem_range_self z)))⟩

/-- A v-closed sieve containing a finite family of affinoid tests contains every test whose
image lies in the union of their images. -/
theorem mem_of_range_perfectTateSpa_map_subset_iUnion {S : Sieve X}
    (hS : (perfectTateSpa p).vTopology.IsClosed S) {ι : Type*} [Finite ι]
    {A : ι → (isPerfectTate.{u} p).FullSubcategoryᵒᵖ} (f : ∀ i, A i ⟶ X)
    (hf : ∀ i, S (f i)) (g : Z ⟶ X)
    (hg : Set.range ((perfectTateSpa p).map g) ⊆ ⋃ i, Set.range ((perfectTateSpa p).map (f i))) :
    S g := by
  choose W a b heq hs hlift using fun i ↦ exists_perfectTateSpa_square (f i) g
  have hc : Presieve.ofArrows W b ∈ (perfectTateSpa p).vPrecoverage Z := by
    refine Functor.ofArrows_mem_vPrecoverage_of_isSpectralMap hs fun z ↦ ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hg (Set.mem_range_self z))
    exact ⟨i, hlift i z hi⟩
  apply hS g
  rw [GrothendieckTopology.covers_iff]
  refine GrothendieckTopology.superset_covering _ ?_ (Precoverage.generate_mem_toGrothendieck hc)
  rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro i
  rw [Sieve.pullback_apply, ← heq i]
  exact S.downward_closed (hf i) (a i)

/-- If a v-closed sieve contains a test, it contains every test whose image is contained
in the image of that test (Scholze, Proposition 10.5). -/
theorem mem_of_range_perfectTateSpa_map_subset {S : Sieve X}
    (hS : (perfectTateSpa p).vTopology.IsClosed S) {f : Y ⟶ X} (hf : S f) (g : Z ⟶ X)
    (hg : Set.range ((perfectTateSpa p).map g) ⊆ Set.range ((perfectTateSpa p).map f)) :
    S g := by
  exact mem_of_range_perfectTateSpa_map_subset_iUnion hS (A := fun _ : Unit ↦ Y)
    (fun _ ↦ f) (fun _ ↦ hf) g (hg.trans
      (Set.subset_iUnion (fun _ : Unit ↦ Set.range ((perfectTateSpa p).map f)) ()))

end

/-- The sieve of tests whose image lies in a given subset of the adic spectrum. -/
def perfectTateSpaRangeSieve (X : (isPerfectTate.{u} p).FullSubcategoryᵒᵖ) :
    Set ((perfectTateSpa p).obj X) →o Sieve X where
  toFun U :=
    { arrows := fun _ f ↦ Set.range ((perfectTateSpa p).map f) ⊆ U
      downward_closed := by
        intro A B f hf g
        rintro _ ⟨b, rfl⟩
        rw [Functor.map_comp, TopCat.comp_app]
        exact hf (Set.mem_range_self _) }
  monotone' := fun _ _ h _ _ hf ↦ Set.Subset.trans hf h

/-- Membership in the range sieve is image containment. -/
-- Use this explicitly. The simp lemma `perfectTateSpa_obj` rewrites the domain first.
theorem perfectTateSpaRangeSieve_apply (U : Set ((perfectTateSpa p).obj X)) (f : Y ⟶ X) :
    perfectTateSpaRangeSieve X U f ↔ Set.range ((perfectTateSpa p).map f) ⊆ U := Iff.rfl

/-- The union of the images of a finite set of tests belonging to a sieve. -/
def perfectTateSpaFiniteImage (S : Sieve X) :
    Finset S.arrows.uncurry →o Set ((perfectTateSpa p).obj X) where
  toFun I := ⋃ i : I, Set.range ((perfectTateSpa p).map i.val.val.2)
  monotone' := by
    intro I K h
    refine Set.iUnion_subset fun i ↦ ?_
    exact Set.subset_iUnion (fun j : K ↦ Set.range ((perfectTateSpa p).map j.val.val.2))
      ⟨i.val, h i.property⟩

/-- The image of a finite set of tests is the union of their ranges. -/
theorem perfectTateSpaFiniteImage_apply (S : Sieve X) (I : Finset S.arrows.uncurry) :
    perfectTateSpaFiniteImage S I = ⋃ i : I, Set.range ((perfectTateSpa p).map i.val.val.2) :=
  Set.ext fun _ ↦ Iff.rfl

/-- Finite unions of affinoid test images are pro-constructible. -/
theorem isProConstructible_perfectTateSpaFiniteImage (S : Sieve X) (I : Finset S.arrows.uncurry) :
    IsProConstructible (perfectTateSpaFiniteImage S I) := by
  rw [perfectTateSpaFiniteImage_apply]
  exact IsProConstructible.iUnion fun _ ↦ isProConstructible_range_perfectTateSpa_map _

/-- Finite unions of affinoid test images are stable under generalization. -/
theorem stableUnderGeneralization_perfectTateSpaFiniteImage (S : Sieve X)
    (I : Finset S.arrows.uncurry) :
    StableUnderGeneralization (perfectTateSpaFiniteImage S I) := by
  rw [perfectTateSpaFiniteImage_apply]
  exact stableUnderGeneralization_iUnion _ fun _ ↦
    stableUnderGeneralization_range_perfectTateSpa_map _

/-- The v-closed stages associated to finite unions of images of tests in a sieve are directed. -/
theorem directed_close_perfectTateSpaRangeSieve (S : Sieve X) :
    Directed (· ≤ ·) fun I : Finset S.arrows.uncurry ↦
      (perfectTateSpa p).vTopology.close (perfectTateSpaRangeSieve X
        (perfectTateSpaFiniteImage S I)) := by
  classical
  exact ((perfectTateSpa p).vTopology.monotone_close.comp
    ((perfectTateSpaRangeSieve X).monotone.comp (perfectTateSpaFiniteImage S).monotone)).directed_le

/-- A v-closed sieve is the union of the v-closed stages associated to finite unions of images
of its tests. In particular every stage lies in the original sieve. -/
theorem iSup_close_perfectTateSpaRangeSieve [Fact p.Prime] {S : Sieve X}
    (hS : (perfectTateSpa p).vTopology.IsClosed S) :
    (⨆ I : Finset S.arrows.uncurry, (perfectTateSpa p).vTopology.close
      (perfectTateSpaRangeSieve X (perfectTateSpaFiniteImage S I))) = S := by
  refine le_antisymm (iSup_le fun I ↦ ?_) ?_
  · refine (perfectTateSpa p).vTopology.le_close_of_isClosed ?_ hS
    intro Y g hg
    rw [perfectTateSpaRangeSieve_apply, perfectTateSpaFiniteImage_apply] at hg
    exact mem_of_range_perfectTateSpa_map_subset_iUnion hS (A := fun i : I ↦ i.val.val.1)
      (fun i ↦ i.val.val.2) (fun i ↦ i.val.property) g hg
  · intro Y g hg
    let a : S.arrows.uncurry := ⟨⟨Y, g⟩, hg⟩
    refine (le_iSup (fun I : Finset S.arrows.uncurry ↦ (perfectTateSpa p).vTopology.close
      (perfectTateSpaRangeSieve X (perfectTateSpaFiniteImage S I))) {a}) g ?_
    refine (perfectTateSpa p).vTopology.le_close _ g ?_
    rw [perfectTateSpaRangeSieve_apply, perfectTateSpaFiniteImage_apply]
    exact Set.subset_iUnion (fun i : ({a} : Finset S.arrows.uncurry) ↦
      Set.range ((perfectTateSpa p).map i.val.val.2)) ⟨a, Finset.mem_singleton_self a⟩

end TauCeti.HuberPairCat

end
