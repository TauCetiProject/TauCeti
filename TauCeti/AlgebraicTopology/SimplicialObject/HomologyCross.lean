/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Bifunctor.Homotopy
public import TauCeti.Algebra.Homology.Monoidal.Homology.Associativity
public import TauCeti.Algebra.Homology.Monoidal.Homology.Braiding
public import TauCeti.AlgebraicTopology.SimplicialObject.EilenbergZilber

/-!
# The homology cross product of simplicial objects

Let `C` be a preadditive monoidal category, for instance `ModuleCat k`, and let `A` and `B` be
simplicial objects in `C`. Write `Hₙ(A)` for the homology of the alternating face map complex of
`A`. The homology cross product is the morphism

`Hₚ(A) ⊗ H_q(B) ⟶ Hₙ(A ⊗ B)`, for `p + q = n`,

where `A ⊗ B` is the degreewise tensor product. It is the cross product
`HomologicalComplex.homologyCross` of the two complexes followed by the map induced by the shuffle
map `CategoryTheory.SimplicialObject.shuffle`, so on classes of cycles it is the class of their
shuffle product. It is natural, associative and graded commutative.

If `A` is a simplicial ring, the cross product followed by the map induced by the multiplication
`A ⊗ A ⟶ A` makes the homology of `A` a graded ring, which is graded commutative if `A` is
commutative. The Hochschild homology of a commutative algebra is of this form.

Associativity is not checked on shuffles. By the Eilenberg–Zilber theorem the Alexander–Whitney map
is inverse to the shuffle map on homology, and it is coassociative
(`CategoryTheory.SimplicialObject.alexanderWhitney_coassoc`).

Throughout, tensoring with an object of `C` on either side is assumed to preserve coproducts and
cokernels, as in `ModuleCat k`.

## Main definitions

* `CategoryTheory.SimplicialObject.homologyCross`: the homology cross product.

## Main results

* `CategoryTheory.SimplicialObject.homologyπ_tensorHom_homologyCross`: its value on classes of
  cycles.
* `CategoryTheory.SimplicialObject.homologyCross_naturality`: naturality in both factors.
* `CategoryTheory.SimplicialObject.homologyCross_assoc`: associativity.
* `CategoryTheory.SimplicialObject.homologyCross_comp_homologyMap_braiding`: graded commutativity.

## References

* S. Eilenberg and J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953).
* C. Weibel, *An Introduction to Homological Algebra*, Section 8.5.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex

universe v u

namespace CategoryTheory.SimplicialObject

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]
  [HasCoproducts.{0} C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X : C) (J : Type), PreservesColimitsOfShape (Discrete J) (tensorLeft X)]
  [∀ (X : C) (J : Type), PreservesColimitsOfShape (Discrete J) (tensorRight X)]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight X)]
  (A B D : SimplicialObject C)

/-- **The homology cross product** `Hₚ(A) ⊗ H_q(B) ⟶ Hₙ(A ⊗ B)` of two simplicial objects, for
`p + q = n`: the cross product of their alternating face map complexes followed by the map induced
by the shuffle map. -/
def homologyCross (p q n : ℕ) (h : p + q = n) :
    ((alternatingFaceMapComplex C).obj A).homology p ⊗
        ((alternatingFaceMapComplex C).obj B).homology q ⟶
      ((alternatingFaceMapComplex C).obj (A ⊗ B)).homology n :=
  HomologicalComplex.homologyCross _ _ p q n h ≫ homologyMap (shuffle A B) n

/-- The homology cross product of simplicial objects is the cross product of their complexes
followed by the map induced by the shuffle map. -/
lemma homologyCross_def (p q n : ℕ) (h : p + q = n) :
    homologyCross A B p q n h =
      HomologicalComplex.homologyCross _ _ p q n h ≫ homologyMap (shuffle A B) n :=
  (rfl)

/-- The cross product of the classes of two cycles is the class of their shuffle product. -/
@[reassoc (attr := simp)]
lemma homologyπ_tensorHom_homologyCross (p q n : ℕ) (h : p + q = n) :
    (((alternatingFaceMapComplex C).obj A).homologyπ p ⊗ₘ
        ((alternatingFaceMapComplex C).obj B).homologyπ q) ≫ homologyCross A B p q n h =
      cyclesCross _ _ p q n h ≫ cyclesMap (shuffle A B) n ≫
        ((alternatingFaceMapComplex C).obj (A ⊗ B)).homologyπ n :=
  (homologyπ_tensorHom_homologyCross_assoc _ _ p q n h _).trans
    (cyclesCross _ _ p q n h ≫= homologyπ_naturality (shuffle A B) n)

variable {A B} in
/-- **Naturality of the homology cross product** in both simplicial objects. -/
@[reassoc]
lemma homologyCross_naturality {A' B' : SimplicialObject C} (f : A ⟶ A') (g : B ⟶ B')
    (p q n : ℕ) (h : p + q = n) :
    (homologyMap ((alternatingFaceMapComplex C).map f) p ⊗ₘ
        homologyMap ((alternatingFaceMapComplex C).map g) q) ≫ homologyCross A' B' p q n h =
      homologyCross A B p q n h ≫ homologyMap ((alternatingFaceMapComplex C).map (f ⊗ₘ g)) n := by
  have hs := congrArg (homologyMap · n) (shuffle_naturality f g)
  simp only [homologyMap_comp] at hs
  rw [homologyCross_def, homologyCross_def, Category.assoc, ← hs]
  exact HomologicalComplex.homologyCross_naturality_assoc _ _ p q n h _

omit [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight X)] in
/-- On homology, the shuffle map followed by the Alexander–Whitney map is the identity. -/
@[reassoc (attr := simp)]
lemma homologyMap_shuffle_comp_homologyMap_alexanderWhitney (n : ℕ) :
    homologyMap (shuffle A B) n ≫ homologyMap (alexanderWhitney A B) n = 𝟙 _ := by
  rw [← homologyMap_comp, (shuffleAlexanderWhitneyHomotopy A B).homologyMap_eq, homologyMap_id]

/-- Under the Eilenberg–Zilber isomorphism, the homology cross product of simplicial objects is the
cross product of their alternating face map complexes. -/
@[reassoc]
lemma homologyCross_comp_homologyMap_alexanderWhitney (p q n : ℕ) (h : p + q = n) :
    homologyCross A B p q n h ≫ homologyMap (alexanderWhitney A B) n =
      HomologicalComplex.homologyCross _ _ p q n h := by
  rw [homologyCross_def, Category.assoc, homologyMap_shuffle_comp_homologyMap_alexanderWhitney]
  -- the monoidal tensor product of complexes is `HomologicalComplex.tensorObj` by definition
  exact Category.comp_id _

omit [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight X)] in
/-- The Alexander–Whitney map of `B` and `D`, tensored with the complex of `A`, induces an
isomorphism on homology. -/
private lemma isIso_homologyMap_whiskerLeft_alexanderWhitney (n : ℕ) :
    IsIso (homologyMap ((alternatingFaceMapComplex C).obj A ◁ alexanderWhitney B D) n) := by
  let e := HomotopyEquiv.mapBifunctor (curriedTensor C) (ComplexShape.down ℕ)
    (HomotopyEquiv.refl ((alternatingFaceMapComplex C).obj A)) (eilenbergZilberHomotopyEquiv B D)
  have he : e.hom = (alternatingFaceMapComplex C).obj A ◁ alexanderWhitney B D := by
    simp [e, whiskerLeft_eq_mapBifunctorMap]
  rw [← he]
  exact (e.toHomologyIso n).isIso_hom

/-- **Associativity of the homology cross product**: the associator `(A ⊗ B) ⊗ D ⟶ A ⊗ (B ⊗ D)`
sends `(a × b) × d` to `a × (b × d)`, with no sign. -/
@[reassoc]
lemma homologyCross_assoc (p q r pq qr n : ℕ) (hpq : p + q = pq) (hqr : q + r = qr)
    (hn : pq + r = n) (hn' : p + qr = n) :
    homologyCross A B p q pq hpq ▷ ((alternatingFaceMapComplex C).obj D).homology r ≫
        homologyCross (A ⊗ B) D pq r n hn ≫
          homologyMap ((alternatingFaceMapComplex C).map (α_ A B D).hom) n =
      (α_ _ _ _).hom ≫ ((alternatingFaceMapComplex C).obj A).homology p ◁
          homologyCross B D q r qr hqr ≫ homologyCross A (B ⊗ D) p qr n hn' := by
  have := isIso_homologyMap_whiskerLeft_alexanderWhitney A B D n
  -- by the Eilenberg–Zilber theorem it is enough to compare the images under Alexander–Whitney maps
  rw [← cancel_mono (homologyMap (alexanderWhitney A (B ⊗ D)) n),
    ← cancel_mono (homologyMap ((alternatingFaceMapComplex C).obj A ◁ alexanderWhitney B D) n)]
  have hA := congrArg (homologyMap · n) (alexanderWhitney_coassoc A B D)
  simp only [homologyMap_comp] at hA
  -- naturality of the algebraic cross product in each factor; the whiskerings of complexes are by
  -- definition the tensor products with identities
  have hL : HomologicalComplex.homologyCross _ _ pq r n hn ≫
      homologyMap (alexanderWhitney A B ▷ (alternatingFaceMapComplex C).obj D) n =
        homologyMap (alexanderWhitney A B) pq ▷ _ ≫
          HomologicalComplex.homologyCross _ _ pq r n hn := by
    have := HomologicalComplex.homologyCross_naturality (alexanderWhitney A B)
      (𝟙 ((alternatingFaceMapComplex C).obj D)) pq r n hn
    rw [homologyMap_id, tensorHom_id] at this
    exact this.symm
  have hR : HomologicalComplex.homologyCross _ _ p qr n hn' ≫
      homologyMap ((alternatingFaceMapComplex C).obj A ◁ alexanderWhitney B D) n =
        _ ◁ homologyMap (alexanderWhitney B D) qr ≫
          HomologicalComplex.homologyCross _ _ p qr n hn' := by
    have := HomologicalComplex.homologyCross_naturality
      (𝟙 ((alternatingFaceMapComplex C).obj A)) (alexanderWhitney B D) p qr n hn'
    rw [homologyMap_id, id_tensorHom] at this
    exact this.symm
  simp only [Category.assoc]
  rw [← hA, homologyCross_comp_homologyMap_alexanderWhitney_assoc,
    homologyCross_comp_homologyMap_alexanderWhitney_assoc, reassoc_of% hL, hR,
    ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
    homologyCross_comp_homologyMap_alexanderWhitney,
    homologyCross_comp_homologyMap_alexanderWhitney]
  exact HomologicalComplex.homologyCross_assoc _ _ _ p q r pq qr n hpq hqr hn hn'

section Braiding

variable [BraidedCategory C]

/-- **Graded commutativity of the homology cross product**: the degreewise braiding
`A ⊗ B ⟶ B ⊗ A` sends `a × b` to `(-1)^(p * q) b × a`, for `a ∈ Hₚ(A)` and `b ∈ H_q(B)`. -/
@[reassoc]
lemma homologyCross_comp_homologyMap_braiding (p q n : ℕ) (h : p + q = n) :
    homologyCross A B p q n h ≫ homologyMap ((alternatingFaceMapComplex C).map (β_ A B).hom) n =
      ((-1 : ℤ) ^ (p * q)) • ((β_ _ _).hom ≫ homologyCross B A q p n (by omega)) := by
  have hs := congrArg (homologyMap · n) (tensorBraiding_hom_comp_shuffle A B)
  simp only [homologyMap_comp] at hs
  rw [homologyCross_def, homologyCross_def, Category.assoc, ← hs]
  refine (ChainComplex.homologyCross_comp_homologyMap_tensorBraiding_hom_assoc _ _ p q n h _).trans
    ?_
  rw [Preadditive.zsmul_comp, Category.assoc]

end Braiding

end CategoryTheory.SimplicialObject
