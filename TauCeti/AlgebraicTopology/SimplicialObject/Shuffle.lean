/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
public import TauCeti.Algebra.Homology.ComplexShape.Signs
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Symmetry
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.SimplicialObject
public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle

/-!
# The shuffle map of simplicial objects

Let `C` be a preadditive monoidal category with coproducts, preserved by tensoring on either side
(for instance `ModuleCat k`), and let `A` and `B` be simplicial objects in `C`. The shuffle map of
Eilenberg and Mac Lane is the morphism of chain complexes
`CategoryTheory.SimplicialObject.shuffle A B` from the tensor product of the alternating face map
complexes of `A` and `B` to the alternating face map complex of the degreewise tensor product
`A ⊗ B`. On `A _⦋p⦌ ⊗ B _⦋q⦌` it is the signed sum, over the nondegenerate `(p + q)`-simplices
`(f, g)` of `Δ[p] × Δ[q]`, that is over the `(p, q)`-shuffles, of the maps
`A.map f.op ⊗ B.map g.op`.

The signed sum of the simplices `(f, g)` is the shuffle chain `SSet.shuffleChain` of `Δ[p] × Δ[q]`,
and `CategoryTheory.SimplicialObject.evalProdChains A B p q` is the chain map which sends the
summand of a simplex `(f, g)` to `A.map f.op ⊗ B.map g.op`. The shuffle map is the composite of the
two. Its compatibility with the differentials follows from that of the shuffle map
`SSet.shuffle` of the simplicial sets `Δ[p]` and `Δ[q]`, because the chains of standard simplices
cover the alternating face map complex of any simplicial object
(`CategoryTheory.SimplicialObject.evalChains`).

The Alexander–Whitney map in the other direction is
`CategoryTheory.SimplicialObject.alexanderWhitney`, and the two are mutually inverse chain homotopy
equivalences (`CategoryTheory.SimplicialObject.eilenbergZilberHomotopyEquiv`).

## Main definitions

* `CategoryTheory.SimplicialObject.evalProdChains`: the chain map from the chains of
  `Δ[p] × Δ[q]` with coefficients in `A _⦋p⦌ ⊗ B _⦋q⦌` to the alternating face map complex of
  `A ⊗ B`.
* `CategoryTheory.SimplicialObject.shuffle`: the shuffle map.

## Main results

* `CategoryTheory.SimplicialObject.evalChains_tensorHom_evalChains_shuffle`: the shuffle maps of
  `A` and `B` and of the standard simplices are compatible.
* `CategoryTheory.SimplicialObject.ιTensorObj_shuffle_f`: the shuffle map in bidegree `(p, q)`,
  with the explicit values `CategoryTheory.SimplicialObject.ιTensorObj_shuffle_f_zero` in bidegree
  `(0, 0)` and `CategoryTheory.SimplicialObject.ιTensorObj_shuffle_f_one_one` in bidegree `(1, 1)`.
* `CategoryTheory.SimplicialObject.ιTensorObj_shuffle_f_zero_left`,
  `CategoryTheory.SimplicialObject.ιTensorObj_shuffle_f_zero_right`: the shuffle map in bidegrees
  `(0, q)` and `(p, 0)`, where it is an iterated degeneracy of one factor.
* `CategoryTheory.SimplicialObject.ιTensorObj_shuffle_f_one_right`: the shuffle map in bidegree
  `(p, 1)`, an alternating sum over the degeneracies of the first factor.
* `CategoryTheory.SimplicialObject.shuffle_naturality`: naturality in both simplicial objects.
* `CategoryTheory.SimplicialObject.tensorBraiding_hom_comp_shuffle`: graded commutativity.

## References

* S. Eilenberg and S. Mac Lane, *On the groups `H(Π, n)`, I*, Ann. of Math. 58 (1953).
* C. Weibel, *An Introduction to Homological Algebra*, Section 8.5.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Opposite HomologicalComplex SSet

open scoped Simplicial

universe v u

namespace CategoryTheory.SimplicialObject

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C] [MonoidalCategory C]

section EvalProdChains

variable (A B : SimplicialObject C)

/-- The chain map from the chains of `Δ[p] × Δ[q]` with coefficients in `A _⦋p⦌ ⊗ B _⦋q⦌` to the
alternating face map complex of `A ⊗ B` which on the summand of a simplex of `Δ[p] × Δ[q]`, that is
a pair of morphisms `f : ⦋n⦌ ⟶ ⦋p⦌` and `g : ⦋n⦌ ⟶ ⦋q⦌`, is `A.map f.op ⊗ B.map g.op`. -/
def evalProdChains (p q : ℕ) :
    ((Δ[p] : SSet.{0}) ⊗ Δ[q]).chainComplex (A _⦋p⦌ ⊗ B _⦋q⦌) ⟶
      (alternatingFaceMapComplex C).obj (A ⊗ B) :=
  SSet.chainComplexDesc (A := A ⊗ B)
    (fun _ x ↦ A.map (stdSimplex.objEquiv x.1).op ⊗ₘ B.map (stdSimplex.objEquiv x.2).op)
    fun m m' f x ↦ by
      have h₁ : ((Δ[p] ⊗ Δ[q] : SSet.{0}).map f x).1 = (Δ[p] : SSet.{0}).map f x.1 :=
        prod_map_fst _ _ f x
      have h₂ : ((Δ[p] ⊗ Δ[q] : SSet.{0}).map f x).2 = (Δ[q] : SSet.{0}).map f x.2 :=
        prod_map_snd _ _ f x
      rw [h₁, h₂, stdSimplex.map_apply, stdSimplex.map_apply, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, op_comp, op_comp, Quiver.Hom.op_unop, Functor.map_comp,
        Functor.map_comp, Monoidal.tensorObj_map, tensorHom_comp_tensorHom]

variable {A B}

/-- `CategoryTheory.SimplicialObject.evalProdChains A B p q` on the summand of a simplex of
`Δ[p] × Δ[q]`. -/
@[reassoc (attr := simp)]
lemma ιChainComplex_evalProdChains_f {p q n : ℕ} (x : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋n⦌) :
    ((Δ[p] : SSet.{0}) ⊗ Δ[q]).ιChainComplex x ≫ (evalProdChains A B p q).f n =
      A.map (stdSimplex.objEquiv x.1).op ⊗ₘ B.map (stdSimplex.objEquiv x.2).op :=
  SSet.ιChainComplex_chainComplexDesc_f _ _ x

variable (A B) in
/-- `CategoryTheory.SimplicialObject.evalProdChains A B p q` on the summand of the simplex of
`Δ[p] × Δ[q]` classified by the maps of standard simplices given by `f` and `g`. -/
@[reassoc]
lemma ιChainComplex_lift_map_evalProdChains_f {p q n : ℕ} (f : ⦋n⦌ ⟶ ⦋p⦌) (g : ⦋n⦌ ⟶ ⦋q⦌) :
    ((Δ[p] : SSet.{0}) ⊗ Δ[q]).ιChainComplex (SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (stdSimplex.map f) (stdSimplex.map g))) ≫
          (evalProdChains A B p q).f n = A.map f.op ⊗ₘ B.map g.op := by
  -- the components of the simplex classified by a pair of maps are those of the two maps
  have h : SSet.yonedaEquiv (CartesianMonoidalCategory.lift (stdSimplex.{0}.map f)
      (stdSimplex.map g)) = (SSet.yonedaEquiv (stdSimplex.map f),
        SSet.yonedaEquiv (stdSimplex.map g)) := rfl
  rw [ιChainComplex_evalProdChains_f, h, SSet.yonedaEquiv_map, SSet.yonedaEquiv_map,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable (A B) in
/-- Applying simplicial operators to the standard simplices or to the coefficients gives the same
map from the chains of `Δ[p] × Δ[q]` to the alternating face map complex of `A ⊗ B`. -/
@[reassoc]
lemma chainComplexMap_evalProdChains {p q p' q' : ℕ} (g : ⦋p⦌ ⟶ ⦋p'⦌) (h : ⦋q⦌ ⟶ ⦋q'⦌) :
    chainComplexMap (stdSimplex.{0}.map g ⊗ₘ stdSimplex.map h) (A _⦋p'⦌ ⊗ B _⦋q'⦌) ≫
        evalProdChains A B p' q' =
      ((chainComplexFunctor C).map (A.map g.op ⊗ₘ B.map h.op)).app _ ≫
        evalProdChains A B p q := by
  ext n ⟨x, y⟩
  obtain ⟨x, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := stdSimplex.objEquiv.symm.surjective y
  -- a tensor product of maps acts on the components of a simplex of a product separately
  have hxy : (stdSimplex.{0}.map g ⊗ₘ stdSimplex.map h).app (op ⦋n⦌)
      (stdSimplex.objEquiv.symm x, stdSimplex.objEquiv.symm y) =
        (stdSimplex.objEquiv.symm (x ≫ g), stdSimplex.objEquiv.symm (y ≫ h)) := rfl
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ι_chainComplexMap_f_assoc, hxy,
    ιChainComplex_chainComplexFunctor_map_app_f_assoc, ιChainComplex_evalProdChains_f,
    ιChainComplex_evalProdChains_f]
  simp only [Equiv.apply_symm_apply, op_comp, Functor.map_comp, tensorHom_comp_tensorHom]

/-- The maps `CategoryTheory.SimplicialObject.evalProdChains` are natural in both simplicial
objects. -/
@[reassoc]
lemma evalProdChains_naturality {A' B' : SimplicialObject C} (f : A ⟶ A') (g : B ⟶ B')
    (p q : ℕ) :
    evalProdChains A B p q ≫ (alternatingFaceMapComplex C).map (f ⊗ₘ g) =
      ((chainComplexFunctor C).map (f.app (op ⦋p⦌) ⊗ₘ g.app (op ⦋q⦌))).app _ ≫
        evalProdChains A' B' p q := by
  ext n x
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ιChainComplex_evalProdChains_f_assoc,
    ιChainComplex_chainComplexFunctor_map_app_f_assoc, ιChainComplex_evalProdChains_f,
    alternatingFaceMapComplex_map_f, Monoidal.tensorHom_app, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, NatTrans.naturality, NatTrans.naturality]

variable (A B) in
/-- The swap of the factors, on the chains of `Δ[p] × Δ[q]` and on the values of the simplicial
objects. -/
@[reassoc]
private lemma chainComplexMap_braiding_evalProdChains [BraidedCategory C] (p q : ℕ) :
    chainComplexMap (β_ (Δ[p] : SSet.{0}) Δ[q]).hom (A _⦋p⦌ ⊗ B _⦋q⦌) ≫
        ((chainComplexFunctor C).map (β_ (A _⦋p⦌) (B _⦋q⦌)).hom).app _ ≫
          evalProdChains B A q p =
      evalProdChains A B p q ≫ (alternatingFaceMapComplex C).map (β_ A B).hom := by
  ext n x
  -- the swap of simplicial sets exchanges the components of a simplex
  have hx : (β_ (Δ[p] : SSet.{0}) Δ[q]).hom.app (op ⦋n⦌) x = (x.2, x.1) := rfl
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ι_chainComplexMap_f_assoc, hx, ιChainComplex_chainComplexFunctor_map_app_f_assoc,
    ιChainComplex_evalProdChains_f, ιChainComplex_evalProdChains_f_assoc,
    alternatingFaceMapComplex_map_f]
  exact (BraidedCategory.braiding_naturality _ _).symm

end EvalProdChains

variable [MonoidalPreadditive C]

section Cover

variable (A B : SimplicialObject C)

/-- The summand `A _⦋p⦌ ⊗ B _⦋q⦌` of the tensor product of the alternating face map complexes is the
image of the summand of the pair of top simplices of `Δ[p]` and `Δ[q]`. -/
@[reassoc]
lemma ιTensorObj_evalChains_tensorHom_evalChains_f (p q n : ℕ) (h : p + q = n) :
    ((Δ[p] : SSet.{0}).ιChainComplex (SSet.yonedaEquiv (𝟙 _)) ⊗ₘ
        (Δ[q] : SSet.{0}).ιChainComplex (SSet.yonedaEquiv (𝟙 _))) ≫ ιTensorObj _ _ p q n h ≫
          (evalChains A p ⊗ₘ evalChains B q).f n =
      ιTensorObj ((alternatingFaceMapComplex C).obj A) ((alternatingFaceMapComplex C).obj B)
        p q n h := by
  rw [ι_tensorHom_f, tensorHom_comp_tensorHom_assoc, ιChainComplex_evalChains_f,
    ιChainComplex_evalChains_f, stdSimplex.objEquiv_yonedaEquiv_id,
    stdSimplex.objEquiv_yonedaEquiv_id, op_id, op_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, id_tensorHom_id, Category.id_comp]

variable {A B} in
/-- The chains of the standard simplices cover the tensor product of the alternating face map
complexes of `A` and `B`. -/
lemma evalChains_tensorHom_evalChains_f_hom_ext {n : ℕ} {Z : C}
    {f g : ((alternatingFaceMapComplex C).obj A ⊗ (alternatingFaceMapComplex C).obj B).X n ⟶ Z}
    (hfg : ∀ p q : ℕ, (evalChains.{0} A p ⊗ₘ evalChains.{0} B q).f n ≫ f =
      (evalChains A p ⊗ₘ evalChains B q).f n ≫ g) : f = g := by
  refine mapBifunctor.hom_ext fun p q h ↦ ?_
  have key (u : _ ⟶ Z) := ιTensorObj_evalChains_tensorHom_evalChains_f_assoc A B p q n h u
  refine (key f).symm.trans (Eq.trans ?_ (key g))
  rw [hfg]

end Cover

variable [∀ (X : C) (J : Type), PreservesColimitsOfShape (Discrete J) (tensorLeft X)]
  [∀ (X : C) (J : Type), PreservesColimitsOfShape (Discrete J) (tensorRight X)]
  (A B : SimplicialObject C)

/-- The degree-`n` component of the shuffle map. -/
private def shuffleX (n : ℕ) :
    ((alternatingFaceMapComplex C).obj A ⊗ (alternatingFaceMapComplex C).obj B).X n ⟶
      ((alternatingFaceMapComplex C).obj (A ⊗ B)).X n :=
  mapBifunctorDesc fun p q h ↦
    shuffleChain (A _⦋p⦌ ⊗ B _⦋q⦌) p q n h ≫ (evalProdChains A B p q).f n

@[reassoc]
private lemma ιTensorObj_shuffleX (p q n : ℕ) (h : p + q = n) :
    ιTensorObj ((alternatingFaceMapComplex C).obj A) ((alternatingFaceMapComplex C).obj B)
        p q n h ≫ shuffleX A B n =
      shuffleChain (A _⦋p⦌ ⊗ B _⦋q⦌) p q n h ≫ (evalProdChains A B p q).f n :=
  ι_mapBifunctorDesc _ _ _ _

@[reassoc]
private lemma evalChains_tensorHom_evalChains_shuffleX (p q n : ℕ) :
    (evalChains.{0} A p ⊗ₘ evalChains.{0} B q).f n ≫ shuffleX A B n =
      (SSet.shuffle Δ[p] Δ[q] (A _⦋p⦌) (B _⦋q⦌)).f n ≫ (evalProdChains A B p q).f n := by
  refine mapBifunctor.hom_ext fun i j h ↦ tensorChainComplexX_hom_ext fun x y ↦ ?_
  -- the map classifying a simplex of `Δ[p]` is induced by the corresponding morphism to `⦋p⦌`
  have hx : SSet.yonedaEquiv.symm x = stdSimplex.map (stdSimplex.objEquiv x) := rfl
  have hy : SSet.yonedaEquiv.symm y = stdSimplex.map (stdSimplex.objEquiv y) := rfl
  rw [ι_tensorHom_f_assoc, tensorHom_comp_tensorHom_assoc, ιChainComplex_evalChains_f,
    ιChainComplex_evalChains_f, ιTensorObj_shuffleX,
    ιChainComplex_tensorHom_ιChainComplex_shuffle_f_assoc, hx, hy, ← HomologicalComplex.comp_f,
    chainComplexMap_evalProdChains, HomologicalComplex.comp_f,
    shuffleChain_chainComplexFunctor_map_app_f_assoc]

/-- **The shuffle map** of two simplicial objects, from the tensor product of their alternating face
map complexes to the alternating face map complex of their degreewise tensor product. On
`A _⦋p⦌ ⊗ B _⦋q⦌` it is the signed sum of the maps `A.map f.op ⊗ B.map g.op` over the
`(p, q)`-shuffles `(f, g)` (`CategoryTheory.SimplicialObject.ιTensorObj_shuffle_f`). It is a
morphism of chain complexes for the Koszul sign convention on the tensor product. -/
def shuffle :
    (alternatingFaceMapComplex C).obj A ⊗ (alternatingFaceMapComplex C).obj B ⟶
      (alternatingFaceMapComplex C).obj (A ⊗ B) where
  f := shuffleX A B
  comm' i j _ := evalChains_tensorHom_evalChains_f_hom_ext fun p q ↦ by
    rw [evalChains_tensorHom_evalChains_shuffleX_assoc, (evalProdChains A B p q).comm,
      (SSet.shuffle _ _ _ _).comm_assoc, ← evalChains_tensorHom_evalChains_shuffleX,
      (evalChains A p ⊗ₘ evalChains B q).comm_assoc]

/-- The shuffle map on `A _⦋p⦌ ⊗ B _⦋q⦌` is the shuffle chain of `Δ[p] × Δ[q]`, evaluated by sending
a simplex `(f, g)` to `A.map f.op ⊗ B.map g.op`. -/
@[reassoc]
lemma ιTensorObj_shuffle_f (p q n : ℕ) (h : p + q = n) :
    ιTensorObj ((alternatingFaceMapComplex C).obj A) ((alternatingFaceMapComplex C).obj B)
        p q n h ≫ (shuffle A B).f n =
      shuffleChain (A _⦋p⦌ ⊗ B _⦋q⦌) p q n h ≫ (evalProdChains A B p q).f n :=
  ιTensorObj_shuffleX A B p q n h

/-- The shuffle map of `A` and `B` restricts along `CategoryTheory.SimplicialObject.evalChains` to
the shuffle map of the simplicial sets `Δ[p]` and `Δ[q]`. -/
@[reassoc]
lemma evalChains_tensorHom_evalChains_shuffle (p q : ℕ) :
    (evalChains.{0} A p ⊗ₘ evalChains.{0} B q) ≫ shuffle A B =
      SSet.shuffle Δ[p] Δ[q] (A _⦋p⦌) (B _⦋q⦌) ≫ evalProdChains A B p q := by
  ext n : 1
  exact evalChains_tensorHom_evalChains_shuffleX A B p q n

variable {A B} in
/-- The shuffle map is natural in both simplicial objects. -/
@[reassoc]
lemma shuffle_naturality {A' B' : SimplicialObject C} (f : A ⟶ A') (g : B ⟶ B') :
    ((alternatingFaceMapComplex C).map f ⊗ₘ (alternatingFaceMapComplex C).map g) ≫
        shuffle A' B' =
      shuffle A B ≫ (alternatingFaceMapComplex C).map (f ⊗ₘ g) := by
  ext n : 1
  refine evalChains_tensorHom_evalChains_f_hom_ext fun p q ↦ ?_
  simp only [← HomologicalComplex.comp_f]
  rw [evalChains_tensorHom_evalChains_shuffle_assoc, evalProdChains_naturality,
    tensorHom_comp_tensorHom_assoc, evalChains_naturality, evalChains_naturality,
    ← tensorHom_comp_tensorHom_assoc, evalChains_tensorHom_evalChains_shuffle,
    shuffle_coefficient_naturality_assoc]

/-- The shuffle product with a chain of degree zero on the left: in bidegree `(0, q)` the shuffle
map applies the iterated degeneracy `A _⦋0⦌ ⟶ A _⦋q⦌` to the first factor. The morphism
`f : ⦋q⦌ ⟶ ⦋0⦌` is unique. -/
@[reassoc]
lemma ιTensorObj_shuffle_f_zero_left {q : ℕ} (f : ⦋q⦌ ⟶ ⦋0⦌) :
    ιTensorObj ((alternatingFaceMapComplex C).obj A) ((alternatingFaceMapComplex C).obj B)
        0 q q (zero_add q) ≫ (shuffle A B).f q = A.map f.op ▷ B _⦋q⦌ := by
  have h := ιChainComplex_lift_map_evalProdChains_f A B f (𝟙 ⦋q⦌)
  rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id, tensorHom_id] at h
  rw [ιTensorObj_shuffle_f, shuffleChain_zero_left _ q _ (stdSimplex.map f), h]

/-- The shuffle product with a chain of degree zero on the right: in bidegree `(p, 0)` the shuffle
map applies the iterated degeneracy `B _⦋0⦌ ⟶ B _⦋p⦌` to the second factor. The morphism
`f : ⦋p⦌ ⟶ ⦋0⦌` is unique. -/
@[reassoc]
lemma ιTensorObj_shuffle_f_zero_right {p : ℕ} (f : ⦋p⦌ ⟶ ⦋0⦌) :
    ιTensorObj ((alternatingFaceMapComplex C).obj A) ((alternatingFaceMapComplex C).obj B)
        p 0 p (add_zero p) ≫ (shuffle A B).f p = A _⦋p⦌ ◁ B.map f.op := by
  have h := ιChainComplex_lift_map_evalProdChains_f A B (𝟙 ⦋p⦌) f
  rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id, id_tensorHom] at h
  rw [ιTensorObj_shuffle_f, shuffleChain_zero_right _ p _ (stdSimplex.map f), h]

/-- In bidegree `(0, 0)` the shuffle map is the identity of `A _⦋0⦌ ⊗ B _⦋0⦌`. -/
@[reassoc (attr := simp)]
lemma ιTensorObj_shuffle_f_zero :
    ιTensorObj ((alternatingFaceMapComplex C).obj A) ((alternatingFaceMapComplex C).obj B)
        0 0 0 rfl ≫ (shuffle A B).f 0 = 𝟙 (A _⦋0⦌ ⊗ B _⦋0⦌) := by
  rw [ιTensorObj_shuffle_f_zero_left A B (𝟙 ⦋0⦌), op_id, CategoryTheory.Functor.map_id,
    id_whiskerRight]

/-- The `n`-simplex `stdSimplex.objMk₁ i` of `Δ[1]` is the morphism `SimplexCategory.toMk₁ i`. -/
private lemma stdSimplex_objEquiv_objMk₁ {n : ℕ} (i : Fin (n + 2)) :
    stdSimplex.objEquiv (stdSimplex.objMk₁.{0} i) = SimplexCategory.toMk₁ i :=
  -- both are defined by the monotone map `j ↦ if j.castSucc < i then 0 else 1`
  rfl

/-- The shuffle product with a chain of degree one on the right: in bidegree `(p, 1)` the shuffle
map is the signed sum over `r ≤ p` of the degeneracy `s_r` of `A`, tensored with the operator of `B`
given by the morphism `⦋p + 1⦌ ⟶ ⦋1⦌` whose value is `0` on `0, …, r` and `1` on
`r + 1, …, p + 1`. -/
@[reassoc]
lemma ιTensorObj_shuffle_f_one_right (p : ℕ) :
    ιTensorObj ((alternatingFaceMapComplex C).obj A) ((alternatingFaceMapComplex C).obj B)
        p 1 (p + 1) rfl ≫ (shuffle A B).f (p + 1) =
      (∑ r : Fin (p + 1), (-1 : ℤ) ^ (p + (r : ℕ)) •
        (A.σ r ⊗ₘ B.map (SimplexCategory.toMk₁ r.succ.castSucc).op) :
          A _⦋p⦌ ⊗ B _⦋1⦌ ⟶ A _⦋p + 1⦌ ⊗ B _⦋p + 1⦌) := by
  rw [ιTensorObj_shuffle_f, shuffleChain_right_interval, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Preadditive.zsmul_comp, ιChainComplex_evalProdChains_f,
    prodStdSimplex₁.nonDegenerateEquiv_fst, prodStdSimplex₁.nonDegenerateEquiv_snd,
    Equiv.apply_symm_apply, stdSimplex_objEquiv_objMk₁, Fin.succ_castSucc, SimplicialObject.σ_def]

/-- In bidegree `(1, 1)` the shuffle map is `s₁ ⊗ s₀ - s₀ ⊗ s₁`. -/
@[reassoc]
lemma ιTensorObj_shuffle_f_one_one :
    ιTensorObj ((alternatingFaceMapComplex C).obj A) ((alternatingFaceMapComplex C).obj B)
        1 1 2 rfl ≫ (shuffle A B).f 2 =
      ((A.σ 1 ⊗ₘ B.σ 0) - (A.σ 0 ⊗ₘ B.σ 1) : A _⦋1⦌ ⊗ B _⦋1⦌ ⟶ A _⦋2⦌ ⊗ B _⦋2⦌) := by
  have h (i : Fin 2) : SimplexCategory.toMk₁ (i.rev.succ.castSucc) = SimplexCategory.σ i := by
    ext j; fin_cases i <;> fin_cases j <;> rfl
  rw [ιTensorObj_shuffle_f_one_right, Fin.sum_univ_two, sub_eq_neg_add]
  simpa [SimplicialObject.σ] using congrArg₂
    (fun f g ↦ -(A.σ 0 ⊗ₘ B.map f.op) + (A.σ 1 ⊗ₘ B.map g.op)) (h 1) (h 0)

section Braiding

variable [BraidedCategory C]

/-- **The shuffle map is graded commutative**: the Koszul braiding `x ⊗ y ↦ (-1)^(p * q) y ⊗ x`
followed by the shuffle map of `B` and `A` is the shuffle map of `A` and `B` followed by the
degreewise braiding. This is an equality of chain maps, not only a chain homotopy. -/
@[reassoc]
lemma tensorBraiding_hom_comp_shuffle :
    (tensorBraiding ((alternatingFaceMapComplex C).obj A)
        ((alternatingFaceMapComplex C).obj B)).hom ≫ shuffle B A =
      shuffle A B ≫ (alternatingFaceMapComplex C).map (β_ A B).hom := by
  ext n : 1
  refine mapBifunctor.hom_ext fun p q h ↦ ?_
  have hβ := congrArg (·.f n) (chainComplexMap_braiding_evalProdChains A B p q)
  have hs := shuffleChain_chainComplexMap_braiding (A _⦋p⦌ ⊗ B _⦋q⦌) p q n h
  simp only [HomologicalComplex.comp_f] at hβ ⊢
  rw [ιTensorObj_tensorBraiding_hom_f_assoc, ιTensorObj_shuffle_f_assoc, ← hβ, reassoc_of% hs]
  simp only [Units.smul_def, ComplexShape.val_σ_down_ℕ, Preadditive.zsmul_comp, Category.assoc]
  rw [ιTensorObj_shuffle_f, shuffleChain_chainComplexFunctor_map_app_f_assoc]
  -- the terms of the alternating face map complexes are those of `A` and `B` by definition
  rfl

end Braiding

end CategoryTheory.SimplicialObject
