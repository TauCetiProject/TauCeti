/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Maps from simplicial chains to a simplicial object

Let `K` be a simplicial set, `A` a simplicial object of a category `C` with coproducts, and `R` an
object of `C`. The simplicial chains of `K` with coefficients in `R` form the simplicial object
`⦋n⦌ ↦ ∐_{K _⦋n⦌} R`, and a morphism from it to `A` is a family of morphisms `φ x : R ⟶ A _⦋n⦌`,
one for each simplex `x` of `K`, compatible with the simplicial operators
(`SSet.simplicialChainsDesc`).

For `K = Δ[p]` and `R = A _⦋p⦌` there is a tautological such family, which sends a simplex of
`Δ[p]`, that is a morphism `f : ⦋n⦌ ⟶ ⦋p⦌`, to `A.map f.op`. The resulting chain map
`CategoryTheory.SimplicialObject.evalChains A p` from `C(Δ[p]; A _⦋p⦌)` to the alternating face map
complex of `A` is the identity on the summand of the top simplex. These maps carry natural
constructions on the chains of standard simplices over to arbitrary simplicial objects.

## Main definitions

* `SSet.simplicialChainsDesc`: the morphism of simplicial objects given by a compatible family.
* `SSet.chainComplexDesc`: the chain map that it induces.
* `CategoryTheory.SimplicialObject.evalChains`: the chain map
  `C(Δ[p]; A _⦋p⦌) ⟶ (alternatingFaceMapComplex C).obj A`.

## Main results

* `CategoryTheory.SimplicialObject.chainComplexMap_evalChains`: a simplicial operator may be applied
  either to the standard simplex or to the coefficients.
* `CategoryTheory.SimplicialObject.evalChains_naturality`: naturality in `A`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicTopology

open scoped Simplicial

universe w v u

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] {K : SSet.{w}} {R : C}
  {A : SimplicialObject C}

/-- The morphism from the simplicial chains of `K` with coefficients in `R` to a simplicial object
`A` given by a family of morphisms `φ x : R ⟶ A.obj m`, one for each simplex `x` of `K`, compatible
with the simplicial operators. -/
def simplicialChainsDesc (φ : ∀ ⦃m : SimplexCategoryᵒᵖ⦄, K.obj m → (R ⟶ A.obj m))
    (hφ : ∀ ⦃m m' : SimplexCategoryᵒᵖ⦄ (f : m ⟶ m') (x : K.obj m),
      φ (K.map f x) = φ x ≫ A.map f) :
    ((SimplicialObject.whiskering _ _).obj (sigmaConst.obj R)).obj K ⟶ A where
  app _ := Sigma.desc fun x ↦ φ x
  naturality m m' f := Sigma.hom_ext _ _ fun x ↦ by
    -- The functor is `sigmaConst` after `K` only up to unfolding `sigmaConst`, so the coproduct
    -- lemmas are applied through `Eq.trans` rather than by rewriting.
    refine ((Sigma.ι_comp_map'_assoc (f := fun _ : K.obj m' ↦ R) (g := fun _ : K.obj m ↦ R) _
      (fun _ ↦ 𝟙 _) x _).trans ((Category.id_comp _).trans
        (Sigma.ι_comp_desc (fun y : K.obj m' ↦ φ y) _))).trans
          (Eq.trans ?_ (Sigma.ι_comp_desc_assoc (fun y : K.obj m ↦ φ y) x _).symm)
    exact hφ f x

/-- `SSet.simplicialChainsDesc φ` is `φ x` on the summand of a simplex `x`. -/
@[reassoc (attr := simp)]
lemma ι_simplicialChainsDesc_app (φ : ∀ ⦃m : SimplexCategoryᵒᵖ⦄, K.obj m → (R ⟶ A.obj m))
    (hφ : ∀ ⦃m m' : SimplexCategoryᵒᵖ⦄ (f : m ⟶ m') (x : K.obj m),
      φ (K.map f x) = φ x ≫ A.map f) {m : SimplexCategoryᵒᵖ} (x : K.obj m) :
    Sigma.ι (fun _ : K.obj m ↦ R) x ≫ (simplicialChainsDesc φ hφ).app m = φ x :=
  Sigma.ι_comp_desc _ _

variable [Preadditive C]

/-- The chain map from the simplicial chains of `K` with coefficients in `R` to the alternating face
map complex of `A` given by a family of morphisms `φ x : R ⟶ A.obj m`, one for each simplex `x` of
`K`, compatible with the simplicial operators. -/
def chainComplexDesc (φ : ∀ ⦃m : SimplexCategoryᵒᵖ⦄, K.obj m → (R ⟶ A.obj m))
    (hφ : ∀ ⦃m m' : SimplexCategoryᵒᵖ⦄ (f : m ⟶ m') (x : K.obj m),
      φ (K.map f x) = φ x ≫ A.map f) :
    K.chainComplex R ⟶ (alternatingFaceMapComplex C).obj A :=
  (alternatingFaceMapComplex C).map (simplicialChainsDesc φ hφ)

/-- `SSet.chainComplexDesc φ` is `φ x` on the summand of a simplex `x`. -/
@[reassoc (attr := simp)]
lemma ιChainComplex_chainComplexDesc_f (φ : ∀ ⦃m : SimplexCategoryᵒᵖ⦄, K.obj m → (R ⟶ A.obj m))
    (hφ : ∀ ⦃m m' : SimplexCategoryᵒᵖ⦄ (f : m ⟶ m') (x : K.obj m),
      φ (K.map f x) = φ x ≫ A.map f) {n : ℕ} (x : K _⦋n⦌) :
    K.ιChainComplex x ≫ (chainComplexDesc φ hφ).f n = φ x :=
  ι_simplicialChainsDesc_app φ hφ x

end SSet

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  (A : SimplicialObject C)

/-- The chain map `C(Δ[p]; A _⦋p⦌) ⟶ (alternatingFaceMapComplex C).obj A` which on the summand of a
simplex of `Δ[p]`, that is a morphism `f : ⦋n⦌ ⟶ ⦋p⦌`, is the simplicial operator `A.map f.op`. -/
def evalChains (p : ℕ) :
    (Δ[p] : SSet.{w}).chainComplex (A _⦋p⦌) ⟶ (alternatingFaceMapComplex C).obj A :=
  SSet.chainComplexDesc (fun _ x ↦ A.map (SSet.stdSimplex.objEquiv x).op) fun _ _ f x ↦ by
    rw [SSet.stdSimplex.map_apply, Equiv.apply_symm_apply, op_comp, Quiver.Hom.op_unop,
      Functor.map_comp]

variable {A} in
/-- `CategoryTheory.SimplicialObject.evalChains A p` on the summand of a simplex of `Δ[p]`. -/
@[reassoc (attr := simp)]
lemma ιChainComplex_evalChains_f {p n : ℕ} (x : (Δ[p] : SSet.{w}) _⦋n⦌) :
    (Δ[p] : SSet.{w}).ιChainComplex x ≫ (evalChains A p).f n =
      A.map (SSet.stdSimplex.objEquiv x).op :=
  SSet.ιChainComplex_chainComplexDesc_f _ _ x

/-- Applying a simplicial operator to the standard simplex or to the coefficients gives the same map
from the chains of a standard simplex to the alternating face map complex of `A`. -/
@[reassoc]
lemma chainComplexMap_evalChains {p q : ℕ} (g : ⦋p⦌ ⟶ ⦋q⦌) :
    SSet.chainComplexMap (SSet.stdSimplex.{w}.map g) (A _⦋q⦌) ≫ evalChains A q =
      ((SSet.chainComplexFunctor C).map (A.map g.op)).app _ ≫ evalChains A p := by
  ext n x
  obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective x
  have hf : (SSet.stdSimplex.{w}.map g).app (op ⦋n⦌) (SSet.stdSimplex.objEquiv.symm f) =
      SSet.stdSimplex.objEquiv.symm (f ≫ g) := (SSet.stdSimplex.objEquiv_symm_comp f g).symm
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc, hf,
    SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc, ιChainComplex_evalChains_f,
    ιChainComplex_evalChains_f, Equiv.apply_symm_apply, Equiv.apply_symm_apply, op_comp,
    Functor.map_comp]

variable {A} in
/-- The maps `CategoryTheory.SimplicialObject.evalChains` are natural in the simplicial object. -/
@[reassoc]
lemma evalChains_naturality {A' : SimplicialObject C} (f : A ⟶ A') (p : ℕ) :
    evalChains.{w} A p ≫ (alternatingFaceMapComplex C).map f =
      ((SSet.chainComplexFunctor C).map (f.app (op ⦋p⦌))).app _ ≫ evalChains A' p := by
  ext n x
  simp only [HomologicalComplex.comp_f, SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc,
    ιChainComplex_evalChains_f, ιChainComplex_evalChains_f_assoc,
    alternatingFaceMapComplex_map_f, NatTrans.naturality]

end CategoryTheory.SimplicialObject
