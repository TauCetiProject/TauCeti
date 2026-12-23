/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import TauCeti.Algebra.Homology.Embedding.MapExtend
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# Cubical chains with coefficients in a module

Let `R` be a commutative ring and `N` an `R`-module. The normalized cubical chains of a space `X`
with coefficients in `N` are the termwise tensor product `C_*(X; R) ⊗[R] N` of the normalized
cubical chain complex with `N`. This file compares them with the simplicial singular chains of `X`
with coefficients in `N`: the comparison map `TauCeti.cubicalToSingular` from normalized cubical to
simplicial singular chains over `R`, tensored with `N` and followed by the identification
`C_*(X; R) ⊗[R] N ≅ C_*(X; N)` of
`CategoryTheory.Functor.singularChainComplexFunctorObjCompMapIso`, is a natural map
`TauCeti.cubicalTensorToSingular`. It is a chain homotopy equivalence on every space, because
`TauCeti.cubicalToSingular` is one and additive functors preserve these.

## Main definitions

* `TauCeti.cubicalTensorToSingular R N`: the natural chain map `C_*(X; R) ⊗[R] N ⟶ C_*(X; N)` from
  normalized cubical to simplicial singular chains.
* `TauCeti.cubicalTensorSingularHomotopyEquiv R N X`: on a space `X` it is a chain homotopy
  equivalence.
* `TauCeti.cubicalTensorToSingularExtend R N X`: the same map on a space `X`, for the chain
  complexes reindexed as cochain complexes in nonpositive degrees.

## Main results

* `TauCeti.quasiIso_cubicalTensorToSingular_app`, `TauCeti.quasiIso_cubicalTensorToSingularExtend`:
  both are quasi-isomorphisms on every space.
* `TauCeti.cubicalTensorToSingular_naturality`: the comparison is natural in the module `N`.
* `TauCeti.cubicalTensorToSingularExtend_naturality`,
  `TauCeti.cubicalTensorToSingularExtend_naturality_coefficient`: the reindexed comparison is
  natural in the space and in the module `N`.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapters V and VII.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

universe u

namespace TauCeti

/-- Tensoring complexes of modules with a module is a bifunctor: a chain map `φ : K ⟶ L`, tensored
with a module, commutes with a linear map `ψ : N ⟶ N'` on the other factor. -/
@[reassoc]
theorem map_tensorRight_mapHomologicalComplex_comp_whisker {R : Type u} [CommRing R] {ι : Type*}
    {c : ComplexShape ι} {N N' : ModuleCat.{u} R} (ψ : N ⟶ N')
    {K L : HomologicalComplex (ModuleCat.{u} R) c} (φ : K ⟶ L) :
    ((tensorRight N).mapHomologicalComplex c).map φ ≫
        (NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).flip.map ψ) c).app L =
      (NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).flip.map ψ) c).app K ≫
        ((tensorRight N').mapHomologicalComplex c).map φ :=
  (NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).flip.map ψ) c).naturality φ

variable (R : Type u) [CommRing R] (N : ModuleCat.{u} R)

/-- **The comparison of cubical and simplicial chains with coefficients in a module**: the natural
chain map from the normalized cubical chains over `R`, tensored with `N`, to the simplicial singular
chains with coefficients in `N`. It is `TauCeti.cubicalToSingular` tensored with `N`, followed by
the identification of the singular chains over `R`, tensored with `N`, with the singular chains with
coefficients in `N`. -/
def cubicalTensorToSingular :
    normalizedCubicalChainComplex.{u} R ⋙ (tensorRight N).mapHomologicalComplex (.down ℕ) ⟶
      (singularChainComplexFunctor (ModuleCat.{u} R)).obj N :=
  Functor.whiskerRight (cubicalToSingular R) _ ≫
    ((tensorRight N).singularChainComplexFunctorObjCompMapIso (𝟙_ (ModuleCat.{u} R))).hom ≫
      (singularChainComplexFunctor (ModuleCat.{u} R)).map (λ_ N).hom

/-- `TauCeti.cubicalTensorToSingular` on a space `X`. -/
theorem cubicalTensorToSingular_app (X : TopCat.{u}) :
    (cubicalTensorToSingular R N).app X =
      ((tensorRight N).mapHomologicalComplex (.down ℕ)).map ((cubicalToSingular R).app X) ≫
        ((tensorRight N).singularChainComplexFunctorObjCompMapIso
            (𝟙_ (ModuleCat.{u} R))).hom.app X ≫
          ((singularChainComplexFunctor (ModuleCat.{u} R)).map (λ_ N).hom).app X :=
  (rfl)

/-- **Cubical and simplicial chains with coefficients in a module are chain homotopy equivalent** on
every space, through the comparison map `TauCeti.cubicalTensorToSingular`. -/
def cubicalTensorSingularHomotopyEquiv (X : TopCat.{u}) :
    HomotopyEquiv
      (((tensorRight N).mapHomologicalComplex (.down ℕ)).obj
        ((normalizedCubicalChainComplex.{u} R).obj X))
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj N).obj X) :=
  ((tensorRight N).mapHomotopyEquiv (cubicalSingularHomotopyEquiv R X).symm).trans
    (.ofIso (((tensorRight N).singularChainComplexFunctorObjCompMapIso
      (𝟙_ (ModuleCat.{u} R))).app X ≪≫
        ((singularChainComplexFunctor (ModuleCat.{u} R)).mapIso (λ_ N)).app X))

/-- The homotopy equivalence `TauCeti.cubicalTensorSingularHomotopyEquiv` is the comparison map. -/
@[simp]
theorem cubicalTensorSingularHomotopyEquiv_hom (X : TopCat.{u}) :
    (cubicalTensorSingularHomotopyEquiv R N X).hom = (cubicalTensorToSingular R N).app X := by
  rw [cubicalTensorToSingular_app, ← cubicalSingularHomotopyEquiv_inv]
  rfl

/-- The comparison map `TauCeti.cubicalTensorToSingular` is a quasi-isomorphism on every space. -/
instance quasiIso_cubicalTensorToSingular_app (X : TopCat.{u}) :
    QuasiIso ((cubicalTensorToSingular R N).app X) := by
  rw [← cubicalTensorSingularHomotopyEquiv_hom]
  exact (cubicalTensorSingularHomotopyEquiv R N X).quasiIso_hom

variable {R N} {N' : ModuleCat.{u} R}

/-- On the singular chains over `R`, tensored with a module, the identification with the singular
chains with coefficients in the module is natural in the module. -/
private theorem singularTensorIso_naturality (ψ : N ⟶ N') (X : TopCat.{u}) :
    ((tensorRight N).singularChainComplexFunctorObjCompMapIso (𝟙_ (ModuleCat.{u} R))).hom.app X ≫
        ((singularChainComplexFunctor (ModuleCat.{u} R)).map ((λ_ N).hom ≫ ψ)).app X =
      (NatTrans.mapHomologicalComplex ((curriedTensor _).flip.map ψ) (.down ℕ)).app
          (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (𝟙_ _)).obj X) ≫
        ((tensorRight N').singularChainComplexFunctorObjCompMapIso
          (𝟙_ (ModuleCat.{u} R))).hom.app X ≫
          ((singularChainComplexFunctor (ModuleCat.{u} R)).map (λ_ N').hom).app X := by
  -- On a space, the identification is Mathlib's comparison for the singular simplicial set.
  have e (N₀ : ModuleCat.{u} R) := (Iso.inv_eq_inv
    (((tensorRight N₀).singularChainComplexFunctorObjCompMapIso (𝟙_ (ModuleCat.{u} R))).app X)
    ((SSet.chainComplexFunctorObjCompMapIso (tensorRight N₀) (𝟙_ (ModuleCat.{u} R))).app
      (TopCat.toSSet.obj X))).1
        (Functor.singularChainComplexFunctorObjCompMapIso_inv_app (tensorRight N₀) _ X)
  simp only [Iso.app_hom] at e
  rw [e, e]
  refine HomologicalComplex.hom_ext _ _ fun n ↦ (Limits.isColimitOfPreserves (tensorRight N)
    ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (𝟙_ (ModuleCat.{u} R)) n)).hom_ext
      fun ⟨σ⟩ ↦ ?_
  -- On the summand of a singular simplex `σ`, both sides are `y ↦ σ ⊗ ψ y`.
  have h (N₀ : ModuleCat.{u} R) {Z : ModuleCat.{u} R} (g : _ ⟶ Z) :=
    (TopCat.toSSet.obj X).map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f_assoc
      (tensorRight N₀) (R := 𝟙_ (ModuleCat.{u} R)) (n := n) σ g
  refine (h N _).trans ((SSet.ιChainComplex_chainComplexFunctor_map_app_f _ σ).trans ?_)
  refine Eq.trans ?_ (whisker_exchange_assoc
    ((TopCat.toSSet.obj X).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R)) σ) ψ _)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) ((h N' _).trans
    (SSet.ιChainComplex_chainComplexFunctor_map_app_f _ σ)).symm)
  exact (congrArg (· ≫ _) (leftUnitor_naturality ψ).symm).trans (Category.assoc _ _ _)

/-- **Naturality in the module.** The comparison map `TauCeti.cubicalTensorToSingular` commutes with
the maps of chains induced by a linear map `ψ : N ⟶ N'`. -/
@[reassoc]
theorem cubicalTensorToSingular_naturality (ψ : N ⟶ N') (X : TopCat.{u}) :
    (cubicalTensorToSingular R N).app X ≫
        ((singularChainComplexFunctor (ModuleCat.{u} R)).map ψ).app X =
      (NatTrans.mapHomologicalComplex ((curriedTensor _).flip.map ψ) (.down ℕ)).app
          ((normalizedCubicalChainComplex R).obj X) ≫
        (cubicalTensorToSingular R N').app X := by
  have h := map_tensorRight_mapHomologicalComplex_comp_whisker ψ ((cubicalToSingular R).app X)
  rw [cubicalTensorToSingular_app, cubicalTensorToSingular_app, Category.assoc, Category.assoc,
    ← NatTrans.comp_app, ← Functor.map_comp, singularTensorIso_naturality]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))

/-! ### Reindexing as cochain complexes -/

variable (R N)

/-- The comparison map `TauCeti.cubicalTensorToSingular` on a space `X`, for the chain complexes
reindexed as cochain complexes in nonpositive degrees along `n ↦ -n`: the tensor product with `N` of
the reindexed normalized cubical chains is the reindexed tensor product
(`HomologicalComplex.mapExtendIso`), which maps to the reindexed singular chains with coefficients
in `N`. -/
def cubicalTensorToSingularExtend (X : TopCat.{u}) :
    ((tensorRight N).mapHomologicalComplex (.up ℤ)).obj
        (((normalizedCubicalChainComplex R).obj X).extend ComplexShape.embeddingDownNat) ⟶
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj N).obj X).extend
        ComplexShape.embeddingDownNat :=
  (HomologicalComplex.mapExtendIso (tensorRight N) _ _).hom ≫
    HomologicalComplex.extendMap ((cubicalTensorToSingular R N).app X) _

/-- `TauCeti.cubicalTensorToSingularExtend` is the reindexing of the comparison map
`TauCeti.cubicalTensorToSingular`. -/
theorem cubicalTensorToSingularExtend_def (X : TopCat.{u}) :
    cubicalTensorToSingularExtend R N X =
      (HomologicalComplex.mapExtendIso (tensorRight N) _ _).hom ≫
        HomologicalComplex.extendMap ((cubicalTensorToSingular R N).app X) _ :=
  (rfl)

/-- The reindexed comparison map is a quasi-isomorphism on every space. -/
instance quasiIso_cubicalTensorToSingularExtend (X : TopCat.{u}) :
    QuasiIso (cubicalTensorToSingularExtend R N X) := by
  rw [cubicalTensorToSingularExtend_def]
  infer_instance

variable {R}

/-- The reindexed comparison map is natural in the space. -/
@[reassoc]
theorem cubicalTensorToSingularExtend_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) :
    ((tensorRight N).mapHomologicalComplex (.up ℤ)).map
          (HomologicalComplex.extendMap ((normalizedCubicalChainComplex R).map f) _) ≫
        cubicalTensorToSingularExtend R N Y =
      cubicalTensorToSingularExtend R N X ≫
        HomologicalComplex.extendMap
          (((singularChainComplexFunctor (ModuleCat.{u} R)).obj N).map f) _ := by
  rw [cubicalTensorToSingularExtend_def, cubicalTensorToSingularExtend_def,
    HomologicalComplex.mapExtendIso_hom_naturality_assoc, Category.assoc,
    ← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp]
  exact congrArg (fun g ↦ _ ≫ HomologicalComplex.extendMap g _)
    ((cubicalTensorToSingular R N).naturality f)

variable {N}

/-- The reindexed comparison map is natural in the module. -/
@[reassoc]
theorem cubicalTensorToSingularExtend_naturality_coefficient (ψ : N ⟶ N') (X : TopCat.{u}) :
    cubicalTensorToSingularExtend R N X ≫
        HomologicalComplex.extendMap (((singularChainComplexFunctor (ModuleCat.{u} R)).map ψ).app X)
          _ =
      (NatTrans.mapHomologicalComplex ((curriedTensor _).flip.map ψ) (.up ℤ)).app _ ≫
        cubicalTensorToSingularExtend R N' X := by
  rw [cubicalTensorToSingularExtend_def, cubicalTensorToSingularExtend_def, Category.assoc,
    ← HomologicalComplex.extendMap_comp, cubicalTensorToSingular_naturality,
    HomologicalComplex.extendMap_comp,
    ← HomologicalComplex.mapExtendIso_hom_natTrans_assoc]

end TauCeti
