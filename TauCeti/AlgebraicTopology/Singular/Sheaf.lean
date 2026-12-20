/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.Topology.Sheaves.Sheaf
public import TauCeti.Algebra.Homology.Functor.AsFunctor
public import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Chains
import TauCeti.Algebra.Homology.Adjunction

/-!
# Relative singular chain presheaf and its sheafification

The relative chains of the pair consisting of a space and the complement of an open set
form a presheaf of chain complexes. Its degreewise sheafification is the local relative
chain complex of sheaves, a model used in Borel–Moore homology.

## References

* Baumann, Kamnitzer and Knutson, *The Mirković–Vilonen basis and Duistermaat–Heckman measures*,
  §5.1.
* Adapted from [HodgeConjecture, Chain.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/Chain.lean).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u v w

namespace TopCat

variable (X : TopCat.{u})

variable {C : Type v} [Category.{w} C] [HasCoproducts.{u} C]

section Preadditive

variable [Preadditive C] (R : C)

/-- The complex of presheaves assigning to an open set the relative singular chains of its
complement in the ambient space. -/
def singularChainPresheafComplex : ChainComplex (X.Presheaf C) ℕ :=
  (TauCeti.complPairDiagram (K := fun U : (Opens X)ᵒᵖ ↦ (U.unop : Set X))
    (fun _ _ f ↦ f.unop.le) ⋙ (TopPair.singularChainComplexFunctor C).obj R).asHomologicalComplex

/-- Sections in degree `n` are the relative singular chains in that degree. -/
@[simp] lemma singularChainPresheafComplex_X_obj (U : (Opens X)ᵒᵖ) (n : ℕ) :
    ((X.singularChainPresheafComplex R).X n).obj U =
      ((TopPair.ofSubset (X := X) (U.unop : Set X)ᶜ).singularChainComplex R).X n := by
  rw [singularChainPresheafComplex, Functor.asHomologicalComplex_X_obj, Functor.comp_obj,
    TopPair.singularChainComplexFunctor_obj_obj]
  rfl

/-- Restriction of relative chains is induced by the map of complement pairs. -/
@[simp] lemma singularChainPresheafComplex_X_map {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (n : ℕ) :
    ((X.singularChainPresheafComplex R).X n).map i =
      eqToHom (X.singularChainPresheafComplex_X_obj R U n) ≫
        (TopPair.singularChainComplexMap
          (TopPair.ofSubsetMap (𝟙 X) (fun _ hx ↦ Set.compl_subset_compl.mpr i.unop.le hx)) R).f n ≫
        eqToHom (X.singularChainPresheafComplex_X_obj R V n).symm := by
  simp only [singularChainPresheafComplex, Functor.asHomologicalComplex_X_map, Functor.comp_map,
    TopPair.singularChainComplexFunctor_obj_map, HomologicalComplex.comp_f,
    HomologicalComplex.eqToHom_f]
  rfl

/-- The differential over an open set is the relative singular boundary. -/
@[simp] lemma singularChainPresheafComplex_d_app (U : (Opens X)ᵒᵖ) (i j : ℕ) :
    ((X.singularChainPresheafComplex R).d i j).app U =
      eqToHom (X.singularChainPresheafComplex_X_obj R U i) ≫
        ((TopPair.ofSubset (X := X) (U.unop : Set X)ᶜ).singularChainComplex R).d i j ≫
        eqToHom (X.singularChainPresheafComplex_X_obj R U j).symm := by
  apply (conj_eqToHom_iff_heq _ _ (X.singularChainPresheafComplex_X_obj R U i)
    (X.singularChainPresheafComplex_X_obj R U j)).2
  rw [singularChainPresheafComplex, Functor.asHomologicalComplex_d_app]
  have hd {K L : ChainComplex C ℕ} (h : K = L) : HEq (K.d i j) (L.d i j) := by
    subst L
    rfl
  exact hd (TopPair.singularChainComplexFunctor_obj_obj _ R)

end Preadditive

section Sheafification

variable [Preadditive C] [HasWeakSheafify (Opens.grothendieckTopology X) C] (R : C)

/-- The degreewise sheafification of the relative singular chain presheaf complex. -/
def singularChainSheafComplex : ChainComplex (X.Sheaf C) ℕ :=
  ((presheafToSheaf (Opens.grothendieckTopology X) C).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (X.singularChainPresheafComplex R)

/-- Its degree-`n` term is the sheafification of the corresponding presheaf. -/
@[simp] lemma singularChainSheafComplex_X (n : ℕ) :
    (X.singularChainSheafComplex R).X n =
      (presheafToSheaf (Opens.grothendieckTopology X) C).obj
        ((X.singularChainPresheafComplex R).X n) := (rfl)

/-- Its boundary is the sheafification of the presheaf boundary. -/
@[simp] lemma singularChainSheafComplex_d (i j : ℕ) :
    (X.singularChainSheafComplex R).d i j =
      eqToHom (X.singularChainSheafComplex_X R i) ≫
        (presheafToSheaf (Opens.grothendieckTopology X) C).map
          ((X.singularChainPresheafComplex R).d i j) ≫
        eqToHom (X.singularChainSheafComplex_X R j).symm := by
  apply (conj_eqToHom_iff_heq _ _ (X.singularChainSheafComplex_X R i)
    (X.singularChainSheafComplex_X R j)).2
  rw [singularChainSheafComplex, Functor.mapHomologicalComplex_obj_d]

/-- The canonical chain map from relative singular chains to their degreewise sheafification. -/
def singularChainSheafificationUnit :
    X.singularChainPresheafComplex R ⟶
      ((sheafToPresheaf (Opens.grothendieckTopology X) C).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (X.singularChainSheafComplex R) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X) C).mapHomologicalComplex
    (ComplexShape.down ℕ)).unit.app _

/-- The component in each degree is the sheafification unit on that presheaf. -/
@[simp] lemma singularChainSheafificationUnit_f (n : ℕ) :
    (X.singularChainSheafificationUnit R).f n =
      toSheafify (Opens.grothendieckTopology X) ((X.singularChainPresheafComplex R).X n) ≫
        eqToHom (by
          rw [Functor.mapHomologicalComplex_obj_X, singularChainSheafComplex_X]
          rfl) := by
  rw [singularChainSheafificationUnit, Adjunction.mapHomologicalComplex_unit_app_f]
  exact (Category.comp_id
    (toSheafify (Opens.grothendieckTopology X) ((X.singularChainPresheafComplex R).X n))).symm

/-- The lifted sheafification adjunction identifies chain maps out of the relative singular chain
sheaf complex with chain maps from the presheaf complex to the underlying complex of presheaves. -/
def singularChainSheafificationHomEquiv (K : ChainComplex (X.Sheaf C) ℕ) :
    (X.singularChainSheafComplex R ⟶ K) ≃
      (X.singularChainPresheafComplex R ⟶
        ((sheafToPresheaf (Opens.grothendieckTopology X) C).mapHomologicalComplex
          (ComplexShape.down ℕ)).obj K) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X) C).mapHomologicalComplex
    (ComplexShape.down ℕ)).homEquiv _ K

/-- The forward equivalence is composition with the sheafification unit, so applying its inverse
gives the unique factorization through the sheaf complex. -/
@[simp] lemma singularChainSheafificationHomEquiv_apply
    {K : ChainComplex (X.Sheaf C) ℕ} (f : X.singularChainSheafComplex R ⟶ K) :
    X.singularChainSheafificationHomEquiv R K f =
      X.singularChainSheafificationUnit R ≫
        ((sheafToPresheaf (Opens.grothendieckTopology X) C).mapHomologicalComplex
          (ComplexShape.down ℕ)).map f := by
  unfold singularChainSheafificationHomEquiv singularChainSheafificationUnit
  exact ((sheafificationAdjunction (Opens.grothendieckTopology X) C).mapHomologicalComplex
    (ComplexShape.down ℕ)).homEquiv_unit _ K f

end Sheafification

end TopCat
