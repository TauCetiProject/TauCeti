/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
public import TauCeti.AlgebraicTopology.Singular.ReducedRelative

/-!
# Naturality of singular homology in the coefficients

Singular chains with coefficients in an object `R` of an abelian category are functorial in `R`:
a morphism `φ : R ⟶ R'` induces chain maps `C(X; R) ⟶ C(X; R')` and `C(X, A; R) ⟶ C(X, A; R')`,
and hence maps of singular homology `Hₙ(X; R) ⟶ Hₙ(X; R')` (the components of
`(singularHomologyFunctor C n).map φ`) and of relative singular homology
(`TopPair.singularHomologyCoefficientMap`). This file shows that the structure maps of singular
homology commute with these coefficient maps, deducing this from the corresponding facts for
simplicial sets.

* The class of a point of a space and the augmentation of zeroth singular homology commute with
  `φ` (`TauCeti.singularHomology₀Section_coefficient_naturality`,
  `TopCat.singularHomology₀ε_coefficient_naturality`), as do the class of a vertex and the
  augmentation for simplicial sets (`SSet.ιHomology₀_coefficient_naturality`,
  `SSet.homology₀ε_coefficient_naturality`).
* The connecting morphisms commute with `φ`: that of a topological pair
  (`TopPair.singularHomologyδ_coefficient_naturality`), from that of a pair of simplicial sets
  (`SSetPair.homologyδ_coefficient_naturality`), and the Mayer–Vietoris connecting morphism of an
  open cover of a space (`TopCat.mayerVietorisδ_coefficient_naturality`), from that of a pushout
  square of simplicial sets (`SSet.mayerVietorisδ_coefficient_naturality`).
* Reduced singular homology is functorial in the coefficients
  (`TauCeti.reducedSingularHomologyCoefficientMap`, with
  `TauCeti.reducedSingularHomologyCoefficientMap_id` and
  `TauCeti.reducedSingularHomologyCoefficientMap_comp`), compatibly with its inclusion into ordinary
  singular homology, and the reduced connecting morphisms of a pair and of an open cover commute
  with the coefficient maps (`TopPair.reducedSingularHomologyδ_coefficient_naturality`,
  `TopCat.reducedMayerVietorisδ_coefficient_naturality`).

These are the steps through which a generator of the homology of a sphere, or of the local
homology of a manifold, built from connecting morphisms and the class of a point, is natural in
the coefficients.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.2 (homology with coefficients) and Section 3.A
  (change of coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Simplicial

universe w v u

namespace TopPair

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] {R R' : A}
  (φ : R ⟶ R')

/-- The map `Hₙ(X, A; R) ⟶ Hₙ(X, A; R')` of relative singular homology induced by a morphism of
coefficients `φ : R ⟶ R'`. -/
def singularHomologyCoefficientMap (P : TopPair.{w}) (n : ℕ) :
    P.singularHomology R n ⟶ P.singularHomology R' n :=
  HomologicalComplex.homologyMap (((SSetPair.chainComplexFunctor A).map φ).app (toSSetPair.obj P)) n

lemma singularHomologyCoefficientMap_def (P : TopPair.{w}) (n : ℕ) :
    P.singularHomologyCoefficientMap φ n = HomologicalComplex.homologyMap
      (((SSetPair.chainComplexFunctor A).map φ).app (toSSetPair.obj P)) n :=
  (rfl)

@[simp]
lemma singularHomologyCoefficientMap_id (P : TopPair.{w}) (n : ℕ) :
    P.singularHomologyCoefficientMap (𝟙 R) n = 𝟙 _ := by
  simp [singularHomologyCoefficientMap]

@[reassoc]
lemma singularHomologyCoefficientMap_comp {R'' : A} (φ' : R' ⟶ R'') (P : TopPair.{w}) (n : ℕ) :
    P.singularHomologyCoefficientMap (φ ≫ φ') n =
      P.singularHomologyCoefficientMap φ n ≫ P.singularHomologyCoefficientMap φ' n := by
  simp [singularHomologyCoefficientMap, HomologicalComplex.homologyMap_comp]

/-- The maps of relative singular homology induced by maps of pairs commute with changes of
coefficients. -/
@[reassoc]
lemma singularHomologyMap_singularHomologyCoefficientMap {P P' : TopPair.{w}} (f : P ⟶ P')
    (n : ℕ) :
    TopPair.singularHomologyMap f R n ≫ P'.singularHomologyCoefficientMap φ n =
      P.singularHomologyCoefficientMap φ n ≫ TopPair.singularHomologyMap f R' n := by
  simp only [singularHomologyCoefficientMap, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (HomologicalComplex.homologyMap · n)
    (((SSetPair.chainComplexFunctor A).map φ).naturality (toSSetPair.map f))

/-- **The connecting morphism `Hₙ(X, A) ⟶ Hₘ(A)` of a topological pair is natural in the
coefficients.** -/
@[reassoc]
lemma singularHomologyδ_coefficient_naturality (P : TopPair.{w}) (n m : ℕ) (h : m + 1 = n) :
    P.singularHomologyδ R n m h ≫
        ((AlgebraicTopology.singularHomologyFunctor A m).map φ).app P.snd =
      P.singularHomologyCoefficientMap φ n ≫ P.singularHomologyδ R' n m h :=
  SSetPair.homologyδ_coefficient_naturality φ (toSSetPair.obj P) n m h

end TopPair

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R R' : C}
  (φ : R ⟶ R')

/-- The class of a point in zeroth singular homology is natural in the coefficients. -/
@[reassoc (attr := simp)]
lemma singularHomology₀Section_coefficient_naturality {X : TopCat.{w}} (x : X) :
    singularHomology₀Section R x ≫ ((singularHomologyFunctor C 0).map φ).app X =
      φ ≫ singularHomology₀Section R' x := by
  rw [singularHomology₀Section_def, singularHomology₀Section_def]
  exact SSet.ιHomology₀_coefficient_naturality φ _ _

end TauCeti

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R R' : C}
  (φ : R ⟶ R')

/-- The augmentation of zeroth singular homology is natural in the coefficients. -/
@[reassoc]
lemma singularHomology₀ε_coefficient_naturality (X : TopCat.{w}) :
    ((singularHomologyFunctor C 0).map φ).app X ≫ X.singularHomology₀ε R' =
      X.singularHomology₀ε R ≫ φ :=
  SSet.homology₀ε_coefficient_naturality φ _

variable {X : TopCat.{w}} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)

/-- **The Mayer–Vietoris connecting morphism `Hₙ(X) ⟶ Hₘ(U ∩ V)` of an open cover is natural in
the coefficients.** -/
@[reassoc]
lemma mayerVietorisδ_coefficient_naturality (n m : ℕ) (h : m + 1 = n) :
    mayerVietorisδ R hU hV hUV n m h ≫ HomologicalComplex.homologyMap
        (((SSet.chainComplexFunctor C).map φ).app (toSSet.obj (of ↥(U ∩ V)))) m =
      HomologicalComplex.homologyMap (((SSet.chainComplexFunctor C).map φ).app (toSSet.obj X)) n ≫
        mayerVietorisδ R' hU hV hUV n m h := by
  -- Both sides are determined on the homology of the singular simplices lying in `U` or in `V`.
  rw [← cancel_epi (TauCeti.smallSingularHomologyIso R ![U, V] (hU.vecCons hV)
    ((U.iUnion_vecCons_pair V).trans hUV) n).hom, TauCeti.smallSingularHomologyIso_hom]
  have hι := congrArg (HomologicalComplex.homologyMap · n)
    (((SSet.chainComplexFunctor C).map φ).naturality (X.smallSingularSubcomplex ![U, V]).ι)
  simp only [HomologicalComplex.homologyMap_comp] at hι
  rw [homologyMap_ι_comp_mayerVietorisδ_assoc R hU hV hUV n m h, reassoc_of% hι,
    homologyMap_ι_comp_mayerVietorisδ R' hU hV hUV n m h]
  exact SSet.mayerVietorisδ_coefficient_naturality φ _ n m h

end TopCat

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R R' : C}

/-- In degree zero, the map `H~₀(X; R) ⟶ H~₀(X; R')` of augmentation kernels induced by a morphism
of coefficients. -/
private def reducedSingularHomologyCoefficientMapZeroApp (φ : R ⟶ R') (X : TopCat.{w}) :
    (reducedSingularHomologyFunctor R 0).obj X ⟶ (reducedSingularHomologyFunctor R' 0).obj X :=
  eqToHom (reducedSingularHomologyFunctor_zero_obj R X) ≫
    kernel.map _ _ (((singularHomologyFunctor C 0).map φ).app X) φ
      (TopCat.singularHomology₀ε_coefficient_naturality φ X).symm ≫
    eqToHom (reducedSingularHomologyFunctor_zero_obj R' X).symm

@[reassoc]
private lemma reducedSingularHomologyCoefficientMapZeroApp_comp_ι (φ : R ⟶ R')
    (X : TopCat.{w}) :
    reducedSingularHomologyCoefficientMapZeroApp φ X ≫ (reducedSingularHomologyι R' 0).app X =
      (reducedSingularHomologyι R 0).app X ≫ ((singularHomologyFunctor C 0).map φ).app X := by
  simp [reducedSingularHomologyCoefficientMapZeroApp]

/-- **Reduced singular homology is functorial in the coefficients.** The map
`H~ₙ(X; R) ⟶ H~ₙ(X; R')` induced by a morphism of coefficients `φ : R ⟶ R'`, natural in `X`: in
degree zero the restriction of the map of zeroth homology to the augmentation kernels, and in
positive degrees the map of singular homology
(`TauCeti.reducedSingularHomologyCoefficientMap_app_comp_ι`). -/
def reducedSingularHomologyCoefficientMap (φ : R ⟶ R') (n : ℕ) :
    reducedSingularHomologyFunctor R n ⟶ reducedSingularHomologyFunctor R' n :=
  match n with
  | 0 =>
    { app X := reducedSingularHomologyCoefficientMapZeroApp φ X
      naturality {X Y} f := by
        rw [← cancel_mono ((reducedSingularHomologyι R' 0).app Y), Category.assoc,
          Category.assoc, reducedSingularHomologyCoefficientMapZeroApp_comp_ι,
          (reducedSingularHomologyι R' 0).naturality,
          reducedSingularHomologyCoefficientMapZeroApp_comp_ι_assoc,
          (reducedSingularHomologyι R 0).naturality_assoc]
        exact congrArg ((reducedSingularHomologyι R 0).app X ≫ ·)
          (((singularHomologyFunctor C 0).map φ).naturality f) }
  | n + 1 => (reducedSingularHomologySuccIso R n).hom ≫ (singularHomologyFunctor C (n + 1)).map φ ≫
      (reducedSingularHomologySuccIso R' n).inv

/-- The coefficient map of reduced singular homology is the coefficient map of singular homology
on the inclusion of reduced into ordinary homology. -/
@[reassoc (attr := simp)]
lemma reducedSingularHomologyCoefficientMap_app_comp_ι (φ : R ⟶ R') (n : ℕ) (X : TopCat.{w}) :
    (reducedSingularHomologyCoefficientMap φ n).app X ≫ (reducedSingularHomologyι R' n).app X =
      (reducedSingularHomologyι R n).app X ≫ ((singularHomologyFunctor C n).map φ).app X := by
  cases n with
  | zero => exact reducedSingularHomologyCoefficientMapZeroApp_comp_ι φ X
  | succ n => simp [reducedSingularHomologyCoefficientMap, ← reducedSingularHomologySuccIso_hom]

/-- The identity of the coefficients induces the identity of reduced singular homology. -/
@[simp]
lemma reducedSingularHomologyCoefficientMap_id (n : ℕ) :
    reducedSingularHomologyCoefficientMap (𝟙 R) n = 𝟙 (reducedSingularHomologyFunctor.{w} R n) := by
  ext X : 2
  rw [← cancel_mono ((reducedSingularHomologyι R n).app X)]
  simp

/-- The coefficient maps of reduced singular homology compose like the morphisms of coefficients. -/
@[reassoc]
lemma reducedSingularHomologyCoefficientMap_comp {R'' : C} (φ : R ⟶ R') (φ' : R' ⟶ R'')
    (n : ℕ) :
    reducedSingularHomologyCoefficientMap.{w} (φ ≫ φ') n =
      reducedSingularHomologyCoefficientMap φ n ≫ reducedSingularHomologyCoefficientMap φ' n := by
  ext X : 2
  rw [← cancel_mono ((reducedSingularHomologyι R'' n).app X)]
  simp

end TauCeti

/-- **The reduced connecting morphism `Hₖ₊₁(X, A) ⟶ H~ₖ(A)` of a topological pair is natural in the
coefficients.** -/
@[reassoc]
lemma TopPair.reducedSingularHomologyδ_coefficient_naturality {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] [Abelian C] {R R' : C} (φ : R ⟶ R') (P : TopPair.{w}) (k : ℕ) :
    P.reducedSingularHomologyδ R k ≫
        (TauCeti.reducedSingularHomologyCoefficientMap φ k).app P.snd =
      P.singularHomologyCoefficientMap φ (k + 1) ≫ P.reducedSingularHomologyδ R' k := by
  rw [← cancel_mono ((TauCeti.reducedSingularHomologyι R' k).app P.snd)]
  simp only [Category.assoc, TauCeti.reducedSingularHomologyCoefficientMap_app_comp_ι,
    reducedSingularHomologyδ_comp_ι_assoc, reducedSingularHomologyδ_comp_ι]
  exact singularHomologyδ_coefficient_naturality φ P (k + 1) k rfl

/-- **The reduced Mayer–Vietoris connecting morphism `Hₖ₊₁(X) ⟶ H~ₖ(U ∩ V)` of an open cover is
natural in the coefficients.** -/
@[reassoc]
lemma TopCat.reducedMayerVietorisδ_coefficient_naturality {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] [Abelian C] {R R' : C} (φ : R ⟶ R') {X : TopCat.{w}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ) :
    reducedMayerVietorisδ R hU hV hUV k ≫
        (TauCeti.reducedSingularHomologyCoefficientMap φ k).app (of ↥(U ∩ V)) =
      HomologicalComplex.homologyMap (((SSet.chainComplexFunctor C).map φ).app (toSSet.obj X))
          (k + 1) ≫
        reducedMayerVietorisδ R' hU hV hUV k := by
  rw [← cancel_mono ((TauCeti.reducedSingularHomologyι R' k).app (of ↥(U ∩ V)))]
  simp only [Category.assoc, TauCeti.reducedSingularHomologyCoefficientMap_app_comp_ι,
    reducedMayerVietorisδ_comp_ι_assoc, reducedMayerVietorisδ_comp_ι]
  exact mayerVietorisδ_coefficient_naturality φ hU hV hUV (k + 1) k rfl
