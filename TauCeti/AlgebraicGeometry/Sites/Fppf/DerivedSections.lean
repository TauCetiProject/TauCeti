/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Corepresentable
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Cohomology
public import TauCeti.CategoryTheory.Sites.GlobalSections

/-!
# The complex of fppf cohomology

Let `T` be an `S`-scheme. The functor `Γ(T, -)` of sections over `T` of abelian sheaves on the big
fppf site of `S` has a bounded below right derived functor `RΓ(T, -)`. For a sheaf `F` the
cohomology of `RΓ(T, F)` is the fppf cohomology `Hⁿ(T, F)` of
`AlgebraicGeometry.Scheme.fppfCohomology`, which is defined as an `Ext` group; both are the
classical right derived functors of `Γ(T, -)`. These identifications are natural in `F` and in `T`.

## Main declarations

* `AlgebraicGeometry.Scheme.derivedFppfSections T`: the functor `RΓ(T, -)`;
* `AlgebraicGeometry.Scheme.derivedFppfSectionsHomologyAddEquiv`: the isomorphism
  `Hⁿ(RΓ(T, F)) ≃ Hⁿ(T, F)`;
* `AlgebraicGeometry.Scheme.fppfCohomology.rightDerivedAddEquiv`: `Hⁿ(T, F)` is the classical right
  derived functor of `Γ(T, -)`.
-/

public section

universe w₁ w₂ u

open CategoryTheory Opposite TauCeti.CategoryTheory

namespace AlgebraicGeometry.Scheme

noncomputable section

variable {S : Scheme.{u}} (T : Over S)

/-- **Derived fppf sections** `RΓ(T, -)` over an `S`-scheme `T`, on the bounded below derived
category of abelian fppf sheaves. -/
abbrev derivedFppfSections
    [HasDerivedCategory.{w₁} (Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1})]
    [HasDerivedCategory.{w₂} AddCommGrpCat.{u + 1}] :
    DerivedCategory.Plus (Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}) ⥤
      DerivedCategory.Plus AddCommGrpCat.{u + 1} :=
  ((sheafSections (fppfTopology.over S) _).obj (op T)).rightDerivedFunctorPlus

variable (F : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1})

namespace fppfCohomology

/-- Under the universal properties of `Γ(T, -)` and `Γ(T', -)`, precomposition with the map
`ℤ_{T'} ⟶ ℤ_T` induced by `f : T' ⟶ T` is the restriction of sections along `f`. -/
private lemma homEquiv_map_comp {T T' : Over S} (f : T' ⟶ T)
    {X : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}}
    (g : (uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S)).obj T ⟶ X) :
    (uliftFreeYonedaSheafCorepresentableBy.{u + 1} (fppfTopology.over S) T').homEquiv
        ((uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S)).map f ≫ g) =
      ((sheafSections (fppfTopology.over S) AddCommGrpCat.{u + 1}).map f.op).app X
        ((uliftFreeYonedaSheafCorepresentableBy.{u + 1} (fppfTopology.over S) T).homEquiv g) := by
  rw [uliftFreeYonedaSheafCorepresentableBy_homEquiv,
    uliftFreeYonedaSheafCorepresentableBy_homEquiv]
  exact uliftFreeYonedaSheafSectionsEquiv_naturality_left _ f X g

/-- **Fppf cohomology is a derived functor**: `Hⁿ(T, F)` is the `n`-th right derived functor of
`Γ(T, -)` at `F`. -/
def rightDerivedAddEquiv (n : ℕ) :
    fppfCohomology F T n ≃+
      (((sheafSections (fppfTopology.over S) AddCommGrpCat.{u + 1}).obj
        (op T)).rightDerived n).obj F :=
  Functor.extAddEquivRightDerived _
    (uliftFreeYonedaSheafCorepresentableBy.{u + 1} (fppfTopology.over S) T) F n

/-- `rightDerivedAddEquiv` is the comparison of `Ext` with the right derived functors of a
corepresentable functor, for the universal property of the free abelian sheaf on `T`. -/
lemma rightDerivedAddEquiv_def (n : ℕ) :
    rightDerivedAddEquiv T F n = Functor.extAddEquivRightDerived _
      (uliftFreeYonedaSheafCorepresentableBy.{u + 1} (fppfTopology.over S) T) F n :=
  (rfl)

/-- In degree zero, `rightDerivedAddEquiv` is the identification `H⁰(T, F) = F(T)` followed by the
canonical map to the zeroth right derived functor. -/
theorem rightDerivedAddEquiv_zero (x : fppfCohomology F T 0) :
    rightDerivedAddEquiv T F 0 x =
      ((sheafSections (fppfTopology.over S) AddCommGrpCat.{u + 1}).obj
        (op T)).toRightDerivedZero.app F (zeroEquiv F T x) := by
  obtain ⟨s, rfl⟩ := (zeroEquiv F T).symm.surjective x
  rw [AddEquiv.apply_symm_apply, zeroEquiv_symm_apply]
  refine (Functor.extAddEquivRightDerived_mk₀ _ _ _).trans ?_
  rw [uliftFreeYonedaSheafCorepresentableBy_homEquiv, AddEquiv.apply_symm_apply]

variable {F} in
/-- The identification of `Hⁿ(T, -)` with a derived functor is natural in the sheaf. -/
theorem rightDerivedAddEquiv_map {G : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}} (φ : F ⟶ G)
    {n : ℕ} (x : fppfCohomology F T n) :
    rightDerivedAddEquiv T G n (map φ T n x) =
      (((sheafSections (fppfTopology.over S) AddCommGrpCat.{u + 1}).obj
        (op T)).rightDerived n).map φ (rightDerivedAddEquiv T F n x) := by
  rw [map_apply]
  exact Functor.extAddEquivRightDerived_comp_mk₀ _ _ φ x

variable {F T} in
/-- The identification of `Hⁿ(T, F)` with a derived functor carries restriction along a morphism to
the map derived from the restriction of sections. -/
theorem rightDerivedAddEquiv_restrict {T' : Over S} (f : T' ⟶ T) {n : ℕ}
    (x : fppfCohomology F T n) :
    rightDerivedAddEquiv T' F n (restrict F f n x) =
      (NatTrans.rightDerived
        ((sheafSections (fppfTopology.over S) AddCommGrpCat.{u + 1}).map f.op) n).app F
        (rightDerivedAddEquiv T F n x) := by
  rw [restrict_apply]
  exact Functor.extAddEquivRightDerived_mk₀_comp _ _ _ _ _ (homEquiv_map_comp f) x

end fppfCohomology

variable [HasDerivedCategory.{w₁} (Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1})]
  [HasDerivedCategory.{w₂} AddCommGrpCat.{u + 1}]

/-- **The cohomology of `RΓ(T, F)` is `Hⁿ(T, F)`**, for an abelian fppf sheaf `F` placed in degree
zero. -/
def derivedFppfSectionsHomologyAddEquiv (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} n).obj
        ((derivedFppfSections T).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≃+
      fppfCohomology F T n :=
  Functor.rightDerivedFunctorPlusHomologyAddEquivExt _
    (uliftFreeYonedaSheafCorepresentableBy.{u + 1} (fppfTopology.over S) T) F n

/-- `derivedFppfSectionsHomologyAddEquiv` is the comparison of the cohomology of the derived functor
of a corepresentable functor with `Ext`, for the universal property of the free abelian sheaf on
`T`. -/
lemma derivedFppfSectionsHomologyAddEquiv_def (n : ℕ) :
    derivedFppfSectionsHomologyAddEquiv.{w₁, w₂} T F n =
      Functor.rightDerivedFunctorPlusHomologyAddEquivExt _
        (uliftFreeYonedaSheafCorepresentableBy.{u + 1} (fppfTopology.over S) T) F n :=
  (rfl)

/-- `derivedFppfSectionsHomologyAddEquiv` is the identification of the cohomology of `RΓ(T, F)` with
the classical right derived functor, followed by the inverse of
`fppfCohomology.rightDerivedAddEquiv`. -/
lemma fppfCohomology.rightDerivedAddEquiv_derivedFppfSectionsHomologyAddEquiv (n : ℕ)
    (x : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} n).obj
      ((derivedFppfSections T).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :
    rightDerivedAddEquiv T F n (derivedFppfSectionsHomologyAddEquiv T F n x) =
      (((sheafSections (fppfTopology.over S) AddCommGrpCat.{u + 1}).obj
        (op T)).rightDerivedFunctorPlusHomologyIso n).hom.app F x :=
  Functor.extAddEquivRightDerived_rightDerivedFunctorPlusHomologyAddEquivExt _ _ F n x

variable {F} in
/-- The identification of the cohomology of `RΓ(T, F)` with `Hⁿ(T, F)` is natural in the sheaf. -/
theorem derivedFppfSectionsHomologyAddEquiv_naturality
    {G : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}} (φ : F ⟶ G) (n : ℕ)
    (x : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} n).obj
      ((derivedFppfSections T).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :
    derivedFppfSectionsHomologyAddEquiv T G n
        ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} n).map
          ((derivedFppfSections T).map ((DerivedCategory.Plus.singleFunctor _ 0).map φ)) x) =
      fppfCohomology.map φ T n (derivedFppfSectionsHomologyAddEquiv T F n x) := by
  rw [fppfCohomology.map_apply]
  exact Functor.rightDerivedFunctorPlusHomologyAddEquivExt_naturality _ _ φ n x

variable {F T} in
/-- The identification of the cohomology of `RΓ(T, F)` with `Hⁿ(T, F)` is natural in `T`: the map
derived from the restriction of sections along `f : T' ⟶ T` corresponds to the restriction
`Hⁿ(T, F) ⟶ Hⁿ(T', F)`. -/
theorem derivedFppfSectionsHomologyAddEquiv_restrict {T' : Over S} (f : T' ⟶ T) (n : ℕ)
    (x : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} n).obj
      ((derivedFppfSections T).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :
    derivedFppfSectionsHomologyAddEquiv T' F n
        ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} n).map
          ((NatTrans.rightDerivedFunctorPlus
            ((sheafSections (fppfTopology.over S) AddCommGrpCat.{u + 1}).map f.op)).app
              ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) x) =
      fppfCohomology.restrict F f n (derivedFppfSectionsHomologyAddEquiv T F n x) := by
  rw [fppfCohomology.restrict_apply]
  exact Functor.rightDerivedFunctorPlusHomologyAddEquivExt_naturality_functor _ _ _ _ _
    (fppfCohomology.homEquiv_map_comp f) F n x

end

end AlgebraicGeometry.Scheme
