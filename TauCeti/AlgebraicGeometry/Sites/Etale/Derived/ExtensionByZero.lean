/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import TauCeti.Algebra.Homology.DerivedCategory.Adjunction
public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Exchange
public import TauCeti.AlgebraicGeometry.Sites.Etale.Support
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Derived extension by zero on the small étale site

Let `j : U ⟶ X` be an étale monomorphism of schemes (in particular an open immersion) and `Λ` a
ring. Abelian extension by zero `j_!` on étale sheaves of `Λ`-modules is exact, so it acts
termwise on the unbounded derived category `D(U, Λ) ⥤ D(X, Λ)`
(`AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedExtensionByZero`).

It is left adjoint to the exact derived inverse image `j^*`
(`AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedExtensionByZeroAdjunction`) and is fully faithful
(`AlgebraicGeometry.Scheme.Hom.fullyFaithfulSmallEtaleDerivedExtensionByZero`). Together with
`j^* ⊣ Rj_*`, this forms the adjoint triple `j_! ⊣ j^* ⊣ Rj_*`
(`smallEtaleDerivedAdjointTripleOfEtaleMono`), and the total direct image `Rj_*` is also fully
faithful on `D(U, Λ)` (`AlgebraicGeometry.Scheme.Hom.fullyFaithfulSmallEtaleTotalDirectImage`).

Because `j_!` is exact, its cohomology sheaves are `Hⁿ(j_! K) ≅ j_! Hⁿ(K)`
(`smallEtaleDerivedExtensionByZeroCompHomologyIso`), it agrees with abelian `j_!` on single
complexes (`smallEtaleDerivedExtensionByZeroSingleIso`), it has the original derived stalks on `U`
and zero derived stalks off the image of `j`, it commutes with composition, and `i^* j_! = 0` for
any morphism `i` whose image is disjoint from the image of `j`.

## References

* The Stacks Project, Section 59.70 (tag 03S2) and Remark 18.19.6 (tag 08P4).
-/

public noncomputable section

open CategoryTheory DerivedCategory Functor Limits TauCeti.AlgebraicGeometry.Scheme

universe u w₁ w₂ w₃

namespace AlgebraicGeometry.Scheme.Hom

variable {Λ : Type u} [Ring Λ]

section ExtensionByZero

variable {U X : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  (j : U ⟶ X) [Etale j] [Mono j] (Λ)

/-- **Derived extension by zero** `j_! : D(U, Λ) ⥤ D(X, Λ)` along an étale monomorphism `j`,
acting termwise on complexes of étale sheaves of `Λ`-modules. -/
abbrev smallEtaleDerivedExtensionByZero :
    DerivedCategory (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)) ⥤
      DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) :=
  (j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapDerivedCategory

/-- **Derived adjunction `j_! ⊣ j^*`** on the unbounded derived categories of étale `Λ`-module
sheaves. -/
abbrev smallEtaleDerivedExtensionByZeroAdjunction :
    j.smallEtaleDerivedExtensionByZero Λ ⊣ j.smallEtaleDerivedPullback Λ :=
  (j.smallEtaleExtensionByZeroAdjunction (ModuleCat.{u} Λ)).mapDerivedCategory

/-- **Derived extension by zero is fully faithful** along an étale monomorphism `j`. -/
def fullyFaithfulSmallEtaleDerivedExtensionByZero :
    (j.smallEtaleDerivedExtensionByZero Λ).FullyFaithful :=
  (j.smallEtaleExtensionByZeroAdjunction (ModuleCat.{u} Λ)).fullyFaithfulMapDerivedCategoryLeft

instance full_smallEtaleDerivedExtensionByZero :
    (j.smallEtaleDerivedExtensionByZero Λ).Full :=
  (j.fullyFaithfulSmallEtaleDerivedExtensionByZero Λ).full

instance faithful_smallEtaleDerivedExtensionByZero :
    (j.smallEtaleDerivedExtensionByZero Λ).Faithful :=
  (j.fullyFaithfulSmallEtaleDerivedExtensionByZero Λ).faithful

/-- The derived adjoint triple `j_! ⊣ j^* ⊣ Rj_*` for an étale monomorphism `j`. -/
@[expose, simps]
def smallEtaleDerivedAdjointTripleOfEtaleMono :
    Adjunction.Triple (j.smallEtaleDerivedExtensionByZero Λ) (j.smallEtaleDerivedPullback Λ)
      (j.smallEtaleTotalDirectImage Λ) where
  adj₁ := j.smallEtaleDerivedExtensionByZeroAdjunction Λ
  adj₂ := j.smallEtaleDerivedAdjunction Λ

/-- **Total direct image `Rj_*` is fully faithful** on `D(U, Λ)` for an étale monomorphism `j`; in
particular, the counit `j^* Rj_* ⟶ 𝟭` is an isomorphism. -/
def fullyFaithfulSmallEtaleTotalDirectImage :
    (j.smallEtaleTotalDirectImage Λ).FullyFaithful :=
  -- Follows from full faithfulness of `j_!` via `Adjunction.Triple.fullyFaithfulEquiv`.
  (j.smallEtaleDerivedAdjointTripleOfEtaleMono Λ).fullyFaithfulEquiv
    (j.fullyFaithfulSmallEtaleDerivedExtensionByZero Λ)

instance full_smallEtaleTotalDirectImage :
    (j.smallEtaleTotalDirectImage Λ).Full :=
  (j.fullyFaithfulSmallEtaleTotalDirectImage Λ).full

instance faithful_smallEtaleTotalDirectImage :
    (j.smallEtaleTotalDirectImage Λ).Faithful :=
  (j.fullyFaithfulSmallEtaleTotalDirectImage Λ).faithful

/-- **Cohomology sheaves of `j_! K`**: `Hⁿ(j_! K) ≅ j_! Hⁿ(K)`. -/
def smallEtaleDerivedExtensionByZeroCompHomologyIso (n : ℤ) :
    j.smallEtaleDerivedExtensionByZero Λ ⋙
        homologyFunctor (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) n ≅
      homologyFunctor (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)) n ⋙
        j.smallEtaleExtensionByZero (ModuleCat.{u} Λ) :=
  (j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapDerivedCategoryCompHomologyFunctorIso n

@[simp]
lemma smallEtaleDerivedExtensionByZeroCompHomologyIso_hom (n : ℤ) :
    (j.smallEtaleDerivedExtensionByZeroCompHomologyIso Λ n).hom =
      ((j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapDerivedCategoryCompHomologyFunctorIso
        n).hom := by rfl

@[simp]
lemma smallEtaleDerivedExtensionByZeroCompHomologyIso_inv (n : ℤ) :
    (j.smallEtaleDerivedExtensionByZeroCompHomologyIso Λ n).inv =
      ((j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapDerivedCategoryCompHomologyFunctorIso
        n).inv := by rfl

/-- Derived `j_!` of a sheaf `F` placed in cohomological degree `n` is `j_! F` placed in
degree `n`. -/
def smallEtaleDerivedExtensionByZeroSingleIso (n : ℤ) :
    singleFunctor (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)) n ⋙
        j.smallEtaleDerivedExtensionByZero Λ ≅
      j.smallEtaleExtensionByZero (ModuleCat.{u} Λ) ⋙
        singleFunctor (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) n :=
  (j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapDerivedCategorySingleFunctor n

@[simp]
lemma smallEtaleDerivedExtensionByZeroSingleIso_hom (n : ℤ) :
    (j.smallEtaleDerivedExtensionByZeroSingleIso Λ n).hom =
      ((j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapDerivedCategorySingleFunctor n).hom :=
  by rfl

@[simp]
lemma smallEtaleDerivedExtensionByZeroSingleIso_inv (n : ℤ) :
    (j.smallEtaleDerivedExtensionByZeroSingleIso Λ n).inv =
      ((j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapDerivedCategorySingleFunctor n).inv :=
  by rfl

/-- For any integer `n`, the degree-`n` cohomology of derived `j_!` applied to a sheaf placed in
cohomological degree `n` is naturally isomorphic to abelian `j_!`. -/
def smallEtaleDerivedExtensionByZeroSingleHomologyIso (n : ℤ) :
    singleFunctor (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)) n ⋙
        j.smallEtaleDerivedExtensionByZero Λ ⋙
          homologyFunctor (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) n ≅
      j.smallEtaleExtensionByZero (ModuleCat.{u} Λ) :=
  Functor.isoWhiskerLeft _ (j.smallEtaleDerivedExtensionByZeroCompHomologyIso Λ n) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (singleFunctorCompHomologyFunctorIso _ n) _ ≪≫
    Functor.leftUnitor _

@[simp]
lemma smallEtaleDerivedExtensionByZeroSingleHomologyIso_hom_app (n : ℤ)
    (F : Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)) :
    (j.smallEtaleDerivedExtensionByZeroSingleHomologyIso Λ n).hom.app F =
      (j.smallEtaleDerivedExtensionByZeroCompHomologyIso Λ n).hom.app
          ((singleFunctor _ n).obj F) ≫
        (j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).map
          ((singleFunctorCompHomologyFunctorIso _ n).hom.app F) := by
  simp [smallEtaleDerivedExtensionByZeroSingleHomologyIso]

@[simp]
lemma smallEtaleDerivedExtensionByZeroSingleHomologyIso_inv_app (n : ℤ)
    (F : Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)) :
    (j.smallEtaleDerivedExtensionByZeroSingleHomologyIso Λ n).inv.app F =
      (j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).map
          ((singleFunctorCompHomologyFunctorIso _ n).inv.app F) ≫
        (j.smallEtaleDerivedExtensionByZeroCompHomologyIso Λ n).inv.app
          ((singleFunctor _ n).obj F) := by
  simp [smallEtaleDerivedExtensionByZeroSingleHomologyIso]

/-- For a sheaf `F` placed in cohomological degree `n`, the degree-`m` cohomology of derived `j_!`
vanishes whenever `m ≠ n`. -/
theorem isZero_homologyFunctor_obj_smallEtaleDerivedExtensionByZero_obj_singleFunctor_obj_of_ne
    (F : Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)) {n m : ℤ} (h : m ≠ n) :
    IsZero ((homologyFunctor _ m).obj
      ((j.smallEtaleDerivedExtensionByZero Λ).obj ((singleFunctor _ n).obj F))) :=
  (j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).isZero_homologyFunctor_obj_mapDerivedCategory_obj
    (isZero_homologyFunctor_obj_singleFunctor_obj F h)

end ExtensionByZero

section Stalks

variable {U X : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (ModuleCat.{u} Λ)]
  (j : U ⟶ X) [Etale j] [Mono j] (Λ)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- **Derived stalks of `j_! K` on the image of `j`**: at `s ≫ j` for a geometric point
`s : Spec Ω ⟶ U`, `(j_! K)_{s ≫ j} ≅ K_s`. -/
def smallEtaleDerivedExtensionByZeroCompEtaleStalkIso (s : Spec (.of Ω) ⟶ U) :
    j.smallEtaleDerivedExtensionByZero Λ ⋙ (etaleStalk Λ (s ≫ j)).mapDerivedCategory ≅
      (etaleStalk Λ s).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategory (j.smallEtaleExtensionByZeroCompSheafFiberIso (ModuleCat.{u} Λ) s)

theorem smallEtaleDerivedExtensionByZeroCompEtaleStalkIso_hom (s : Spec (.of Ω) ⟶ U) :
    (j.smallEtaleDerivedExtensionByZeroCompEtaleStalkIso Λ s).hom =
      (Functor.mapDerivedCategoryCompIso (j.smallEtaleExtensionByZero (ModuleCat.{u} Λ))
          (etaleStalk Λ (s ≫ j))).hom ≫
        NatTrans.mapDerivedCategory
          (j.smallEtaleExtensionByZeroCompSheafFiberIso (ModuleCat.{u} Λ) s).hom := by
  simp [smallEtaleDerivedExtensionByZeroCompEtaleStalkIso]

theorem smallEtaleDerivedExtensionByZeroCompEtaleStalkIso_inv (s : Spec (.of Ω) ⟶ U) :
    (j.smallEtaleDerivedExtensionByZeroCompEtaleStalkIso Λ s).inv =
      NatTrans.mapDerivedCategory
          (j.smallEtaleExtensionByZeroCompSheafFiberIso (ModuleCat.{u} Λ) s).inv ≫
        (Functor.mapDerivedCategoryCompIso (j.smallEtaleExtensionByZero (ModuleCat.{u} Λ))
          (etaleStalk Λ (s ≫ j))).inv := by
  simp [smallEtaleDerivedExtensionByZeroCompEtaleStalkIso]

/-- **Derived stalks of `j_! K` off the image of `j`**: at a geometric point `s : Spec Ω ⟶ X`
whose image lies outside `Set.range j`, `(j_! K)_s = 0`. -/
theorem isZero_derivedEtaleStalk_smallEtaleDerivedExtensionByZero_obj_of_notMem_range
    {s : Spec (.of Ω) ⟶ X} (hs : s default ∉ Set.range j)
    (K : DerivedCategory (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))) :
    IsZero ((etaleStalk Λ s).mapDerivedCategory.obj
      ((j.smallEtaleDerivedExtensionByZero Λ).obj K)) := by
  rw [Functor.isZero_mapDerivedCategory_obj_iff]
  intro n
  exact (j.isZero_sheafFiber_smallEtaleExtensionByZero_obj_of_notMem_range (ModuleCat.{u} Λ) hs
    ((homologyFunctor _ n).obj K)).of_iso
      ((etaleStalk Λ s).mapIso
        ((j.smallEtaleDerivedExtensionByZeroCompHomologyIso Λ n).app K))

end Stalks

section CompositionAndVanishing

variable {U V X : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology V) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  (Λ)

/-- **Composition of derived extension by zero**: `(j₁ ≫ j₂)_! ≅ j₂! ∘ j₁!`. -/
def smallEtaleDerivedExtensionByZeroComp (j₁ : U ⟶ V) (j₂ : V ⟶ X)
    [Etale j₁] [Mono j₁] [Etale j₂] [Mono j₂] :
    (j₁ ≫ j₂).smallEtaleDerivedExtensionByZero Λ ≅
      j₁.smallEtaleDerivedExtensionByZero Λ ⋙ j₂.smallEtaleDerivedExtensionByZero Λ :=
  NatIso.mapDerivedCategory (j₁.smallEtaleExtensionByZeroComp j₂ (ModuleCat.{u} Λ)) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm

theorem smallEtaleDerivedExtensionByZeroComp_hom (j₁ : U ⟶ V) (j₂ : V ⟶ X)
    [Etale j₁] [Mono j₁] [Etale j₂] [Mono j₂] :
    (j₁.smallEtaleDerivedExtensionByZeroComp Λ j₂).hom =
      NatTrans.mapDerivedCategory (j₁.smallEtaleExtensionByZeroComp j₂ (ModuleCat.{u} Λ)).hom ≫
        (Functor.mapDerivedCategoryCompIso (j₁.smallEtaleExtensionByZero (ModuleCat.{u} Λ))
          (j₂.smallEtaleExtensionByZero (ModuleCat.{u} Λ))).inv := by
  simp [smallEtaleDerivedExtensionByZeroComp]

theorem smallEtaleDerivedExtensionByZeroComp_inv (j₁ : U ⟶ V) (j₂ : V ⟶ X)
    [Etale j₁] [Mono j₁] [Etale j₂] [Mono j₂] :
    (j₁.smallEtaleDerivedExtensionByZeroComp Λ j₂).inv =
      (Functor.mapDerivedCategoryCompIso (j₁.smallEtaleExtensionByZero (ModuleCat.{u} Λ))
          (j₂.smallEtaleExtensionByZero (ModuleCat.{u} Λ))).hom ≫
        NatTrans.mapDerivedCategory
          (j₁.smallEtaleExtensionByZeroComp j₂ (ModuleCat.{u} Λ)).inv := by
  simp [smallEtaleDerivedExtensionByZeroComp]

/-- **Derived extension by zero vanishes off the image**: if the images of `i : Z ⟶ X` and of the
étale monomorphism `j : U ⟶ X` are disjoint, then `i^* j_! K = 0`. -/
theorem isZero_smallEtaleDerivedPullback_smallEtaleDerivedExtensionByZero_obj
    {Z : Scheme.{u}}
    [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))]
    (j : U ⟶ X) [Etale j] [Mono j] (i : Z ⟶ X) (hij : Disjoint (Set.range i) (Set.range j))
    (K : DerivedCategory (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))) :
    IsZero ((i.smallEtaleDerivedPullback Λ).obj
      ((j.smallEtaleDerivedExtensionByZero Λ).obj K)) := by
  rw [Functor.isZero_mapDerivedCategory_obj_iff]
  intro n
  exact (j.isZero_smallEtalePullback_smallEtaleExtensionByZero_obj i hij
    ((homologyFunctor _ n).obj K)).of_iso
      ((i.smallEtalePullback (ModuleCat.{u} Λ)).mapIso
        ((j.smallEtaleDerivedExtensionByZeroCompHomologyIso Λ n).app K))

end CompositionAndVanishing

end AlgebraicGeometry.Scheme.Hom
