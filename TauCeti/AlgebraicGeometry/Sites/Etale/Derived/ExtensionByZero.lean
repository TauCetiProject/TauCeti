/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
public import TauCeti.AlgebraicGeometry.Sites.Etale.ExtensionByZero

/-!
# Derived extension by zero on the small étale site

For an étale monomorphism `j`, extension by zero of étale module sheaves is exact, so it acts
termwise on cochain complexes and descends to a triangulated functor on the unbounded derived
categories. It is fully faithful and left adjoint to derived restriction. Its cohomology is
extension by zero of the original cohomology sheaves, and the degree-zero embedding recovers
the abelian functor. For an open immersion into a compactification this is the extension by zero
used before taking the derived direct image of the proper map.

The base-change comparison comes from the ordinary direct-image comparison along an étale map,
by conjugating across the adjunctions and passing to derived categories. The construction uses
no boundedness or torsion assumptions on the complexes, and preserves lower cohomological bounds.
The identity and composition comparisons are induced by the corresponding comparisons of inverse
images via the adjunction.

## References

* The Stacks Project, Section 59.70, Extension by zero (tag 03S3).
* The Stacks Project, Section 63.9, Derived lower shriek via compactifications (tag 0F7H).
-/

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DerivedCategory

universe u w₁ w₂ w₃ w₄

namespace AlgebraicGeometry.Scheme.Hom

variable {U X U' X' : Scheme.{u}}

variable (j : U ⟶ X) [Etale j] [Mono j] (Λ : Type u) [Ring Λ]

variable [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]

/-- Derived extension by zero for an étale monomorphism, induced by applying the exact functor
`j_!` degreewise to an étale module complex. -/
noncomputable def smallEtaleDerivedExtensionByZero :
    DerivedCategory (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)) ⥤
      DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) :=
  (j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapDerivedCategory

/-- The comparison of derived extension by zero with termwise extension by zero on complexes. -/
noncomputable def smallEtaleDerivedExtensionByZeroFactors :
    Q ⋙ j.smallEtaleDerivedExtensionByZero Λ ≅
      (j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapHomologicalComplex (.up ℤ) ⋙ Q :=
  (j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapDerivedCategoryFactors

noncomputable instance : (j.smallEtaleDerivedExtensionByZero Λ).CommShift ℤ :=
  inferInstanceAs ((j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapDerivedCategory.CommShift ℤ)

instance : (j.smallEtaleDerivedExtensionByZero Λ).IsTriangulated :=
  inferInstanceAs
    ((j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapDerivedCategory.IsTriangulated)

/-- Cohomology of a derived extension by zero is extension by zero of the cohomology sheaves. -/
noncomputable def smallEtaleDerivedExtensionByZeroCompHomologyFunctorIso (n : ℤ) :
    j.smallEtaleDerivedExtensionByZero Λ ⋙
      homologyFunctor (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) n ≅
      homologyFunctor (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)) n ⋙
        j.smallEtaleExtensionByZero (ModuleCat.{u} Λ) :=
  (j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapDerivedCategoryCompHomologyFunctorIso n

/-- Derived extension by zero preserves any lower bound on the cohomological degrees. -/
instance isGE_smallEtaleDerivedExtensionByZero_obj
    (K : DerivedCategory (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))) (n : ℤ) [K.IsGE n] :
    ((j.smallEtaleDerivedExtensionByZero Λ).obj K).IsGE n := by
  refine (isGE_iff _ _).2 fun i hi ↦ ?_
  exact ((j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).map_isZero
    (K.isZero_of_isGE n i hi)).of_iso
      ((j.smallEtaleDerivedExtensionByZeroCompHomologyFunctorIso Λ i).app K)

/-- Derived extension by zero of a sheaf placed in degree `n` is its ordinary extension by zero
placed in degree `n`. -/
noncomputable def smallEtaleDerivedExtensionByZeroSingleFunctorIso (n : ℤ) :
    singleFunctor (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)) n ⋙
      j.smallEtaleDerivedExtensionByZero Λ ≅
      j.smallEtaleExtensionByZero (ModuleCat.{u} Λ) ⋙
        singleFunctor (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) n :=
  (j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapDerivedCategorySingleFunctor n

/-- Derived extension by zero is left adjoint to derived inverse image. -/
noncomputable def smallEtaleDerivedExtensionByZeroAdjunction :
    j.smallEtaleDerivedExtensionByZero Λ ⊣
      (j.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory :=
  (j.smallEtaleExtensionByZeroAdjunction (ModuleCat.{u} Λ)).mapDerivedCategory

/-- Restricting a derived extension by zero along the original étale monomorphism recovers the
original complex in the derived category. -/
noncomputable def smallEtaleDerivedExtensionByZeroCompPullbackIso :
    j.smallEtaleDerivedExtensionByZero Λ ⋙
      (j.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory ≅
      𝟭 (DerivedCategory (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))) :=
  mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategory (j.smallEtaleExtensionByZeroCompSmallEtalePullbackIso
      (ModuleCat.{u} Λ)) ≪≫
    mapDerivedCategoryIdIso _

/-- Derived extension by zero along an étale monomorphism is fully faithful. -/
noncomputable def fullyFaithfulSmallEtaleDerivedExtensionByZero :
    (j.smallEtaleDerivedExtensionByZero Λ).FullyFaithful :=
  (j.smallEtaleDerivedExtensionByZeroAdjunction Λ).fullyFaithfulLOfCompIsoId
    (j.smallEtaleDerivedExtensionByZeroCompPullbackIso Λ)

variable (X) in
/-- Derived extension by zero along the identity is the identity functor. -/
noncomputable def smallEtaleDerivedExtensionByZeroIdIso :
    smallEtaleDerivedExtensionByZero (𝟙 X) Λ ≅
      𝟭 (DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :=
  NatIso.mapDerivedCategory
    ((smallEtaleExtensionByZeroAdjunction (𝟙 X) (ModuleCat.{u} Λ)).leftAdjointIdIso
      (smallEtalePullbackId X _)) ≪≫ mapDerivedCategoryIdIso _

/-- Extending by zero successively along two étale monomorphisms agrees with extending along
their composite. -/
noncomputable def smallEtaleDerivedExtensionByZeroCompIso
    {Y : Scheme.{u}} [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
    (k : X ⟶ Y) [Etale k] [Mono k] :
    j.smallEtaleDerivedExtensionByZero Λ ⋙ k.smallEtaleDerivedExtensionByZero Λ ≅
      (j ≫ k).smallEtaleDerivedExtensionByZero Λ :=
  mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategory (Adjunction.leftAdjointCompIso
      (j.smallEtaleExtensionByZeroAdjunction (ModuleCat.{u} Λ))
      (k.smallEtaleExtensionByZeroAdjunction (ModuleCat.{u} Λ))
      ((j ≫ k).smallEtaleExtensionByZeroAdjunction (ModuleCat.{u} Λ))
      (j.smallEtalePullbackComp k (ModuleCat.{u} Λ)).symm)

/-- Derived extension by zero commutes with pullback in any Cartesian square whose horizontal
maps `j` and `j'` are étale monomorphisms. -/
noncomputable def smallEtaleDerivedExtensionByZeroBaseChangeIso
    [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology U') (ModuleCat.{u} Λ))]
    [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology X') (ModuleCat.{u} Λ))]
    {j' : U' ⟶ X'} {f : X' ⟶ X} {f' : U' ⟶ U}
    (sq : IsPullback j' f' f j) :
    haveI : Etale j' := MorphismProperty.of_isPullback sq.flip ‹Etale j›
    haveI : Mono j' := sq.mono_fst_of_mono
    j.smallEtaleDerivedExtensionByZero Λ ⋙
      (f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory ≅
      (f'.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory ⋙
        j'.smallEtaleDerivedExtensionByZero Λ := by
  letI : Etale j' := MorphismProperty.of_isPullback sq.flip ‹Etale j›
  letI : Mono j' := sq.mono_fst_of_mono
  exact mapDerivedCategoryCompIso _ _ ≪≫
      NatIso.mapDerivedCategory (j.smallEtaleExtensionByZeroBaseChangeIso sq Λ) ≪≫
      (mapDerivedCategoryCompIso _ _).symm

end AlgebraicGeometry.Scheme.Hom
