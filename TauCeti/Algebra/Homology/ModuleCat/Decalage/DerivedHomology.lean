/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Derived
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Cohomology of derived principal décalage

The canonical isomorphism from cohomology modulo the submodule killed by `f` to
cohomology of `Lη_f` is natural for every morphism in the derived category.
-/

public section

noncomputable section

open CategoryTheory CochainComplex Submodule

universe w u

variable {R : Type u} [CommRing R]

namespace ModuleCat

/-- Quotient by the submodule annihilated by `f`, not by all power torsion. -/
@[expose]
def quotientTorsionBy (f : R) : ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj X := ModuleCat.of R (X ⧸ torsionBy R X f)
  map {X Y} φ := ModuleCat.ofHom ((torsionBy R X f).mapQ (torsionBy R Y f) φ.hom
    (fun x hx ↦ by
      rw [mem_comap, mem_torsionBy_iff, ← map_smul, (mem_torsionBy_iff _ _).mp hx, map_zero]))
  map_id X := by
    refine ConcreteCategory.ext_apply fun x ↦ ?_
    obtain ⟨x, rfl⟩ := mkQ_surjective (torsionBy R X f) x
    rfl
  map_comp {X Y Z} φ ψ := by
    refine ConcreteCategory.ext_apply fun x ↦ ?_
    obtain ⟨x, rfl⟩ := mkQ_surjective (torsionBy R X f) x
    rfl

end ModuleCat

namespace DerivedCategory

variable {f : R} (hf : IsRegular f) (n : ℤ)

/-- Compute cohomology on the cellular resolution first. -/
def resolvedPrincipalDecalageHomologyIso :
    moduleCellularResolution R ⋙ HomologicalComplex.homologyFunctor _ _ n ⋙
        ModuleCat.quotientTorsionBy f ≅
      resolvedPrincipalDecalage hf ⋙ HomologicalComplex.homologyFunctor _ _ n :=
  NatIso.ofComponents (fun K ↦
    (((moduleCellularResolution R).obj K).homologyPrincipalDecalageEquiv f
      (isSMulRegular_moduleCellularResolution_X hf K) n).toModuleIso)
    (fun {K L} φ ↦ ModuleCat.hom_ext
      (homologyPrincipalDecalageEquiv_naturality (isSMulRegular_moduleCellularResolution_X hf K)
        (isSMulRegular_moduleCellularResolution_X hf L)
        ((moduleCellularResolution R).map φ) n).symm)

/-- Augmentation identifies cohomology of the resolution with ordinary cohomology. -/
def cellularResolutionHomologyIso (R : Type u) [CommRing R] (n : ℤ) :
    moduleCellularResolution R ⋙ HomologicalComplex.homologyFunctor _ _ n ≅
      HomologicalComplex.homologyFunctor _ _ n := by
  let α := Functor.whiskerRight (moduleCellularResolutionπ R)
    (HomologicalComplex.homologyFunctor _ _ n)
  have (K : CochainComplex (ModuleCat.{u} R) ℤ) : IsIso (α.app K) := by
    have := quasiIso_moduleCellularResolutionπ K
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp inferInstance
  exact NatIso.ofComponents (fun K ↦ asIso (α.app K)) (fun φ ↦ α.naturality φ) ≪≫
    Functor.leftUnitor _

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The quotient formula after precomposition with the localization functor. -/
def principalDecalageHomologyQIso :
    Q ⋙ homologyFunctor (ModuleCat.{u} R) n ⋙ ModuleCat.quotientTorsionBy f ≅
      Q ⋙ principalDecalage hf ⋙ homologyFunctor _ n :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (homologyFunctorFactors _ n) _ ≪≫
    Functor.isoWhiskerRight (cellularResolutionHomologyIso R n).symm _ ≪≫
    Functor.associator _ _ _ ≪≫ resolvedPrincipalDecalageHomologyIso hf n ≪≫
    Functor.isoWhiskerLeft _ (homologyFunctorFactors _ n).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (principalDecalageResolutionIso hf).symm _ ≪≫
    Functor.associator _ _ _

/-- Natural cohomology formula for derived principal décalage. -/
def principalDecalageHomologyIso :
    homologyFunctor (ModuleCat.{u} R) n ⋙ ModuleCat.quotientTorsionBy f ≅
      principalDecalage hf ⋙ homologyFunctor _ n :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _ _ _ _ (principalDecalageHomologyQIso hf n)

end DerivedCategory
