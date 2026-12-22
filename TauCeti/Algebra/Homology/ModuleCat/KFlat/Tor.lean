/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Monoidal.Tor
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.Projective.QuotientResolution
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.CategoryTheory.Abelian.Projective.Extend
import TauCeti.Algebra.Homology.BalancedTor.Commutative
import TauCeti.Algebra.Homology.Embedding.MapExtend
import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic
import TauCeti.CategoryTheory.Abelian.LeftDerived.Comp

/-!
# The cohomology of derived extension of scalars is `Tor`

Let `f : R →+* S` be a homomorphism of commutative rings and `M` an `R`-module, placed in degree
zero of `D(R)`. The cohomology of the derived extension of scalars `M ⊗^L_R S` in degree `-n` is the
`n`-th left derived functor of extension of scalars at `M`. After restriction of scalars to `R` it
is `Tor_n^R(M, S)`. It vanishes in positive degrees, and in degree zero it is the extension of
scalars `S ⊗_R M`.

The derived extension of scalars is computed on a projective resolution `P` of `M`: as a cochain
complex in nonpositive degrees, `P` is K-flat, so `M ⊗^L_R S` is the degreewise extension of scalars
of `P`, whose homology computes the left derived functors.

## Main definitions

* `TauCeti.homologyDerivedExtendScalarsSingleIso`: the cohomology of `M ⊗^L_R S` in degree `-n` is
  the left derived functor of extension of scalars, as an `S`-module.
* `TauCeti.homologyZeroDerivedExtendScalarsSingleIso`: in degree zero it is `S ⊗_R M`.
* `TauCeti.leftDerivedExtendScalarsIsoTor`: restricted to `R`, the left derived functors of
  extension of scalars are `Tor_n^R(-, S)`.

## Main results

* `TauCeti.isZero_homology_derivedExtendScalars_single`: `M ⊗^L_R S` has no cohomology in positive
  degrees.
* `TauCeti.isZero_homology_derivedExtendScalars_single_iff`: its cohomology in degree `-n` vanishes
  exactly when `Tor_n^R(M, S)` does.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe w w' u

namespace TauCeti

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

section LeftDerived

/-- Extension of scalars followed by restriction of scalars is the tensor product with `S`. -/
private def extendRestrictScalarsIsoTensoringRight :
    ModuleCat.extendScalars.{u, u, u} f ⋙ ModuleCat.restrictScalars.{u} f ≅
      (tensoringRight (ModuleCat.{u} R)).obj
        ((ModuleCat.restrictScalars.{u} f).obj (ModuleCat.of S S)) :=
  -- `S ⊗_R M` restricted to `R` is by definition the tensor product of the `R`-modules `S` and `M`.
  NatIso.ofComponents
    (fun M ↦ β_ ((ModuleCat.restrictScalars.{u} f).obj (ModuleCat.of S S)) M)
    fun g ↦ BraidedCategory.braiding_naturality_right _ g

/-- **The left derived functors of extension of scalars are `Tor`.** After restriction of scalars to
`R`, the `n`-th left derived functor of extension of scalars along `f : R →+* S` is
`Tor_n^R(-, S)`. -/
def leftDerivedExtendScalarsIsoTor (n : ℕ) :
    (ModuleCat.extendScalars.{u, u, u} f).leftDerived n ⋙ ModuleCat.restrictScalars.{u} f ≅
      (Tor (ModuleCat.{u} R) n).flip.obj
        ((ModuleCat.restrictScalars.{u} f).obj (ModuleCat.of S S)) :=
  Functor.leftDerivedCompIso _ _ _ (extendRestrictScalarsIsoTensoringRight f) n ≪≫
    ((flipFunctor _ _ _).mapIso (torIsoTor' R n)).symm.app _

end LeftDerived

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]
  (M : ModuleCat.{u} R)

/-- The derived extension of scalars of a module, computed on a projective resolution. -/
private def derivedExtendScalarsSingleIsoResolution (P : ProjectiveResolution M) :
    (derivedExtendScalars.{u, w, w'} f).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      DerivedCategory.Q.obj ((((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex
        (.down ℕ)).obj P.complex).extend ComplexShape.embeddingDownNat) :=
  have : P.cochainComplex.IsKFlat :=
    CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat P.cochainComplex 0 fun _ ↦ inferInstance
  (derivedExtendScalars f).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M ≪≫
      (asIso (DerivedCategory.Q.map P.π')).symm) ≪≫
    derivedExtendScalarsKFlatIso f P.cochainComplex ≪≫
    DerivedCategory.Q.mapIso (HomologicalComplex.mapExtendIso (ModuleCat.extendScalars f)
      P.complex ComplexShape.embeddingDownNat)

/-- **The cohomology of the derived extension of scalars of a module.** For an `R`-module `M`, the
cohomology of `M ⊗^L_R S` in degree `-n` is the `n`-th left derived functor of extension of scalars
at `M`. -/
def homologyDerivedExtendScalarsSingleIso (n : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} S) (-n)).obj
        ((derivedExtendScalars.{u, w, w'} f).obj ((DerivedCategory.singleFunctor _ 0).obj M)) ≅
      ((ModuleCat.extendScalars.{u, u, u} f).leftDerived n).obj M :=
  (DerivedCategory.homologyFunctor _ _).mapIso
      (derivedExtendScalarsSingleIsoResolution f M (projectiveResolution M)) ≪≫
    (DerivedCategory.homologyFunctorFactors _ _).app _ ≪≫
    HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingDownNat (j := n) (by simp) ≪≫
    ((projectiveResolution M).isoLeftDerivedObj _ n).symm

/-- The derived extension of scalars of a module has no cohomology in positive degrees. -/
theorem isZero_homology_derivedExtendScalars_single {n : ℤ} (hn : 0 < n) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) n).obj
      ((derivedExtendScalars.{u, w, w'} f).obj ((DerivedCategory.singleFunctor _ 0).obj M))) := by
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ _).mapIso
      (derivedExtendScalarsSingleIsoResolution f M (projectiveResolution M)) ≪≫
    (DerivedCategory.homologyFunctorFactors _ _).app _)
  exact (CochainComplex.exactAt_of_isLE _ 0 n hn).isZero_homology

/-- In degree zero, the cohomology of the derived extension of scalars of an `R`-module `M` is the
ordinary extension of scalars `S ⊗_R M`. -/
def homologyZeroDerivedExtendScalarsSingleIso :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} S) 0).obj
        ((derivedExtendScalars.{u, w, w'} f).obj ((DerivedCategory.singleFunctor _ 0).obj M)) ≅
      (ModuleCat.extendScalars.{u, u, u} f).obj M :=
  have := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).isLeftAdjoint
  homologyDerivedExtendScalarsSingleIso f M 0 ≪≫
    (ModuleCat.extendScalars.{u, u, u} f).leftDerivedZeroIsoSelf.app M

/-- **The cohomology of the derived extension of scalars vanishes with `Tor`.** For an `R`-module
`M`, the cohomology of `M ⊗^L_R S` in degree `-n` vanishes exactly when `Tor_n^R(M, S)` does. -/
theorem isZero_homology_derivedExtendScalars_single_iff (n : ℕ) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) (-n)).obj
        ((derivedExtendScalars.{u, w, w'} f).obj ((DerivedCategory.singleFunctor _ 0).obj M))) ↔
      IsZero (((Tor (ModuleCat.{u} R) n).obj M).obj
        ((ModuleCat.restrictScalars.{u} f).obj (ModuleCat.of S S))) := by
  refine (homologyDerivedExtendScalarsSingleIso f M n).isZero_iff.trans (Iff.trans ?_
    ((leftDerivedExtendScalarsIsoTor f n).app M).isZero_iff)
  refine ⟨fun h ↦ (ModuleCat.restrictScalars f).map_isZero h, fun h ↦ ?_⟩
  exact (IsZero.iff_id_eq_zero _).2 ((ModuleCat.restrictScalars f).map_injective (h.eq_of_src _ _))

end TauCeti
