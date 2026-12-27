/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Monoidal.Tor
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Abelian.Projective.Extend
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.ChangeOfRings
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Map
import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic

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

## Main results

* `TauCeti.isZero_homology_derivedExtendScalars_single`: `M ⊗^L_R S` has no cohomology in positive
  degrees.
* `TauCeti.isZero_homology_derivedExtendScalars_single_iff`: its cohomology in degree `-n` vanishes
  exactly when `Tor_n^R(M, S)` does.
* `RingHom.isIso_derivedExtendScalarsSingleHom_app_iff`: the canonical comparison from derived to
  ordinary extension of scalars on a module is invertible exactly when all higher Tor groups vanish.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe w w' u

namespace TauCeti

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]
  (M : ModuleCat.{u} R)

/-- The derived extension of scalars of a module, computed on a projective resolution. -/
private def derivedExtendScalarsSingleIsoResolution (P : ProjectiveResolution M) :
    (derivedExtendScalars.{u, w, w'} f).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      DerivedCategory.Q.obj (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex
        (.up ℤ)).obj P.cochainComplex) :=
  (derivedExtendScalars f).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M ≪≫
      (asIso (DerivedCategory.Q.map P.π')).symm) ≪≫
    derivedExtendScalarsKFlatIso f P.cochainComplex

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
    -- `cochainComplex` is by definition the extension by zero of `complex`
    HomologicalComplex.mapExtendHomologyIso (ModuleCat.extendScalars.{u, u, u} f)
      (projectiveResolution M).complex ComplexShape.embeddingDownNat (j := n) (by simp) ≪≫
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

namespace RingHom

open TauCeti DerivedCategory

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]
  (M : ModuleCat.{u} R)

/-- The comparison from derived to ordinary extension of scalars induces a bijection on maps
into any module placed in the same degree as the input. -/
lemma bijective_precomp_derivedExtendScalarsSingleHom_app (n : ℤ) (N : ModuleCat.{u} S) :
    Function.Bijective (fun g : (singleFunctor _ n).obj ((ModuleCat.extendScalars f).obj M) ⟶
        (singleFunctor _ n).obj N ↦
      (f.derivedExtendScalarsSingleHom.{u, w, w'} n).app M ≫ g) := by
  let e := (ModuleCat.restrictScalars.{u} f).mapDerivedCategorySingleFunctor n
  let a := ModuleCat.extendRestrictScalarsAdj.{u, u, u} f
  let b := derivedExtendScalarsAdj.{u, w, w'} f
  let H := Functor.FullyFaithful.ofFullyFaithful (singleFunctor (ModuleCat.{u} R) n)
  let K := Functor.FullyFaithful.ofFullyFaithful (singleFunctor (ModuleCat.{u} S) n)
  rw [← Function.Bijective.of_comp_iff' (b.homEquiv _ _).bijective,
    ← Function.Bijective.of_comp_iff _ (K.map_bijective _ _)]
  have h (g : (ModuleCat.extendScalars f).obj M ⟶ N) :
      b.homEquiv _ _ ((f.derivedExtendScalarsSingleHom n).app M ≫ (singleFunctor _ n).map g) =
        (singleFunctor _ n).map (a.homEquiv _ _ g) ≫ e.inv.app N := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_comp,
      Category.assoc,
      f.derivedExtendScalarsAdj_unit_app_comp_derivedExtendScalarsSingleHom_app_assoc]
    exact congrArg (_ ≫ ·) (e.inv.naturality g).symm
  simp only [Function.comp_def, h]
  exact (e.symm.app N).homToEquiv.bijective.comp
    ((H.map_bijective _ _).comp (a.homEquiv M N).bijective)

/-- Derived extension of scalars agrees with ordinary extension on a module exactly when all its
positive Tor groups with the target ring vanish. The map tested here is the canonical comparison. -/
theorem isIso_derivedExtendScalarsSingleHom_app_iff :
    IsIso ((f.derivedExtendScalarsSingleHom.{u, w, w'} 0).app M) ↔
      ∀ n : ℕ, IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj M).obj
        ((ModuleCat.restrictScalars.{u} f).obj (ModuleCat.of S S))) := by
  let X := (derivedExtendScalars.{u, w, w'} f).obj ((singleFunctor _ 0).obj M)
  let φ := (f.derivedExtendScalarsSingleHom.{u, w, w'} 0).app M
  simp only [← isZero_homology_derivedExtendScalars_single_iff.{w, w'}]
  constructor
  · intro h n
    exact IsZero.of_iso (isZero_of_isGE
      ((singleFunctor _ 0).obj ((ModuleCat.extendScalars f).obj M)) 0 _ (by lia))
      ((homologyFunctor _ _).mapIso (asIso φ))
  intro h
  have : X.IsLE 0 := (isLE_iff _ _).2 fun _ hi ↦
    isZero_homology_derivedExtendScalars_single f M hi
  have : X.IsGE 0 := by
    refine (isGE_iff _ _).2 fun i hi ↦ ?_
    obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hi.le
    cases n with
    | zero => lia
    | succ n => exact h n
  obtain ⟨N, ⟨e⟩⟩ := X.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
  obtain ⟨g, hg⟩ := (f.bijective_precomp_derivedExtendScalarsSingleHom_app M 0 N).surjective e.hom
  dsimp only at hg
  have hi : φ ≫ g ≫ e.inv = 𝟙 _ := by
    rw [← Category.assoc, hg]
    exact e.hom_inv_id
  refine ⟨g ≫ e.inv, hi, ?_⟩
  apply (f.bijective_precomp_derivedExtendScalarsSingleHom_app M 0 _).injective
  dsimp only
  rw [← Category.assoc, hi, Category.id_comp, Category.comp_id]

end RingHom
