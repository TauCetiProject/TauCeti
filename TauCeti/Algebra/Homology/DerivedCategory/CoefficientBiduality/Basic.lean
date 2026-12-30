/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Module.Injective
public import TauCeti.Algebra.Homology.DerivedCategory.DerivedHom.Biduality
public import TauCeti.Algebra.Homology.LinearHomComplex.Bidual
public import TauCeti.Algebra.Homology.ModuleCat.KInjective

import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.MorphismProperty.Basic
import TauCeti.Algebra.Homology.LinearHomComplex.Biduality

/-!
# Derived biduality over self-injective coefficients

The coefficient dual of an object of the derived category of modules is its derived Hom into
the coefficient ring in degree zero, the duality functor `TauCeti.derivedDual` at `R[0]`. The
dual of a K-projective complex is computed by its linear dual complex, naturally in the complex
(`derivedDualCoefficientQObjIso`, `derivedDualCoefficientQObjIso_hom_naturality`). When the ring
is self-injective, the coefficient complex is K-injective. The dual of a cochain model is then
computed by its linear dual complex. The isomorphism `derivedDualCoefficientQhObjIso` intertwines
duality on cochain maps with precomposition, as expressed by
`derivedDualCoefficientQhObjIso_hom_naturality`.

The biduality map `TauCeti.derivedBidual` at `R[0]`, from a derived object to its double
coefficient dual, is then invertible on a cochain model exactly when the signed bidual map into
the double linear dual complex is a quasi-isomorphism
(`isIso_derivedBidual_coefficient_app_Qh_iff`). Hence it is invertible exactly when the cohomology
modules are reflexive, with no boundedness hypothesis (`isIso_derivedBidual_coefficient_app_iff`).
The cohomology calculation is provided by `CochainComplex.quasiIso_bidualHom_iff`.

## References

* D. Hansen, T. Kaletha and J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), Lemma B.1.2(1).
-/

public section

open CategoryTheory DerivedCategory Opposite

noncomputable section

namespace TauCeti

universe u v

variable (R : Type u) [CommRing R] [HasDerivedCategory.{v} (ModuleCat.{u} R)]

local notation "C" => ModuleCat R
local notation "D" => DerivedCategory C
local notation "H" => HomotopyCategory C (ComplexShape.up ℤ)
local notation "q" => HomotopyCategory.quotient C (ComplexShape.up ℤ)
private abbrev coefficientComplex (R : Type u) [CommRing R] : CochainComplex (ModuleCat.{u} R) ℤ :=
  (CochainComplex.singleFunctor _ 0).obj (ModuleCat.of R R)

local notation "S" => coefficientComplex R
local notation "Ω" => Functor.obj (DerivedCategory.singleFunctor C 0) (ModuleCat.of R R)
local notation "G" => derivedDual R Ω

/-- The derived coefficient dual of a K-projective complex, such as a bounded above complex of
projective modules, is represented by its linear dual complex. The ring is arbitrary; compare
`TauCeti.derivedDualCoefficientQhObjIso` for all complexes over a self-injective ring. -/
def derivedDualCoefficientQObjIso (K : CochainComplex (ModuleCat.{u} R) ℤ) [K.IsKProjective] :
    (G).obj (op (Q.obj K)) ≅ Q.obj (CochainComplex.linearDual R K) :=
  ((derivedHom R C).obj (op (Q.obj K))).mapIso
      ((singleFunctorIsoCompQ C 0).app (ModuleCat.of R R)) ≪≫
    derivedHomQObjIsoOfIsKProjective R K _

/-- The comparison `derivedDualCoefficientQObjIso` is the identification of the coefficient dual
with derived Hom into the coefficient ring (`derivedDual_def`), then that of the
coefficient ring in degree zero with the class of a complex, and then the comparison of the derived
Hom out of a K-projective complex with the linear Hom complex. -/
theorem derivedDualCoefficientQObjIso_hom (K : CochainComplex (ModuleCat.{u} R) ℤ)
    [K.IsKProjective] :
    (derivedDualCoefficientQObjIso R K).hom =
      (eqToHom (derivedDual_def R _)).app (op (Q.obj K)) ≫
        ((derivedHom R C).obj (op (Q.obj K))).map
            ((singleFunctorIsoCompQ C 0).hom.app (ModuleCat.of R R)) ≫
          (derivedHomQObjIsoOfIsKProjective R K _).hom := by
  rw [eqToHom_app]
  -- `derivedDual_def` holds by definition, so the transport along it is an identity.
  exact (Category.id_comp _).symm

/-- Under the comparison with linear dual complexes, the derived dual of a map of K-projective
complexes is induced by precomposition. -/
@[reassoc]
theorem derivedDualCoefficientQObjIso_hom_naturality {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    [K.IsKProjective] [L.IsKProjective] (φ : K ⟶ L) :
    (G).map (Q.map φ).op ≫ (derivedDualCoefficientQObjIso R K).hom =
      (derivedDualCoefficientQObjIso R L).hom ≫ Q.map (linearHomComplexPrecomp R φ _) :=
  -- The coefficient dual is the flipped derived Hom at the coefficient complex by definition.
  ((CommSq.mk (((derivedHom R C).map (Q.map φ).op).naturality
      ((singleFunctorIsoCompQ C 0).hom.app (ModuleCat.of R R)))).horiz_comp
    (CommSq.mk (derivedHomQObjIsoOfIsKProjective_hom_naturality_left R φ _).symm)).w.symm

variable [Module.Injective R R]

local notation "I" => kInjectiveReplacement C
local notation "a" => kInjectiveReplacementAdjunction C

private instance coefficientIsKInjective : (S).IsKInjective := by
  let : Injective (ModuleCat.of R R) := Module.injective_object_of_injective_module R R
  exact CochainComplex.isKInjective_of_injective _ 0

/-- The coefficient complex already is K-injective, so its replacement unit is invertible. -/
private def coefficientReplacementIso :
    (q).obj S ≅ (I).obj ((DerivedCategory.singleFunctor C 0).obj (ModuleCat.of R R)) :=
  have : CochainComplex.IsKInjective ((q).obj S).as := coefficientIsKInjective R
  asIso ((a).unit.app ((q).obj S)) ≪≫ (I).mapIso
    ((DerivedCategory.quotientCompQhIso C).app S ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ C 0).app (ModuleCat.of R R)).symm)

/-- Changing the target of the Hom complex out of `K` from the K-injective replacement of `R[0]`
back to `R[0]`. -/
private def replacementTargetIso (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (q).obj (CochainComplex.linearHomComplex R K ((I).obj Ω).as) ≅
      (q).obj (CochainComplex.linearDual R K) :=
  -- The Hom complex `Hom(K, M)` is by definition the value of the Hom bifunctor on the homotopy
  -- category at the classes of `K` and `M` (`linearHomComplexHomotopyFunctor_obj_obj`).
  ((linearHomComplexHomotopyFunctor R C).obj (op ((q).obj K))).mapIso
    (coefficientReplacementIso R).symm

/-- The derived coefficient dual of the image of a cochain complex is represented by its
linear dual complex: the Hom complex into the K-injective replacement of `R[0]`
(`TauCeti.derivedDualQhObjIso`), followed by the homotopy equivalence of that replacement with
`R[0]`. -/
def derivedDualCoefficientQhObjIso (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (G).obj (op (Qh.obj ((q).obj K))) ≅ Qh.obj ((q).obj (CochainComplex.linearDual R K)) :=
  derivedDualQhObjIso R Ω K ≪≫ Qh.mapIso (replacementTargetIso R K)

/-- Under the comparison with linear dual complexes, the derived dual of a cochain map
is induced by precomposition. -/
@[reassoc]
theorem derivedDualCoefficientQhObjIso_hom_naturality
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L) :
    (G).map (Qh.map ((q).map f)).op ≫ (derivedDualCoefficientQhObjIso R K).hom =
      (derivedDualCoefficientQhObjIso R L).hom ≫
        Qh.map ((q).map (linearHomComplexPrecomp R f
          ((CochainComplex.singleFunctor _ 0).obj (ModuleCat.of R R)))) := by
  -- Precomposition with `f` commutes with the change of target along the replacement of `R[0]`.
  have h := ((linearHomComplexHomotopyFunctor R C).map ((q).map f).op).naturality
    (coefficientReplacementIso R).inv
  rw [linearHomComplexHomotopyFunctor_map_app] at h
  -- The K-injective replacement `(I).obj Ω` is by definition the class of its underlying complex,
  -- so the component of precomposition there is `(q).map (linearHomComplexPrecomp R f _)`.
  have h' : (q).map (linearHomComplexPrecomp R f ((I).obj Ω).as) ≫
      (replacementTargetIso R K).hom =
        (replacementTargetIso R L).hom ≫ (q).map (linearHomComplexPrecomp R f S) :=
    h.symm
  rw [derivedDualCoefficientQhObjIso, derivedDualCoefficientQhObjIso, Iso.trans_hom,
    Iso.trans_hom, derivedDualQhObjIso_hom_naturality_assoc, Category.assoc, Functor.mapIso_hom,
    Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp, h']

/-- **Biduality over self-injective coefficients on a cochain model.** For `ω = R[0]` over a
self-injective ring, the biduality map of `TauCeti.derivedBidual` on a cochain complex `K` is
invertible exactly when the signed bidual map `K ⟶ K∨∨` into the double linear dual is a
quasi-isomorphism. -/
theorem isIso_derivedBidual_coefficient_app_Qh_iff (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    IsIso ((derivedBidual R Ω).app (Qh.obj ((q).obj K))) ↔
      QuasiIso (CochainComplex.bidualHom K) := by
  -- The coefficient complex is homotopy equivalent to its K-injective replacement, so the signed
  -- evaluation into that replacement may be computed into `R[0]`.
  obtain ⟨g, hg⟩ := (q).map_surjective (coefficientReplacementIso R).hom
  have : IsIso ((q).map g) := by
    rw [hg]
    infer_instance
  rw [isIso_derivedBidual_app_Qh_iff,
    ← CochainComplex.quasiIso_linearHomComplexEval_iff_of_isIso g,
    CochainComplex.linearHomComplexEval_eq_bidualHom]

/-- Over a self-injective ring `R`, the biduality map `TauCeti.derivedBidual` at `R[0]` is
invertible exactly when every cohomology module is reflexive. -/
theorem isIso_derivedBidual_coefficient_app_iff (X : D) :
    IsIso ((derivedBidual R Ω).app X) ↔
      ∀ n : ℤ, Module.IsReflexive R ((DerivedCategory.homologyFunctor C n).obj X) := by
  let K := (Q : CochainComplex (ModuleCat.{u} R) ℤ ⥤ D).objPreimage X
  let e := (Q : CochainComplex (ModuleCat.{u} R) ℤ ⥤ D).objObjPreimageIso X
  let eh : Qh.obj ((q).obj K) ≅ X := (DerivedCategory.quotientCompQhIso C).app K ≪≫ e
  rw [NatTrans.isIso_app_iff_of_iso (derivedBidual R Ω) eh.symm,
    isIso_derivedBidual_coefficient_app_Qh_iff, CochainComplex.quasiIso_bidualHom_iff]
  apply forall_congr'
  intro n
  let Hn := DerivedCategory.homologyFunctor C n
  let e' : Hn.obj X ≅ K.homology n :=
    Hn.mapIso e.symm ≪≫ (DerivedCategory.homologyFunctorFactors C n).app K
  exact ⟨fun _ ↦ Module.equiv e'.toLinearEquiv.symm,
    fun _ ↦ Module.equiv e'.toLinearEquiv⟩

end TauCeti
