/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.Exactness
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Pullback of complexes of associated sheaves

A map of complexes of modules that is a quasi-isomorphism after every scalar extension
remains a quasi-isomorphism after sheafification and pullback to any scheme over the spectrum.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- Sheafifying the homology after extending scalars agrees with taking homology after
pulling back the associated-sheaf complex. -/
def tildeHomologyPullbackIso {A B : CommRingCat.{u}} {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{u} A) c) (φ : A ⟶ B) (q : ι) :
    tilde ((((ModuleCat.extendScalars φ.hom).mapHomologicalComplex c).obj K).homology q) ≅
      ((((tilde.functor A).mapHomologicalComplex c ⋙
        (Scheme.Modules.pullback (Spec.map φ)).mapHomologicalComplex c).obj K).homology q) := by
  let P := ((ModuleCat.extendScalars φ.hom).mapHomologicalComplex c).obj K
  let e := Functor.mapHomologicalComplexCompIso (tildeFunctorCompPullbackIso φ) c
  exact ((P.sc q).mapHomologyIso (tilde.functor B)).symm ≪≫
    (HomologicalComplex.homologyMapIso (e.app K) q).symm

/-- The homology comparison first inverts the mapped-homology comparison and then inverts the
homology of the termwise tilde-pullback comparison. -/
theorem tildeHomologyPullbackIso_hom {A B : CommRingCat.{u}} {ι : Type*}
    {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{u} A) c) (φ : A ⟶ B) (q : ι) :
    let P := ((ModuleCat.extendScalars φ.hom).mapHomologicalComplex c).obj K
    let e := Functor.mapHomologicalComplexCompIso (tildeFunctorCompPullbackIso φ) c
    (tildeHomologyPullbackIso K φ q).hom =
      ((P.sc q).mapHomologyIso (tilde.functor B)).inv ≫
        (HomologicalComplex.homologyMapIso (e.app K) q).inv :=
  (rfl)

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

/-- A scalar-extension-stable quasi-isomorphism of complexes on `Spec R` remains a
quasi-isomorphism after pullback to any scheme. -/
theorem quasiIso_pullback_tilde_of_quasiIso_extendScalars
    {R : CommRingCat.{u}} {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex (ModuleCat.{u} R) c} (φ : K ⟶ L)
    (hφ : ∀ (A : CommRingCat.{u}) (f : R ⟶ A),
      QuasiIso (((ModuleCat.extendScalars f.hom).mapHomologicalComplex c).map φ))
    {Y : Scheme.{u}} (g : Y ⟶ Spec R) :
    QuasiIso (((tilde.functor R).mapHomologicalComplex c ⋙
      (pullback g).mapHomologicalComplex c).map φ) := by
  refine quasiIso_of_forall_isAffineOpen _ fun W hW ↦ ?_
  let f := Spec.preimage (hW.fromSpec ≫ g)
  let F := tilde.functor R
  let P := pullback g
  let Q := restrictFunctor W.ι
  let E := ModuleCat.extendScalars f.hom
  let T := tilde.functor (Y.presheaf.obj (Opposite.op W)) ⋙ pullback hW.isoSpec.hom
  let eF := Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ P)) c) (Q.mapHomologicalComplex c) ≪≫
    Functor.mapHomologicalComplexCompIso (Functor.associator F P Q) c
  let eT := Functor.mapHomologicalComplexCompIso (Iso.refl (E ⋙ T)) c
  let e := eF ≪≫ NatIso.mapHomologicalComplex (restrictPullbackTildeIso g hW) c ≪≫ eT.symm
  apply (NatIso.quasiIso_map_iff e φ).2
  have : QuasiIso ((E.mapHomologicalComplex c).map φ) := hφ _ f
  rw [Functor.comp_map]
  exact HomologicalComplex.quasiIso_map_of_preservesHomology _ _

end AlgebraicGeometry.Scheme.Modules
