/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Cohomology
public import TauCeti.AlgebraicGeometry.LineBundle.Zariski.Cohomology
public import TauCeti.AlgebraicGeometry.Sites.Big.Etale.Comparison
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Restrict

/-!
# Étale Hilbert 90

For every scheme `X`, `hilbert90` identifies its Picard group with the first
small étale cohomology of `𝔾_m`. The equivalences `zariskiEtaleUnitsH1MulEquiv`
and `etaleFppfUnitsH1MulEquiv` compare the first cohomology of units on the
Zariski, étale and fppf sites. All three use local generators, so the Zariski
comparison takes the inverse of the frame class from `LineBundleClass.unitsH1MulEquiv`.
See Stacks Project, Theorem 59.24.1 (03P8).
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Scheme Sheaf.NonabelianH1

universe u

variable (X : Scheme.{u})

namespace AlgebraicGeometry.Scheme

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass

/-- Étale Hilbert 90 identifies the Picard group with the first small étale cohomology
of `𝔾_m`. In the local-generator convention a bundle maps to the inverse class of its
restricted frame torsor. -/
def hilbert90 : LineBundleClass X ≃* Multiplicative ((GmEtale X).H 1) :=
  (frameTorsorClassMulEquiv
    (etaleTopology_le_proetaleTopology.trans proetaleTopology_le_fpqcTopology)
    zariskiTopology_le_etaleTopology).trans
    (restrictMulEquiv (J := smallEtaleTopology X) (Etale.forget X)
      (GmGrp X etaleTopology
        (etaleTopology_le_proetaleTopology.trans proetaleTopology_le_fpqcTopology)))
    |>.trans (mapMulEquiv X.restrictSmallEtaleGmGrpIso)
    |>.trans (mulEquivSheafH (GmEtale X))
    |>.trans (MulEquiv.inv _)

/-- The comparison sends a bundle to the negative class of its restricted frame torsor. -/
@[simp]
lemma hilbert90_mk (L : InvertibleSheaf X) :
    hilbert90 X (LineBundleClass.mk L) =
      (Multiplicative.ofAdd (equivSheafH (GmEtale X)
        (Sheaf.NonabelianH1.map X.restrictSmallEtaleGmGrpIso.hom
          (Sheaf.NonabelianH1.mk (Sheaf.Torsor.restrict (smallEtaleTopology X) (Etale.forget X)
            (Modules.frameTorsor L.obj
              (etaleTopology_le_proetaleTopology.trans proetaleTopology_le_fpqcTopology)
              zariskiTopology_le_etaleTopology))))))⁻¹ := by
  simp only [hilbert90, MulEquiv.trans_apply, frameTorsorClassMulEquiv_apply,
    frameTorsorClass_mk, restrictMulEquiv_apply, restrict_mk, mapMulEquiv_apply,
    mulEquivSheafH_apply, MulEquiv.inv_apply]

/-- Comparison of Zariski and small étale cohomology of units via the Picard group. -/
def zariskiEtaleUnitsH1MulEquiv :
    Multiplicative (X.regularUnitSheaf.H 1) ≃* Multiplicative ((GmEtale X).H 1) :=
  (MulEquiv.inv _).trans ((unitsH1MulEquiv X).symm.trans (hilbert90 X))

/-- The comparison identifies the two classes of local generators. -/
@[simp↓]
lemma zariskiEtaleUnitsH1MulEquiv_apply (L : LineBundleClass X) :
    zariskiEtaleUnitsH1MulEquiv X (unitsH1MulEquiv X L)⁻¹ = hilbert90 X L := by
  simp [zariskiEtaleUnitsH1MulEquiv]

/-- The Zariski frame class maps to the inverse of the étale class of local generators. -/
@[simp↓]
lemma zariskiEtaleUnitsH1MulEquiv_unitsH1MulEquiv (L : LineBundleClass X) :
    zariskiEtaleUnitsH1MulEquiv X (unitsH1MulEquiv X L) = (hilbert90 X L)⁻¹ := by
  simpa only [map_inv, inv_inv] using zariskiEtaleUnitsH1MulEquiv_apply X L⁻¹

/-- The inverse comparison takes a generator class back to its Zariski class. -/
@[simp↓]
lemma zariskiEtaleUnitsH1MulEquiv_symm_apply (L : LineBundleClass X) :
    (zariskiEtaleUnitsH1MulEquiv X).symm (hilbert90 X L) = (unitsH1MulEquiv X L)⁻¹ :=
  (MulEquiv.symm_apply_eq _).mpr (zariskiEtaleUnitsH1MulEquiv_apply X L).symm

/-- Comparison of small étale and big fppf cohomology of units via the Picard group. -/
def etaleFppfUnitsH1MulEquiv :
    Multiplicative ((GmEtale X).H 1) ≃*
      Multiplicative (Sheaf.H.{u + 1} ((fppfSheafLift X).obj (Gm X)) 1) :=
  (hilbert90 X).symm.trans (lineBundleClassMulEquivFppfH1 X)

/-- The comparison preserves the Picard class. -/
@[simp↓]
lemma etaleFppfUnitsH1MulEquiv_apply (L : LineBundleClass X) :
    etaleFppfUnitsH1MulEquiv X (hilbert90 X L) = lineBundleClassMulEquivFppfH1 X L := by
  simp [etaleFppfUnitsH1MulEquiv]

/-- The inverse comparison recovers the étale class of the same bundle. -/
@[simp↓]
lemma etaleFppfUnitsH1MulEquiv_symm_apply (L : LineBundleClass X) :
    (etaleFppfUnitsH1MulEquiv X).symm (lineBundleClassMulEquivFppfH1 X L) = hilbert90 X L :=
  (MulEquiv.symm_apply_eq _).mpr (etaleFppfUnitsH1MulEquiv_apply X L).symm

end AlgebraicGeometry.Scheme
