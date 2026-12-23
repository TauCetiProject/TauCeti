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
and `etaleFppfUnitsH1MulEquiv` compare small Zariski, small étale and big fppf
cohomology in degree one via the Picard group.

Units act on frames by precomposition with the inverse. Passing to local generators
therefore inverts the frame class. The étale and fppf equivalences use local generators,
whereas `LineBundleClass.unitsH1MulEquiv` gives the Zariski frame class.

## References

* [Stacks Project, Theorem 59.24.1 (03P8)](https://stacks.math.columbia.edu/tag/03P8).
* [Stacks Project, Lemma 21.6.1 (040E)](https://stacks.math.columbia.edu/tag/040E),
  the torsor of local generators.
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
    (restrictMulEquiv (J := smallEtaleTopology X) (Etale.forget X) _)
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

/-- The Zariski frame class maps to the inverse of the étale class of local generators. -/
@[simp↓]
lemma zariskiEtaleUnitsH1MulEquiv_unitsH1MulEquiv (L : LineBundleClass X) :
    zariskiEtaleUnitsH1MulEquiv X (unitsH1MulEquiv X L) = (hilbert90 X L)⁻¹ := by
  simp [zariskiEtaleUnitsH1MulEquiv]

/-- The inverse comparison sends the étale class of local generators to the inverse of the
Zariski frame class. -/
@[simp↓]
lemma zariskiEtaleUnitsH1MulEquiv_symm_hilbert90 (L : LineBundleClass X) :
    (zariskiEtaleUnitsH1MulEquiv X).symm (hilbert90 X L) = (unitsH1MulEquiv X L)⁻¹ := by
  rw [MulEquiv.symm_apply_eq, map_inv, zariskiEtaleUnitsH1MulEquiv_unitsH1MulEquiv, inv_inv]

/-- Comparison of small étale and big fppf cohomology of units via the Picard group. -/
def etaleFppfUnitsH1MulEquiv :
    Multiplicative ((GmEtale X).H 1) ≃*
      Multiplicative (Sheaf.H.{u + 1} ((fppfSheafLift X).obj (Gm X)) 1) :=
  (hilbert90 X).symm.trans (lineBundleClassMulEquivFppfH1 X)

/-- The comparison preserves the Picard class. -/
@[simp↓]
lemma etaleFppfUnitsH1MulEquiv_hilbert90 (L : LineBundleClass X) :
    etaleFppfUnitsH1MulEquiv X (hilbert90 X L) = lineBundleClassMulEquivFppfH1 X L := by
  simp [etaleFppfUnitsH1MulEquiv]

/-- The inverse comparison recovers the étale class of the same bundle. -/
@[simp↓]
lemma etaleFppfUnitsH1MulEquiv_symm_lineBundleClassMulEquivFppfH1 (L : LineBundleClass X) :
    (etaleFppfUnitsH1MulEquiv X).symm (lineBundleClassMulEquivFppfH1 X L) = hilbert90 X L :=
  (MulEquiv.symm_apply_eq _).mpr (etaleFppfUnitsH1MulEquiv_hilbert90 X L).symm

end AlgebraicGeometry.Scheme
