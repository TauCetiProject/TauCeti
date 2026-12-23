/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Etale.Cohomology
public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic

/-!
# Étale units on affine schemes and the projective line

The affine Picard comparison and the degree classification on the projective line
compute small étale cohomology via Hilbert 90 (Stacks Project, 03P8).
-/

public noncomputable section

open AlgebraicGeometry Scheme

universe u

namespace AlgebraicGeometry.Scheme

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass

variable (X : Scheme.{u}) [IsAffine X]

/-- On an affine scheme, first étale cohomology of units is the Picard group of global sections. -/
def etaleUnitsH1MulEquivPicOfIsAffine :
    Multiplicative ((GmEtale X).H 1) ≃* CommRing.Pic Γ(X, ⊤) :=
  (hilbert90 X).symm.trans (equivPicOfIsAffine X)

@[simp↓]
lemma etaleUnitsH1MulEquivPicOfIsAffine_apply (L : LineBundleClass X) :
    etaleUnitsH1MulEquivPicOfIsAffine X (hilbert90 X L) = equivPicOfIsAffine X L := by
  rw [etaleUnitsH1MulEquivPicOfIsAffine, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

@[simp]
lemma etaleUnitsH1MulEquivPicOfIsAffine_symm_apply (L : CommRing.Pic Γ(X, ⊤)) :
    (etaleUnitsH1MulEquivPicOfIsAffine X).symm L =
      hilbert90 X ((equivPicOfIsAffine X).symm L) := by
  rw [etaleUnitsH1MulEquivPicOfIsAffine, MulEquiv.symm_trans_apply, MulEquiv.symm_symm]

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry.LineBundleClass

/-- On a spectrum, first étale cohomology of units is the Picard group of the base ring. -/
def specEtaleUnitsH1MulEquivPic (R : Type u) [CommRing R] :
    Multiplicative ((GmEtale (Spec (.of R))).H 1) ≃* CommRing.Pic R :=
  (hilbert90 (Spec (.of R))).symm.trans (specEquivPic R)

@[simp↓]
lemma specEtaleUnitsH1MulEquivPic_apply (R : Type u) [CommRing R]
    (L : LineBundleClass (Spec (.of R))) :
    specEtaleUnitsH1MulEquivPic R (hilbert90 _ L) = specEquivPic R L := by
  rw [specEtaleUnitsH1MulEquivPic, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

@[simp]
lemma specEtaleUnitsH1MulEquivPic_symm_apply (R : Type u) [CommRing R]
    (L : CommRing.Pic R) :
    (specEtaleUnitsH1MulEquivPic R).symm L = hilbert90 _ ((specEquivPic R).symm L) := by
  rw [specEtaleUnitsH1MulEquivPic, MulEquiv.symm_trans_apply, MulEquiv.symm_symm]

/-- On the projective line over a field the degree identifies first étale
cohomology of units with the integers. -/
def projectiveLineEtaleUnitsH1Equiv (k : Type u) [Field k] :
    (GmEtale (projectiveLine k)).H 1 ≃+ ℤ :=
  (MulEquiv.toAdditiveLeft (hilbert90 _)).symm.trans
    (projectiveLine.picardDegreeEquiv k)

@[simp↓]
lemma projectiveLineEtaleUnitsH1Equiv_apply (k : Type u) [Field k]
    (L : LineBundleClass (projectiveLine k)) :
    projectiveLineEtaleUnitsH1Equiv k (hilbert90 _ L).toAdd =
      projectiveLine.picardDegreeEquiv k (Additive.ofMul L) := by
  simp [projectiveLineEtaleUnitsH1Equiv, MulEquiv.toAdditiveLeft]

/-- The inverse sends an integer to the étale class of the corresponding twist. -/
@[simp]
lemma projectiveLineEtaleUnitsH1Equiv_symm_apply (k : Type u) [Field k] (n : ℤ) :
    (projectiveLineEtaleUnitsH1Equiv k).symm n =
      (hilbert90 _ (projectiveLine.twistingSheafClass k n)).toAdd := by
  rw [AddEquiv.symm_apply_eq, projectiveLineEtaleUnitsH1Equiv_apply,
    projectiveLine.twistingSheafClass_eq_mk, ← projectiveLine.picardDegreeEquiv_symm_apply,
    AddEquiv.apply_symm_apply]

end TauCeti.AlgebraicGeometry.LineBundleClass
