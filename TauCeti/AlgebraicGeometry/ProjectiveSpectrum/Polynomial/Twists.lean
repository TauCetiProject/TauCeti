/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ZeroLocus
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
public import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import TauCeti.AlgebraicGeometry.Modules.Pullback.Congr

/-!
# Pullback of twists to polynomial projective quotients

The ambient twist is finite locally free (`projectiveTwist`), with underlying module sheaf
given by `projectiveTwist_obj`. Its canonical pullback along a projective quotient is the twist
defined by the quotient grading.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme.Modules TauCeti.AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.Proj

/-- The twist on polynomial projective space as a finite locally free sheaf. -/
def projectiveTwist (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :
    FiniteLocallyFreeSheaf (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) := by
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
  let M := twistingSheaf A d
  have h := isInvertible_twistingSheaf_of_iSup_eq_top (𝒜 := A)
    (fun i : ULift.{u} (Fin (n + 1)) ↦ MvPolynomial.X i.down)
    (fun i ↦ MvPolynomial.X_mem_homogeneousSubmodule i.down)
    ((Function.Surjective.iSup_comp ULift.down_surjective
      (fun j ↦ basicOpen A (MvPolynomial.X j))).trans
      (iSup_basicOpen_eq_top A MvPolynomial.X (MvPolynomial.irrelevant_eq_span_X _ _).le))
    d
  exact ⟨M, (Proj A).isInvertible_le_isFiniteLocallyFree M h⟩

/-- The underlying sheaf of the polynomial projective twist is the twisting sheaf. -/
@[simp]
theorem projectiveTwist_obj (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :
    (projectiveTwist R n d).obj =
      twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d := (rfl)

end AlgebraicGeometry.Proj

namespace HomogeneousIdeal

variable {R : Type u} [CommRing R] {n : ℕ}
  (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) (d : ℤ)

local notation "A₀" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

local notation "hf" =>
  (irrelevant_le_map_of_surjective _ I.quotientGradingMk_surjective)

/-- The twist on the quotient is the pullback of the ambient twist. -/
def pullbackProjιTwistingSheafIso : (pullback I.projι).obj (Proj.twistingSheaf A₀ d) ≅
    Proj.twistingSheaf I.quotientGrading d :=
  (pullbackCongr I.projι_def).app _ ≪≫
    Proj.pullbackTwistingSheafIso I.quotientGradingMk hf
    MvPolynomial.X MvPolynomial.X_mem_homogeneousSubmodule
    (Proj.iSup_basicOpen_eq_top A₀ MvPolynomial.X (MvPolynomial.irrelevant_eq_span_X _ _).le) d

/-- The isomorphism of twists is induced by the quotient map on the graded rings. -/
@[simp]
theorem pullbackProjιTwistingSheafIso_hom : (I.pullbackProjιTwistingSheafIso d).hom =
    (pullbackCongr I.projι_def).hom.app _ ≫
      Proj.pullbackTwistingSheafMap I.quotientGradingMk hf d := by
  rw [pullbackProjιTwistingSheafIso, Iso.trans_hom, Iso.app_hom,
    Proj.pullbackTwistingSheafIso_hom]

/-- The transported quotient map of twists is the transpose of the pullback comparison. -/
@[reassoc]
theorem unit_app_comp_pushforward_map_pullbackProjιTwistingSheafIso_hom :
    (pullbackPushforwardAdjunction I.projι).unit.app (Proj.twistingSheaf A₀ d) ≫
      (pushforward I.projι).map (I.pullbackProjιTwistingSheafIso d).hom =
    Proj.twistingSheafMap I.quotientGradingMk hf d ≫ (pushforwardCongr I.projι_def).inv.app _ := by
  rw [pullbackProjιTwistingSheafIso_hom, unit_comp_pushforward_map_pullbackCongr_hom_app,
    Proj.unit_app_comp_pushforward_map_pullbackTwistingSheafMap_assoc]

end HomogeneousIdeal
