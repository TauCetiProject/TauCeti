/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling.Laurent
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Laurent difference connections on a family over the projective line

The shift on the first factor of `𝔾ₘ × ℙ¹` fixes the projection to the second factor.
Thus every twist on the base gives a pole-free difference connection. The section at
one detects its underlying bundle even though the shift can move the section.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.projectiveLine

open RelativeDifferenceConnection

universe u

noncomputable section

variable (R : Type u) [CommRing R] (q : Rˣ)

local notation "p" => projectiveLine R ↘ Spec (CommRingCat.of R)

local notation "ℒ" m => (ObjectProperty.FullSubcategory.mk
  (Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) m) inferInstance :
    InvertibleSheaf (projectiveLine R))

local notation "E" m => Functor.obj (InvertibleSheaf.toFiniteLocallyFree (projectiveLine R)) (ℒ m)

/-- The natural pole-free shift on the pullback of `𝒪(m)`. -/
def laurentTwist (m : ℤ) : RelativeDifferenceConnection (laurentShift R q p) ⊤ :=
  ofPullbackInvariant (laurentProjection R p) (laurentShift_projection R q p) ⊤ (E m)

lemma laurentTwist_def (m : ℤ) :
    laurentTwist R q m =
      ofPullbackInvariant (laurentProjection R p) (laurentShift_projection R q p) ⊤ (E m) := (rfl)

/-- The shift connections distinguish all twists on the base. -/
@[simp] theorem nonempty_iso_laurentTwist_iff [Nontrivial R] (m d : ℤ) :
    Nonempty (laurentTwist R q m ≅ laurentTwist R q d) ↔ m = d := by
  rw [laurentTwist_def, laurentTwist_def, nonempty_iso_ofPullbackInvariant_iff]
  rw [← (ObjectProperty.fullyFaithfulι _).nonempty_iso_obj_iff]
  exact nonempty_iso_twistingSheaf_iff_eq R m d

/-- Over a nonzero ring, the underlying line bundle of `laurentTwist R q m` is trivial
exactly when `m = 0`. In particular, the pullback of `𝒪(1)` is nontrivial. -/
@[simp] theorem nonempty_iso_laurentTwist_free_iff [Nontrivial R] (m : ℤ) :
    Nonempty ((laurentTwist R q m).sheaf ≅ FiniteLocallyFreeSheaf.free _ PUnit.{u+1}) ↔
      m = 0 := by
  rw [laurentTwist_def, ofPullbackInvariant_sheaf,
    FiniteLocallyFreeSheaf.nonempty_iso_pullback_free_iff_of_isSplitEpi]
  let a : (E 0) ≅ FiniteLocallyFreeSheaf.free (projectiveLine R) PUnit.{u+1} :=
    ObjectProperty.isoMk _ ((Proj.unitIsoTwistingSheafZero _).symm ≪≫
      (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)
  rw [(Iso.isoCongrRight a.symm).nonempty_congr,
    ← (ObjectProperty.fullyFaithfulι _).nonempty_iso_obj_iff]
  exact nonempty_iso_twistingSheaf_iff_eq R m 0

end

end TauCeti.AlgebraicGeometry.projectiveLine
