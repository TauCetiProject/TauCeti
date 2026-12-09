/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Twisting sheaves on the projective line

Coefficient extension preserves twists and their standard chart generators.
On chart overlaps the transition formulas specialize the graded identities to the
homogeneous coordinates of the projective line.
-/

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization Opposite
open Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "P" => projectiveLine R
local notation "D" i => Proj.basicOpen 𝒜 (coord R i)

/-- Extension of the coefficient ring on the projective line preserves twists. -/
noncomputable def pullbackBaseChangeProjectionTwistingSheafIso
    (S : Type u) [CommRing S] [Algebra R S] (m : ℤ) :
    (pullback (baseChangeProjection R S)).obj (Proj.twistingSheaf 𝒜 m) ≅
      Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)) m :=
  (pullbackCongr (baseChangeProjection_eq_map R S)).app _ ≪≫
    Proj.pullbackTwistingSheafIso (coefficientMap R S) (coefficientMap_irrelevant R S)
      (coord R) (coord_mem R) (iSup_basicOpen_coord_eq_top R) m

variable (S : Type u) [CommRing S] [Algebra R S]

local notation "ℬ" => SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)
local notation "F" => Proj.map (coefficientMap R S) (coefficientMap_irrelevant R S)

/-- The base-change projection pulls a standard chart back to its extended chart. -/
@[simp]
theorem baseChangeProjection_preimage_basicOpen_coord (i : Fin 2) :
    (baseChangeProjection R S) ⁻¹ᵁ (D i) = Proj.basicOpen ℬ (coord S i) := by
  rw [baseChangeProjection_eq_map, Proj.map_preimage_basicOpen, coefficientMap_coord]

private theorem generator_under_pullbackCongr (m : ℤ) (i : Fin 2)
    (f : projectiveLine S ⟶ projectiveLine R) (h : f = F) :
    ((pullbackCongr h).app _ ≪≫
      Proj.pullbackTwistingSheafIso (coefficientMap R S) (coefficientMap_irrelevant R S)
        (coord R) (coord_mem R) (iSup_basicOpen_coord_eq_top R) m).hom.app (f ⁻¹ᵁ D i)
      (f.pullbackSections (Proj.twistingSheaf 𝒜 m) (D i)
        (Proj.twistingSheaf.chartGenerator m (coord R i) (coord_mem R i) (D i) le_rfl)) =
      Proj.twistingSheaf.chartGenerator m (coord S i) (coord_mem S i) (f ⁻¹ᵁ D i)
        (by rw [h, Proj.map_preimage_basicOpen, coefficientMap_coord]) := by
  subst f
  rw [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Iso.app_hom]
  rw [← Scheme.Hom.pullbackSectionsLE_self]
  rw [Scheme.Hom.pullbackSectionsLE_congr, Scheme.Hom.pullbackSectionsLE_self,
    Proj.pullbackTwistingSheafIso_hom, Proj.pullbackTwistingSheafMap_app_pullbackSections]
  simpa only [coefficientMap_coord R S i] using
    Proj.twistingSheaf.comap_chartGenerator (coefficientMap R S) (coefficientMap_irrelevant R S)
      m (coord_mem R i) le_rfl Set.Subset.rfl

/-- The coefficient-extension isomorphism sends each pulled-back chart generator to the
corresponding generator over the extended coefficients. -/
@[simp]
theorem pullbackBaseChangeProjectionTwistingSheafIso_hom_app_generator (m : ℤ) (i : Fin 2) :
    (pullbackBaseChangeProjectionTwistingSheafIso R S m).hom.app
      ((baseChangeProjection R S) ⁻¹ᵁ D i)
      ((baseChangeProjection R S).pullbackSections (Proj.twistingSheaf 𝒜 m) (D i)
        (Proj.twistingSheaf.chartGenerator m (coord R i) (coord_mem R i) (D i) le_rfl)) =
      Proj.twistingSheaf.chartGenerator m (coord S i) (coord_mem S i)
        ((baseChangeProjection R S) ⁻¹ᵁ D i)
        (baseChangeProjection_preimage_basicOpen_coord R S i).le := by
  rw [pullbackBaseChangeProjectionTwistingSheafIso]
  exact generator_under_pullbackCongr R S m i _ (baseChangeProjection_eq_map R S)

/-- On the overlap, the generator at the other coordinate equals the chosen generator times
the `n`th power of the restricted affine coordinate. -/
theorem chartGenerator_transition (n : ℕ) (i : Fin 2) (V : (P).Opens)
    (hi : V ≤ D i) (hj : V ≤ D i.rev) :
    Proj.twistingSheaf.chartGenerator (n : ℤ) (coord R i.rev) (coord_mem R i.rev) V hj =
      ((P).presheaf.map (homOfLE hi).op (affineCoordinate R i)) ^ n •
        Proj.twistingSheaf.chartGenerator (n : ℤ) (coord R i) (coord_mem R i) V hi := by
  rw [affineCoordinate_def, awayEquivPolynomial_symm_X]
  exact Proj.twistingSheaf.chartGenerator_transition n (coord_mem R i) (coord_mem R i.rev) V hi hj

/-- On the overlap, the degree `-n` generator at coordinate `i` equals the other generator times
the `n`th power of the restricted affine coordinate. -/
theorem chartGenerator_neg_transition (n : ℕ) (i : Fin 2) (V : (P).Opens)
    (hi : V ≤ D i) (hj : V ≤ D i.rev) :
    Proj.twistingSheaf.chartGenerator (-(n : ℤ)) (coord R i) (coord_mem R i) V hi =
      ((P).presheaf.map (homOfLE hi).op (affineCoordinate R i)) ^ n •
        Proj.twistingSheaf.chartGenerator (-(n : ℤ)) (coord R i.rev) (coord_mem R i.rev) V hj := by
  rw [affineCoordinate_def, awayEquivPolynomial_symm_X]
  exact Proj.twistingSheaf.chartGenerator_neg_transition n
    (coord_mem R i) (coord_mem R i.rev) V hi hj

end TauCeti.AlgebraicGeometry.projectiveLine
