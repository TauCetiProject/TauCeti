/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.Ideles.GaloisModule
public import TauCeti.NumberTheory.ClassFieldTheory.Global.PlacewiseCohomology
import TauCeti.NumberTheory.ClassFieldTheory.ClassField
import TauCeti.NumberTheory.ClassFieldTheory.Formation.ContinuousCohomology
import TauCeti.NumberTheory.ClassFieldTheory.Global.Semilocal.DegreeThree

/-!
# The third cohomology of the ideles

For a finite Galois extension `K/F` of number fields with group `G`, a class of `H³(G, I_K)` is
zero when all its semi-local components are zero
(`eq_zero_of_forall_groupCohomology_map_semilocal_eq_zero`). The semi-local `H³` vanish at every
place, so `H³(G, I_K)` vanishes.

The same then holds for every finite layer of the idele formation, and in the limit
`H³(G_K, I_{Kˢ}) = 0` for the absolute Galois group `G_K` of a number field `K`.

## Main results

* `TauCeti.ClassFieldTheory.subsingleton_groupCohomology_three_idelesRep`: `H³(G, I_K)` vanishes.
* `TauCeti.ClassFieldTheory.NormalLayer.subsingleton_H3_ideleFormation`: `H³` of every layer of
  the idele formation vanishes.
* `TauCeti.ClassFieldTheory.subsingleton_h3_ideleCoeff`: `H³(G_K, I_{Kˢ}) = 0`.

## References

* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VII, §11.
-/

public section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

/-! ### Finite Galois extensions -/

section FiniteExtension

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- For a finite Galois extension `K/F` of number fields with group `G`, the third cohomology
`H³(G, I_K)` of the ideles vanishes. -/
theorem subsingleton_groupCohomology_three_idelesRep :
    Subsingleton (groupCohomology (idelesRep F K) 3) :=
  subsingleton_of_forall_eq 0 fun _ ↦ eq_zero_of_forall_groupCohomology_map_semilocal_eq_zero K 3
    (fun v ↦ (HeightOneSpectrum.subsingleton_groupCohomology_three_semilocalUnitsRep v).elim _ _)
    (fun w ↦ (InfinitePlace.subsingleton_groupCohomology_three_infiniteSemilocalUnitsRep w
      ).elim _ _)

end FiniteExtension

/-! ### The layers and the absolute Galois group -/

section Absolute

open CategoryTheory IntermediateField TauCeti.ContCohomology

variable (K : Type) [Field K] [NumberField K]

variable {K} in
/-- **The third cohomology of every layer of the idele formation vanishes**: with `F` and `L` the
fixed fields of the ground and the top subgroup, it is `H³(Gal(L/F), I_L)`. -/
theorem NormalLayer.subsingleton_H3_ideleFormation (Lay : NormalLayer (AbsoluteGaloisGroup K)) :
    Subsingleton (Lay.H (ideleFormation K) 3) := by
  have hle : fixedField Lay.ground.toSubgroup ≤ fixedField Lay.top.toSubgroup :=
    fixedField_le (OpenSubgroup.toSubgroup_le.2 Lay.top_le_ground)
  have : NumberField (fixedField Lay.ground.toSubgroup) := .of_module_finite K _
  have : NumberField (fixedField Lay.top.toSubgroup) := .of_module_finite K _
  let := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (fixedField Lay.ground.toSubgroup) (fixedField Lay.top.toSubgroup)
      (SeparableClosure K) := .of_algebraMap_eq fun _ ↦ rfl
  have := Lay.isGalois_of_fixedField rfl rfl
  have := subsingleton_groupCohomology_three_idelesRep (fixedField Lay.ground.toSubgroup)
    (fixedField Lay.top.toSubgroup)
  exact (Lay.ideleCohomologyEquiv rfl
    (Lay.coe_galEquivOfFixedField_mk_apply rfl rfl) 3).injective.subsingleton

/-- **`H³(G_K, I_{Kˢ}) = 0`** for the ideles of the separable closure of a number field `K`. -/
theorem subsingleton_h3_ideleCoeff :
    Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (IdeleCoeff K))) :=
  ((ideleFormation K).subsingleton_continuousCohomology_ofDiscreteModule_iff_of_addEquiv
    (ideleCoeffEquivIdeleFormation K) (ideleCoeffEquivIdeleFormation_smul K) 3).2 <|
      (ideleFormation K).subsingleton_continuousCohomology_of_forall_ofOpenNormal 3 fun V ↦
        (NormalLayer.ofOpenNormal V).subsingleton_H3_ideleFormation

end Absolute

end TauCeti.ClassFieldTheory
