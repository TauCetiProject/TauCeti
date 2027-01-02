/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Extension.ResidueField
public import TauCeti.FieldTheory.FunctionField.Place.TameValue

/-!
# Residues and tame values along an extension of places

Let `F' / k'` be a field extension lying over `F / k`, with `F'` algebraic over `F`, and let `P'` be
a place of `F' / k'` over the place `P` of `F / k`. A function of `F` that is a unit at `P` has the
same residue at `P'` as at `P`, in the larger residue field, and the tame value at `P'` of two
functions of `F` is the `e(P' ∣ P)`-th power of their tame value at `P`.

## Main results

* `TauCeti.Place.residueUnit_map_algebraMap_restrict`: the residue of a function of `F` at a place
  above `P` is its residue at `P`.
* `TauCeti.Place.tameValue_map_algebraMap_restrict`: the ramification formula for tame values.

## References

* C. Weibel, *The K-book*, Remark III.6.3.1.
-/

public section

namespace TauCeti.Place

variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
  [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
  [IsScalarTower k k' F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F']

/-- **The residue of a function of `F` at a place `P'` above `P`** is its residue at `P`, seen in
the larger residue field: `u(P') = u(P)` for `u ∈ Fˣ` of order zero at `P = P' ∩ F`. -/
theorem residueUnit_map_algebraMap_restrict (P' : Place k' F') {u : Fˣ}
    (hu : (P'.restrict k F).ord (u : F) = 0) :
    P'.residueUnit (Units.map (algebraMap F F' : F →* F') u)
        (by simp [ord_algebraMap_restrict k F P', hu]) =
      Units.map (algebraMap (P'.restrict k F).ResidueField P'.ResidueField :
        (P'.restrict k F).ResidueField →* P'.ResidueField)
          ((P'.restrict k F).residueUnit u hu) := by
  ext
  simp only [coe_residueUnit, Units.coe_map, MonoidHom.coe_ofClass]
  exact (algebraMap_residueField_residue k F P' ⟨u, _⟩ _).symm

/-- **The ramification formula for tame values**: the tame value at a place `P'` of `F'` of two
functions of `F` is the `e(P' ∣ P)`-th power of their tame value at the place `P` below `P'`. -/
theorem tameValue_map_algebraMap_restrict (P' : Place k' F')
    (f g : Fˣ) :
    P'.tameValue (Units.map (algebraMap F F' : F →* F') f)
        (Units.map (algebraMap F F' : F →* F') g) =
      Units.map (algebraMap (P'.restrict k F).ResidueField P'.ResidueField :
        (P'.restrict k F).ResidueField →* P'.ResidueField)
          ((P'.restrict k F).tameValue f g) ^ P'.ramificationIdx F := by
  rw [tameValue_def, tameValue_def, (P'.restrict k F).valuation.tameSymbol_map_algebraMap
    P'.valuation (e := P'.ramificationIdx F)
      (fun r ↦ by simpa only [ord_valuation] using ord_algebraMap_restrict k F P' r),
    zpow_natCast, map_pow]
  congr 1
  ext
  simp only [Units.coe_map, MonoidHom.coe_ofClass]
  exact residueFieldEquivValuationSubring_symm_algebraMap k F P' _

end TauCeti.Place
