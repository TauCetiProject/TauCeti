/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Extension.ResidueField
public import TauCeti.FieldTheory.FunctionField.Place.TameValue

/-!
# The tame value at a place of an extension

Let `F' / k'` lie over `F / k` with `F'` algebraic over `F`, and let `P'` be a place of `F' / k'`
lying over `P = P'.restrict k F`. The tame value at `P'` of two functions of `F` is the image under
the embedding of residue fields `F_P → F'_{P'}` of the `e(P' ∣ P)`-th power of their tame value at
`P`. In particular the tame values at an unramified place are those of the place below.

## Main results

* `TauCeti.Place.tameValue_map_algebraMap_restrict`: the ramification formula for tame values.

## References

* C. Weibel, *The K-book*, Remark III.6.3.1.
-/

public section

namespace TauCeti.Place

variable {k k' F F' : Type*} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k k'] [Algebra k' F'] [Algebra F F'] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] [Algebra.IsIntegral F F']

/-- **The ramification formula for tame values**: the tame value at `P'` of two functions of the
smaller field is the `e(P' ∣ P)`-th power of the image of their tame value at the place `P` below
`P'`. -/
theorem tameValue_map_algebraMap_restrict (P' : Place k' F') (f g : Fˣ) :
    P'.tameValue (Units.map (algebraMap F F' : F →* F') f)
        (Units.map (algebraMap F F' : F →* F') g) =
      Units.map (algebraMap (P'.restrict k F).ResidueField P'.ResidueField : _ →* _)
        ((P'.restrict k F).tameValue f g) ^ ramificationIdx F P' := by
  let P := P'.restrict k F
  -- The identification of residue fields in the definition of `tameValue` respects restriction.
  have hres (z : IsLocalRing.ResidueField P.valuation.valuationSubring) :
      P'.residueFieldEquivValuationSubring.symm (algebraMap _ _ z) =
        algebraMap P.ResidueField P'.ResidueField (P.residueFieldEquivValuationSubring.symm z) := by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
    rw [residueFieldEquivValuationSubring_symm_residue, IsLocalRing.ResidueField.algebraMap_residue,
      IsLocalRing.ResidueField.algebraMap_residue, residueFieldEquivValuationSubring_symm_residue]
    refine congrArg _ (Subtype.ext ?_)
    exact (Valuation.HasExtension.coe_algebraMap_valuationSubring_eq P.valuation P'.valuation
      x).trans (coe_algebraMap_integers k F P' ⟨x, P.integers_def.symm ▸ x.property⟩).symm
  rw [tameValue_def, tameValue_def, P.valuation.tameSymbol_map_algebraMap P'.valuation
    (e := ramificationIdx F P') (fun r ↦ by
      rw [ord_valuation, ord_valuation, ord_algebraMap_restrict k F]), map_zpow, zpow_natCast]
  congr 1
  ext
  exact hres _

end TauCeti.Place
