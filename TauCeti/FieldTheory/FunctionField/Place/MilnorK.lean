/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Residue
public import TauCeti.RingTheory.MilnorK.Residue

/-!
# Milnor K-theory at a place

Let `P` be a place of `K / k` and `t ∈ Kˣ` of order one at `P`. The specialization
`Valuation.milnorSpecialization` of the valuation of `P`, read in the residue field
`P.ResidueField` of the place through `TauCeti.Place.residueFieldEquivValuationSubring`, is a ring
homomorphism `λ_t : K_*ᴹ(K) → K_*ᴹ(K_P)`. It sends the class of a function of order zero to the
class of its residue, and on the classes of constants it is the map induced by `k → K_P`. At a
place of degree one that map is injective, so there `λ_t` detects constant classes.

## Main results

* `TauCeti.Place.map_milnorSpecialization_ofUnit`: the specialization of a unit at `P` is its
  residue.
* `TauCeti.Place.map_milnorSpecialization_map_algebraMap`: the specialization restricts to
  constants as the map to the residue field.
* `TauCeti.Place.milnorK_map_algebraMap_injective`: at a place of degree one the constants map
  injectively into the Milnor K-theory of the residue field.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Theorem III.7.3.
-/

public section

namespace TauCeti

namespace Place

open MilnorK

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (P : Place k K)

/-- **The specialization of a unit is its residue.** For `t` of order one at `P`, the
specialization `λ_t : K_*ᴹ(K) → K_*ᴹ(K_P)` sends `{f}` to `{f(P)}` when `f` has order zero. -/
theorem map_milnorSpecialization_ofUnit {t : Kˣ} (ht : P.ord (t : K) = 1) {f : Kˣ}
    (hf : P.ord (f : K) = 0) :
    MilnorK.map (P.residueFieldEquivValuationSubring.symm : _ →+* P.ResidueField)
      (P.valuation.milnorSpecialization t (by rwa [Place.ord_valuation]) (ofUnit f)) =
        ofUnit (P.residueUnit f hf) := by
  rw [Valuation.milnorSpecialization_ofUnit, map_ofUnit,
    P.valuation.unitPartResidue_of_ord_eq_zero t _ (by rwa [Place.ord_valuation]),
    P.residueUnit_eq_map_unitGroupToResidueFieldUnits hf]
  -- the two sides differ only in the route by which `residueFieldEquivValuationSubring.symm`
  -- is coerced to a monoid homomorphism
  exact congrArg ofUnit (Units.ext (by simp))

/-- **The specialization at a place restricts to constants as the map to the residue field.** -/
theorem map_milnorSpecialization_map_algebraMap {t : Kˣ} (ht : P.ord (t : K) = 1)
    (x : MilnorK k) :
    MilnorK.map (P.residueFieldEquivValuationSubring.symm : _ →+* P.ResidueField)
      (P.valuation.milnorSpecialization t (by rwa [Place.ord_valuation])
        (MilnorK.map (algebraMap k K) x)) = MilnorK.map (algebraMap k P.ResidueField) x := by
  suffices H : ((MilnorK.map (P.residueFieldEquivValuationSubring.symm : _ →+* P.ResidueField)).comp
      (P.valuation.milnorSpecialization t (by rwa [Place.ord_valuation]))).comp
        (MilnorK.map (algebraMap k K)) = MilnorK.map (algebraMap k P.ResidueField) from
    RingHom.congr_fun H x
  refine MilnorK.ringHom_ext fun c ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, map_ofUnit, map_ofUnit,
    P.map_milnorSpecialization_ofUnit ht (by simp), P.residueUnit_map_algebraMap]

/-- At a place of degree one the constants map injectively into the Milnor K-theory of the
residue field, which is then `k` itself. -/
theorem milnorK_map_algebraMap_injective (hP : P.degree = 1) :
    Function.Injective (MilnorK.map (algebraMap k P.ResidueField)) :=
  map_algebraMap_injective_of_algHom (P.residueFieldEquivOfDegreeEqOne hP).symm.toAlgHom

end Place

end TauCeti
