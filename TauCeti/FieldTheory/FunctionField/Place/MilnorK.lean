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

## Main definitions

* `TauCeti.Place.milnorSpecialization`: the specialization `λ_t` at a place.

## Main results

* `TauCeti.Place.milnorSpecialization_ofUnit`, `TauCeti.Place.milnorSpecialization_ofUnit_self`:
  `λ_t{f} = {f(P)}` for `f` of order zero at `P`, and `λ_t{t} = 0`.
* `TauCeti.Place.milnorSpecialization_ofUnit_eq_residueUnit`: for any `f`, `λ_t{f}` is the class of
  the residue of `f t^{-ord_P f}`.
* `TauCeti.Place.milnorSpecialization_map_algebraMap`: `λ_t` restricts to constants as the map to
  the residue field.
* `TauCeti.Place.milnorSpecialization_mem_degree`: `λ_t` preserves degrees.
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

/-- The **specialization** `λ_t : K_*ᴹ(K) → K_*ᴹ(K_P)` at a place `P`, for `t` of order one at `P`:
the specialization `Valuation.milnorSpecialization` of the valuation of `P`, read in the residue
field of the place. It depends on the choice of `t`. -/
noncomputable def milnorSpecialization {t : Kˣ} (ht : P.ord (t : K) = 1) :
    MilnorK K →+* MilnorK P.ResidueField :=
  (MilnorK.map (P.residueFieldEquivValuationSubring.symm : _ →+* P.ResidueField)).comp
    (P.valuation.milnorSpecialization t (by rwa [ord_valuation]))

/-- Unfolding of `TauCeti.Place.milnorSpecialization`. -/
theorem milnorSpecialization_apply {t : Kˣ} (ht : P.ord (t : K) = 1) (x : MilnorK K) :
    P.milnorSpecialization ht x =
      MilnorK.map (P.residueFieldEquivValuationSubring.symm : _ →+* P.ResidueField)
        (P.valuation.milnorSpecialization t (by rwa [ord_valuation]) x) := by
  rw [milnorSpecialization, RingHom.comp_apply]

/-- **The specialization of a unit is its residue**: `λ_t{f} = {f(P)}` when `f` has order zero. -/
@[simp]
theorem milnorSpecialization_ofUnit {t : Kˣ} (ht : P.ord (t : K) = 1) {f : Kˣ}
    (hf : P.ord (f : K) = 0) :
    P.milnorSpecialization ht (ofUnit f) = ofUnit (P.residueUnit f hf) := by
  rw [milnorSpecialization_apply, Valuation.milnorSpecialization_ofUnit, map_ofUnit,
    P.valuation.unitPartResidue_of_ord_eq_zero t _ (by rwa [ord_valuation]),
    P.residueUnit_eq_map_unitGroupToResidueFieldUnits hf]
  -- the two sides differ only in the route by which `residueFieldEquivValuationSubring.symm`
  -- is coerced to a monoid homomorphism
  exact congrArg ofUnit (Units.ext (by simp))

/-- The specialization `λ_t` kills `{t}`. -/
@[simp]
theorem milnorSpecialization_ofUnit_self {t : Kˣ} (ht : P.ord (t : K) = 1) :
    P.milnorSpecialization ht (ofUnit t) = 0 := by
  rw [milnorSpecialization_apply, Valuation.milnorSpecialization_ofUnit,
    Valuation.unitPartResidue_self, ofUnit_one, map_zero]

/-- **The specialization of any function**: `λ_t{f}` is the class of the residue of
`f t^{-ord_P f}`, a function of order zero. -/
theorem milnorSpecialization_ofUnit_eq_residueUnit {t : Kˣ} (ht : P.ord (t : K) = 1) (f : Kˣ) :
    P.milnorSpecialization ht (ofUnit f) =
      ofUnit (P.residueUnit (f * t ^ (-P.ord (f : K)))
        (by simp [ord_mul, ord_zpow, ht, -zpow_neg])) := by
  rw [← P.milnorSpecialization_ofUnit ht, ofUnit_mul, map_add, ofUnit_zpow, map_zsmul,
    milnorSpecialization_ofUnit_self, smul_zero, add_zero]

/-- **The specialization at a place restricts to constants as the map to the residue field.** -/
@[simp]
theorem milnorSpecialization_map_algebraMap {t : Kˣ} (ht : P.ord (t : K) = 1) (x : MilnorK k) :
    P.milnorSpecialization ht (MilnorK.map (algebraMap k K) x) =
      MilnorK.map (algebraMap k P.ResidueField) x := by
  suffices H : (P.milnorSpecialization ht).comp (MilnorK.map (algebraMap k K)) =
      MilnorK.map (algebraMap k P.ResidueField) from RingHom.congr_fun H x
  refine MilnorK.ringHom_ext fun c ↦ ?_
  rw [RingHom.comp_apply, map_ofUnit, map_ofUnit, P.milnorSpecialization_ofUnit ht (by simp),
    P.residueUnit_map_algebraMap]

/-- The specialization at a place preserves degrees. -/
theorem milnorSpecialization_mem_degree {t : Kˣ} (ht : P.ord (t : K) = 1) {n : ℕ} {x : MilnorK K}
    (hx : x ∈ MilnorK.degree K n) :
    P.milnorSpecialization ht x ∈ MilnorK.degree P.ResidueField n := by
  rw [milnorSpecialization_apply]
  exact map_mem_degree _ (Valuation.milnorSpecialization_mem_degree _ _ _ hx)

/-- At a place of degree one the constants map injectively into the Milnor K-theory of the
residue field, which is then `k` itself. -/
theorem milnorK_map_algebraMap_injective (hP : P.degree = 1) :
    Function.Injective (MilnorK.map (algebraMap k P.ResidueField)) :=
  map_injective_of_comp_eq_id
    (P.residueFieldEquivOfDegreeEqOne hP).symm.toAlgHom.comp_algebraMap

end Place

end TauCeti
