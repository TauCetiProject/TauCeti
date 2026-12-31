/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Map
public import TauCeti.FieldTheory.FunctionField.Place.Residue
public import TauCeti.RingTheory.MilnorK.Residue
import TauCeti.RingTheory.MilnorK.Ramification

/-!
# Milnor K-theory at a place

Let `P` be a place of `K / k` and `t ∈ Kˣ` of order one at `P`. The specialization
`Valuation.milnorSpecialization` of the valuation of `P`, read in the residue field
`P.ResidueField` of the place through `TauCeti.Place.residueFieldEquivValuationSubring`, is a ring
homomorphism `λ_t : K_*ᴹ(K) → K_*ᴹ(K_P)`. It sends the class of a function of order zero to the
class of its residue, and on the classes of constants it is the map induced by `k → K_P`. At a
place of degree one that map is injective, so there `λ_t` detects constant classes, and
`K_*ᴹ(k) → K_*ᴹ(K)` is injective as soon as `K / k` has a place of degree one.

An isomorphism `e : K ≃ K'` over `k` carries `P` to a place `P.map e` of `K' / k`, and the residue
`Valuation.milnorResidue` at `P.map e` of the image of a class is the image of its residue at `P`.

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
* `TauCeti.Place.milnorResidue_map_algebraMap_eq_zero`: the residue at a place kills the classes of
  constants.
* `TauCeti.Place.milnorResidue_map_algEquiv`,
  `TauCeti.Place.milnorResidue_map_algEquiv_eq_zero_iff`: the residues under an isomorphism over
  `k`.
* `TauCeti.MilnorK.map_algebraMap_injective_of_degree_eq_one`,
  `TauCeti.MilnorK.degreeMap_algebraMap_injective_of_degree_eq_one`: `K_*ᴹ(k) → K_*ᴹ(K)` is
  injective, as a whole and in each degree, if `K / k` has a place of degree one.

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

/-- **The residue at a place kills the classes of constants.** -/
@[simp]
theorem milnorResidue_map_algebraMap_eq_zero {t : Kˣ} (ht : P.valuation.ord (t : K) = 1)
    (x : MilnorK k) : P.valuation.milnorResidue t ht (MilnorK.map (algebraMap k K) x) = 0 :=
  Valuation.milnorResidue_map_of_forall_ord_eq_zero _ _ t ht
    (fun c ↦ by rw [ord_valuation, ord_algebraMap]) x

/-! ### Residues under isomorphisms -/

section Map

variable {K' : Type*} [Field K'] [Algebra k K'] (e : K ≃ₐ[k] K')

/-- **The residue at a transported place.** For an isomorphism `e : K ≃ K'` over `k`, the residue at
`P.map e` of the image of a class `x` of `K_*ᴹ(K)` is the image of the residue of `x` at `P` under
the isomorphism `TauCeti.Place.residueFieldEquivMap` of residue fields. -/
theorem milnorResidue_map_algEquiv {t : Kˣ} (ht : P.valuation.ord (t : K) = 1) {s : K'ˣ}
    (hs : (P.map e).valuation.ord (s : K') = 1) (x : MilnorK K) :
    (P.map e).valuation.milnorResidue s hs (MilnorK.map (e : K →+* K') x) =
      MilnorK.map ((P.residueFieldEquivValuationSubring.symm.trans
          (residueFieldEquivMap e P).toRingEquiv).trans
            (P.map e).residueFieldEquivValuationSubring : _ →+* _)
        (P.valuation.milnorResidue t ht x) := by
  refine Valuation.milnorResidue_map_of_comap_eq _ _ _
    (Valuation.ext fun f ↦ by simp) t ht s hs _ (fun a b hab ↦ ?_) x
  simp only [RingEquiv.toRingHom_trans, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_comp,
    RingHom.coe_coe, Function.comp_apply, residueFieldEquivValuationSubring_symm_residue,
    residueFieldEquivMap_residue, residueFieldEquivValuationSubring_residue]
  exact congrArg _ (Subtype.ext (by simpa using hab.symm))

/-- The residue at `P.map e` of the image of a class vanishes exactly when the residue at `P` of the
class does. -/
theorem milnorResidue_map_algEquiv_eq_zero_iff {t : Kˣ} (ht : P.valuation.ord (t : K) = 1) {s : K'ˣ}
    (hs : (P.map e).valuation.ord (s : K') = 1) (x : MilnorK K) :
    (P.map e).valuation.milnorResidue s hs (MilnorK.map (e : K →+* K') x) = 0 ↔
      P.valuation.milnorResidue t ht x = 0 := by
  rw [P.milnorResidue_map_algEquiv e ht hs]
  exact map_eq_zero_iff _ (map_injective_of_comp_eq_id (RingEquiv.symm_comp _))

end Map

end Place

namespace MilnorK

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **Constants inject into the Milnor K-theory of a field with a rational place**: if `K / k` has a
place `P` of degree one, then `K_*ᴹ(k) → K_*ᴹ(K)` is injective. -/
theorem map_algebraMap_injective_of_degree_eq_one (P : Place k K) (hP : P.degree = 1) :
    Function.Injective (MilnorK.map (algebraMap k K)) := by
  obtain ⟨t, ht⟩ := P.valuation.surjective_iff_exists_ord_eq_one.1 P.valuation_surjective
  rw [Place.ord_valuation] at ht
  refine fun x y hxy ↦ P.milnorK_map_algebraMap_injective hP ?_
  rw [← P.milnorSpecialization_map_algebraMap ht, ← P.milnorSpecialization_map_algebraMap ht, hxy]

/-- If `K / k` has a place `P` of degree one, then `K_nᴹ(k) → K_nᴹ(K)` is injective: the degree `n`
part of `TauCeti.MilnorK.map_algebraMap_injective_of_degree_eq_one`. -/
theorem degreeMap_algebraMap_injective_of_degree_eq_one (P : Place k K) (hP : P.degree = 1)
    (n : ℕ) : Function.Injective (degreeMap (algebraMap k K) n) := fun x y hxy ↦
  Subtype.ext <| map_algebraMap_injective_of_degree_eq_one P hP <| by
    rw [← coe_degreeMap, ← coe_degreeMap, hxy]

end MilnorK

end TauCeti
