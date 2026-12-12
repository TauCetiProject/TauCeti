/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Residue
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Norm-one finite ideles supported at a conjugate pair of places of a CM field

Let `E` be a CM field, `v` a finite place of `E` and `ι_v : E_vˣ → 𝔸_{E,f}^×` the embedding of
`E_vˣ` as the finite ideles concentrated at `v` (`FiniteAdeleRing.unitsOfAdicCompletion`). For
`x ∈ E_vˣ` the norm-one finite idele `ι_v(x) / star ι_v(x)` has component `1` away from `v` and
`conj v`, so it is a unit off `{v, conj v}`, and an integral unit when `x` is a unit.

At a place distinct from its conjugate, any residue unit lifts to such an integral norm-one finite
idele, dividing the embedded local unit `FiniteAdeleRing.integralUnitsOfAdicCompletion` by its
conjugate. Choosing a generator of the residue unit group then gives a scaling whose residue has
order `Nm(w) - 1`. By `orderOf_dvd_iff_pow_eq_one`, its `i`-th power reduces to `1` exactly when
`Nm(w) - 1` divides `i`.

The generator construction follows `New.Data.exists_isScalingAt_valuation_pow_iff` in
`grh/src/New/UpperBound/Size/ShortColumns.lean` of lsernau/grh-lean, revision `72fead1`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace IsDedekindDomain.FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {v w : HeightOneSpectrum (𝓞 E)}

/-- The finite idele `ι_v(x) / star ι_v(x)` has component `1` at every place other than `v` and
`conj v`. -/
theorem unitsProj_unitsOfAdicCompletion_div_star_of_ne (hv : w ≠ v) (hc : w ≠ v.conjPlace)
    (x : (v.adicCompletion E)ˣ) :
    unitsProj E w (unitsOfAdicCompletion E v x / star (unitsOfAdicCompletion E v x)) = 1 := by
  have hc' : w.conjPlace ≠ v := fun h ↦ hc (by rw [← h, HeightOneSpectrum.conjPlace_conjPlace])
  rw [map_div, unitsProj_unitsOfAdicCompletion_of_ne hv,
    unitsProj_star_eq_one_iff.mpr (unitsProj_unitsOfAdicCompletion_of_ne hc' x), div_one]

/-- The finite idele `ι_v(x) / star ι_v(x)` is a unit off `{v, conj v}`. -/
theorem unitsOfAdicCompletion_div_star_mem_sIntegralUnits (x : (v.adicCompletion E)ˣ) :
    unitsOfAdicCompletion E v x / star (unitsOfAdicCompletion E v x) ∈
      sIntegralUnits (𝓞 E) E {v, v.conjPlace} := by
  refine mem_sIntegralUnits_iff.mpr fun w hw ↦ ?_
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
  rw [← coe_unitsProj_apply, unitsProj_unitsOfAdicCompletion_div_star_of_ne hw.1 hw.2,
    Units.val_one, map_one]

/-- If `x ∈ E_vˣ` is a unit of the valuation ring, the finite idele `ι_v(x) / star ι_v(x)` is an
everywhere-integral unit. -/
theorem unitsOfAdicCompletion_div_star_mem_integralUnits {x : (v.adicCompletion E)ˣ}
    (hx : Valued.v (x : v.adicCompletion E) = 1) :
    unitsOfAdicCompletion E v x / star (unitsOfAdicCompletion E v x) ∈ integralUnits (𝓞 E) E :=
  have h := unitsOfAdicCompletion_mem_integralUnits_iff.mpr hx
  div_mem h (star_mem_integralUnits_iff.mpr h)

end IsDedekindDomain.FiniteAdeleRing

namespace IsDedekindDomain.HeightOneSpectrum

open FiniteAdeleRing

/-- Every residue unit at a split place of a CM number field lifts to an integral finite idele
of norm one that is `1` away from the place and its conjugate. -/
theorem exists_unitary_integral_idele_reduction_eq {E : Type*} [Field E] [NumberField E]
    [IsCMField E] (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w)
    (r : (IsLocalRing.ResidueField (w.adicCompletionIntegers E))ˣ) :
    ∃ z : integralUnits (𝓞 E) E, (z : (𝔸ᶠ[E])ˣ) ∈ unitary ((𝔸ᶠ[E])ˣ) ∧
      (∀ v, v ≠ w → v ≠ w.conjPlace → unitsProj E v z = 1) ∧
      w.integralUnitsReduction z = r := by
  obtain ⟨u, rfl⟩ := (w.adicCompletionIntegers E).surjective_unitGroupToResidueFieldUnits r
  let a := integralUnitsOfAdicCompletion E w u
  refine ⟨a / star a, ?_, fun v hv hvc ↦ ?_, ?_⟩
  · rw [Subgroup.coe_div, coe_star_integralUnits, div_eq_mul_inv, Unitary.mul_inv_mem_iff,
      star_star, mul_comm]
  · rw [Subgroup.coe_div, coe_star_integralUnits, coe_integralUnitsOfAdicCompletion]
    exact unitsProj_unitsOfAdicCompletion_div_star_of_ne hv hvc _
  · rw [map_div, w.integralUnitsReduction_integralUnitsOfAdicCompletion,
      w.integralUnitsReduction_star_integralUnitsOfAdicCompletion_of_ne hw.symm, div_one]

/-- At a split place of a CM number field there is an integral norm-one finite idele,
trivial away from the conjugate pair, whose residue has order equal to the absolute norm
of the prime minus one. -/
theorem exists_unitary_integral_idele_residue_generator {E : Type*} [Field E] [NumberField E]
    [IsCMField E] (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) :
    ∃ z : integralUnits (𝓞 E) E, (z : (𝔸ᶠ[E])ˣ) ∈ unitary ((𝔸ᶠ[E])ˣ) ∧
      (∀ v, v ≠ w → v ≠ w.conjPlace → unitsProj E v z = 1) ∧
      orderOf (w.integralUnitsReduction z) = Ideal.absNorm w.asIdeal - 1 := by
  obtain ⟨r, hr⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (IsLocalRing.ResidueField (w.adicCompletionIntegers E))ˣ)
  obtain ⟨z, hz, hs, hrz⟩ := w.exists_unitary_integral_idele_reduction_eq hw r
  refine ⟨z, hz, hs, ?_⟩
  rw [hrz, hr, Nat.card_units, w.natCard_residueField_adicCompletionIntegers_eq_absNorm]

end IsDedekindDomain.HeightOneSpectrum
