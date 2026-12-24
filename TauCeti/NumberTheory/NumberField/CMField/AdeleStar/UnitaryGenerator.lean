/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ConjFreeModulus
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Generator
public import TauCeti.Algebra.Star.Unitary.Basic

/-!
# The unitary generator of a modulus of a CM field

Let `𝔪` be a modulus of a CM field `E`, with support `S` and generator `t`
(`TauCeti.GlobalNumberFields.Modulus.generator`). The finite idele `z = t / conj t` is unitary,
`conj z · z = 1` (`TauCeti.GlobalNumberFields.Modulus.unitaryGenerator`). It is trivial off
`S ∪ conj S`, and when `𝔪` is conjugation-free it agrees with `t` above `S`.

## Main definitions

* `TauCeti.GlobalNumberFields.Modulus.unitaryGenerator`: the unitary finite idele `t / conj t`.

## Main results

* `TauCeti.GlobalNumberFields.Modulus.unitsProj_toUnits_unitaryGenerator_of_notMem`: `z` is
  trivial off `S ∪ conj S`.
* `TauCeti.GlobalNumberFields.Modulus.IsConjFree.indicatorOne_mul_unitaryGenerator`: `z = t`
  above `S` for a conjugation-free modulus.

## Attribution

Adapted from `New.Modulus.flipScalar` in `src/Lib/Weil/DualPair/Flip.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields.Modulus

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (𝔪 : Modulus E)

/-- The **unitary generator** `z = t / conj t` of `𝔪`, for the generator `t` of `𝔪`: a unitary
finite idele, equal to `t` above the support `S` of `𝔪` and trivial off `S ∪ conj S` when `𝔪` is
conjugation-free. -/
noncomputable def unitaryGenerator : unitary 𝔸ᶠ[E] :=
  haveI : IsStarNormal 𝔪.generator := ⟨Commute.all _ _⟩
  unitarySubgroupUnitsEquiv ⟨𝔪.generator * (star 𝔪.generator)⁻¹, Unitary.mul_star_inv_mem _⟩

/-- The unitary generator of `𝔪`, as a unit, is `t / conj t` for the generator `t` of `𝔪`. -/
theorem toUnits_unitaryGenerator :
    Unitary.toUnits 𝔪.unitaryGenerator = 𝔪.generator * (star 𝔪.generator)⁻¹ := by
  rw [unitaryGenerator, ← coe_unitarySubgroupUnitsEquiv_symm_apply, MulEquiv.symm_apply_apply]

/-- The unitary generator of `𝔪` is `t / conj t` for the generator `t` of `𝔪`. -/
theorem coe_unitaryGenerator :
    (𝔪.unitaryGenerator : 𝔸ᶠ[E]) = ((𝔪.generator * (star 𝔪.generator)⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) := by
  rw [← Unitary.val_toUnits_apply, toUnits_unitaryGenerator]

/-- At a place `v` whose conjugate is not in the support of `𝔪`, the unitary generator of `𝔪`
is its generator. -/
theorem unitsProj_toUnits_unitaryGenerator_of_conjPlace_notMem {v : HeightOneSpectrum (𝓞 E)}
    (hv : conjPlace v ∉ (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))) :
    unitsProj E v (Unitary.toUnits 𝔪.unitaryGenerator) = unitsProj E v 𝔪.generator := by
  have h : unitsProj E v (star 𝔪.generator) = 1 :=
    unitsProj_star_eq_one_iff.2 (Units.ext (by
      rw [coe_unitsProj_apply, 𝔪.generator_apply_of_notMem hv, Units.val_one]))
  rw [toUnits_unitaryGenerator, map_mul, map_inv, h, inv_one, mul_one]

/-- The unitary generator of `𝔪` is trivial off `S ∪ conj S`, for the support `S` of `𝔪`. -/
theorem unitsProj_toUnits_unitaryGenerator_of_notMem {v : HeightOneSpectrum (𝓞 E)}
    (hv : v ∉ (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) ∪
      conjPlace ⁻¹' (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))) :
    unitsProj E v (Unitary.toUnits 𝔪.unitaryGenerator) = 1 := by
  rw [Set.mem_union, not_or, Set.mem_preimage] at hv
  rw [𝔪.unitsProj_toUnits_unitaryGenerator_of_conjPlace_notMem hv.2]
  exact Units.ext (by rw [coe_unitsProj_apply, 𝔪.generator_apply_of_notMem hv.1, Units.val_one])

/-- Above the support `S` of a conjugation-free modulus `𝔪`, the unitary generator of `𝔪` is its
generator: `e_S z = e_S t`. -/
theorem IsConjFree.indicatorOne_mul_unitaryGenerator {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree) :
    indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) *
        (𝔪.unitaryGenerator : 𝔸ᶠ[E]) =
      indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) *
        (𝔪.generator : 𝔸ᶠ[E]) := by
  refine FiniteAdeleRing.ext E fun v ↦ ?_
  rw [FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply]
  by_cases hv : v ∈ (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
  · have h := 𝔪.unitsProj_toUnits_unitaryGenerator_of_conjPlace_notMem (h𝔪.conjPlace_notMem hv)
    rw [← Unitary.val_toUnits_apply, ← coe_unitsProj_apply, ← coe_unitsProj_apply, h]
  · rw [indicatorOne_apply_of_notMem hv, zero_mul, zero_mul]

end TauCeti.GlobalNumberFields.Modulus
