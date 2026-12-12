/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Scalar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Factorization
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Units
import TauCeti.NumberTheory.NumberField.CMField.SplitIdele

/-!
# Scalar translations at the theta-lift level prime

At each prime in the chosen level factor, a norm-one idele supported on the conjugate pair
produces a central matrix with residue of order `N - 1`. At a residue level imposing the
identity on scalars at this prime, the powers in the level are exactly the multiples of
`N - 1`. In particular, fixing the last row suffices for cyclic
ramification tests on level forms.

The period calculation follows `New.Data.scalarFin_scalingGenerator_pow_mem_levelX_iff` in
[lsernau/grh-lean, `New/UpperBound/Size/ShortColumns.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean).
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
open Matrix NumberField NumberField.IsCMField TauCeti.NumberField
open TauCeti.integralAdelicUnitaryGroup TauCeti.finiteAdelicUnitaryGroup
open scoped NNReal NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => P.hostField (22 * D.e)

private theorem scalingPlace_conjPlace_ne (w : D.levelPrimePlaces) : w.val.conjPlace ≠ w.val := by
  intro h
  have hval := (D.intValuation_πN_eq_and_intValuation_conjPlace_πN_eq_one_of_mem w.property).2
  rw [h] at hval
  exact (HeightOneSpectrum.intValuation_eq_one_iff.mp hval)
    (D.mem_levelPrimePlaces_iff.mp w.property)

/-- A choice of integral norm-one idele supported on `w` and its conjugate whose residue
generates the unit group at `w`. -/
def scalingIdele (w : D.levelPrimePlaces) : integralUnits (𝓞 E) E :=
  (w.val.exists_unitary_integral_idele_residue_generator (D.scalingPlace_conjPlace_ne w)).choose

/-- The scaling idele has norm one. -/
theorem scalingIdele_mem_unitary (w : D.levelPrimePlaces) :
    (D.scalingIdele w : (𝔸ᶠ[E])ˣ) ∈ unitary ((𝔸ᶠ[E])ˣ) :=
  (w.val.exists_unitary_integral_idele_residue_generator
    (D.scalingPlace_conjPlace_ne w)).choose_spec.1

/-- The scaling idele has component `1` away from the conjugate pair. -/
@[simp] theorem unitsProj_scalingIdele_of_ne (w : D.levelPrimePlaces) {v : HeightOneSpectrum (𝓞 E)}
    (hv : v ≠ w.val) (hvc : v ≠ w.val.conjPlace) : unitsProj E v (D.scalingIdele w) = 1 :=
  (w.val.exists_unitary_integral_idele_residue_generator
    (D.scalingPlace_conjPlace_ne w)).choose_spec.2.1 v hv hvc

/-- The residue of the scaling idele at its chosen place has order `N - 1`. -/
theorem orderOf_integralUnitsReduction_scalingIdele (w : D.levelPrimePlaces) :
    orderOf (w.val.integralUnitsReduction (D.scalingIdele w)) = D.N - 1 := by
  rw [← D.absNorm_eq_of_mem_levelPrimePlaces w.property]
  exact (w.val.exists_unitary_integral_idele_residue_generator
    (D.scalingPlace_conjPlace_ne w)).choose_spec.2.2

/-- The level-prime scaling idele viewed as a norm-one element of the integral adeles. -/
def scalingUnitaryAdele (w : D.levelPrimePlaces) : unitary (integralAdeles (𝓞 E) E) :=
  (exists_unitary_integralAdeles_of_integralUnits _ (D.scalingIdele_mem_unitary w)).choose

/-- The norm-one integral adele representing the scaling has the chosen idele as its image. -/
@[simp] theorem unitsMap_scalingUnitaryAdele (w : D.levelPrimePlaces) :
    Units.map ((integralAdeles (𝓞 E) E).val : _ →* 𝔸ᶠ[E])
      (Unitary.toUnits (D.scalingUnitaryAdele w)) = (D.scalingIdele w : (𝔸ᶠ[E])ˣ) :=
  (exists_unitary_integralAdeles_of_integralUnits _ (D.scalingIdele_mem_unitary w)).choose_spec

/-- The integral unitary scalar matrix of the level-prime scaling idele. -/
def scalingGenerator (w : D.levelPrimePlaces) : integralAdelicUnitaryGroup E ι :=
  integralScalar E ι (D.scalingUnitaryAdele w)

/-- The scaling generator is the image of the scaling coefficient under the scalar homomorphism. -/
theorem scalingGenerator_eq_integralScalar (w : D.levelPrimePlaces) :
    D.scalingGenerator (ι := ι) w = integralScalar E ι (D.scalingUnitaryAdele w) := by
  unfold scalingGenerator
  rfl

/-- The underlying matrix of the scaling generator is scalar with coefficient the scaling idele. -/
@[simp] theorem coe_scalingGenerator (w : D.levelPrimePlaces) :
    ((D.scalingGenerator (ι := ι) w : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.scalar ι (D.scalingIdele w).val := by
  rw [D.scalingGenerator_eq_integralScalar, coe_integralScalar]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.toRingHom_toMonoidHom, D.unitsMap_scalingUnitaryAdele]

/-- The level-prime scaling acts by a central translation. -/
theorem scalingGenerator_mem_center (w : D.levelPrimePlaces) :
    (D.scalingGenerator (ι := ι) w : finiteAdelicUnitaryGroup E ι) ∈ Subgroup.center _ := by
  rw [D.scalingGenerator_eq_integralScalar, Subgroup.mem_center_iff]
  exact fun g ↦ (commute_integralScalar (D.scalingUnitaryAdele w) g).symm.eq

/-- The level-prime scaling does not change components away from the conjugate pair. -/
theorem scalingGenerator_mem_supportedOn (w : D.levelPrimePlaces) :
    (D.scalingGenerator (ι := ι) w : finiteAdelicUnitaryGroup E ι) ∈
      supportedOn E ι {w.val, w.val.conjPlace} := by
  refine mem_supportedOn_iff.2 fun v hv ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
  rw [D.scalingGenerator_eq_integralScalar, proj_integralScalar]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.toRingHom_toMonoidHom, D.unitsMap_scalingUnitaryAdele,
    D.unitsProj_scalingIdele_of_ne w hv.1 hv.2, map_one]

/-- The residue matrix of the scaling is the scalar matrix of the reduced idele. -/
@[simp] theorem residueProj_scalingGenerator (w : D.levelPrimePlaces)
    (v : HeightOneSpectrum (𝓞 E)) :
    residueProj E ι v (D.scalingGenerator w) =
      GeneralLinearGroup.scalar ι (v.integralUnitsReduction (D.scalingIdele w)) := by
  rw [D.scalingGenerator_eq_integralScalar, residueProj_integralScalar]
  apply congrArg (GeneralLinearGroup.scalar ι)
  apply Units.ext
  simpa only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.comp_apply] using
    v.residue_integralProj_units (Unitary.toUnits (D.scalingUnitaryAdele w)) (D.scalingIdele w)
      (D.unitsMap_scalingUnitaryAdele w)

/-- The residue at the selected place of the scaling matrix has order `N - 1` in positive rank. -/
theorem orderOf_residueProj_scalingGenerator [Nonempty ι] (w : D.levelPrimePlaces) :
    orderOf (residueProj E ι w.val (D.scalingGenerator w)) = D.N - 1 := by
  rw [D.residueProj_scalingGenerator, orderOf_injective _ ?_,
    D.orderOf_integralUnitsReduction_scalingIdele]
  exact GeneralLinearGroup.scalar_injective

/-- At a residue level that excludes nonidentity scalars at `w`, a power of the scaling lies
in the level exactly when its exponent is a multiple of `N - 1`.
For example, the test at `w` can require the last row to be the last row of the identity.
Other coordinates may impose arbitrary subgroup conditions. -/
theorem scalingGenerator_pow_mem_residueLevel_iff (w : D.levelPrimePlaces) {α : Type*}
    (v : α → HeightOneSpectrum (𝓞 E)) (i : α) (hi : v i = w.val)
    (H : Subgroup (∀ j, GL ι (IsLocalRing.ResidueField ((v j).adicCompletionIntegers E))))
    (hH : ∀ a ∈ H, ∀ u, a i = GeneralLinearGroup.scalar ι u → u = 1) (n : ℕ) :
    (D.scalingGenerator (ι := ι) w : finiteAdelicUnitaryGroup E ι) ^ n ∈
      residueLevel E ι v H ↔ (D.N - 1) ∣ n := by
  let g := D.scalingGenerator (ι := ι) w
  rw [← (integralAdelicUnitaryGroup E ι).coe_pow, coe_mem_residueLevel_iff]
  have horder : (D.N - 1) ∣ n ↔ (w.val.integralUnitsReduction (D.scalingIdele w)) ^ n = 1 := by
    rw [← D.orderOf_integralUnitsReduction_scalingIdele, orderOf_dvd_iff_pow_eq_one]
  have hpow (v' : HeightOneSpectrum (𝓞 E)) : residueProj E ι v' (g ^ n) =
      GeneralLinearGroup.scalar ι ((v'.integralUnitsReduction (D.scalingIdele w)) ^ n) := by
    rw [map_pow, D.residueProj_scalingGenerator, map_pow]
  refine ⟨fun h ↦ horder.mpr ?_, fun h ↦ ?_⟩
  · have hh := hH _ h _ ((residuePi_apply v (g ^ n) i).trans (hpow (v i)))
    rwa [hi] at hh
  · suffices hred : residuePi E ι v (g ^ n) = 1 from hred ▸ H.one_mem
    funext j
    rw [residuePi_apply, Pi.one_apply]
    have hone : residueProj E ι w.val (g ^ n) = 1 := by rw [hpow, horder.mp h, map_one]
    by_cases hj : v j = w.val
    · rwa [hj]
    by_cases hjc : v j = w.val.conjPlace
    · rw [hjc, residueProj_conjPlace_eq_one_iff]
      exact hone
    have hvj : v j ∉ ({w.val, w.val.conjPlace} : Set _) := by simp [hj, hjc]
    have hp := mem_supportedOn_iff.mp (D.scalingGenerator_mem_supportedOn (ι := ι) w) (v j) hvj
    have hp' : integralProj E ι (v j) g = 1 := integralProj_eq_iff.mpr (by simpa using hp)
    rw [map_pow, residueProj_apply, hp', map_one, one_pow]

end TauCeti.OneSidedBound.AdmissibleData
