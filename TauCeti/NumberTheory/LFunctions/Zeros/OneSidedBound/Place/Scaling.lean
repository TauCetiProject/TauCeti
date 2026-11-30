/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Scalar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
import TauCeti.NumberTheory.NumberField.CMField.SplitIdele
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.RingTheory.RamificationInertia.ConjugateFactors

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
local instance : IsCMField E := IsCMField.of_isAbelianGalois E

/-- The conjugate of a prime dividing the level factor does not divide that factor. -/
theorem conjPlace_not_mem_levelPrimePlaces (w : D.levelPrimePlaces) :
    w.val.conjPlace ∉ D.levelPrimePlaces := by
  intro hw
  let σ := RingOfIntegers.mapRingEquiv (complexConj E).toRingEquiv
  have hmem : σ D.πN ∈ w.val.asIdeal := by
    have h := D.mem_levelPrimePlaces_iff.mp hw
    have hσ : σ (σ D.πN) = D.πN := ringOfIntegersComplexConj_apply_apply E _
    rw [w.val.asIdeal_conjPlace, ← hσ] at h
    exact Ideal.apply_mem_of_equiv_iff (f := σ) |>.mp h
  let := D.liesOver_of_mem_levelPrimePlaces w.property
  have he : w.val.asIdeal.ramificationIdx ℤ = 1 :=
    (Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
      (Ideal.span {(D.N : ℤ)}) w.val.asIdeal
      (by rw [NumberField.RingOfIntegers.rank]; exact D.ncard_primesOver_levelPrime)).1
  have hmul := (w.val.asIdeal.mem_and_notMem_sq_algebraMap_mul (c := (1 : ℤ))
    (r := (D.N : ℤ)) (by simpa using (Nat.cast_ne_zero.mpr D.prime_N.ne_zero :
      (D.N : 𝓞 E) ≠ 0)) (fun h ↦ D.prime_N.not_dvd_one
        (Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp h))) he).2
  apply hmul
  have hmem' : ringOfIntegersComplexConj E D.πN ∈ w.val.asIdeal := hmem
  simpa [pow_two, ← D.πN_mul_conj] using
    (Ideal.mul_mem_mul (D.mem_levelPrimePlaces_iff.mp w.property) hmem')

/-- An integral norm-one idele supported on the chosen pair with full residue order. -/
private theorem exists_scalingIdele (w : D.levelPrimePlaces) :
    ∃ z : integralUnits (𝓞 E) E, (z : (𝔸ᶠ[E])ˣ) ∈ unitary ((𝔸ᶠ[E])ˣ) ∧
      (∀ v, v ≠ w.val → v ≠ w.val.conjPlace → unitsProj E v z = 1) ∧
      orderOf (w.val.integralUnitsReduction z) = D.N - 1 := by
  have hsplit : w.val.conjPlace ≠ w.val := fun h ↦
    D.conjPlace_not_mem_levelPrimePlaces w (h.symm ▸ w.property)
  simpa only [D.absNorm_eq_of_mem_levelPrimePlaces w.property] using
    w.val.exists_unitary_integral_idele_residue_generator hsplit

/-- A choice of integral norm-one idele supported on `w` and its conjugate whose residue
generates the unit group at `w`. -/
def scalingIdele (w : D.levelPrimePlaces) : integralUnits (𝓞 E) E :=
  (D.exists_scalingIdele w).choose

/-- The scaling idele has norm one. -/
theorem scalingIdele_mem_unitary (w : D.levelPrimePlaces) :
    (D.scalingIdele w : (𝔸ᶠ[E])ˣ) ∈ unitary ((𝔸ᶠ[E])ˣ) :=
  (D.exists_scalingIdele w).choose_spec.1

/-- The scaling idele has component `1` away from the conjugate pair. -/
theorem unitsProj_scalingIdele_of_ne (w : D.levelPrimePlaces) {v : HeightOneSpectrum (𝓞 E)}
    (hv : v ≠ w.val) (hvc : v ≠ w.val.conjPlace) : unitsProj E v (D.scalingIdele w) = 1 :=
  (D.exists_scalingIdele w).choose_spec.2.1 v hv hvc

/-- The residue of the scaling idele at its chosen place has order `N - 1`. -/
theorem orderOf_integralUnitsReduction_scalingIdele (w : D.levelPrimePlaces) :
    orderOf (w.val.integralUnitsReduction (D.scalingIdele w)) = D.N - 1 :=
  (D.exists_scalingIdele w).choose_spec.2.2

/-- The integral unitary scalar matrix of the level-prime scaling idele. -/
def scalingGenerator (w : D.levelPrimePlaces) : integralAdelicUnitaryGroup E ι :=
  ofScalar (D.scalingIdele w) (D.scalingIdele_mem_unitary w)

/-- The underlying matrix of the scaling generator is scalar with coefficient the scaling idele. -/
@[simp] theorem coe_scalingGenerator (w : D.levelPrimePlaces) :
    ((D.scalingGenerator (ι := ι) w : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.scalar ι (D.scalingIdele w).val :=
  coe_ofScalar ..

/-- The level-prime scaling acts by a central translation. -/
theorem scalingGenerator_mem_center (w : D.levelPrimePlaces) :
    (D.scalingGenerator (ι := ι) w : finiteAdelicUnitaryGroup E ι) ∈ Subgroup.center _ :=
  ofScalar_mem_center ..

/-- The level-prime scaling does not change components away from the conjugate pair. -/
theorem scalingGenerator_mem_supportedOn (w : D.levelPrimePlaces) :
    (D.scalingGenerator (ι := ι) w : finiteAdelicUnitaryGroup E ι) ∈
      supportedOn E ι {w.val, w.val.conjPlace} := by
  refine mem_supportedOn_iff.2 fun v hv ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
  rw [scalingGenerator, proj_ofScalar, D.unitsProj_scalingIdele_of_ne w hv.1 hv.2, map_one]

/-- The residue matrix of the scaling is the scalar matrix of the reduced idele. -/
@[simp] theorem residueProj_scalingGenerator (w : D.levelPrimePlaces)
    (v : HeightOneSpectrum (𝓞 E)) :
    residueProj E ι v (D.scalingGenerator w) =
      GeneralLinearGroup.scalar ι (v.integralUnitsReduction (D.scalingIdele w)) :=
  residueProj_ofScalar ..

/-- The residue at the selected place of the scaling matrix has order `N - 1` in positive rank. -/
theorem orderOf_residueProj_scalingGenerator [Nonempty ι] (w : D.levelPrimePlaces) :
    orderOf (residueProj E ι w.val (D.scalingGenerator w)) = D.N - 1 := by
  rw [D.residueProj_scalingGenerator, orderOf_injective _ ?_,
    D.orderOf_integralUnitsReduction_scalingIdele]
  intro a b h
  have he := congrArg Units.val h
  exact Units.ext (Matrix.scalar_inj.mp (by simpa only [GeneralLinearGroup.coe_scalar] using he))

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
