/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DiagonalModification
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic

/-!
# Changes of lattice at a split level prime

On the selected side of the conjugate pairs above the level prime `N`, the direct lattice
shift multiplies the marked coordinate by `N` at primes dividing `πN`. The shift used for the
mirror datum multiplies it by `N⁻¹` on the complementary primes. Both shifts are unitary adelic
points, so their components on the other side are determined by conjugate inverse transpose.
The local lattice criteria make the changes of integrality explicit in the standard frame.

These are the points `New.Data.diagPointN` and `New.Data.dualPointN` in
`grh/src/New/UpperBound/Divisibility/SetupAtLevel.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public noncomputable section

open Ideal IsDedekindDomain HeightOneSpectrum Matrix NumberField
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => P.hostField (22 * D.e)

/-- The rational level prime is a uniformizer in each completion above it. -/
theorem valued_levelPrime_eq_exp_neg_one (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver (span {(D.N : ℤ)})] :
    Valued.v (D.N : w.adicCompletion E) = WithZero.exp (-1) := by
  let : Fact D.N.Prime := ⟨D.prime_N⟩
  have he := (ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
    (span {(D.N : ℤ)}) w.asIdeal (by
      rw [NumberField.RingOfIntegers.rank]
      exact D.ncard_primesOver_levelPrime)).1
  have hv := w.intValuation_natCast_eq_exp_neg_ramificationIdx (p := D.N)
  rw [he] at hv
  have hc : algebraMap (𝓞 E) (w.adicCompletion E) (D.N : 𝓞 E) =
      ((algebraMap (𝓞 E) E (D.N : 𝓞 E) : E) : w.adicCompletion E) :=
    congr_fun (w.algebraMap_adicCompletion (K := E) (S := 𝓞 E)) _
  rw [← map_natCast (algebraMap (𝓞 E) (w.adicCompletion E)), hc,
    w.valuedAdicCompletion_eq_valuation', w.valuation_of_algebraMap]
  simpa only [Nat.cast_one] using hv

open Classical in
/-- The direct level shift uses `N` in the marked coordinate at the selected places that
contain `πN`, and the inverse scaling at their conjugates. -/
def levelLatticeShift (S : Finset (HeightOneSpectrum (𝓞 E))) (l : ι) :
    finiteAdelicUnitaryGroup E ι :=
  finiteAdelicUnitaryGroup.diagonalModification (S ∩ D.levelPrimePlaces)
    (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero)) l

open Classical in
/-- The mirror level shift uses `N⁻¹` in the marked coordinate at the selected places that
do not contain `πN`, and the inverse scaling at their conjugates. -/
def levelLatticeDualShift (S : Finset (HeightOneSpectrum (𝓞 E))) (l : ι) :
    finiteAdelicUnitaryGroup E ι :=
  finiteAdelicUnitaryGroup.diagonalModification (S \ D.levelPrimePlaces)
    (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero))⁻¹ l

open Classical in
/-- The direct level shift tightens the marked coordinate at the intersection with the primes
of `πN`, loosens it at the conjugate intersection, and is trivial elsewhere. -/
theorem coe_proj_levelLatticeShift (S : Finset (HeightOneSpectrum (𝓞 E))) (l : ι)
    (w : HeightOneSpectrum (𝓞 E)) :
    (finiteAdelicUnitaryGroup.proj E ι w (D.levelLatticeShift S l) :
      Matrix ι ι (w.adicCompletion E)) =
    Matrix.diagonal fun i ↦ if i = l then
      (if w ∈ S ∩ D.levelPrimePlaces then (D.N : w.adicCompletion E) else 1) /
        (if w.conjPlace ∈ S ∩ D.levelPrimePlaces then (D.N : w.adicCompletion E) else 1)
      else 1 := by
  rw [levelLatticeShift, finiteAdelicUnitaryGroup.coe_proj_diagonalModification]
  simp only [Units.val_mk0, Rat.cast_natCast]

open Classical in
/-- The mirror level shift has the opposite scaling on the selected primes away from `πN`
and their conjugates; its other components are trivial. -/
theorem coe_proj_levelLatticeDualShift (S : Finset (HeightOneSpectrum (𝓞 E))) (l : ι)
    (w : HeightOneSpectrum (𝓞 E)) :
    (finiteAdelicUnitaryGroup.proj E ι w (D.levelLatticeDualShift S l) :
      Matrix ι ι (w.adicCompletion E)) =
    Matrix.diagonal fun i ↦ if i = l then
      (if w.conjPlace ∈ S \ D.levelPrimePlaces then (D.N : w.adicCompletion E) else 1) /
        (if w ∈ S \ D.levelPrimePlaces then (D.N : w.adicCompletion E) else 1) else 1 := by
  rw [levelLatticeDualShift, finiteAdelicUnitaryGroup.coe_proj_diagonalModification]
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, Rat.cast_inv, Rat.cast_natCast]
  congr 1
  funext i
  split_ifs <;> simp [div_eq_mul_inv, mul_comm]

open Classical in
/-- On the selected side, a direct shift tightens the marked coordinate precisely at the
primes containing `πN`; the remaining coordinates are integral without modification. -/
theorem mem_range_proj_levelLatticeShift_mulVec_iff (S : Finset (HeightOneSpectrum (𝓞 E)))
    (l : ι) {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ S) (hwc : w.conjPlace ∉ S)
    (v : ι → w.adicCompletion E) :
    v ∈ Set.range (fun y : ι → w.adicCompletionIntegers E ↦
      (finiteAdelicUnitaryGroup.proj E ι w (D.levelLatticeShift S l) :
        Matrix ι ι (w.adicCompletion E)) *ᵥ fun i ↦ (y i : w.adicCompletion E)) ↔
    (∀ i ≠ l, v i ∈ w.adicCompletionIntegers E) ∧
      v l / (if w ∈ D.levelPrimePlaces then (D.N : w.adicCompletion E) else 1) ∈
        w.adicCompletionIntegers E := by
  rw [levelLatticeShift, finiteAdelicUnitaryGroup.mem_range_proj_diagonalModification_mulVec_iff]
  · simp only [Finset.mem_inter, hw, true_and, Units.val_mk0, Rat.cast_natCast]
  · simp [hwc]

open Classical in
/-- On the selected side, a mirror shift allows one more power of the level prime in the
marked coordinate's denominator precisely where `πN` is a unit. -/
theorem mem_range_proj_levelLatticeDualShift_mulVec_iff (S : Finset (HeightOneSpectrum (𝓞 E)))
    (l : ι) {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ S) (hwc : w.conjPlace ∉ S)
    (v : ι → w.adicCompletion E) :
    v ∈ Set.range (fun y : ι → w.adicCompletionIntegers E ↦
      (finiteAdelicUnitaryGroup.proj E ι w (D.levelLatticeDualShift S l) :
        Matrix ι ι (w.adicCompletion E)) *ᵥ fun i ↦ (y i : w.adicCompletion E)) ↔
    (∀ i ≠ l, v i ∈ w.adicCompletionIntegers E) ∧
      v l * (if w ∈ D.levelPrimePlaces then 1 else (D.N : w.adicCompletion E)) ∈
        w.adicCompletionIntegers E := by
  rw [levelLatticeDualShift,
    finiteAdelicUnitaryGroup.mem_range_proj_diagonalModification_mulVec_iff]
  · simp only [Finset.mem_sdiff, hw, true_and,
      Units.val_inv_eq_inv_val, Units.val_mk0, Rat.cast_inv, Rat.cast_natCast]
    by_cases h : w ∈ D.levelPrimePlaces <;> simp [h, div_inv_eq_mul]
  · simp [hwc]

end TauCeti.OneSidedBound.AdmissibleData
