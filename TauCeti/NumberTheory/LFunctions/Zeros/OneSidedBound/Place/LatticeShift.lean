/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DiagonalModification
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RowLevel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Factorization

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

open IsDedekindDomain HeightOneSpectrum Matrix NumberField
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => P.hostField (22 * D.e)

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
/-- The direct level shift is the diagonal modification by `N` on `S ∩ D.levelPrimePlaces`. -/
theorem levelLatticeShift_def (S : Finset (HeightOneSpectrum (𝓞 E))) (l : ι) :
    D.levelLatticeShift S l = finiteAdelicUnitaryGroup.diagonalModification (S ∩ D.levelPrimePlaces)
      (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero)) l :=
  (rfl)

open Classical in
/-- The mirror level shift is the diagonal modification by `N⁻¹` on `S \ D.levelPrimePlaces`. -/
theorem levelLatticeDualShift_def (S : Finset (HeightOneSpectrum (𝓞 E))) (l : ι) :
    D.levelLatticeDualShift S l =
      finiteAdelicUnitaryGroup.diagonalModification (S \ D.levelPrimePlaces)
        (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero))⁻¹ l :=
  (rfl)

open Classical in
/-- The direct level shift tightens the marked coordinate at the intersection with the primes
of `πN`, loosens it at the conjugate intersection, and is trivial elsewhere. -/
@[simp]
theorem coe_proj_levelLatticeShift (S : Finset (HeightOneSpectrum (𝓞 E))) (l : ι)
    (w : HeightOneSpectrum (𝓞 E)) :
    (finiteAdelicUnitaryGroup.proj E ι w (D.levelLatticeShift S l) :
      Matrix ι ι (w.adicCompletion E)) =
    Matrix.diagonal fun i ↦ if i = l then
      (if w ∈ S ∩ D.levelPrimePlaces then (D.N : w.adicCompletion E) else 1) /
        (if w.conjPlace ∈ S ∩ D.levelPrimePlaces then (D.N : w.adicCompletion E) else 1)
      else 1 := by
  rw [levelLatticeShift_def, finiteAdelicUnitaryGroup.coe_proj_diagonalModification]
  simp only [Units.val_mk0, Rat.cast_natCast]

open Classical in
/-- The mirror level shift has the opposite scaling on the selected primes away from `πN`
and their conjugates; its other components are trivial. -/
@[simp]
theorem coe_proj_levelLatticeDualShift (S : Finset (HeightOneSpectrum (𝓞 E))) (l : ι)
    (w : HeightOneSpectrum (𝓞 E)) :
    (finiteAdelicUnitaryGroup.proj E ι w (D.levelLatticeDualShift S l) :
      Matrix ι ι (w.adicCompletion E)) =
    Matrix.diagonal fun i ↦ if i = l then
      (if w.conjPlace ∈ S \ D.levelPrimePlaces then (D.N : w.adicCompletion E) else 1) /
        (if w ∈ S \ D.levelPrimePlaces then (D.N : w.adicCompletion E) else 1) else 1 := by
  rw [levelLatticeDualShift_def, finiteAdelicUnitaryGroup.coe_proj_diagonalModification]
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
  rw [levelLatticeShift_def,
    finiteAdelicUnitaryGroup.mem_range_proj_diagonalModification_mulVec_iff]
  simp only [Finset.mem_inter, hw, hwc, true_and, false_and, ite_false, div_one, Units.val_mk0,
    Rat.cast_natCast]

open Classical in
/-- On the selected side, the marked coordinate of the mirror lattice may be divided by `N`
at places not dividing `πN`. This adds one denominator power at such places above `N`,
and changes nothing away from `N`. -/
theorem mem_range_proj_levelLatticeDualShift_mulVec_iff (S : Finset (HeightOneSpectrum (𝓞 E)))
    (l : ι) {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ S) (hwc : w.conjPlace ∉ S)
    (v : ι → w.adicCompletion E) :
    v ∈ Set.range (fun y : ι → w.adicCompletionIntegers E ↦
      (finiteAdelicUnitaryGroup.proj E ι w (D.levelLatticeDualShift S l) :
        Matrix ι ι (w.adicCompletion E)) *ᵥ fun i ↦ (y i : w.adicCompletion E)) ↔
    (∀ i ≠ l, v i ∈ w.adicCompletionIntegers E) ∧
      v l * (if w ∈ D.levelPrimePlaces then 1 else (D.N : w.adicCompletion E)) ∈
        w.adicCompletionIntegers E := by
  rw [levelLatticeDualShift_def,
    finiteAdelicUnitaryGroup.mem_range_proj_diagonalModification_mulVec_iff]
  simp only [Finset.mem_sdiff, hw, hwc, true_and, false_and, ite_false, div_one,
    Units.val_inv_eq_inv_val, Units.val_mk0, Rat.cast_inv, Rat.cast_natCast]
  by_cases h : w ∈ D.levelPrimePlaces <;> simp [h, div_inv_eq_mul]

open Classical in
/-- The inverse of the mirror level shift is the diagonal modification by `N` on
`S \ D.levelPrimePlaces`. -/
theorem levelLatticeDualShift_inv (S : Finset (HeightOneSpectrum (𝓞 E))) (l : ι) :
    (D.levelLatticeDualShift S l)⁻¹ =
      finiteAdelicUnitaryGroup.diagonalModification (S \ D.levelPrimePlaces)
        (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero)) l := by
  rw [levelLatticeDualShift_def, finiteAdelicUnitaryGroup.diagonalModification_inv, inv_inv]

open Classical in
/-- Multiplying the mirror shift by the uniform diagonal modification by `N` gives the direct
shift. -/
theorem levelLatticeDualShift_mul_diagonalModification_eq_levelLatticeShift
    (S : Finset (HeightOneSpectrum (𝓞 E))) (l : ι) :
    D.levelLatticeDualShift S l *
      finiteAdelicUnitaryGroup.diagonalModification S
        (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero)) l =
      D.levelLatticeShift S l := by
  have hN_ne (w : HeightOneSpectrum (𝓞 E)) : (D.N : w.adicCompletion E) ≠ 0 :=
    Nat.cast_ne_zero.mpr D.prime_N.ne_zero
  refine finiteAdelicUnitaryGroup.ext_proj fun w ↦ Units.ext ?_
  rw [map_mul, Units.val_mul, D.coe_proj_levelLatticeDualShift,
    finiteAdelicUnitaryGroup.coe_proj_diagonalModification, D.coe_proj_levelLatticeShift,
    Matrix.diagonal_mul_diagonal]
  ext a b
  simp only [Matrix.diagonal_apply, Units.val_mk0, Rat.cast_natCast]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a = l
    · subst ha
      simp only [ite_true]
      by_cases hw : w ∈ S <;> by_cases hwc : w.conjPlace ∈ S <;>
        by_cases hπ : w ∈ D.levelPrimePlaces <;> by_cases hπc : w.conjPlace ∈ D.levelPrimePlaces <;>
        simp [hw, hwc, hπ, hπc, hN_ne w]
    · simp [ha]
  · simp [hab]

/-- Helper: off-diagonal entry in row `l` of `N⁻¹ * proj w k` is integral at
`w ∈ D.levelPrimePlaces` for `k ∈ rowUnitaryLevel E M (Ideal.span {D.πN}) l`. -/
private theorem inv_N_mul_proj_row_mem_integers {M : Ideal (𝓞 E)} {l : ι}
    {k : finiteAdelicUnitaryGroup E ι} (hk : k ∈ rowUnitaryLevel E M (Ideal.span {D.πN}) l)
    {w : HeightOneSpectrum (𝓞 E)} (hπ : w ∈ D.levelPrimePlaces) {b : ι} (hb : b ≠ l) :
    (D.N : w.adicCompletion E)⁻¹ *
      (finiteAdelicUnitaryGroup.proj E ι w k : Matrix ι ι (w.adicCompletion E)) l b ∈
        w.adicCompletionIntegers E := by
  have hrow := algebraMap_inv_mul_sub_one_mem_of_mem_rowUnitaryLevel hk b
  have hrow_w : (algebraMap (𝓞 E) (w.adicCompletion E) D.πN)⁻¹ *
      (finiteAdelicUnitaryGroup.proj E ι w k : Matrix ι ι (w.adicCompletion E)) l b ∈
        w.adicCompletionIntegers E := by
    have hcomp := FiniteAdeleRing.mem_integralAdeles.mp hrow w
    have halg : (algebraMap E (FiniteAdeleRing (𝓞 E) E) (algebraMap (𝓞 E) E D.πN)⁻¹) w =
        (algebraMap (𝓞 E) (w.adicCompletion E) D.πN)⁻¹ := by
      rw [FiniteAdeleRing.algebraMap_apply_eq_algebraMap, map_inv₀,
        ← IsScalarTower.algebraMap_apply (𝓞 E) E (w.adicCompletion E)]
    simpa only [FiniteAdeleRing.mul_apply, halg, Matrix.sub_apply,
      Matrix.one_apply_ne (Ne.symm hb), sub_zero, finiteAdelicUnitaryGroup.proj_apply] using hcomp
  let πN' : 𝓞 E := IsCMField.ringOfIntegersComplexConj E D.πN
  have hstar_notMem : πN' ∉ w.asIdeal := fun hmem ↦
    D.conjPlace_notMem_levelPrimePlaces hπ (D.mem_levelPrimePlaces_iff.mpr (by
      simpa only [HeightOneSpectrum.mem_asIdeal_conjPlace_iff, πN'] using hmem))
  have hstar_val : Valued.v (algebraMap (𝓞 E) (w.adicCompletion E) πN') = 1 :=
    (w.notMem_asIdeal_iff_valued_algebraMap_eq_one (K := E)).mp hstar_notMem
  have hstar_inv_mem : (algebraMap (𝓞 E) (w.adicCompletion E) πN')⁻¹ ∈
      w.adicCompletionIntegers E := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hstar_val, inv_one]
  have hN_eq : (D.N : w.adicCompletion E) =
      algebraMap (𝓞 E) (w.adicCompletion E) D.πN *
        algebraMap (𝓞 E) (w.adicCompletion E) πN' := by
    rw [← map_mul, D.πN_mul_conj, map_natCast]
  rw [hN_eq, _root_.mul_inv_rev, mul_assoc]
  exact Subring.mul_mem _ hstar_inv_mem hrow_w

open Classical in
/-- Helper: at `w ∈ S ∩ D.levelPrimePlaces`, `proj w (levelLatticeShift S l)` scales row `l`
by `N`. -/
private theorem coe_proj_levelLatticeShift_of_mem {S : Finset (HeightOneSpectrum (𝓞 E))}
    (l : ι) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ S) (hπ : w ∈ D.levelPrimePlaces) :
    (finiteAdelicUnitaryGroup.proj E ι w (D.levelLatticeShift S l) :
      Matrix ι ι (w.adicCompletion E)) =
    Matrix.diagonal fun i ↦ if i = l then (D.N : w.adicCompletion E) else 1 := by
  have hπc : w.conjPlace ∉ D.levelPrimePlaces := D.conjPlace_notMem_levelPrimePlaces hπ
  rw [D.coe_proj_levelLatticeShift]
  congr 1; funext i; simp [hw, hπ, hπc]

open Classical in
/-- Helper: at `w ∈ S ∩ D.levelPrimePlaces`, `proj w (levelLatticeShift S l)⁻¹` scales row `l`
by `N⁻¹`. -/
private theorem coe_proj_levelLatticeShift_inv_of_mem {S : Finset (HeightOneSpectrum (𝓞 E))}
    (l : ι) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ S) (hπ : w ∈ D.levelPrimePlaces) :
    (finiteAdelicUnitaryGroup.proj E ι w (D.levelLatticeShift S l)⁻¹ :
      Matrix ι ι (w.adicCompletion E)) =
    Matrix.diagonal fun i ↦ if i = l then (D.N : w.adicCompletion E)⁻¹ else 1 := by
  have hπc : w.conjPlace ∉ D.levelPrimePlaces := D.conjPlace_notMem_levelPrimePlaces hπ
  rw [D.levelLatticeShift_def, finiteAdelicUnitaryGroup.diagonalModification_inv,
    finiteAdelicUnitaryGroup.coe_proj_diagonalModification]
  congr 1; funext i; simp [hw, hπ, hπc]

open Classical in
/-- **Integrality of a conjugated row level.** Conjugating any element of
`rowUnitaryLevel E M (Ideal.span {D.πN}) l` by `D.levelLatticeShift S l` yields an element of
`integralAdelicUnitaryGroup E ι`. -/
theorem inv_levelLatticeShift_mul_mul_mem_integralAdelicUnitaryGroup
    {S : Finset (HeightOneSpectrum (𝓞 E))} {M : Ideal (𝓞 E)} {l : ι}
    {k : finiteAdelicUnitaryGroup E ι}
    (hk : k ∈ rowUnitaryLevel E M (Ideal.span {D.πN}) l) :
    (D.levelLatticeShift S l)⁻¹ * k * D.levelLatticeShift S l ∈
      integralAdelicUnitaryGroup E ι := by
  have h_entry {k' : finiteAdelicUnitaryGroup E ι}
      (hk' : k' ∈ rowUnitaryLevel E M (Ideal.span {D.πN}) l)
      {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ S) (hπ : w ∈ D.levelPrimePlaces) (a b : ι) :
      (finiteAdelicUnitaryGroup.proj E ι w
        ((D.levelLatticeShift S l)⁻¹ * k' * D.levelLatticeShift S l) :
          Matrix ι ι (w.adicCompletion E)) a b ∈ w.adicCompletionIntegers E := by
    have hk_entry (i i' : ι) :
        (finiteAdelicUnitaryGroup.proj E ι w k' : Matrix ι ι (w.adicCompletion E)) i i' ∈
          w.adicCompletionIntegers E := by
      rw [finiteAdelicUnitaryGroup.proj_apply]
      exact finiteAdelicUnitaryGroup.entry_mem_adicCompletionIntegers_of_mem_integralOn
        (finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn Set.univ
          (principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι M
            (rowUnitaryLevel_le_principalUnitaryLevel M _ l hk'))) (Set.mem_univ w) i i'
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul,
      D.coe_proj_levelLatticeShift_inv_of_mem l hw hπ,
      D.coe_proj_levelLatticeShift_of_mem l hw hπ, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases ha : a = l <;> by_cases hb : b = l
    · subst ha hb; simpa only [ite_true, mul_right_comm,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr D.prime_N.ne_zero : (D.N : w.adicCompletion E) ≠ 0),
        one_mul] using hk_entry _ _
    · subst ha; simpa only [ite_true, hb, ite_false, mul_one] using
        D.inv_N_mul_proj_row_mem_integers hk' hπ hb
    · subst hb; simpa only [ha, ite_false, one_mul, ite_true] using
        mul_mem (hk_entry _ _) (natCast_mem (w.adicCompletionIntegers E) D.N)
    · simpa only [ha, hb, ite_false, one_mul, mul_one] using hk_entry _ _
  have hSπ : (D.levelLatticeShift S l)⁻¹ * k * D.levelLatticeShift S l ∈
      finiteAdelicUnitaryGroup.integralOn E ι ((S ∩ D.levelPrimePlaces : Finset _) : Set _) := by
    refine finiteAdelicUnitaryGroup.mem_integralOn_iff.mpr fun w hw ↦ ?_
    obtain ⟨hwS, hwπ⟩ := Finset.mem_inter.mp hw
    refine (Matrix.GeneralLinearGroup.mem_range_map_subtype_iff
      (w.adicCompletionIntegers E).toSubring).2 ⟨h_entry hk hwS hwπ, fun a b ↦ ?_⟩
    rw [← map_inv, show ((D.levelLatticeShift S l)⁻¹ * k * D.levelLatticeShift S l)⁻¹ =
      (D.levelLatticeShift S l)⁻¹ * k⁻¹ * D.levelLatticeShift S l by group]
    exact h_entry (inv_mem hk) hwS hwπ a b
  rw [← finiteAdelicUnitaryGroup.integralOn_univ, finiteAdelicUnitaryGroup.mem_integralOn_iff]
  intro w _
  by_cases hw : w ∈ S ∩ D.levelPrimePlaces
  · exact finiteAdelicUnitaryGroup.mem_integralOn_iff.mp hSπ w hw
  · by_cases hwc : w.conjPlace ∈ S ∩ D.levelPrimePlaces
    · rw [← finiteAdelicUnitaryGroup.integralOn_preimage_conjPlace] at hSπ
      exact finiteAdelicUnitaryGroup.mem_integralOn_iff.mp hSπ w hwc
    · have hδ : finiteAdelicUnitaryGroup.proj E ι w (D.levelLatticeShift S l) = 1 := by
        refine Units.ext ?_; rw [D.coe_proj_levelLatticeShift]
        ext i i'; simp [hw, hwc, Matrix.diagonal_apply, Matrix.one_apply]
      simp only [map_mul, map_inv, hδ, inv_one, one_mul, mul_one]
      exact finiteAdelicUnitaryGroup.mem_integralOn_iff.mp
        (finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn _
          (principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι M
            (rowUnitaryLevel_le_principalUnitaryLevel M _ l hk))) w (Set.mem_univ w)

end TauCeti.OneSidedBound.AdmissibleData
