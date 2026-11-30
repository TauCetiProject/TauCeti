/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.UpOperator

/-!
# Level invariance of the direct theta datum

The direct datum tests whether a marked source column is the marked target basis vector.
Left and right translations preserve this test precisely when they preserve the two marked
lines and their scalars cancel. In particular, fixing each marked vector suffices. The lift
law then transports the corresponding invariance to vectors produced by the direct lift.

This is the residue-matrix calculation underlying
`New.Data.omega_schrodingerOpAtN_directDatum` in `New/UpperBound/Divisibility/ValuationAtLevel.lean`
of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ValuationAtLevel.lean
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.ThetaLift

section ResidueMatrices

variable {k R m m' : Type*} [Zero k] [One k] [DecidableEq R] [Fintype m'] [DecidableEq m']

/-- The direct datum is supported on matrices sending the marked source vector to the marked
target vector. -/
@[simp]
theorem directDatum_eq_one_iff [Zero R] [One R] [NeZero (1 : k)] (l : m) (l' : m')
    (T : Matrix m' m R) : directDatum k l l' T = 1 ↔ T.col l = Pi.single l' 1 := by
  simp [directDatum_def, (NeZero.ne (1 : k)).symm]

variable [CommSemiring R] [Fintype m] [DecidableEq m]

/-- Translating on both sides by matrices scaling the marked basis vectors by inverse units
preserves the direct datum. -/
theorem directDatum_mul_mul (l : m) (l' : m') (A : Matrix m m R) (B : GL m' R)
    (u : Rˣ) (hA : A.col l = Pi.single l (u : R))
    (hB : (B : Matrix m' m' R).col l' = Pi.single l' (↑u⁻¹ : R))
    (T : Matrix m' m R) : directDatum k l l' (B.val * T * A) = directDatum k l l' T := by
  have hcol : (B.val * T * A).col l = B.val *ᵥ ((u : R) • T.col l) := by
    have hsingle : Pi.single l (u : R) = (u : R) • (Pi.single l 1 : m → R) := by
      ext i
      by_cases hi : i = l <;> simp [hi]
    rw [Matrix.mul_assoc, col_mul_eq_mulVec_col, col_mul_eq_mulVec_col, hA, hsingle,
      mulVec_smul, mulVec_single_one]
  have he : B.val *ᵥ ((u : R) • (Pi.single l' 1 : m' → R)) = Pi.single l' 1 := by
    rw [mulVec_smul, mulVec_single_one, hB]
    ext i
    by_cases hi : i = l' <;> simp [hi]
  have hc : (B.val * T * A).col l = Pi.single l' 1 ↔ T.col l = Pi.single l' 1 := by
    calc
      _ ↔ B.val *ᵥ ((u : R) • T.col l) = B.val *ᵥ ((u : R) • Pi.single l' 1) := by
        rw [hcol, he]
      _ ↔ _ := (mulVec_injective_of_isUnit B.isUnit).eq_iff.trans u.isUnit.smul_left_cancel
  simp only [directDatum_def, lastColDatum_apply, hc]

/-- If the direct datum distinguishes zero and one, a translation preserves it exactly when the
source and target marked columns are scaled by inverse units. No invertibility of the source
matrix off the marked line is needed. -/
theorem directDatum_mul_mul_eq_iff [IsLeftCancelAdd R] [NeZero (1 : k)] (l : m) (l' : m')
    (A : Matrix m m R) (B : GL m' R) :
    (∀ T : Matrix m' m R, directDatum k l l' (B.val * T * A) = directDatum k l l' T) ↔
      ∃ u : Rˣ, A.col l = Pi.single l (u : R) ∧ B.val.col l' = Pi.single l' (↑u⁻¹ : R) := by
  refine ⟨?_, fun ⟨u, hA, hB⟩ T ↦ directDatum_mul_mul l l' A B u hA hB T⟩
  intro h
  let T₀ : Matrix m' m R := Matrix.single l' l 1
  have col_test (T : Matrix m' m R) (hT : T.col l = Pi.single l' 1) :
      B.val *ᵥ (T *ᵥ A.col l) = Pi.single l' 1 := by
    have he := (directDatum_eq_one_iff (k := k) l l' (B.val * T * A)).mp
      ((h T).trans ((directDatum_eq_one_iff l l' T).mpr hT))
    simpa only [Matrix.mul_assoc, col_mul_eq_mulVec_col] using he
  have hbase : T₀.col l = Pi.single l' 1 := by
    ext i
    simp [T₀, Matrix.single_apply, Pi.single_apply, eq_comm]
  have h₀ := col_test T₀ hbase
  -- Vary one unmarked column without leaving the support of the indicator.
  have hA (i : m) (hi : i ≠ l) : A i l = 0 := by
    let T : Matrix m' m R := Matrix.single l' l 1 + Matrix.single l' i 1
    have hT : T.col l = Pi.single l' 1 := by
      ext j
      simp [T, Matrix.single_apply_of_col_ne l' j hi, ← hbase, T₀]
    have he := mulVec_injective_of_isUnit B.isUnit ((col_test T hT).trans h₀.symm)
    have he' : A l l + A i l = A l l + 0 := by
      simpa [T, T₀, add_mulVec, Matrix.single_mulVec_eq, col_apply] using congrFun he l'
    exact add_left_cancel he'
  have hdiag : A.col l = Pi.single l (A l l) := by
    ext i
    by_cases hi : i = l <;> simp [col_apply, hi, hA]
  have hscaled : A l l • B.val.col l' = Pi.single l' 1 := by
    have hvec : T₀ *ᵥ A.col l = A l l • Pi.single l' 1 := by
      simp [T₀, Matrix.single_mulVec_eq, col_apply]
    rwa [hvec, mulVec_smul, mulVec_single_one] at h₀
  -- The marked coordinate of the image of the base test matrix gives a scalar inverse.
  have hunit : IsUnit (A l l) := by
    have hm : A l l * B.val l' l' = 1 := by
      simpa [col_apply] using congrFun hscaled l'
    exact IsUnit.of_mul_eq_one _ hm
  obtain ⟨u, hu⟩ := hunit
  refine ⟨u, hu.symm ▸ hdiag, ?_⟩
  rw [← hu] at hscaled
  apply u.isUnit.smul_left_cancel.mp
  rw [hscaled]
  ext i
  by_cases hi : i = l' <;> simp [hi]

end ResidueMatrices

section Lift

variable {k A F R : Type*} [CommRing k] [CommRing A] [CommRing F] [Algebra A F]
  [CommRing R] [DecidableEq R] {m m' : Type*} [Fintype m] [DecidableEq m]
  [Fintype m'] [DecidableEq m'] {V V' : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k V']
  {red : A →+* R} {π : Representation k (GL m F) V} {π' : Representation k (GL m' F) V'}
  {D : GL m F} {D' : GL m' F} {l : m} {l' : m'}
  {L : (Matrix m' m R → k) →ₗ[k] V →ₗ[k] V'} {γ : k}

/-- Matched column scalings leave a direct lift unchanged under the paired source and target
translations. This applies in particular to levels that fix the marked columns after reduction. -/
theorem LiftLaw.map_directDatum_apply (hL : LiftLaw red π π' D D' l l' L γ)
    (a : GL m A) (b : GL m' A) (u : Rˣ)
    (ha : (map red a).val.col l = Pi.single l (u : R))
    (hb : (map red b).val.col l' = Pi.single l' (↑u⁻¹ : R)) (φ : V) :
    π' (map (algebraMap A F) b) (L (directDatum k l l') (π (map (algebraMap A F) a) φ)) =
      L (directDatum k l l') φ := by
  have hdatum : (fun T ↦ directDatum k l l' ((map red b).val * T * (map red a).val)) =
      directDatum k l l' := funext (directDatum_mul_mul l l' _ _ u ha hb)
  simpa only [hdatum] using hL.equivariant a b (directDatum k l l') φ

end Lift

end TauCeti.ThetaLift
