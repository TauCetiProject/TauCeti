/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

/-!
# Reversed characteristic polynomials after a rank-one perturbation

The reversed characteristic polynomials `det (1 - X A)` and `det (1 - X (A + u vᵀ))` differ by the
power series factor `1 - ∑ k, (vᵀ A ^ k u) X ^ (k + 1)`, the expansion of
`1 - X vᵀ (1 - X A)⁻¹ u`. This is `Matrix.coe_charpolyRev_add_vecMulVec`. It holds over every
commutative ring.
-/

public section

namespace Matrix

open Polynomial

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- **A rank-one perturbation of the reversed characteristic polynomial**, as power series:
`det (1 - X (A + u vᵀ)) = det (1 - X A) * (1 - ∑ k, (vᵀ A ^ k u) X ^ (k + 1))`. -/
theorem coe_charpolyRev_add_vecMulVec (A : Matrix ι ι R) (u v : ι → R) :
    ((A + vecMulVec u v).charpolyRev : PowerSeries R) =
      (A.charpolyRev : PowerSeries R) *
        (1 - PowerSeries.X * PowerSeries.mk fun k ↦ v ⬝ᵥ (A ^ k *ᵥ u)) := by
  have hrev (B : Matrix ι ι R) : (B.charpolyRev : PowerSeries R) =
      (1 - (PowerSeries.X : PowerSeries R) • B.map PowerSeries.C).det := by
    rw [← coeToPowerSeries.ringHom_apply, charpolyRev, RingHom.map_det]
    congr 1
    ext1 i j
    by_cases hij : i = j <;> simp [hij, -X_mul_C]
  -- `w = ∑ k, (A ^ k u) X ^ k` solves `(1 - X A) w = u`
  let w : ι → PowerSeries R := fun i ↦ PowerSeries.mk fun k ↦ (A ^ k *ᵥ u) i
  have hw : (1 - (PowerSeries.X : PowerSeries R) • A.map PowerSeries.C) *ᵥ w =
      PowerSeries.C ∘ u := by
    ext i k
    rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub]
    cases k with
    | zero => simp [w]
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp only [w, PowerSeries.coeff_mk, pow_succ', ← mulVec_mulVec]
      simp [mulVec, dotProduct]
  have hmul : 1 - (PowerSeries.X : PowerSeries R) • (A + vecMulVec u v).map PowerSeries.C =
      (1 - (PowerSeries.X : PowerSeries R) • A.map PowerSeries.C) *
        ((1 : PowerSeries R) • 1 + vecMulVec (-(PowerSeries.X : PowerSeries R) • w)
          (PowerSeries.C ∘ v)) := by
    rw [one_smul, Matrix.mul_add, mul_one, mul_vecMulVec, mulVec_smul, hw]
    ext1 i j
    simp [vecMulVec_apply]
    ring
  rw [hrev, hrev, hmul, det_mul, det_smul_one_add_vecMulVec, dotProduct_comm]
  simp only [one_pow, mul_one]
  congr 1
  ext k
  cases k <;> simp [w, dotProduct]

end Matrix
