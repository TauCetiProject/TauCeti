/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.LinearAlgebra.Unimodular
import Mathlib.Tactic.LinearCombination

/-!
# The special linear group acting on unimodular vectors and on `ℙ¹(R)`

Let `R` be a commutative ring. A matrix of determinant one sends unimodular column vectors to
unimodular column vectors and commutes with multiplication by units, so `SL(n, R)` acts on the
unimodular vectors of `Rⁿ` (`TauCeti.Module.unimodularSubMulAction R (n → R)`) and on their
classes up to a unit. For `n = 2` these classes are the points `(x : y)` of the projective line
`ℙ¹(R)`, the model of `ℙ¹(R)` used for the cosets of the congruence levels `K₀(I)`.

The action of `SL(2, R)` is transitive on unimodular vectors, over every commutative ring: if
`x b₀ + y b₁ = 1`, then the matrix `!![x, -b₁; y, b₀]` has determinant one and first column
`(x, y)`. The stabilizer of the point `(1 : 0)` consists of the matrices with lower-left entry
zero. Through reduction modulo `N`, these two facts identify the cosets of `Γ₀(N)` in
`SL(2, ℤ)` with `ℙ¹(ℤ/N)`.

## Main declarations

* `Matrix.SpecialLinearGroup.instMulActionUnimodular`: `SL(n, R)` acts on the unimodular vectors
  of `Rⁿ` by matrix-vector multiplication, commuting with the units of `R`; it therefore acts on
  their unit orbits.
* `Matrix.SpecialLinearGroup.exists_smul_unimodularOneZero_eq`: every unimodular vector of `R²`
  is the first column of a matrix of `SL(2, R)`, so `SL(2, R)` acts transitively on the
  unimodular vectors and on `ℙ¹(R)`.
* `Matrix.SpecialLinearGroup.smul_mk_unimodularOneZero_eq_iff`: a matrix of `SL(2, R)` fixes
  `(1 : 0)` exactly when its lower-left entry vanishes.
* `Matrix.SpecialLinearGroup.neg_one_smul_projectiveLine`: `-1` acts trivially on `ℙ¹(R)`, so
  the action of `SL(2, R)` on `ℙ¹(R)` is one of `SL(2, R) / {±1}`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer 2005, §3.8.
* J. Voight, *Quaternion Algebras*, GTM 288, §26.4, for the projective line over a ring.
-/

public section

open TauCeti.Module

namespace Matrix.SpecialLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- A matrix of determinant one maps a unimodular column vector to a unimodular one. -/
theorem isUnimodular_smul_iff (A : SpecialLinearGroup n R) {v : n → R} :
    Module.IsUnimodular R (A • v) ↔ Module.IsUnimodular R v := by
  rw [SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]
  exact Matrix.GeneralLinearGroup.isUnimodular_mulVec_iff (toGL A)

/-- `SL(n, R)` acts on the unimodular column vectors of `Rⁿ` by matrix-vector multiplication. -/
instance instMulActionUnimodular :
    MulAction (SpecialLinearGroup n R) (unimodularSubMulAction R (n → R)) where
  smul A v := ⟨A • (v : n → R), mem_unimodularSubMulAction.mpr
    ((isUnimodular_smul_iff A).mpr (mem_unimodularSubMulAction.mp v.property))⟩
  one_smul v := Subtype.ext (one_smul _ (v : n → R))
  mul_smul A B v := Subtype.ext (mul_smul A B (v : n → R))

/-- The action on unimodular vectors is matrix-vector multiplication. -/
@[simp]
theorem coe_smul_unimodular (A : SpecialLinearGroup n R) (v : unimodularSubMulAction R (n → R)) :
    ((A • v : unimodularSubMulAction R (n → R)) : n → R) = A • (v : n → R) :=
  (rfl)

/-- The action on unimodular vectors commutes with multiplication by units, so `SL(n, R)` also
acts on the unit orbits of unimodular vectors. -/
instance instSMulCommClassUnitsUnimodular :
    SMulCommClass (SpecialLinearGroup n R) Rˣ (unimodularSubMulAction R (n → R)) where
  smul_comm A u v := Subtype.ext <| by
    simp only [coe_smul_unimodular, SubMulAction.val_smul, Units.smul_def]
    exact smul_comm A (u : R) (v : n → R)

/-! ### The projective line `ℙ¹(R)` -/

/-- The unimodular vector `(1, 0)` of `R²`, representing the point `(1 : 0)` of `ℙ¹(R)`. -/
def unimodularOneZero (R : Type*) [CommRing R] : unimodularSubMulAction R (Fin 2 → R) :=
  ⟨![1, 0], mem_unimodularSubMulAction.mpr (IsUnit.isUnimodular_pi (i := 0) (by simp))⟩

@[simp]
theorem coe_unimodularOneZero : (unimodularOneZero R : Fin 2 → R) = ![1, 0] :=
  (rfl)

/-- A matrix of `SL(2, R)` sends `(1, 0)` to its first column. -/
@[simp]
theorem smul_vecCons_one_zero (A : SpecialLinearGroup (Fin 2) R) :
    A • ![(1 : R), 0] = ![A 0 0, A 1 0] := by
  ext i
  fin_cases i <;> simp [SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

/-- A matrix of `SL(2, R)` sends the unimodular vector `(1, 0)` to its first column. -/
theorem coe_smul_unimodularOneZero (A : SpecialLinearGroup (Fin 2) R) :
    ((A • unimodularOneZero R : unimodularSubMulAction R (Fin 2 → R)) : Fin 2 → R) =
      ![A 0 0, A 1 0] := by
  simp

/-- **Every unimodular vector of `R²` is the first column of a matrix of `SL(2, R)`**, over every
commutative ring `R`. -/
theorem exists_smul_unimodularOneZero_eq (v : unimodularSubMulAction R (Fin 2 → R)) :
    ∃ A : SpecialLinearGroup (Fin 2) R, A • unimodularOneZero R = v := by
  obtain ⟨b, hb⟩ := TauCeti.Module.isUnimodular_pi_iff.mp (mem_unimodularSubMulAction.mp v.property)
  rw [Fin.sum_univ_two] at hb
  have hdet : (!![(v : Fin 2 → R) 0, -b 1; (v : Fin 2 → R) 1, b 0]).det = 1 := by
    rw [Matrix.det_fin_two_of]
    linear_combination hb
  obtain ⟨A, hA⟩ : ∃ A : SpecialLinearGroup (Fin 2) R,
      (A : Matrix (Fin 2) (Fin 2) R) = !![(v : Fin 2 → R) 0, -b 1; (v : Fin 2 → R) 1, b 0] :=
    ⟨⟨_, hdet⟩, rfl⟩
  refine ⟨A, Subtype.ext ?_⟩
  rw [coe_smul_unimodularOneZero, hA]
  ext i
  fin_cases i <;> rfl

/-- `SL(2, R)` acts transitively on the unimodular vectors of `R²`. -/
instance instIsPretransitiveUnimodular :
    MulAction.IsPretransitive (SpecialLinearGroup (Fin 2) R)
      (unimodularSubMulAction R (Fin 2 → R)) where
  exists_smul_eq v w := by
    obtain ⟨A, rfl⟩ := exists_smul_unimodularOneZero_eq v
    obtain ⟨B, rfl⟩ := exists_smul_unimodularOneZero_eq w
    exact ⟨B * A⁻¹, by rw [mul_smul, inv_smul_smul]⟩

/-- `SL(2, R)` acts transitively on `ℙ¹(R)`, the unimodular vectors of `R²` up to a unit. -/
instance instIsPretransitiveProjectiveLine :
    MulAction.IsPretransitive (SpecialLinearGroup (Fin 2) R)
      (MulAction.orbitRel.Quotient Rˣ (unimodularSubMulAction R (Fin 2 → R))) where
  exists_smul_eq x y := by
    induction x using Quotient.inductionOn with | h v => ?_
    induction y using Quotient.inductionOn with | h w => ?_
    obtain ⟨A, rfl⟩ := MulAction.exists_smul_eq (SpecialLinearGroup (Fin 2) R) v w
    exact ⟨A, rfl⟩

/-- **The stabilizer of `(1 : 0)`.** A matrix of `SL(2, R)` fixes the point `(1 : 0)` of `ℙ¹(R)`
exactly when its lower-left entry vanishes. -/
theorem smul_mk_unimodularOneZero_eq_iff (A : SpecialLinearGroup (Fin 2) R) :
    A • (Quotient.mk _ (unimodularOneZero R) :
        MulAction.orbitRel.Quotient Rˣ (unimodularSubMulAction R (Fin 2 → R))) =
      Quotient.mk _ (unimodularOneZero R) ↔ A 1 0 = 0 := by
  rw [MulAction.orbitRel.Quotient.smul_mk, Quotient.eq, MulAction.orbitRel_apply]
  constructor
  · rintro ⟨u, hu⟩
    simpa using (congrFun (congrArg Subtype.val hu) 1).symm
  · intro h
    have hdet : A 0 0 * A 1 1 = 1 := by
      have hA := A.det_coe
      rwa [Matrix.det_fin_two, h, mul_zero, sub_zero] at hA
    refine ⟨Units.mkOfMulEqOne _ _ hdet, Subtype.ext ?_⟩
    ext i
    fin_cases i <;> simp [Units.smul_def, h]

/-- The matrix `-1` of `SL(2, R)` acts trivially on `ℙ¹(R)`: it multiplies by the unit `-1`. -/
@[simp]
theorem neg_one_smul_projectiveLine
    (x : MulAction.orbitRel.Quotient Rˣ (unimodularSubMulAction R (Fin 2 → R))) :
    (-1 : SpecialLinearGroup (Fin 2) R) • x = x := by
  induction x using Quotient.inductionOn with | h v => ?_
  rw [MulAction.orbitRel.Quotient.smul_mk, Quotient.eq, MulAction.orbitRel_apply]
  refine ⟨-1, Subtype.ext ?_⟩
  simp [Units.smul_def, SpecialLinearGroup.smul_def]

end Matrix.SpecialLinearGroup
