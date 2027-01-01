/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.GroupTheory.SurfaceGroup.LowGenus
public import TauCeti.GroupTheory.SurfaceGroup.PureMappingClass.Twist

/-!
# Matrix action of torus Dehn twists

On the torus group `S⁺(1, 0) ≅ ℤ²` (`torusEquiv`), the two Dehn twists `twistA 0 k` and
`twistB 0 k` act by the standard unipotent matrices in `SL₂(ℤ)`:

* `twistA` fixes `a` and sends `b` to `a ^ k * b`, hence acts by `!![1, k; 0, 1]`;
* `twistB` fixes `b` and sends `a` to `b ^ k * a`, hence acts by `!![1, 0; k, 1]`.

Both matrices have determinant one, matching the orientation-preserving (symplectic) action of
`Mod⁺(T²) ≅ SL₂(ℤ)` on `H₁(T²; ℤ)`.

## Main results

* `TauCeti.SurfaceGroup.Orientable.torusTwistAMatrix`,
  `torusTwistBMatrix`: the matrices `!![1, k; 0, 1]` and `!![1, 0; k, 1]`.
* `torusEquiv_twistA_a/b`, `torusEquiv_twistB_a/b`: the action on the basis generators.
* `torusTwistA_matrix`, `torusTwistB_matrix`: the matrix-vector formulas on all of `ℤ²`.
* `torusTwistA_matrix_det`, `torusTwistB_matrix_det`: both determinants are one.
-/

public section

noncomputable section

open scoped Matrix

namespace TauCeti

namespace SurfaceGroup

namespace Orientable

/-- The matrix `!![1, k; 0, 1]` of the Dehn twist `twistA 0 k` on the torus. -/
def torusTwistAMatrix (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, k; 0, 1]

/-- The matrix `!![1, 0; k, 1]` of the Dehn twist `twistB 0 k` on the torus. -/
def torusTwistBMatrix (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 0; k, 1]

/-- `twistA 0 k` fixes the first torus generator `a`. -/
@[simp]
theorem torusEquiv_twistA_a (k : ℤ) :
    torusEquiv (twistA (m := 0) (0 : Fin 1) k (a 1 0 0)) =
      Multiplicative.ofAdd (Pi.single 0 1) := by
  rw [twistA_a, torusEquiv_a]

/-- `twistA 0 k` sends the second torus generator `b` to `a ^ k * b`. -/
@[simp]
theorem torusEquiv_twistA_b (k : ℤ) :
    torusEquiv (twistA (m := 0) (0 : Fin 1) k (b 1 0 0)) =
      Multiplicative.ofAdd (fun i : Fin 2 => if i = 0 then k else 1) := by
  rw [twistA_b_self, map_mul, map_zpow, torusEquiv_a, torusEquiv_b]
  apply Multiplicative.ofAdd.injective
  ext i
  fin_cases i <;> simp [Pi.single]

/-- `twistB 0 k` sends the first torus generator `a` to `b ^ k * a`. -/
@[simp]
theorem torusEquiv_twistB_a (k : ℤ) :
    torusEquiv (twistB (m := 0) (0 : Fin 1) k (a 1 0 0)) =
      Multiplicative.ofAdd (fun i : Fin 2 => if i = 0 then 1 else k) := by
  rw [twistB_a_self, map_mul, map_zpow, torusEquiv_a, torusEquiv_b]
  apply Multiplicative.ofAdd.injective
  ext i
  fin_cases i <;> simp [Pi.single]

/-- `twistB 0 k` fixes the second torus generator `b`. -/
@[simp]
theorem torusEquiv_twistB_b (k : ℤ) :
    torusEquiv (twistB (m := 0) (0 : Fin 1) k (b 1 0 0)) =
      Multiplicative.ofAdd (Pi.single 1 1) := by
  rw [twistB_b, torusEquiv_b]

/-- The Dehn twist `twistA 0 k` acts on `ℤ²` by the matrix `!![1, k; 0, 1]`. -/
theorem torusTwistA_matrix (k : ℤ) (v : Fin 2 → ℤ) :
    Multiplicative.toAdd
        (torusEquiv (twistA (m := 0) (0 : Fin 1) k
          (torusEquiv.symm (Multiplicative.ofAdd v)))) =
      torusTwistAMatrix k *ᵥ v := by
  simp only [torusEquiv_symm_apply, toAdd_ofAdd]
  have hcalc : twistA (m := 0) (0 : Fin 1) k
      (a 1 0 0 ^ v 0 * b 1 0 0 ^ v 1) =
      a 1 0 0 ^ (v 0 + k * v 1) * b 1 0 0 ^ v 1 := by
    rw [map_mul, map_zpow, map_zpow, twistA_a, twistA_b_self]
    have hcomm : Commute (a 1 0 0 ^ k) (b 1 0 0) :=
      commute_torus_a_b.zpow_left k
    rw [hcomm.mul_zpow (v 1), ← zpow_mul, ← mul_assoc, ← zpow_add]
  rw [hcalc, map_mul, map_zpow, map_zpow, torusEquiv_a, torusEquiv_b]
  apply Multiplicative.ofAdd.injective
  ext i
  fin_cases i <;>
    simp [torusTwistAMatrix, dotProduct, Fin.sum_univ_two, Pi.single]

/-- The Dehn twist `twistB 0 k` acts on `ℤ²` by the matrix `!![1, 0; k, 1]`. -/
theorem torusTwistB_matrix (k : ℤ) (v : Fin 2 → ℤ) :
    Multiplicative.toAdd
        (torusEquiv (twistB (m := 0) (0 : Fin 1) k
          (torusEquiv.symm (Multiplicative.ofAdd v)))) =
      torusTwistBMatrix k *ᵥ v := by
  simp only [torusEquiv_symm_apply, toAdd_ofAdd]
  have hcalc : twistB (m := 0) (0 : Fin 1) k
      (a 1 0 0 ^ v 0 * b 1 0 0 ^ v 1) =
      a 1 0 0 ^ v 0 * b 1 0 0 ^ (k * v 0 + v 1) := by
    rw [map_mul, map_zpow, map_zpow, twistB_a_self, twistB_b]
    have hcomm : Commute (b 1 0 0 ^ k) (a 1 0 0) :=
      commute_torus_a_b.symm.zpow_left k
    rw [hcomm.mul_zpow (v 0), ← zpow_mul,
      (commute_torus_a_b.symm.zpow_zpow (k * v 0) (v 0)).eq, mul_assoc, ← zpow_add]
  rw [hcalc, map_mul, map_zpow, map_zpow, torusEquiv_a, torusEquiv_b]
  apply Multiplicative.ofAdd.injective
  ext i
  fin_cases i <;>
    simp [torusTwistBMatrix, dotProduct, Fin.sum_univ_two, Pi.single]

/-- The matrix of `twistA` has determinant one. -/
theorem torusTwistA_matrix_det (k : ℤ) :
    (torusTwistAMatrix k).det = 1 := by
  simp [torusTwistAMatrix, Matrix.det_fin_two]

/-- The matrix of `twistB` has determinant one. -/
theorem torusTwistB_matrix_det (k : ℤ) :
    (torusTwistBMatrix k).det = 1 := by
  simp [torusTwistBMatrix, Matrix.det_fin_two]

end Orientable

end SurfaceGroup

end TauCeti
