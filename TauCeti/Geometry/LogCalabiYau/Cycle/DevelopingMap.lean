/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.LogCalabiYau.Cycle.ConeComplex
public import TauCeti.Geometry.LogCalabiYau.Cycle.Monodromy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Developing a cycle of rational curves

The integer-indexed developing matrices extend the products of step matrices to negative
indices. They determine the rays of the lifted cone complex. For cycles of length at least two, the
developing map on each lifted open star is a chart followed by a linear map
(`developingMap_eq_devMatrixInt_mulVec_chart`). Translation by a full period acts by
the monodromy matrix (`developingMap_deck`).

## References

* M. Gross, P. Hacking, and S. Keel, *Mirror symmetry for log Calabi–Yau surfaces I*,
  Publ. Math. IHÉS 122 (2015), §1.2, (1.1), Example 1.7, and Lemma 1.8.
-/

public section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.LogCalabiYau

open CycleConePoint

section Developing

-- Reduce the action on basis vectors before expanding the matrix entries.
@[simp↓] theorem transitionMatrix_mulVec_e2 (k : ℤ) :
    (transitionMatrix k : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![0, 1] = ![1, 0] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp↓] theorem stepMatrix_mulVec_e2 (k : ℤ) :
    (stepMatrix k : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![0, 1] = ![-1, -k] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp↓] theorem stepMatrix_mulVec_e1 (k : ℤ) :
    (stepMatrix k : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] = ![0, 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The `z`-th developing ray `(devMatrixInt d z) *ᵥ ![0, 1]` in `ℤ^2` on the lift. -/
def devRayInt {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) : Fin 2 → ℤ :=
  (devMatrixInt d z : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![0, 1]

@[simp] theorem devRayInt_zero {n : ℕ} (d : ZMod n → ℤ) : devRayInt d 0 = ![0, 1] := by
  simp [devRayInt]

theorem devRayInt_sub_one_eq {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    devRayInt d (z - 1) = (devMatrixInt d z : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] := by
  rw [devRayInt, devMatrixInt_sub_one, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
    transitionMatrix_mulVec_e2]

theorem devRayInt_add_one_eq {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    devRayInt d (z + 1) = (devMatrixInt d z : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
      ![-1, -affineWeight d z] := by
  rw [devRayInt, devMatrixInt_add_one, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
    stepMatrix_mulVec_e2]

@[simp] theorem devRayInt_one {n : ℕ} (d : ZMod n → ℤ) :
    devRayInt d 1 = ![-1, -affineWeight d 0] := by
  simpa using devRayInt_add_one_eq d 0

/-- Deck translation by `n` acts on `devRayInt` via `monodromy d`. -/
theorem devRayInt_add_length {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    devRayInt d (z + n) = (monodromy d : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ devRayInt d z := by
  simp only [devRayInt, devMatrixInt_add_length, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mulVec_mulVec]

/-- The wall relation for three consecutive developing rays on the integer lift. -/
theorem devRayInt_add_devRayInt {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    devRayInt d z + devRayInt d (z + 2) =
      (-affineWeight d ((z + 1 : ℤ) : ZMod n)) • devRayInt d (z + 1) := by
  have hp := devRayInt_sub_one_eq d (z + 1)
  rw [add_sub_cancel_right] at hp
  rw [hp, show z + 2 = z + 1 + 1 by omega, devRayInt_add_one_eq, devRayInt,
    ← Matrix.mulVec_add, ← Matrix.mulVec_smul]
  congr 1; ext t; fin_cases t <;> simp

/-- The integer-indexed rays and open cones of the lifted punctured complex. -/
inductive LiftedConePoint (R : Type*) [Zero R] [LT R] where
  | ray : ℤ → {x : R // 0 < x} → LiftedConePoint R
  | interior : ℤ → {x : R // 0 < x} → {x : R // 0 < x} → LiftedConePoint R

namespace LiftedConePoint

section Lifted

variable {R : Type*} [Zero R] [LT R]

/-- Project the lifted rays and cones by reducing their indices modulo `n`. -/
def proj (n : ℕ) : LiftedConePoint R → CycleConePoint n R
  | .ray z r => .ray (z : ZMod n) r
  | .interior z a b => .interior (z : ZMod n) a b

@[simp] theorem proj_ray (n : ℕ) (z : ℤ) (r : {x : R // 0 < x}) :
    (ray z r).proj n = .ray (z : ZMod n) r := (rfl)

@[simp] theorem proj_interior (n : ℕ) (z : ℤ) (a b : {x : R // 0 < x}) :
    (interior z a b).proj n = .interior (z : ZMod n) a b := (rfl)

/-- Deck translation by `n` (one full turn around the cycle). -/
def deck (n : ℕ) : LiftedConePoint R ≃ LiftedConePoint R where
  toFun | .ray z r => .ray (z + n) r | .interior z a b => .interior (z + n) a b
  invFun | .ray z r => .ray (z - n) r | .interior z a b => .interior (z - n) a b
  left_inv p := by cases p <;> simp
  right_inv p := by cases p <;> simp

@[simp] theorem deck_ray (n : ℕ) (z : ℤ) (r : {x : R // 0 < x}) :
    deck n (ray z r) = ray (z + n) r := (rfl)

@[simp] theorem deck_interior (n : ℕ) (z : ℤ) (a b : {x : R // 0 < x}) :
    deck n (interior z a b) = interior (z + n) a b := (rfl)

@[simp] theorem deck_symm_ray (n : ℕ) (z : ℤ) (r : {x : R // 0 < x}) :
    (deck n).symm (ray z r) = ray (z - n) r := (rfl)

@[simp] theorem deck_symm_interior (n : ℕ) (z : ℤ) (a b : {x : R // 0 < x}) :
    (deck n).symm (interior z a b) = interior (z - n) a b := (rfl)

@[simp] theorem proj_deck (n : ℕ) (p : LiftedConePoint R) :
    (deck n p).proj n = p.proj n := by cases p <;> simp

/-- The lifted open star around ray `z : ℤ`. -/
def openStar (z : ℤ) : Set (LiftedConePoint R) :=
  {p | (∃ r, p = .ray z r) ∨ (∃ a b, p = .interior (z - 1) a b) ∨
    (∃ a b, p = .interior z a b)}

@[simp] theorem mem_openStar_iff (z : ℤ) (p : LiftedConePoint R) :
    p ∈ openStar z ↔ (∃ r, p = .ray z r) ∨ (∃ a b, p = .interior (z - 1) a b) ∨
      (∃ a b, p = .interior z a b) := .rfl

end Lifted

end LiftedConePoint

/-- The developing map `LiftedConePoint R → R^2` on the lift of `Σ(D) \ {0}`. -/
noncomputable def developingMap {n : ℕ} {R : Type*} [CommRing R] [LT R]
    (d : ZMod n → ℤ) : LiftedConePoint R → (Fin 2 → R)
  | .ray z r => r.val • fun t => (devRayInt d z t : R)
  | .interior z a b =>
    a.val • (fun t => (devRayInt d z t : R)) + b.val • (fun t => (devRayInt d (z + 1) t : R))

@[simp]
theorem developingMap_ray {n : ℕ} {R : Type*} [CommRing R] [LT R]
    (d : ZMod n → ℤ) (z : ℤ) (r : {x : R // 0 < x}) :
    developingMap d (.ray z r) = r.val • fun t => (devRayInt d z t : R) := (rfl)

@[simp]
theorem developingMap_interior {n : ℕ} {R : Type*} [CommRing R] [LT R]
    (d : ZMod n → ℤ) (z : ℤ) (a b : {x : R // 0 < x}) :
    developingMap d (.interior z a b) =
      a.val • (fun t => (devRayInt d z t : R)) +
        b.val • (fun t => (devRayInt d (z + 1) t : R)) := (rfl)

private theorem cast_mulVec {R : Type*} [CommRing R] (M : SL(2, ℤ)) (v : Fin 2 → ℤ) :
    (fun t ↦ (((M : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) t : R)) =
      ((M : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ (fun t ↦ (v t : R)) := by
  ext t
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem cast_devRayInt {R : Type*} [CommRing R] {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    (fun t ↦ (devRayInt d z t : R)) =
      ((devMatrixInt d z : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ ![0, 1] := by
  rw [devRayInt, cast_mulVec]
  congr 1; ext t; fin_cases t <;> simp

/-- For `1 < n`, on each lifted open star `openStar z`, `developingMap d` agrees with the lifted
chart
`chart d (z : ZMod n)` via `devMatrixInt d z`. -/
theorem developingMap_eq_devMatrixInt_mulVec_chart {n : ℕ} {R : Type*} [CommRing R] [LT R]
    (hn : 1 < n) (d : ZMod n → ℤ) (z : ℤ) {p : LiftedConePoint R}
    (hp : p ∈ LiftedConePoint.openStar z) :
    developingMap d p =
      ((devMatrixInt d z : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ
        chart d (z : ZMod n) (p.proj n) := by
  have hray_pred : (fun t => (devRayInt d (z - 1) t : R)) =
      ((devMatrixInt d z : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ ![1, 0] := by
    rw [devRayInt_sub_one_eq, cast_mulVec]
    congr 1; ext t; fin_cases t <;> simp
  have hray_self := cast_devRayInt (R := R) d z
  have hray_succ : (fun t => (devRayInt d (z + 1) t : R)) =
      ((devMatrixInt d z : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ
        ![-1, -(d (z : ZMod n) : R)] := by
    have hw : affineWeight d (z : ZMod n) = d (z : ZMod n) :=
      affineWeight_of_ne_one (by omega) d _
    rw [devRayInt_add_one_eq, hw, cast_mulVec]
    congr 1; ext t; fin_cases t <;> simp
  rcases hp with ⟨r, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · rw [developingMap_ray, LiftedConePoint.proj_ray, chart_ray_self (by omega), hray_self,
      ← Matrix.mulVec_smul]
    congr 1; ext t; fin_cases t <;> simp
  · rw [developingMap_interior, LiftedConePoint.proj_interior, Int.cast_sub, Int.cast_one,
      chart_interior_pred, sub_add_cancel, hray_pred, hray_self, ← Matrix.mulVec_smul,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
    congr 1; ext t; fin_cases t <;> simp
  · rw [developingMap_interior, LiftedConePoint.proj_interior, chart_interior_self (by omega),
      hray_self, hray_succ, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
    congr 1; ext t; fin_cases t <;> simp [sub_eq_add_neg, add_comm, mul_comm]

/-- Deck translation by `n` acts equivariantly on `developingMap d` via `monodromy d`. -/
theorem developingMap_deck {n : ℕ} {R : Type*} [CommRing R] [LT R]
    (d : ZMod n → ℤ) (p : LiftedConePoint R) :
    developingMap d (LiftedConePoint.deck n p) =
      ((monodromy d : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ developingMap d p := by
  have hvec (z : ℤ) : (fun t => (devRayInt d (z + n) t : R)) =
      ((monodromy d : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ
        (fun t => (devRayInt d z t : R)) := by
    rw [devRayInt_add_length, cast_mulVec]
  cases p with
  | ray z r => simp [hvec, Matrix.mulVec_smul]
  | interior z a b =>
    simp [add_right_comm z (n : ℤ) 1,
      hvec, Matrix.mulVec_add, Matrix.mulVec_smul]

end Developing

end TauCeti.LogCalabiYau
