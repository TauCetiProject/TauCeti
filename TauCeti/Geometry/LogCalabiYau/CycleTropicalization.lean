/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.LogCalabiYau.CycleConeComplex

import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Developing map, monodromy, and toric compatibility for cycle pairs

This module defines the developing matrices `devMatrix` and `devMatrixInt`, the monodromy
`monodromy`, the developing map `developingMap` on the universal cover `LiftedConePoint R` of
the punctured cone complex `Σ(D) \ {0}`, and the global identification `toricMapHomeomorph`
with the ambient plane `R^2` when the cycle arises from a complete regular toric fan.

## Main declarations

* `TauCeti.LogCalabiYau.devMatrix`, `devMatrixInt`, `monodromy`, `devRay`, `devRayInt`:
  developing matrices and rays on `ℕ` and `ℤ`, with `monodromy_rotate`,
  `isConj_monodromy_rotate`, and the interior blow-up shear identity `monodromy_interiorBlowup`.
* `TauCeti.LogCalabiYau.LiftedConePoint`, `developingMap`: the universal cover of `Σ(D) \ {0}`
  and its developing map, agreeing with lifted charts
  (`developingMap_eq_devMatrixInt_mulVec_chart`) and equivariant under deck translation
  (`developingMap_deck`).
* `TauCeti.LogCalabiYau.toricMap`, `toricFrameMatrix`, `IsCompleteRegularFan`,
  `toricMapHomeomorph`: chart compatibility (`toricMap_eq_toricFrameMatrix_mulVec_chart`),
  trivial monodromy (`monodromy_eq_one_of_toric`), and global homeomorphism with `R^2`.

## References

* M. Gross, P. Hacking, and S. Keel, *Mirror symmetry for log Calabi–Yau surfaces I*,
  Publ. Math. IHÉS 122 (2015), §1.2, (1.1), Example 1.7, and Lemma 1.8.
-/

public section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.LogCalabiYau

section Developing

/-- The developing matrix at step `r : ℕ`, equal to `∏_{m < r} stepMatrix (affineWeight d m)`. -/
def devMatrix {n : ℕ} (d : ZMod n → ℤ) : ℕ → SL(2, ℤ)
  | 0 => 1
  | r + 1 => devMatrix d r * stepMatrix (affineWeight d r)

@[simp] theorem devMatrix_zero {n : ℕ} (d : ZMod n → ℤ) : devMatrix d 0 = 1 := (rfl)
@[simp] theorem devMatrix_succ {n : ℕ} (d : ZMod n → ℤ) (r : ℕ) :
    devMatrix d (r + 1) = devMatrix d r * stepMatrix (affineWeight d r) := (rfl)

/-- The monodromy around the cycle of length `n`. -/
def monodromy {n : ℕ} (d : ZMod n → ℤ) : SL(2, ℤ) := devMatrix d n
theorem monodromy_def {n : ℕ} (d : ZMod n → ℤ) : monodromy d = devMatrix d n := (rfl)

lemma affineWeight_shift {n : ℕ} (d : ZMod n → ℤ) (a m : ℕ) :
    affineWeight (fun i => d (i + (a : ZMod n))) m = affineWeight d ((a + m : ℕ) : ZMod n) := by
  by_cases hn1 : n = 1
  · subst hn1; simp [Subsingleton.elim ((m : ZMod 1) + a) (a + m : ℕ)]
  · simp [affineWeight_of_ne_one hn1, add_comm]

/-- Multiplicativity of `devMatrix` under addition of step counts. -/
theorem devMatrix_add {n : ℕ} (d : ZMod n → ℤ) (a b : ℕ) :
    devMatrix d (a + b) = devMatrix d a * devMatrix (fun i => d (i + (a : ZMod n))) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, devMatrix_succ, ih, devMatrix_succ, affineWeight_shift, mul_assoc]

/-- Congruence of `devMatrix` on initial segments where `affineWeight` agrees. -/
theorem devMatrix_congr {n₁ n₂ : ℕ} {d₁ : ZMod n₁ → ℤ} {d₂ : ZMod n₂ → ℤ} (r : ℕ)
    (h : ∀ m < r, affineWeight d₁ m = affineWeight d₂ m) : devMatrix d₁ r = devMatrix d₂ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [devMatrix, ih (fun m hm => h m (Nat.lt_succ_of_lt hm)), h r (Nat.lt_succ_self r)]

private def devMatrixNeg {n : ℕ} (d : ZMod n → ℤ) : ℕ → SL(2, ℤ)
  | 0 => 1
  | r + 1 => devMatrixNeg d r * transitionMatrix (affineWeight d (Int.negSucc r : ℤ))

/-- The developing matrix indexed by `ℤ` on the universal cover of the cycle. -/
def devMatrixInt {n : ℕ} (d : ZMod n → ℤ) : ℤ → SL(2, ℤ)
  | Int.ofNat r => devMatrix d r
  | Int.negSucc r => devMatrixNeg d (r + 1)

@[simp] theorem devMatrixInt_zero {n : ℕ} (d : ZMod n → ℤ) : devMatrixInt d 0 = 1 := (rfl)
@[simp] theorem devMatrixInt_natCast {n : ℕ} (d : ZMod n → ℤ) (r : ℕ) :
    devMatrixInt d r = devMatrix d r := (rfl)

/-- Advancing by `+1` on the universal cover multiplies `devMatrixInt` on the right by
`stepMatrix (affineWeight d z)`. -/
theorem devMatrixInt_add_one {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    devMatrixInt d (z + 1) = devMatrixInt d z * stepMatrix (affineWeight d (z : ZMod n)) := by
  cases z with
  | ofNat r => change devMatrixInt d (Int.ofNat (r + 1)) = _; simp [devMatrixInt]
  | negSucc r =>
    cases r with
    | zero => simp [devMatrixInt, devMatrixNeg, Int.negSucc_eq]
    | succ r =>
      rw [show (Int.negSucc (r + 1) + 1 : ℤ) = Int.negSucc r by omega]
      dsimp only [devMatrixInt, devMatrixNeg]
      rw [mul_assoc, transitionMatrix_mul_stepMatrix, mul_one]

/-- Stepping back by `-1` on the universal cover multiplies `devMatrixInt` on the right by
`transitionMatrix (affineWeight d (z - 1))`. -/
theorem devMatrixInt_sub_one {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    devMatrixInt d (z - 1) =
      devMatrixInt d z * transitionMatrix (affineWeight d ((z - 1 : ℤ) : ZMod n)) := by
  have h := devMatrixInt_add_one d (z - 1)
  rw [sub_add_cancel] at h
  rw [h, mul_assoc, stepMatrix_mul_transitionMatrix, mul_one]

private lemma affineWeight_add_length {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    affineWeight d ((z + n : ℤ) : ZMod n) = affineWeight d (z : ZMod n) := by
  rw [show ((z + n : ℤ) : ZMod n) = (z : ZMod n) by
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]]

/-- Deck translation by `n` multiplies `devMatrixInt d z` on the left by `monodromy d`. -/
theorem devMatrixInt_add_length {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    devMatrixInt d (z + n) = monodromy d * devMatrixInt d z := by
  induction z using Int.induction_on with
  | zero => simp [monodromy]
  | succ z ih =>
    rw [show ((z : ℤ) + 1 + n : ℤ) = ((z : ℤ) + n) + 1 by ring, devMatrixInt_add_one, ih,
      affineWeight_add_length, mul_assoc, ← devMatrixInt_add_one]
  | pred z ih =>
    rw [show (-(z : ℤ) - 1 + n : ℤ) = (-(z : ℤ) + n) - 1 by ring, devMatrixInt_sub_one, ih,
      show ((-(z : ℤ) + n - 1 : ℤ) : ZMod n) = (((-(z : ℤ) - 1 : ℤ) + n : ℤ) : ZMod n) by
        push_cast; ring,
      affineWeight_add_length, mul_assoc, ← devMatrixInt_sub_one]

/-- The `r`-th developing ray `(devMatrix d r) *ᵥ ![0, 1]` in `ℤ^2`. -/
def devRay {n : ℕ} (d : ZMod n → ℤ) (r : ℕ) : Fin 2 → ℤ :=
  (devMatrix d r : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![0, 1]

/-- The `z`-th developing ray `(devMatrixInt d z) *ᵥ ![0, 1]` in `ℤ^2` on the universal cover. -/
def devRayInt {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) : Fin 2 → ℤ :=
  (devMatrixInt d z : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![0, 1]

@[simp] theorem devRayInt_natCast {n : ℕ} (d : ZMod n → ℤ) (r : ℕ) :
    devRayInt d r = devRay d r := (rfl)
@[simp] theorem devRay_zero {n : ℕ} (d : ZMod n → ℤ) : devRay d 0 = ![0, 1] := by
  ext t; fin_cases t <;> simp [devRay, devMatrix]
@[simp] theorem devRay_one {n : ℕ} (d : ZMod n → ℤ) : devRay d 1 = ![-1, -affineWeight d 0] := by
  ext t; fin_cases t <;> simp [devRay, devMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Deck translation by `n` acts on `devRayInt` via `monodromy d`. -/
theorem devRayInt_add_length {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    devRayInt d (z + n) = (monodromy d : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ devRayInt d z := by
  simp only [devRayInt, devMatrixInt_add_length, SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]

/-- Wall relation for consecutive developing rays:
`devRay d r + devRay d (r + 2) = (-affineWeight d (r + 1)) • devRay d (r + 1)`. -/
theorem devRay_add_devRay {n : ℕ} (d : ZMod n → ℤ) (r : ℕ) :
    devRay d r + devRay d (r + 2) = (-affineWeight d (r + 1 : ℕ)) • devRay d (r + 1) := by
  have h0 : devRay d r = (devMatrix d (r + 1) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] := by
    simp only [devRay, devMatrix, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
    congr 1; ext t; fin_cases t <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : devRay d (r + 2) =
      (devMatrix d (r + 1) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![-1, -affineWeight d (r + 1 : ℕ)] := by
    simp only [devRay, devMatrix, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      Nat.cast_add, Nat.cast_one]
    congr 1; ext t; fin_cases t <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsum : (![1, 0] : Fin 2 → ℤ) + ![-1, -affineWeight d (r + 1 : ℕ)] =
      (-affineWeight d (r + 1 : ℕ)) • (![0, 1] : Fin 2 → ℤ) := by
    ext t; fin_cases t <;> simp
  rw [h0, h2, ← Matrix.mulVec_add, hsum, Matrix.mulVec_smul, devRay]

/-- Points of the universal cover of the punctured cone complex `Σ(D) \ {0}`. -/
inductive LiftedConePoint (R : Type*) [Zero R] [LT R] where
  | ray : ℤ → {x : R // 0 < x} → LiftedConePoint R
  | interior : ℤ → {x : R // 0 < x} → {x : R // 0 < x} → LiftedConePoint R

namespace LiftedConePoint

section Lifted

variable {R : Type*} [Zero R] [LT R]

/-- Covering projection from `LiftedConePoint R` to `CycleConePoint n R`. -/
def proj (n : ℕ) : LiftedConePoint R → CycleConePoint n R
  | .ray z r => .ray (z : ZMod n) r
  | .interior z a b => .interior (z : ZMod n) a b

/-- Deck translation by `n` (one full turn around the cycle). -/
def deck (n : ℕ) : LiftedConePoint R ≃ LiftedConePoint R where
  toFun | .ray z r => .ray (z + n) r | .interior z a b => .interior (z + n) a b
  invFun | .ray z r => .ray (z - n) r | .interior z a b => .interior (z - n) a b
  left_inv p := by cases p <;> simp
  right_inv p := by cases p <;> simp

@[simp] theorem proj_deck (n : ℕ) (p : LiftedConePoint R) :
    (deck n p).proj n = p.proj n := by cases p <;> simp [deck, proj]

/-- The lifted open star around ray `z : ℤ`. -/
def openStar (z : ℤ) : Set (LiftedConePoint R) :=
  {p | (∃ r, p = .ray z r) ∨ (∃ a b, p = .interior (z - 1) a b) ∨
    (∃ a b, p = .interior z a b)}

end Lifted

end LiftedConePoint

/-- The developing map `LiftedConePoint R → R^2` on the universal cover of `Σ(D) \ {0}`. -/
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

/-- On each lifted open star `openStar z`, `developingMap d` agrees with the lifted chart
`chart d (z : ZMod n)` via `devMatrixInt d z`. -/
theorem developingMap_eq_devMatrixInt_mulVec_chart {n : ℕ} {R : Type*} [CommRing R] [LT R]
    (hn : 3 ≤ n) (d : ZMod n → ℤ) (z : ℤ) {p : LiftedConePoint R}
    (hp : p ∈ LiftedConePoint.openStar z) :
    developingMap d p =
      ((devMatrixInt d z : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ
        chart d (z : ZMod n) (p.proj n) := by
  have hray_pred : (fun t => (devRayInt d (z - 1) t : R)) =
      ((devMatrixInt d z : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ ![1, 0] := by
    ext t
    simp only [devRayInt, devMatrixInt_sub_one, SpecialLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec]
    have hm : (transitionMatrix (affineWeight d ((z - 1 : ℤ) : ZMod n)) :
        Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![0, 1] = ![1, 0] := by
      ext s; fin_cases s <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hm]; fin_cases t <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hray_self : (fun t => (devRayInt d z t : R)) =
      ((devMatrixInt d z : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ ![0, 1] := by
    ext t; fin_cases t <;> simp [devRayInt, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hray_succ : (fun t => (devRayInt d (z + 1) t : R)) =
      ((devMatrixInt d z : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ
        ![-1, -(d (z : ZMod n) : R)] := by
    have hw : affineWeight d (z : ZMod n) = d (z : ZMod n) :=
      affineWeight_of_ne_one (by omega) d _
    ext t
    simp only [devRayInt, devMatrixInt_add_one, hw, SpecialLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec]
    have hm : (stepMatrix (d (z : ZMod n)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![0, 1] =
        ![-1, -d (z : ZMod n)] := by
      ext s; fin_cases s <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hm]; fin_cases t <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rcases hp with ⟨r, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · rw [developingMap_ray, LiftedConePoint.proj, chart_ray_self hn, hray_self,
      ← Matrix.mulVec_smul]
    congr 1; ext t; fin_cases t <;> simp
  · rw [developingMap_interior, LiftedConePoint.proj, Int.cast_sub, Int.cast_one,
      chart_interior_pred, sub_add_cancel, hray_pred, hray_self, ← Matrix.mulVec_smul,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
    congr 1; ext t; fin_cases t <;> simp
  · rw [developingMap_interior, LiftedConePoint.proj, chart_interior_self hn, hray_self,
      hray_succ, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
    congr 1; ext t; fin_cases t <;> simp [sub_eq_add_neg, add_comm, mul_comm]

/-- Deck translation by `n` acts equivariantly on `developingMap d` via `monodromy d`. -/
theorem developingMap_deck {n : ℕ} {R : Type*} [CommRing R] [LT R]
    (d : ZMod n → ℤ) (p : LiftedConePoint R) :
    developingMap d (LiftedConePoint.deck n p) =
      ((monodromy d : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ developingMap d p := by
  have hvec (z : ℤ) : (fun t => (devRayInt d (z + n) t : R)) =
      ((monodromy d : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ
        (fun t => (devRayInt d z t : R)) := by
    ext t
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congrArg (fun x : ℤ => (x : R)) (congrFun (devRayInt_add_length d z) t)
  cases p with
  | ray z r => simp [LiftedConePoint.deck, developingMap, hvec, Matrix.mulVec_smul]
  | interior z a b =>
    simp [LiftedConePoint.deck, developingMap, show z + n + 1 = z + 1 + n by ring,
      hvec, Matrix.mulVec_add, Matrix.mulVec_smul]

/-- Rotating the cycle by one step conjugates the monodromy by `stepMatrix (affineWeight d 0)`. -/
theorem monodromy_rotate {n : ℕ} (d : ZMod n → ℤ) :
    monodromy (fun i => d (i + 1)) =
      (stepMatrix (affineWeight d 0))⁻¹ * monodromy d * stepMatrix (affineWeight d 0) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [monodromy, devMatrix]
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    have h1 : monodromy d = stepMatrix (affineWeight d 0) *
        devMatrix (fun i => d (i + 1)) (n - 1) := by
      rw [monodromy, congrArg (devMatrix d) (by omega : n = 1 + (n - 1)), devMatrix_add,
        devMatrix_succ, devMatrix_zero, one_mul]; simp
    have h2 : monodromy (fun i => d (i + 1)) =
        devMatrix (fun i => d (i + 1)) (n - 1) * stepMatrix (affineWeight d 0) := by
      rw [monodromy, congrArg (devMatrix (fun i => d (i + 1))) (Nat.sub_add_cancel hn).symm,
        devMatrix_succ]; congr 2
      have hlast : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by simp [Nat.cast_sub hn]
      by_cases hn1 : n = 1
      · subst hn1; simp [Subsingleton.elim (1 : ZMod 1) 0]
      · simp [affineWeight_of_ne_one hn1, hlast]
    rw [h1, h2]; simp only [inv_mul_cancel_left]

/-- Rotating a cycle preserves `monodromy` up to conjugacy in `SL(2, ℤ)`. -/
theorem isConj_monodromy_rotate {n : ℕ} (d : ZMod n → ℤ) :
    IsConj (monodromy d) (monodromy (fun i => d (i + 1))) :=
  isConj_iff.mpr ⟨(stepMatrix (affineWeight d 0))⁻¹, by rw [monodromy_rotate, inv_inv]⟩

/-- Lowering `d k` by `1` (an interior blow-up) multiplies `monodromy d` on the left by a
conjugate of `shearMatrix`. -/
theorem monodromy_interiorBlowup {n : ℕ} (d : ZMod n → ℤ) (k : Fin n) :
    monodromy (Function.update d (k : ZMod n) (d k - 1)) =
      (devMatrix d k.val * shearMatrix * (devMatrix d k.val)⁻¹) * monodromy d := by
  let d' := Function.update d (k : ZMod n) (d k - 1)
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  have hwt {m : ℕ} (hm : m < n) (hmk : m ≠ k.val) : affineWeight d' m = affineWeight d m := by
    by_cases hn1 : n = 1
    · omega
    · have hne : (m : ZMod n) ≠ k := fun heq => by
        have hmod := (ZMod.natCast_eq_natCast_iff' m k.val n).mp (by simpa using heq)
        rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt k.isLt] at hmod; exact hmk hmod
      simp only [affineWeight_of_ne_one hn1, d', Function.update_of_ne hne]
  have hleft : devMatrix d' k.val = devMatrix d k.val :=
    devMatrix_congr k.val fun m hm => hwt (by omega) (by omega)
  have hright : devMatrix (fun i => d' (i + ((k.val + 1 : ℕ) : ZMod n))) (n - (k.val + 1)) =
      devMatrix (fun i => d (i + ((k.val + 1 : ℕ) : ZMod n))) (n - (k.val + 1)) :=
    devMatrix_congr _ fun m hm => by
      rw [affineWeight_shift, affineWeight_shift]; exact hwt (by omega) (by omega)
  have hwk : affineWeight d' k.val = affineWeight d k.val - 1 := by
    by_cases hn1 : n = 1
    · subst hn1; simp [d']; ring
    · simp [affineWeight_of_ne_one hn1, d']
  have hsplit (f : ZMod n → ℤ) : monodromy f =
      devMatrix f k.val * stepMatrix (affineWeight f k.val) *
        devMatrix (fun i => f (i + ((k.val + 1 : ℕ) : ZMod n))) (n - (k.val + 1)) := by
    rw [monodromy, congrArg (devMatrix f) (by omega : n = k.val + 1 + (n - (k.val + 1))),
      devMatrix_add, devMatrix_succ, mul_assoc]
  rw [hsplit d', hleft, hright, hwk, stepMatrix_sub_one, hsplit d]
  simp only [mul_assoc, inv_mul_cancel_left]

end Developing

section ToricCompatibility

/-- The developing map to `R^2` induced by a toric ray cycle `u : ZMod n → Fin 2 → ℤ`. -/
noncomputable def toricMap {n : ℕ} {R : Type*} [CommRing R] [LT R]
    (u : ZMod n → Fin 2 → ℤ) : CycleConePoint n R → (Fin 2 → R)
  | .origin => 0
  | .ray i r => r.val • fun t => (u i t : R)
  | .interior i a b => a.val • (fun t => (u i t : R)) + b.val • (fun t => (u (i + 1) t : R))

@[simp] theorem toricMap_origin {n : ℕ} {R : Type*} [CommRing R] [LT R] (u : ZMod n → Fin 2 → ℤ) :
    toricMap (R := R) u .origin = 0 := (rfl)
@[simp] theorem toricMap_ray {n : ℕ} {R : Type*} [CommRing R] [LT R] (u : ZMod n → Fin 2 → ℤ)
    (i : ZMod n) (r : {x : R // 0 < x}) :
    toricMap (R := R) u (.ray i r) = r.val • fun t => (u i t : R) := (rfl)
@[simp] theorem toricMap_interior {n : ℕ} {R : Type*} [CommRing R] [LT R] (u : ZMod n → Fin 2 → ℤ)
    (i : ZMod n) (a b : {x : R // 0 < x}) :
    toricMap (R := R) u (.interior i a b) =
      a.val • (fun t => (u i t : R)) + b.val • (fun t => (u (i + 1) t : R)) := (rfl)

/-- Evaluation of `toricMap` on `coneMk`. -/
@[simp]
theorem toricMap_coneMk {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    (u : ZMod n → Fin 2 → ℤ) (i : ZMod n) {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    toricMap u (CycleConePoint.coneMk i a b ha hb) =
      a • (fun t => (u i t : R)) + b • (fun t => (u (i + 1) t : R)) := by
  rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl <;>
    simp [CycleConePoint.coneMk_pos_pos, CycleConePoint.coneMk_pos_zero,
      CycleConePoint.coneMk_zero_pos, *]

/-- The `SL(2, ℤ)` frame matrix with columns `u (i - 1)` and `u i`. -/
def toricFrameMatrix {n : ℕ} (u : ZMod n → Fin 2 → ℤ)
    (hdet : ∀ i, u i 0 * u (i + 1) 1 - u i 1 * u (i + 1) 0 = 1) (i : ZMod n) : SL(2, ℤ) :=
  .mk !![u (i - 1) 0, u i 0; u (i - 1) 1, u i 1] (by
    simpa [det_fin_two_of, sub_add_cancel, mul_comm (u i 0)] using hdet (i - 1))

/-- For a toric ray cycle satisfying the wall relations, the chart `chart d i` agrees with
`toricMap u` up to the `SL(2, ℤ)` frame change `toricFrameMatrix u hdet i`. -/
theorem toricMap_eq_toricFrameMatrix_mulVec_chart {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    (hn : 3 ≤ n) (d : ZMod n → ℤ) (u : ZMod n → Fin 2 → ℤ)
    (hdet : ∀ i, u i 0 * u (i + 1) 1 - u i 1 * u (i + 1) 0 = 1)
    (hwall : ∀ i, u (i - 1) + u (i + 1) = (-d i) • u i)
    (i : ZMod n) {p : CycleConePoint n R} (hp : p ∈ CycleConePoint.chartDomain i) :
    toricMap u p =
      ((toricFrameMatrix u hdet i : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ chart d i p := by
  have hw (t : Fin 2) : (u (i + 1) t : R) = -(u (i - 1) t : R) - (d i : R) * (u i t : R) := by
    have htR : (u (i - 1) t : R) + (u (i + 1) t : R) = -(d i : R) * (u i t : R) := by
      simpa using congrArg (fun x : ℤ => (x : R)) (congrFun (hwall i) t)
    rw [sub_eq_add_neg, ← neg_mul, ← htR]; ring
  rw [CycleConePoint.mem_chartDomain_iff, CycleConePoint.mem_cone_iff_exists_coneMk,
    CycleConePoint.mem_cone_iff_exists_coneMk] at hp
  rcases hp with ⟨a, b, ha, hb, rfl⟩ | ⟨a, b, ha, hb, rfl⟩
  · rw [chart_coneMk_pred hn d i ha hb, toricMap_coneMk, sub_add_cancel]
    ext t; fin_cases t <;>
      simp [toricFrameMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  · rw [chart_coneMk_self hn d i ha hb, toricMap_coneMk]
    ext t; fin_cases t <;>
      simp [toricFrameMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw] <;> ring

/-- A cycle satisfying the toric wall relations has trivial monodromy (`monodromy d = 1`). -/
theorem monodromy_eq_one_of_toric {n : ℕ} (d : ZMod n → ℤ)
    (u : ZMod n → Fin 2 → ℤ)
    (hdet : ∀ i, u i 0 * u (i + 1) 1 - u i 1 * u (i + 1) 0 = 1)
    (hwall : ∀ i, u (i - 1) + u (i + 1) = (-d i) • u i) :
    monodromy d = 1 := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have : n = 0 := by omega
    subst this; simp [monodromy, devMatrix]
  · exfalso; have h0 := hdet 0; rw [Subsingleton.elim (0 + 1 : ZMod 1) 0] at h0
    linarith [mul_comm (u 0 0) (u 0 1)]
  · have hstep (i : ZMod n) :
        toricFrameMatrix u hdet i * stepMatrix (affineWeight d i) =
          toricFrameMatrix u hdet (i + 1) := by
      have hw (t : Fin 2) : u (i + 1) t = -u (i - 1) t - d i * u i t := by
        have ht := congrFun (hwall i) t
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht; linarith
      rw [affineWeight_of_ne_one (by omega)]
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [toricFrameMatrix, Matrix.mul_apply, Fin.sum_univ_two, add_sub_cancel_right, hw] <;>
        ring
    have hdev (r : ℕ) :
        toricFrameMatrix u hdet 0 * devMatrix d r = toricFrameMatrix u hdet r := by
      induction r with
      | zero => simp [devMatrix]
      | succ r ih => rw [devMatrix_succ, ← mul_assoc, ih, hstep, Nat.cast_add, Nat.cast_one]
    have hn0 := hdev n
    simp only [ZMod.natCast_self] at hn0
    exact mul_left_cancel (a := toricFrameMatrix u hdet 0) (by simpa [monodromy] using hn0)

/-- The closed ray generated by `u i` in `R^2`. -/
def toricRay {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    (u : ZMod n → Fin 2 → ℤ) (i : ZMod n) : Set (Fin 2 → R) :=
  {v | ∃ r : R, 0 ≤ r ∧ v = r • fun t => (u i t : R)}

section ToricCones

variable {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]

/-- The closed cone generated by `u i` and `u (i + 1)` in `R^2`. -/
def toricCone (u : ZMod n → Fin 2 → ℤ) (i : ZMod n) : Set (Fin 2 → R) :=
  {v | ∃ a b : R, 0 ≤ a ∧ 0 ≤ b ∧
    v = a • (fun t => (u i t : R)) + b • (fun t => (u (i + 1) t : R))}

/-- Membership in a regular toric cone `toricCone u i` expressed by determinant inequalities. -/
theorem mem_toricCone_iff (u : ZMod n → Fin 2 → ℤ)
    (hdet : ∀ i, u i 0 * u (i + 1) 1 - u i 1 * u (i + 1) 0 = 1) (i : ZMod n) (v : Fin 2 → R) :
    v ∈ toricCone u i ↔ 0 ≤ v 0 * (u (i + 1) 1 : R) - v 1 * (u (i + 1) 0 : R) ∧
      0 ≤ (u i 0 : R) * v 1 - (u i 1 : R) * v 0 := by
  have hd : (u i 0 : R) * (u (i + 1) 1 : R) - (u i 1 : R) * (u (i + 1) 0 : R) = 1 := by
    have := congrArg (Int.cast (R := R)) (hdet i); simpa using this
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    have h1 : (a * (u i 0 : R) + b * (u (i + 1) 0 : R)) * (u (i + 1) 1 : R) -
        (a * (u i 1 : R) + b * (u (i + 1) 1 : R)) * (u (i + 1) 0 : R) = a := by
      calc _ = a * ((u i 0 : R) * (u (i + 1) 1 : R) - (u i 1 : R) * (u (i + 1) 0 : R)) := by ring
        _ = a := by rw [hd, mul_one]
    have h2 : (u i 0 : R) * (a * (u i 1 : R) + b * (u (i + 1) 1 : R)) -
        (u i 1 : R) * (a * (u i 0 : R) + b * (u (i + 1) 0 : R)) = b := by
      calc _ = b * ((u i 0 : R) * (u (i + 1) 1 : R) - (u i 1 : R) * (u (i + 1) 0 : R)) := by ring
        _ = b := by rw [hd, mul_one]
    exact ⟨by simpa [h1] using ha, by simpa [h2] using hb⟩
  · rintro ⟨ha, hb⟩
    refine ⟨v 0 * (u (i + 1) 1 : R) - v 1 * (u (i + 1) 0 : R),
      (u i 0 : R) * v 1 - (u i 1 : R) * v 0, ha, hb, ?_⟩
    ext t; fin_cases t <;> dsimp
    · symm; calc _ = v 0 * ((u i 0 : R) * (u (i + 1) 1 : R) -
          (u i 1 : R) * (u (i + 1) 0 : R)) := by ring
        _ = v 0 := by rw [hd, mul_one]
    · symm; calc _ = v 1 * ((u i 0 : R) * (u (i + 1) 1 : R) -
          (u i 1 : R) * (u (i + 1) 0 : R)) := by ring
        _ = v 1 := by rw [hd, mul_one]

/-- Every regular toric cone `toricCone u i` is closed in `R^2`. -/
theorem isClosed_toricCone [TopologicalSpace R] [OrderClosedTopology R] [IsTopologicalRing R]
    (u : ZMod n → Fin 2 → ℤ)
    (hdet : ∀ i, u i 0 * u (i + 1) 1 - u i 1 * u (i + 1) 0 = 1) (i : ZMod n) :
    IsClosed (toricCone (R := R) u i) := by
  have heq : toricCone (R := R) u i =
      {v : Fin 2 → R | 0 ≤ v 0 * (u (i + 1) 1 : R) - v 1 * (u (i + 1) 0 : R) ∧
        0 ≤ (u i 0 : R) * v 1 - (u i 1 : R) * v 0} := by
    ext v; exact mem_toricCone_iff u hdet i v
  rw [heq]
  have h0 : Continuous (fun v : Fin 2 → R => v 0) := continuous_apply 0
  have h1 : Continuous (fun v : Fin 2 → R => v 1) := continuous_apply 1
  exact (isClosed_le continuous_const
      ((h0.mul continuous_const).sub (h1.mul continuous_const))).inter
    (isClosed_le continuous_const ((continuous_const.mul h1).sub (continuous_const.mul h0)))

/-- Adjacent cones of a regular toric cycle intersect in their shared ray. -/
theorem toricCone_inter_succ_subset_toricRay [IsStrictOrderedRing R] (u : ZMod n → Fin 2 → ℤ)
    (hdet : ∀ i, u i 0 * u (i + 1) 1 - u i 1 * u (i + 1) 0 = 1) (i : ZMod n) :
    toricCone (R := R) u i ∩ toricCone u (i + 1) ⊆ toricRay u (i + 1) := by
  rintro v ⟨hv1, hv2⟩
  rw [mem_toricCone_iff u hdet i v] at hv1
  rw [mem_toricCone_iff u hdet (i + 1) v] at hv2
  have hd : (u (i + 1) 0 : R) * (u (i + 1 + 1) 1 : R) -
      (u (i + 1) 1 : R) * (u (i + 1 + 1) 0 : R) = 1 := by
    have := congrArg (Int.cast (R := R)) (hdet (i + 1)); simpa using this
  have ha0 : v 0 * (u (i + 1) 1 : R) - v 1 * (u (i + 1) 0 : R) = 0 := by linarith [hv1.1, hv2.2]
  refine ⟨v 0 * (u (i + 1 + 1) 1 : R) - v 1 * (u (i + 1 + 1) 0 : R), hv2.1, ?_⟩
  ext t; fin_cases t <;> dsimp
  · symm
    calc _ = v 0 * ((u (i + 1) 0 : R) * (u (i + 1 + 1) 1 : R) -
            (u (i + 1) 1 : R) * (u (i + 1 + 1) 0 : R)) +
          (u (i + 1 + 1) 0 : R) * (v 0 * (u (i + 1) 1 : R) - v 1 * (u (i + 1) 0 : R)) := by ring
      _ = v 0 := by rw [hd, ha0]; ring
  · symm
    calc _ = v 1 * ((u (i + 1) 0 : R) * (u (i + 1 + 1) 1 : R) -
            (u (i + 1) 1 : R) * (u (i + 1 + 1) 0 : R)) +
          (u (i + 1 + 1) 1 : R) * (v 0 * (u (i + 1) 1 : R) - v 1 * (u (i + 1) 0 : R)) := by ring
      _ = v 1 := by rw [hd, ha0]; ring

end ToricCones

/-- A cyclic enumeration of the rays of a complete regular two-dimensional toric fan over `R`. -/
structure IsCompleteRegularFan {n : ℕ} (R : Type*) [CommRing R] [LinearOrder R]
    (u : ZMod n → Fin 2 → ℤ) (d : ZMod n → ℤ) : Prop where
  three_le : 3 ≤ n
  det_eq_one : ∀ i, u i 0 * u (i + 1) 1 - u i 1 * u (i + 1) 0 = 1
  wall : ∀ i, u (i - 1) + u (i + 1) = (-d i) • u i
  cover : ∀ v : Fin 2 → R, ∃ i, v ∈ toricCone u i
  inter_subset : ∀ i j, i ≠ j → toricCone (R := R) u i ∩ toricCone u j ⊆
    if j = i + 1 then toricRay u (i + 1) else if i = j + 1 then toricRay u i else {0}

section ToricFan

variable {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]

private lemma toricMap_coneMk_eq_iff (u : ZMod n → Fin 2 → ℤ)
    (hdet : ∀ i, u i 0 * u (i + 1) 1 - u i 1 * u (i + 1) 0 = 1)
    {i : ZMod n} {a₁ b₁ a₂ b₂ : R} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) :
    toricMap u (CycleConePoint.coneMk i a₁ b₁ ha₁ hb₁) =
      toricMap u (CycleConePoint.coneMk i a₂ b₂ ha₂ hb₂) ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun heq => ?_, fun ⟨h1, h2⟩ => by subst h1 h2; rfl⟩
  have hd : (u i 0 : R) * (u (i + 1) 1 : R) - (u i 1 : R) * (u (i + 1) 0 : R) = 1 := by
    have := congrArg (Int.cast (R := R)) (hdet i); simpa using this
  rw [toricMap_coneMk, toricMap_coneMk] at heq
  have h0 := congrFun heq 0; have h1 := congrFun heq 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
  constructor
  · have hdiff : a₁ - a₂ =
        (u (i + 1) 1 : R) * (a₁ * u i 0 + b₁ * u (i + 1) 0 - (a₂ * u i 0 + b₂ * u (i + 1) 0)) -
        (u (i + 1) 0 : R) * (a₁ * u i 1 + b₁ * u (i + 1) 1 - (a₂ * u i 1 + b₂ * u (i + 1) 1)) := by
      calc a₁ - a₂ = (a₁ - a₂) * 1 := (mul_one _).symm
        _ = (a₁ - a₂) * ((u i 0 : R) * u (i + 1) 1 - u i 1 * u (i + 1) 0) := by rw [hd]
        _ = _ := by ring
    exact sub_eq_zero.mp (by rw [hdiff, h0, h1]; ring)
  · have hdiff : b₁ - b₂ =
        (u i 0 : R) * (a₁ * u i 1 + b₁ * u (i + 1) 1 - (a₂ * u i 1 + b₂ * u (i + 1) 1)) -
        (u i 1 : R) * (a₁ * u i 0 + b₁ * u (i + 1) 0 - (a₂ * u i 0 + b₂ * u (i + 1) 0)) := by
      calc b₁ - b₂ = (b₁ - b₂) * 1 := (mul_one _).symm
        _ = (b₁ - b₂) * ((u i 0 : R) * u (i + 1) 1 - u i 1 * u (i + 1) 0) := by rw [hd]
        _ = _ := by ring
    exact sub_eq_zero.mp (by rw [hdiff, h0, h1]; ring)

private lemma toricMap_coneMk_mem_toricRay (u : ZMod n → Fin 2 → ℤ)
    (hdet : ∀ i, u i 0 * u (i + 1) 1 - u i 1 * u (i + 1) 0 = 1)
    {k₁ k₂ : ZMod n} (hne : k₁ ≠ k₁ + 1) {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : toricMap u (CycleConePoint.coneMk k₁ x y hx hy) ∈ toricRay u k₂)
    (hk : k₂ = k₁ ∨ k₂ = k₁ + 1) : (k₂ = k₁ → y = 0) ∧ (k₂ = k₁ + 1 → x = 0) := by
  rcases h with ⟨r, hr, hvec⟩
  by_cases hk1 : k₂ = k₁
  · subst hk1
    have heq : toricMap u (CycleConePoint.coneMk k₂ x y hx hy) =
        toricMap u (CycleConePoint.coneMk k₂ r 0 hr le_rfl) := by
      simpa [toricMap_coneMk] using hvec
    exact ⟨fun _ => ((toricMap_coneMk_eq_iff u hdet hx hy hr le_rfl).mp heq).2,
      fun h2 => absurd h2 hne⟩
  · have hk2 : k₂ = k₁ + 1 := hk.resolve_left hk1; subst hk2
    have heq : toricMap u (CycleConePoint.coneMk k₁ x y hx hy) =
        toricMap u (CycleConePoint.coneMk k₁ 0 r le_rfl hr) := by
      simpa [toricMap_coneMk] using hvec
    exact ⟨fun h1 => absurd h1 hk1,
      fun _ => ((toricMap_coneMk_eq_iff u hdet hx hy le_rfl hr).mp heq).1⟩

private lemma exists_coneMk_eq (p : CycleConePoint n R) :
    ∃ i a b ha hb, p = CycleConePoint.coneMk i a b ha hb := by
  cases p with
  | origin => exact ⟨0, 0, 0, le_rfl, le_rfl, (CycleConePoint.coneMk_zero_zero 0).symm⟩
  | ray i r =>
    exact ⟨i, r.val, 0, r.property.le, le_rfl, (CycleConePoint.coneMk_pos_zero i r.property).symm⟩
  | interior i a b =>
    exact ⟨i, a.val, b.val, a.property.le, b.property.le,
      (CycleConePoint.coneMk_pos_pos i a.property b.property).symm⟩

private lemma toricMap_injective {u : ZMod n → Fin 2 → ℤ} {d : ZMod n → ℤ}
    (hfan : IsCompleteRegularFan R u d) : Function.Injective (toricMap (R := R) u) := by
  have hne_succ (k : ZMod n) : k ≠ k + 1 := fun hk => by
    have h0 := hfan.det_eq_one k; rw [← hk] at h0; linarith [mul_comm (u k 0) (u k 1)]
  intro p q heq
  obtain ⟨i, a, b, ha, hb, rfl⟩ := exists_coneMk_eq p
  obtain ⟨j, c, e, hc, he, rfl⟩ := exists_coneMk_eq q
  by_cases hij : i = j
  · subst hij
    obtain ⟨rfl, rfl⟩ := (toricMap_coneMk_eq_iff u hfan.det_eq_one ha hb hc he).mp heq; rfl
  · have hv : toricMap u (CycleConePoint.coneMk i a b ha hb) ∈ toricCone u i ∩ toricCone u j :=
      ⟨by rw [toricMap_coneMk]; exact ⟨a, b, ha, hb, rfl⟩,
       heq ▸ by rw [toricMap_coneMk]; exact ⟨c, e, hc, he, rfl⟩⟩
    have hsub := hfan.inter_subset i j hij hv
    split_ifs at hsub with h1 h2
    · subst h1
      have ha0 := (toricMap_coneMk_mem_toricRay u hfan.det_eq_one (hne_succ i) ha hb hsub
        (Or.inr rfl)).2 rfl
      have he0 := (toricMap_coneMk_mem_toricRay u hfan.det_eq_one (hne_succ (i + 1)) hc he
        (heq ▸ hsub) (Or.inl rfl)).1 rfl
      subst ha0 he0; rw [CycleConePoint.coneMk_zero_left i hb] at heq ⊢
      obtain ⟨hbc, -⟩ := (toricMap_coneMk_eq_iff u hfan.det_eq_one hb le_rfl hc le_rfl).mp heq
      subst hbc; rfl
    · subst h2
      have hb0 := (toricMap_coneMk_mem_toricRay u hfan.det_eq_one (hne_succ (j + 1)) ha hb hsub
        (Or.inl rfl)).1 rfl
      have hc0 := (toricMap_coneMk_mem_toricRay u hfan.det_eq_one (hne_succ j) hc he
        (heq ▸ hsub) (Or.inr rfl)).2 rfl
      subst hb0 hc0; rw [CycleConePoint.coneMk_zero_left j he] at heq ⊢
      obtain ⟨hae, -⟩ := (toricMap_coneMk_eq_iff u hfan.det_eq_one ha le_rfl he le_rfl).mp heq
      subst hae; rfl
    · have h0 : toricMap u (CycleConePoint.coneMk i a b ha hb) = 0 := hsub
      obtain ⟨rfl, rfl⟩ := (toricMap_coneMk_eq_iff u hfan.det_eq_one ha hb le_rfl le_rfl).mp
        (by simpa [toricMap_coneMk] using h0)
      obtain ⟨rfl, rfl⟩ := (toricMap_coneMk_eq_iff u hfan.det_eq_one hc he le_rfl le_rfl).mp
        (by simpa [toricMap_coneMk] using heq.symm.trans h0)
      simp

/-- A complete regular fan identifies the cone complex bijectively with `R^2`. -/
theorem toricMap_bijective {u : ZMod n → Fin 2 → ℤ} {d : ZMod n → ℤ}
    (hfan : IsCompleteRegularFan R u d) : Function.Bijective (toricMap (R := R) u) := by
  refine ⟨toricMap_injective hfan, fun v => ?_⟩
  obtain ⟨i, a, b, ha, hb, rfl⟩ := hfan.cover v
  exact ⟨CycleConePoint.coneMk i a b ha hb, toricMap_coneMk u i ha hb⟩

private lemma toricMapHomeomorph_inv_aux (u : ZMod n → Fin 2 → ℤ)
    (hdet : ∀ i, u i 0 * u (i + 1) 1 - u i 1 * u (i + 1) 0 = 1)
    (i : ZMod n) {v : Fin 2 → R} (hv : v ∈ toricCone u i) :
    toricMap u (CycleConePoint.coneMkPair i
      (⟨max (v 0 * (u (i + 1) 1 : R) - v 1 * (u (i + 1) 0 : R)) 0, le_max_right _ _⟩,
       ⟨max ((u i 0 : R) * v 1 - (u i 1 : R) * v 0) 0, le_max_right _ _⟩)) = v := by
  have hmem := (mem_toricCone_iff u hdet i v).mp hv
  have hd : (u i 0 : R) * (u (i + 1) 1 : R) - (u i 1 : R) * (u (i + 1) 0 : R) = 1 := by
    have := congrArg (Int.cast (R := R)) (hdet i); simpa using this
  simp only [CycleConePoint.coneMkPair_apply, max_eq_left hmem.1, max_eq_left hmem.2,
    toricMap_coneMk]
  ext t; fin_cases t <;> dsimp
  · calc _ = v 0 * ((u i 0 : R) * (u (i + 1) 1 : R) - (u i 1 : R) * (u (i + 1) 0 : R)) := by ring
      _ = v 0 := by rw [hd, mul_one]
  · calc _ = v 1 * ((u i 0 : R) * (u (i + 1) 1 : R) - (u i 1 : R) * (u (i + 1) 0 : R)) := by ring
      _ = v 1 := by rw [hd, mul_one]

section ToricTop

variable [TopologicalSpace R] [OrderClosedTopology R] [IsTopologicalRing R]

private lemma continuous_toricMap_inv {u : ZMod n → Fin 2 → ℤ} {d : ZMod n → ℤ}
    (hfan : IsCompleteRegularFan R u d) :
    Continuous (Equiv.ofBijective (toricMap u) (toricMap_bijective hfan)).symm := by
  have : NeZero n := ⟨by have := hfan.three_le; omega⟩
  rw [continuous_iff_isClosed]; intro F hF
  let e := Equiv.ofBijective (toricMap (R := R) u) (toricMap_bijective hfan)
  have hunion : e.symm ⁻¹' F = ⋃ i : ZMod n, (toricCone (R := R) u i ∩ e.symm ⁻¹' F) := by
    ext v; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hv => let ⟨i, hi⟩ := hfan.cover v; ⟨i, hi, hv⟩, fun ⟨_, _, hv⟩ => hv⟩
  rw [hunion]; refine isClosed_iUnion_of_finite fun i => ?_
  let g : (Fin 2 → R) → CycleConePoint n R := fun v =>
    CycleConePoint.coneMkPair i
      (⟨max (v 0 * (u (i + 1) 1 : R) - v 1 * (u (i + 1) 0 : R)) 0, le_max_right _ _⟩,
       ⟨max ((u i 0 : R) * v 1 - (u i 1 : R) * v 0) 0, le_max_right _ _⟩)
  have hg : Continuous g := (CycleConePoint.continuous_coneMkPair i).comp
    (Continuous.prodMk
      ((((continuous_apply 0).mul continuous_const).sub
        ((continuous_apply 1).mul continuous_const)).max continuous_const |>.subtype_mk _)
      ((((continuous_const.mul (continuous_apply 1)).sub
        (continuous_const.mul (continuous_apply 0))).max continuous_const).subtype_mk _))
  have heq_on : toricCone (R := R) u i ∩ e.symm ⁻¹' F = toricCone (R := R) u i ∩ g ⁻¹' F := by
    ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, and_congr_right_iff]; intro hv
    rw [e.symm_apply_eq.mpr (toricMapHomeomorph_inv_aux u hfan.det_eq_one i hv).symm]
  rw [heq_on]; exact (isClosed_toricCone u hfan.det_eq_one i).inter (hF.preimage hg)

/-- The global homeomorphism `CycleConePoint n R ≃ₜ (Fin 2 → R)` induced by a complete regular
toric fan. -/
noncomputable def toricMapHomeomorph {u : ZMod n → Fin 2 → ℤ} {d : ZMod n → ℤ}
    (hfan : IsCompleteRegularFan R u d) : CycleConePoint n R ≃ₜ (Fin 2 → R) where
  toEquiv := Equiv.ofBijective (toricMap u) (toricMap_bijective hfan)
  continuous_toFun := by
    rw [CycleConePoint.continuous_iff_coneMkPair]; intro i
    have heq : (fun x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} =>
        toricMap u (CycleConePoint.coneMkPair i x)) =
        fun x => x.1.val • (fun t => (u i t : R)) + x.2.val • (fun t => (u (i + 1) t : R)) := by
      ext x t; simp [toricMap_coneMk]
    change Continuous (fun x => toricMap u (CycleConePoint.coneMkPair i x)); rw [heq]
    have hfst : Continuous (fun x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} => x.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    have hsnd : Continuous (fun x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} => x.2.val) :=
      continuous_subtypeVal.comp continuous_snd
    exact (hfst.smul continuous_const).add (hsnd.smul continuous_const)
  continuous_invFun := continuous_toricMap_inv hfan

@[simp] theorem toricMapHomeomorph_apply {u : ZMod n → Fin 2 → ℤ} {d : ZMod n → ℤ}
    (hfan : IsCompleteRegularFan R u d) (p : CycleConePoint n R) :
    toricMapHomeomorph hfan p = toricMap u p := (rfl)

end ToricTop

end ToricFan

theorem toricMapHomeomorph_origin {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [TopologicalSpace R] [OrderClosedTopology R] [IsTopologicalRing R]
    {u : ZMod n → Fin 2 → ℤ} {d : ZMod n → ℤ} (hfan : IsCompleteRegularFan R u d) :
    toricMapHomeomorph hfan .origin = 0 := (rfl)

end ToricCompatibility

end TauCeti.LogCalabiYau
