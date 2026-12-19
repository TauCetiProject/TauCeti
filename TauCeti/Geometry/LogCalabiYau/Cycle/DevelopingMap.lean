/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.LogCalabiYau.Cycle.ConeComplex
public import TauCeti.Geometry.LogCalabiYau.Cycle.Monodromy
import Mathlib.Tactic.FinCases
import TauCeti.Data.Fin.VecNotation
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Developing a cycle of rational curves

The integer-indexed developing matrices extend the products of step matrices to negative
indices. The rays `devRayInt` satisfy the wall relation `devRayInt_add_devRayInt`.
The combinatorial lift `LiftedConePoint` records rays and interiors without reducing indices
modulo the length of the cycle. For cycles of length at least two, the
developing map on each lifted open star is a chart followed by a linear map
(`developingMap_eq_devMatrixInt_mulVec_chart`). Translation by a full period acts by
the monodromy matrix (`developingMap_deck`).

## References

* M. Gross, P. Hacking, and S. Keel, *Mirror symmetry for log Calabi–Yau surfaces I*,
  Publ. Math. IHÉS 122 (2015), §1.2, (1.1).
-/

public section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.LogCalabiYau

open CycleConePoint

section Developing

@[simp] theorem transitionMatrix_mul_stepMatrix (k : ℤ) :
    transitionMatrix k * stepMatrix k = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp] theorem stepMatrix_mul_transitionMatrix (k : ℤ) :
    stepMatrix k * transitionMatrix k = 1 :=
  mul_eq_one_comm.mp (transitionMatrix_mul_stepMatrix k)

@[simp] theorem transitionMatrix_inv (k : ℤ) :
    (transitionMatrix k)⁻¹ = stepMatrix k :=
  inv_eq_of_mul_eq_one_right (transitionMatrix_mul_stepMatrix k)

@[simp] theorem stepMatrix_inv (k : ℤ) :
    (stepMatrix k)⁻¹ = transitionMatrix k :=
  inv_eq_of_mul_eq_one_right (stepMatrix_mul_transitionMatrix k)

private def devMatrixNeg {n : ℕ} (d : ZMod n → ℤ) : ℕ → SL(2, ℤ)
  | 0 => 1
  | r + 1 => devMatrixNeg d r * transitionMatrix (affineWeight d (Int.negSucc r : ℤ))

/-- The developing matrix indexed by `ℤ` on the lifted cycle. -/
def devMatrixInt {n : ℕ} (d : ZMod n → ℤ) : ℤ → SL(2, ℤ)
  | Int.ofNat r => devMatrix d r
  | Int.negSucc r => devMatrixNeg d (r + 1)

@[simp] theorem devMatrixInt_zero {n : ℕ} (d : ZMod n → ℤ) : devMatrixInt d 0 = 1 :=
  devMatrix_zero d
@[simp] theorem devMatrixInt_natCast {n : ℕ} (d : ZMod n → ℤ) (r : ℕ) :
    devMatrixInt d r = devMatrix d r := (rfl)

/-- Advancing by `+1` on the lift multiplies `devMatrixInt` on the right by
`stepMatrix (affineWeight d z)`. -/
theorem devMatrixInt_add_one {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    devMatrixInt d (z + 1) = devMatrixInt d z * stepMatrix (affineWeight d (z : ZMod n)) := by
  cases z with
  | ofNat r =>
    rw [Int.ofNat_eq_natCast, ← Nat.cast_succ, devMatrixInt_natCast, devMatrixInt_natCast,
      devMatrix_succ, Int.cast_natCast]
  | negSucc r =>
    cases r with
    | zero => simp [devMatrixInt, devMatrixNeg, Int.negSucc_eq]
    | succ r =>
      have h : Int.negSucc (r + 1) + 1 = Int.negSucc r := by omega
      rw [h]
      dsimp only [devMatrixInt, devMatrixNeg]
      rw [mul_assoc, transitionMatrix_mul_stepMatrix, mul_one]

/-- Stepping back by `-1` on the lift multiplies `devMatrixInt` on the right by
`transitionMatrix (affineWeight d (z - 1))`. -/
theorem devMatrixInt_sub_one {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    devMatrixInt d (z - 1) =
      devMatrixInt d z * transitionMatrix (affineWeight d ((z - 1 : ℤ) : ZMod n)) := by
  have h := devMatrixInt_add_one d (z - 1)
  rw [sub_add_cancel] at h
  rw [h, mul_assoc, stepMatrix_mul_transitionMatrix, mul_one]

/-- The developing matrices compose after shifting the origin of the lifted cycle. -/
theorem devMatrixInt_add {n : ℕ} (d : ZMod n → ℤ) (a b : ℤ) :
    devMatrixInt d (a + b) =
      devMatrixInt d a * devMatrixInt (fun i ↦ d (i + (a : ZMod n))) b := by
  have hw (z : ℤ) : affineWeight (fun i ↦ d (i + (a : ZMod n))) (z : ZMod n) =
      affineWeight d ((a + z : ℤ) : ZMod n) := by
    by_cases h : n = 1
    · subst n
      simp [Subsingleton.elim (a : ZMod 1) 0]
    · simp [affineWeight_of_ne_one h, add_comm]
  induction b using Int.induction_on with
  | zero => simp
  | succ z ih =>
    rw [← add_assoc, devMatrixInt_add_one, ih, devMatrixInt_add_one, hw, mul_assoc]
  | pred z ih =>
    rw [← add_sub_assoc, devMatrixInt_sub_one, ih, devMatrixInt_sub_one, hw, add_sub_assoc,
      mul_assoc]

/-- A whole number of turns gives the corresponding power of monodromy. -/
theorem devMatrixInt_mul_length {n : ℕ} (d : ZMod n → ℤ) (k : ℤ) :
    devMatrixInt d (n * k) = monodromy d ^ k := by
  have step (z : ℤ) : devMatrixInt d (z + n) = monodromy d * devMatrixInt d z := by
    rw [add_comm, devMatrixInt_add]
    simp [monodromy_def]
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, step, ih, add_comm, _root_.zpow_add, zpow_one]
  | pred k ih =>
    rw [mul_sub, mul_one]
    apply mul_left_cancel (a := monodromy d)
    rw [← step, sub_add_cancel, ih]
    have hp := _root_.zpow_add (monodromy d) 1 (-(k : ℤ) - 1)
    rw [zpow_one, show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by omega] at hp
    exact hp

/-- Translating the lift by any number of turns acts by a power of monodromy. -/
theorem devMatrixInt_add_mul_length {n : ℕ} (d : ZMod n → ℤ) (z k : ℤ) :
    devMatrixInt d (z + n * k) = monodromy d ^ k * devMatrixInt d z := by
  rw [add_comm, devMatrixInt_add, devMatrixInt_mul_length]
  simp

/-- Deck translation by `n` acts by the monodromy of the cycle. -/
theorem devMatrixInt_add_length {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    devMatrixInt d (z + n) = monodromy d * devMatrixInt d z := by
  simpa using devMatrixInt_add_mul_length d z 1

/-- A negative turn acts by inverse monodromy. -/
theorem devMatrixInt_sub_length {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    devMatrixInt d (z - n) = (monodromy d)⁻¹ * devMatrixInt d z := by
  simpa [sub_eq_add_neg] using devMatrixInt_add_mul_length d z (-1)

/-- The `z`-th developing ray `(devMatrixInt d z) *ᵥ ![0, 1]` in `ℤ^2` on the lift. -/
def devRayInt {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) : Fin 2 → ℤ :=
  (devMatrixInt d z : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![0, 1]

theorem devRayInt_def {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    devRayInt d z = (devMatrixInt d z : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![0, 1] := (rfl)

@[simp] theorem devRayInt_zero {n : ℕ} (d : ZMod n → ℤ) : devRayInt d 0 = ![0, 1] := by
  simp [devRayInt]

theorem devRayInt_sub_one_eq {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    devRayInt d (z - 1) = (devMatrixInt d z : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] := by
  rw [devRayInt, devMatrixInt_sub_one, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
    transitionMatrix_mulVec_e2]

@[simp] theorem devRayInt_neg_one {n : ℕ} (d : ZMod n → ℤ) :
    devRayInt d (-1) = ![1, 0] := by
  simpa using devRayInt_sub_one_eq d 0

theorem devRayInt_add_one_eq {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    devRayInt d (z + 1) = (devMatrixInt d z : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
      ![-1, -affineWeight d z] := by
  rw [devRayInt, devMatrixInt_add_one, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
    stepMatrix_mulVec_e2]

@[simp] theorem devRayInt_one {n : ℕ} (d : ZMod n → ℤ) :
    devRayInt d 1 = ![-1, -affineWeight d 0] := by
  simpa using devRayInt_add_one_eq d 0

/-- Whole turns act on developing rays by powers of monodromy. -/
theorem devRayInt_add_mul_length {n : ℕ} (d : ZMod n → ℤ) (z k : ℤ) :
    devRayInt d (z + n * k) = ↑(monodromy d ^ k : SL(2, ℤ)) *ᵥ devRayInt d z := by
  simp only [devRayInt, devMatrixInt_add_mul_length, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mulVec_mulVec]

/-- Deck translation by `n` acts on `devRayInt` via `monodromy d`. -/
theorem devRayInt_add_length {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    devRayInt d (z + n) = (monodromy d : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ devRayInt d z := by
  simpa using devRayInt_add_mul_length d z 1

/-- A negative turn on a developing ray acts by inverse monodromy. -/
theorem devRayInt_sub_length {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    devRayInt d (z - n) =
      ↑((monodromy d)⁻¹ : SL(2, ℤ)) *ᵥ devRayInt d z := by
  simpa [sub_eq_add_neg] using devRayInt_add_mul_length d z (-1)

/-- The wall relation for three consecutive developing rays on the integer lift. -/
theorem devRayInt_add_devRayInt {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    devRayInt d z + devRayInt d (z + 2) =
      (-affineWeight d ((z + 1 : ℤ) : ZMod n)) • devRayInt d (z + 1) := by
  have hp := devRayInt_sub_one_eq d (z + 1)
  rw [add_sub_cancel_right] at hp
  have hs := devRayInt_add_one_eq d (z + 1)
  rw [add_assoc, one_add_one_eq_two] at hs
  rw [hp, hs, devRayInt,
    ← Matrix.mulVec_add, ← Matrix.mulVec_smul]
  congr 1; ext t; fin_cases t <;> simp

/-- The integer-indexed rays and open cones of the lifted punctured complex. -/
inductive LiftedConePoint (R : Type*) [Zero R] [LT R] where
  /-- The point r • v_z on the ray with lifted index z. -/
  | ray : ℤ → {x : R // 0 < x} → LiftedConePoint R
  /-- The point a • v_z + b • v_{z+1} between consecutive rays. -/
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
def deck (n : ℕ) : Equiv.Perm (LiftedConePoint R) where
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

@[simp] theorem proj_ne_origin (n : ℕ) (p : LiftedConePoint R) :
    p.proj n ≠ .origin := by
  cases p <;> simp

/-- Precisely the points of the punctured cone lift. -/
theorem range_proj (n : ℕ) :
    Set.range (proj (R := R) n) = {q | q ≠ .origin} := by
  ext q
  refine ⟨by rintro ⟨p, rfl⟩; exact proj_ne_origin n p, fun h ↦ ?_⟩
  cases q with
  | origin => exact False.elim (h rfl)
  | ray i r =>
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
    exact ⟨ray z r, rfl⟩
  | interior i a b =>
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
    exact ⟨interior z a b, rfl⟩

private theorem deck_zpow_apply (n : ℕ) (f : ℤ → LiftedConePoint R)
    (hf : ∀ z, deck n (f z) = f (z + n)) (k z : ℤ) :
    (deck n ^ k) (f z) = f (z + n * k) := by
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add, zpow_one, Equiv.Perm.mul_apply, hf, ih, mul_add, mul_one]
    congr 1
    omega
  | pred k ih =>
    have hinv : (deck n)⁻¹ (f z) = f (z - n) := by
      apply (deck n).injective
      rw [hf, sub_add_cancel, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    rw [_root_.zpow_sub, zpow_one, Equiv.Perm.mul_apply, hinv, ih, mul_sub, mul_one]
    congr 1
    omega

@[simp] theorem deck_zpow_ray (n : ℕ) (k z : ℤ) (r : {x : R // 0 < x}) :
    (deck n ^ k) (ray z r) = ray (z + n * k) r :=
  deck_zpow_apply n (fun i ↦ ray i r) (fun i ↦ deck_ray n i r) k z

@[simp] theorem deck_zpow_interior (n : ℕ) (k z : ℤ) (a b : {x : R // 0 < x}) :
    (deck n ^ k) (interior z a b) = interior (z + n * k) a b :=
  deck_zpow_apply n (fun i ↦ interior i a b) (fun i ↦ deck_interior n i a b) k z

@[simp] theorem proj_deck_zpow (n : ℕ) (k : ℤ) (p : LiftedConePoint R) :
    ((deck n ^ k) p).proj n = p.proj n := by
  cases p <;> simp

@[simp] theorem proj_deck (n : ℕ) (p : LiftedConePoint R) :
    (deck n p).proj n = p.proj n := by
  simpa using proj_deck_zpow n 1 p

@[simp] theorem proj_deck_symm (n : ℕ) (p : LiftedConePoint R) :
    ((deck n).symm p).proj n = p.proj n := by
  simpa [Equiv.Perm.inv_def] using proj_deck_zpow n (-1) p

/-- Two lifts project to the same point precisely when they differ by whole turns. -/
theorem proj_eq_proj_iff (n : ℕ) (p q : LiftedConePoint R) :
    p.proj n = q.proj n ↔ ∃ k : ℤ, (deck n ^ k) p = q := by
  constructor
  · cases p <;> cases q <;> simp only [proj_ray, proj_interior, CycleConePoint.ray.injEq,
      CycleConePoint.interior.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub, reduceCtorEq]
    · rintro ⟨⟨k, hk⟩, rfl⟩
      exact ⟨k, by rw [deck_zpow_ray, ← hk, add_sub_cancel]⟩
    · exact False.elim
    · exact False.elim
    · rintro ⟨⟨k, hk⟩, rfl, rfl⟩
      exact ⟨k, by rw [deck_zpow_interior, ← hk, add_sub_cancel]⟩
  · rintro ⟨k, rfl⟩
    exact (proj_deck_zpow n k p).symm

/-- The lifted open star around ray `z : ℤ`. -/
def openStar (z : ℤ) : Set (LiftedConePoint R) :=
  {p | (∃ r, p = .ray z r) ∨ (∃ a b, p = .interior (z - 1) a b) ∨
    (∃ a b, p = .interior z a b)}

@[simp] theorem mem_openStar_iff (z : ℤ) (p : LiftedConePoint R) :
    p ∈ openStar z ↔ (∃ r, p = .ray z r) ∨ (∃ a b, p = .interior (z - 1) a b) ∨
      (∃ a b, p = .interior z a b) := .rfl

theorem exists_mem_openStar (p : LiftedConePoint R) : ∃ z, p ∈ openStar z := by
  cases p with
  | ray z r => exact ⟨z, Or.inl ⟨r, rfl⟩⟩
  | interior z a b => exact ⟨z, Or.inr (Or.inr ⟨a, b, rfl⟩)⟩

theorem proj_mem_openStar (n : ℕ) {z : ℤ} {p : LiftedConePoint R} (hp : p ∈ openStar z) :
    p.proj n ∈ CycleConePoint.openStar (z : ZMod n) := by
  rcases hp with ⟨r, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ <;> simp

/-- The two adjacent cones of a lifted star stay distinct when the cycle has length other
than one. -/
theorem bijOn_proj_openStar {n : ℕ} (hn : n ≠ 1) (z : ℤ) :
    Set.BijOn (proj (R := R) n) (openStar z) (CycleConePoint.openStar (z : ZMod n)) := by
  have := ZMod.nontrivial_iff.mpr hn
  refine ⟨fun _ hp ↦ proj_mem_openStar n hp, ?_, ?_⟩
  · rintro _ (⟨r, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩)
      _ (⟨s, rfl⟩ | ⟨c, d, rfl⟩ | ⟨c, d, rfl⟩) <;> simp [eq_sub_iff_add_eq]
  · intro q hq
    rcases CycleConePoint.mem_openStar_iff.mp hq with (⟨r, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩)
    · exact ⟨ray z r, Or.inl ⟨r, rfl⟩, rfl⟩
    · exact ⟨interior (z - 1) a b, Or.inr (Or.inl ⟨a, b, rfl⟩), by simp⟩
    · exact ⟨interior z a b, Or.inr (Or.inr ⟨a, b, rfl⟩), rfl⟩

/-- For a one-component cycle the two adjacent interiors project to the same point. -/
theorem not_injOn_proj_one_openStar (z : ℤ) (a : {x : R // 0 < x}) :
    ¬ Set.InjOn (proj (R := R) 1) (openStar z) := by
  intro h
  have he := h (x₁ := interior (z - 1) a a) (Or.inr (Or.inl ⟨a, a, rfl⟩))
    (x₂ := interior z a a) (Or.inr (Or.inr ⟨a, a, rfl⟩))
    (by rw [proj_interior, proj_interior, Subsingleton.elim ((z - 1 : ℤ) : ZMod 1) (z : ZMod 1)])
  simp at he

theorem deck_zpow_mem_openStar_iff (n : ℕ) (k : ℤ) (p : LiftedConePoint R) (z : ℤ) :
    (deck n ^ k) p ∈ openStar z ↔ p ∈ openStar (z - n * k) := by
  cases p <;> simp [eq_sub_iff_add_eq, add_right_comm]

theorem deck_mem_openStar_iff (n : ℕ) (p : LiftedConePoint R) (z : ℤ) :
    deck n p ∈ openStar z ↔ p ∈ openStar (z - n) := by
  simpa using deck_zpow_mem_openStar_iff n 1 p z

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

theorem cast_devRayInt {R : Type*} [CommRing R] {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    (fun t ↦ (devRayInt d z t : R)) =
      ((devMatrixInt d z : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ ![0, 1] := by
  rw [devRayInt, cast_mulVec]
  congr 1
  simpa [Function.comp_def] using Matrix.comp_vec2 (Int.cast : ℤ → R) 0 1

theorem cast_devRayInt_sub_one {R : Type*} [CommRing R] {n : ℕ} (d : ZMod n → ℤ) (z : ℤ) :
    (fun t ↦ (devRayInt d (z - 1) t : R)) =
      ((devMatrixInt d z : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ ![1, 0] := by
  rw [devRayInt_sub_one_eq, cast_mulVec]
  congr 1
  simpa [Function.comp_def] using Matrix.comp_vec2 (Int.cast : ℤ → R) 1 0

theorem cast_devRayInt_add_one {R : Type*} [CommRing R] {n : ℕ}
    (d : ZMod n → ℤ) (z : ℤ) :
    (fun t ↦ (devRayInt d (z + 1) t : R)) =
      ((devMatrixInt d z : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ
        ![-1, -(affineWeight d (z : ZMod n) : R)] := by
  rw [devRayInt_add_one_eq, cast_mulVec]
  congr 1
  simpa [Function.comp_def] using
    Matrix.comp_vec2 (Int.cast : ℤ → R) (-1) (-affineWeight d z)

/-- For `n ≠ 1` and `p ∈ openStar z`, the developing map applies `devMatrixInt d z` to the
chart coordinates of the projected point `p.proj n` at the ray `(z : ZMod n)`. -/
theorem developingMap_eq_devMatrixInt_mulVec_chart {n : ℕ} {R : Type*} [CommRing R] [LT R]
    (hn : n ≠ 1) (d : ZMod n → ℤ) (z : ℤ) {p : LiftedConePoint R}
    (hp : p ∈ LiftedConePoint.openStar z) :
    developingMap d p =
      ((devMatrixInt d z : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ
        chart d (z : ZMod n) (p.proj n) := by
  have hray_self := cast_devRayInt (R := R) d z
  have hray_pred := cast_devRayInt_sub_one (R := R) d z
  have hray_succ := cast_devRayInt_add_one (R := R) d z
  rw [affineWeight_of_ne_one hn] at hray_succ
  rcases hp with ⟨r, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · simp [chart_ray_self hn, hray_self, mul_comm]
  · simp [hray_pred, hray_self, mul_comm]
  · ext t
    fin_cases t <;> simp [chart_interior_self hn, hray_self, hray_succ] <;> ring

/-- The developing map intertwines deck transformations with powers of monodromy. -/
theorem developingMap_deck_zpow {n : ℕ} {R : Type*} [CommRing R] [LT R]
    (d : ZMod n → ℤ) (k : ℤ) (p : LiftedConePoint R) :
    developingMap d ((LiftedConePoint.deck n ^ k) p) =
      ↑((monodromy d : SL(2, R)) ^ k : SL(2, R)) *ᵥ developingMap d p := by
  have hvec (z : ℤ) : (fun t => (devRayInt d (z + n * k) t : R)) =
      ↑((monodromy d : SL(2, R)) ^ k : SL(2, R)) *ᵥ
        (fun t => (devRayInt d z t : R)) := by
    rw [devRayInt_add_mul_length, cast_mulVec]
    rw [map_zpow (Matrix.SpecialLinearGroup.map (Int.castRingHom R))]
  cases p with
  | ray z r => simp [hvec, Matrix.mulVec_smul]
  | interior z a b =>
    simp [add_right_comm z (n * k) 1,
      hvec, Matrix.mulVec_add, Matrix.mulVec_smul]

/-- Deck translation by `n` acts equivariantly on `developingMap d` via `monodromy d`. -/
theorem developingMap_deck {n : ℕ} {R : Type*} [CommRing R] [LT R]
    (d : ZMod n → ℤ) (p : LiftedConePoint R) :
    developingMap d (LiftedConePoint.deck n p) =
      ((monodromy d : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ developingMap d p := by
  simpa using developingMap_deck_zpow d 1 p

/-- The inverse deck translation acts by the inverse monodromy on the developing map. -/
theorem developingMap_deck_symm {n : ℕ} {R : Type*} [CommRing R] [LT R]
    (d : ZMod n → ℤ) (p : LiftedConePoint R) :
    developingMap d ((LiftedConePoint.deck n).symm p) =
      ↑((monodromy d : SL(2, R))⁻¹ : SL(2, R)) *ᵥ developingMap d p := by
  simpa [Equiv.Perm.inv_def] using developingMap_deck_zpow d (-1) p

end Developing

end TauCeti.LogCalabiYau
