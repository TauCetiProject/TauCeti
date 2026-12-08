/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.GroupWithZero.Basic

/-!
# Rosenberg substitution

The quadratic penalty `rosenbergPenalty a b y` enforces `y = a * b` on binary real
variables. Replacing the cubic term `c * a * b * d` by `c * y * d` and adding this
penalty recovers the cubic value when minimizing over the auxiliary bit alone, for each
fixed assignment of the original bits, precisely when the penalty weight is at least `|c|`.
Strict inequality makes the correct auxiliary bit the unique minimizer, uniformly over
the three original bits.

The polynomial definitions take real arguments, so they apply directly to `bit x i`.
The pointwise minimization theorems restrict `a`, `b`, and the auxiliary variable to `{0, 1}`
and allow arbitrary real `d`, with penalty threshold `|c * d|`. The uniform threshold
statements restrict all three original arguments to bits. The matrix `rosenbergQuboMatrix`
realizes the replacement as a QUBO at arbitrary coordinates.

## References

* I. G. Rosenberg, *Reduction of bivalent maximization to the quadratic case*,
  Cahiers Centre Études Rech. Opér. **17** (1975), 71–74.
-/

public section

namespace TauCeti

/-- The quadratic Rosenberg penalty for replacing the product `a * b` by `y`. -/
def rosenbergPenalty (a b y : ℝ) : ℝ :=
  a * b - 2 * a * y - 2 * b * y + 3 * y

theorem rosenbergPenalty_def (a b y : ℝ) :
    rosenbergPenalty a b y = a * b - 2 * a * y - 2 * b * y + 3 * y :=
  (rfl)

/-- The quadratic replacement of the cubic term `c * a * b * d`, with penalty weight `M`. -/
def rosenbergEnergy (c M a b d y : ℝ) : ℝ :=
  c * y * d + M * rosenbergPenalty a b y

theorem rosenbergEnergy_def (c M a b d y : ℝ) :
    rosenbergEnergy c M a b d y = c * y * d + M * rosenbergPenalty a b y :=
  (rfl)

/-- The correct auxiliary bit incurs no penalty. -/
@[simp]
theorem rosenbergPenalty_mul {a b : ℝ} (ha : a ∈ ({0, 1} : Set ℝ))
    (hb : b ∈ ({0, 1} : Set ℝ)) : rosenbergPenalty a b (a * b) = 0 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    norm_num [rosenbergPenalty_def]

/-- An incorrect auxiliary bit incurs a penalty of at least one. -/
theorem one_le_rosenbergPenalty_of_ne {a b y : ℝ} (ha : a ∈ ({0, 1} : Set ℝ))
    (hb : b ∈ ({0, 1} : Set ℝ)) (hy : y ∈ ({0, 1} : Set ℝ)) (hne : y ≠ a * b) :
    1 ≤ rosenbergPenalty a b y := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hy
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hy with rfl | rfl <;> norm_num [rosenbergPenalty_def] at *

/-- The Rosenberg penalty is nonnegative on binary inputs. -/
theorem rosenbergPenalty_nonneg {a b y : ℝ} (ha : a ∈ ({0, 1} : Set ℝ))
    (hb : b ∈ ({0, 1} : Set ℝ)) (hy : y ∈ ({0, 1} : Set ℝ)) :
    0 ≤ rosenbergPenalty a b y := by
  by_cases h : y = a * b
  · simp [h, ha, hb]
  · exact le_trans (by norm_num) (one_le_rosenbergPenalty_of_ne ha hb hy h)

/-- The penalty vanishes exactly when the auxiliary bit equals the product it replaces. -/
@[simp]
theorem rosenbergPenalty_eq_zero_iff {a b y : ℝ} (ha : a ∈ ({0, 1} : Set ℝ))
    (hb : b ∈ ({0, 1} : Set ℝ)) (hy : y ∈ ({0, 1} : Set ℝ)) :
    rosenbergPenalty a b y = 0 ↔ y = a * b := by
  by_cases h : y = a * b
  · simp [h, ha, hb]
  · have := one_le_rosenbergPenalty_of_ne ha hb hy h
    constructor
    · intro hz
      linarith
    · exact fun heq ↦ (h heq).elim

/-- At the correct auxiliary bit the replacement agrees with the original cubic term. -/
@[simp]
theorem rosenbergEnergy_mul (c M d : ℝ) {a b : ℝ}
    (ha : a ∈ ({0, 1} : Set ℝ)) (hb : b ∈ ({0, 1} : Set ℝ)) :
    rosenbergEnergy c M a b d (a * b) = c * a * b * d := by
  rw [rosenbergEnergy_def, rosenbergPenalty_mul ha hb]
  ring

private theorem rosenbergEnergy_gap {c M a b d y : ℝ} (hM : 0 ≤ M)
    (ha : a ∈ ({0, 1} : Set ℝ)) (hb : b ∈ ({0, 1} : Set ℝ))
    (hy : y ∈ ({0, 1} : Set ℝ)) (hne : y ≠ a * b) :
    M - |c * d| ≤ rosenbergEnergy c M a b d y - c * a * b * d := by
  have hdiff : |a * b - y| ≤ 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hy
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      rcases hy with rfl | rfl <;> norm_num
  have hcost : c * d * (a * b - y) ≤ |c * d| :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hdiff)
  have hpenalty := le_mul_of_one_le_right hM (one_le_rosenbergPenalty_of_ne ha hb hy hne)
  rw [rosenbergEnergy_def]
  nlinarith

/-- With penalty weight at least `|c * d|`, every binary auxiliary choice bounds the cubic
term from above, for fixed original arguments. -/
theorem le_rosenbergEnergy {c M a b d y : ℝ} (hM : |c * d| ≤ M)
    (ha : a ∈ ({0, 1} : Set ℝ)) (hb : b ∈ ({0, 1} : Set ℝ))
    (hy : y ∈ ({0, 1} : Set ℝ)) :
    c * a * b * d ≤ rosenbergEnergy c M a b d y := by
  by_cases h : y = a * b
  · simp [h, ha, hb]
  · have := rosenbergEnergy_gap (c := c) (d := d) ((abs_nonneg _).trans hM) ha hb hy h
    linarith

/-- With penalty weight greater than `|c * d|`, every incorrect auxiliary bit strictly raises
the energy, for fixed original arguments. -/
theorem lt_rosenbergEnergy_of_ne {c M a b d y : ℝ} (hM : |c * d| < M)
    (ha : a ∈ ({0, 1} : Set ℝ)) (hb : b ∈ ({0, 1} : Set ℝ))
    (hy : y ∈ ({0, 1} : Set ℝ)) (hne : y ≠ a * b) :
    c * a * b * d < rosenbergEnergy c M a b d y := by
  have := rosenbergEnergy_gap (c := c) (d := d) ((abs_nonneg _).trans hM.le) ha hb hy hne
  linarith

/-- Minimizing the quadratic replacement over the auxiliary bit recovers the cubic term. -/
theorem min_rosenbergEnergy {c M a b d : ℝ} (hM : |c * d| ≤ M)
    (ha : a ∈ ({0, 1} : Set ℝ)) (hb : b ∈ ({0, 1} : Set ℝ)) :
    min (rosenbergEnergy c M a b d 0) (rosenbergEnergy c M a b d 1) = c * a * b * d := by
  apply le_antisymm
  · rw [← rosenbergEnergy_mul c M d ha hb]
    have hab := mul_mem_zero_one ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hab
    rcases hab with hab | hab <;> rw [hab]
    · exact min_le_left _ _
    · exact min_le_right _ _
  · exact le_min (le_rosenbergEnergy hM ha hb (by simp))
      (le_rosenbergEnergy hM ha hb (by simp))

/-- Minimizing over the auxiliary bit alone recovers the cubic value at every original-bit
assignment exactly when `M ≥ |c|`. -/
theorem forall_min_rosenbergEnergy_eq_iff_abs_le (c M : ℝ) :
    (∀ a ∈ ({0, 1} : Set ℝ), ∀ b ∈ ({0, 1} : Set ℝ), ∀ d ∈ ({0, 1} : Set ℝ),
      min (rosenbergEnergy c M a b d 0) (rosenbergEnergy c M a b d 1) = c * a * b * d) ↔
      |c| ≤ M := by
  constructor
  · intro h
    have hplus := h 1 (by simp) 1 (by simp) 1 (by simp)
    have hminus := h 1 (by simp) 0 (by simp) 1 (by simp)
    norm_num [rosenbergEnergy_def, rosenbergPenalty_def, min_eq_right_iff] at hplus
    norm_num [rosenbergEnergy_def, rosenbergPenalty_def, min_eq_left_iff] at hminus
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hM a ha b hb d hd
    rcases Set.mem_insert_iff.mp hd with rfl | hd
    · exact min_rosenbergEnergy (by simpa using (abs_nonneg c).trans hM) ha hb
    · exact min_rosenbergEnergy (by simpa [Set.mem_singleton_iff.mp hd] using hM) ha hb

/-- Above the strict threshold, the correct auxiliary bit is the only binary minimizer. -/
theorem isMinOn_rosenbergEnergy_iff {c M a b d y : ℝ} (hM : |c * d| < M)
    (ha : a ∈ ({0, 1} : Set ℝ)) (hb : b ∈ ({0, 1} : Set ℝ))
    (hy : y ∈ ({0, 1} : Set ℝ)) :
    IsMinOn (rosenbergEnergy c M a b d) {0, 1} y ↔ y = a * b := by
  constructor
  · intro hmin
    by_contra hne
    have hle : rosenbergEnergy c M a b d y ≤ rosenbergEnergy c M a b d (a * b) :=
      hmin (mul_mem_zero_one ha hb)
    rw [rosenbergEnergy_mul c M d ha hb] at hle
    exact (lt_rosenbergEnergy_of_ne hM ha hb hy hne).not_ge hle
  · rintro rfl z hz
    rw [rosenbergEnergy_mul c M d ha hb]
    exact le_rosenbergEnergy hM.le ha hb hz

/-- The correct auxiliary bit is uniformly the unique binary minimizer exactly when
`M > |c|`. At equality some original-bit assignment has a tie, so uniqueness is not
guaranteed uniformly. -/
theorem forall_isMinOn_rosenbergEnergy_iff_eq_mul_iff_abs_lt (c M : ℝ) :
    (∀ a ∈ ({0, 1} : Set ℝ), ∀ b ∈ ({0, 1} : Set ℝ), ∀ d ∈ ({0, 1} : Set ℝ),
      ∀ y ∈ ({0, 1} : Set ℝ),
        IsMinOn (rosenbergEnergy c M a b d) {0, 1} y ↔ y = a * b) ↔ |c| < M := by
  constructor
  · intro h
    have hplus := h 1 (by simp) 1 (by simp) 1 (by simp) 0 (by simp)
    have hminus := h 1 (by simp) 0 (by simp) 1 (by simp) 1 (by simp)
    norm_num [isMinOn_iff, rosenbergEnergy_def, rosenbergPenalty_def] at hplus hminus
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro hM a ha b hb d hd y hy
    rcases Set.mem_insert_iff.mp hd with rfl | hd
    · exact isMinOn_rosenbergEnergy_iff (by simpa using (abs_nonneg c).trans_lt hM) ha hb hy
    · exact isMinOn_rosenbergEnergy_iff (by simpa [Set.mem_singleton_iff.mp hd] using hM) ha hb hy

/-- A coefficient matrix for the Rosenberg replacement at coordinates `i, j, k, y`.
Each coupling is inserted in one orientation, so the ordered-pair QUBO sum counts it once.
Coincident coordinates accumulate their coefficients. -/
def rosenbergQuboMatrix {ι : Type*} [DecidableEq ι] (i j k y : ι) (c M : ℝ) :
    Matrix ι ι ℝ :=
  Matrix.single i j M + Matrix.single i y (-2 * M) + Matrix.single j y (-2 * M) +
    Matrix.single y k c + Matrix.single y y (3 * M)

theorem rosenbergQuboMatrix_def {ι : Type*} [DecidableEq ι] (i j k y : ι) (c M : ℝ) :
    rosenbergQuboMatrix i j k y c M =
      Matrix.single i j M + Matrix.single i y (-2 * M) + Matrix.single j y (-2 * M) +
        Matrix.single y k c + Matrix.single y y (3 * M) :=
  (rfl)

/-- The QUBO at arbitrary coordinates is exactly the quadratic replacement energy. -/
@[simp]
theorem qubo_rosenbergQuboMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j k y : ι) (c M : ℝ) (x : ι → Bool) :
    qubo (rosenbergQuboMatrix i j k y c M) x =
      rosenbergEnergy c M (bit x i) (bit x j) (bit x k) (bit x y) := by
  simp [rosenbergQuboMatrix_def, mul_assoc, rosenbergEnergy_def, rosenbergPenalty_def]
  ring

/-- For each fixed assignment of the original bits, minimizing the explicit four-variable
QUBO over the auxiliary bit alone recovers the cubic value when `M ≥ |c * bit x 2|`. -/
theorem min_qubo_rosenbergQuboMatrix {c M : ℝ} (x : Fin 3 → Bool) (hM : |c * bit x 2| ≤ M) :
    min (qubo (rosenbergQuboMatrix 0 1 2 3 c M) (Fin.snoc x false))
      (qubo (rosenbergQuboMatrix 0 1 2 3 c M) (Fin.snoc x true)) =
        c * bit x 0 * bit x 1 * bit x 2 := by
  have hqubo (y : Bool) : qubo (rosenbergQuboMatrix 0 1 2 3 c M) (Fin.snoc x y) =
      rosenbergEnergy c M (bit x 0) (bit x 1) (bit x 2) (if y then 1 else 0) := by
    rw [qubo_rosenbergQuboMatrix]
    have hcast2 : (2 : Fin 3).castSucc = (2 : Fin 4) := by decide
    have hlast3 : Fin.last 3 = (3 : Fin 4) := by decide
    conv_lhs =>
      rw [← Fin.castSucc_zero (n := 3), ← Fin.castSucc_one (n := 1), ← hcast2, ← hlast3]
    simp only [bit_def, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hqubo, hqubo]
  exact min_rosenbergEnergy hM (by simp) (by simp)

/-- The cubic value is the attained least QUBO value as the auxiliary bit varies, with the
original three bits held fixed. -/
theorem isLeast_range_qubo_rosenbergQuboMatrix {c M : ℝ} (x : Fin 3 → Bool)
    (hM : |c * bit x 2| ≤ M) :
    IsLeast (Set.range fun y : Bool ↦ qubo (rosenbergQuboMatrix 0 1 2 3 c M) (Fin.snoc x y))
      (c * bit x 0 * bit x 1 * bit x 2) := by
  rw [← min_qubo_rosenbergQuboMatrix x hM, Bool.range_eq]
  exact ⟨min_choice _ _, by simp [lowerBounds]⟩

end TauCeti
