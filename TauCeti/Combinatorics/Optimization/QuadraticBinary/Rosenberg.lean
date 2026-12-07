/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
import Mathlib.Tactic.NormNum

/-!
# Rosenberg substitution

The quadratic penalty `rosenbergPenalty a b y` enforces `y = a * b` on binary real
variables. Replacing the cubic term `c * a * b * d` by `c * y * d` and adding this
penalty preserves its minimum uniformly over the original bits precisely when the
penalty weight is at least `|c|`. Strict inequality makes the correct auxiliary bit
the unique minimizer, again uniformly over the three original bits.

The polynomial definitions take real arguments, so they apply directly to `bit x i`.
Their minimization theorems restrict each argument to the binary set `{0, 1}`.
The explicit four-variable matrix `rosenbergQuboMatrix` realizes the replacement as
a QUBO, with the auxiliary bit in the last coordinate.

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

/-- The Rosenberg penalty is nonnegative on binary inputs. -/
theorem rosenbergPenalty_nonneg {a b y : ℝ} (ha : a ∈ ({0, 1} : Set ℝ))
    (hb : b ∈ ({0, 1} : Set ℝ)) (hy : y ∈ ({0, 1} : Set ℝ)) :
    0 ≤ rosenbergPenalty a b y := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hy
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hy with rfl | rfl <;> norm_num [rosenbergPenalty_def]

/-- The penalty vanishes exactly when the auxiliary bit equals the product it replaces. -/
@[simp]
theorem rosenbergPenalty_eq_zero_iff {a b y : ℝ} (ha : a ∈ ({0, 1} : Set ℝ))
    (hb : b ∈ ({0, 1} : Set ℝ)) (hy : y ∈ ({0, 1} : Set ℝ)) :
    rosenbergPenalty a b y = 0 ↔ y = a * b := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hy
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hy with rfl | rfl <;> norm_num [rosenbergPenalty_def]

/-- An incorrect auxiliary bit incurs a penalty of at least one. -/
theorem one_le_rosenbergPenalty_of_ne {a b y : ℝ} (ha : a ∈ ({0, 1} : Set ℝ))
    (hb : b ∈ ({0, 1} : Set ℝ)) (hy : y ∈ ({0, 1} : Set ℝ)) (hne : y ≠ a * b) :
    1 ≤ rosenbergPenalty a b y := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hy
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hy with rfl | rfl <;> norm_num [rosenbergPenalty_def] at *

/-- At the correct auxiliary bit the replacement agrees with the original cubic term. -/
@[simp]
theorem rosenbergEnergy_mul (c M d : ℝ) {a b : ℝ}
    (ha : a ∈ ({0, 1} : Set ℝ)) (hb : b ∈ ({0, 1} : Set ℝ)) :
    rosenbergEnergy c M a b d (a * b) = c * a * b * d := by
  rw [rosenbergEnergy_def, rosenbergPenalty_mul ha hb]
  ring

/-- With penalty weight at least `|c|`, every binary auxiliary choice bounds the cubic term
from above. -/
theorem le_rosenbergEnergy {c M a b d y : ℝ} (hM : |c| ≤ M)
    (ha : a ∈ ({0, 1} : Set ℝ)) (hb : b ∈ ({0, 1} : Set ℝ))
    (hd : d ∈ ({0, 1} : Set ℝ)) (hy : y ∈ ({0, 1} : Set ℝ)) :
    c * a * b * d ≤ rosenbergEnergy c M a b d y := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hM
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hd hy
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hd with rfl | rfl <;> rcases hy with rfl | rfl <;>
    norm_num [rosenbergEnergy_def, rosenbergPenalty_def] <;> linarith

/-- With penalty weight greater than `|c|`, every incorrect auxiliary bit strictly raises
the energy. -/
theorem lt_rosenbergEnergy_of_ne {c M a b d y : ℝ} (hM : |c| < M)
    (ha : a ∈ ({0, 1} : Set ℝ)) (hb : b ∈ ({0, 1} : Set ℝ))
    (hd : d ∈ ({0, 1} : Set ℝ)) (hy : y ∈ ({0, 1} : Set ℝ)) (hne : y ≠ a * b) :
    c * a * b * d < rosenbergEnergy c M a b d y := by
  obtain ⟨hc₁, hc₂⟩ := abs_lt.mp hM
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hd hy
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hd with rfl | rfl <;> rcases hy with rfl | rfl <;>
    norm_num [rosenbergEnergy_def, rosenbergPenalty_def] at * <;> linarith

/-- Minimizing the quadratic replacement over the auxiliary bit recovers the cubic term. -/
theorem min_rosenbergEnergy {c M a b d : ℝ} (hM : |c| ≤ M)
    (ha : a ∈ ({0, 1} : Set ℝ)) (hb : b ∈ ({0, 1} : Set ℝ))
    (hd : d ∈ ({0, 1} : Set ℝ)) :
    min (rosenbergEnergy c M a b d 0) (rosenbergEnergy c M a b d 1) = c * a * b * d := by
  apply le_antisymm
  · rw [← rosenbergEnergy_mul c M d ha hb]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      norm_num only [zero_mul, one_mul] <;> first | exact min_le_left _ _ | exact min_le_right _ _
  · exact le_min (le_rosenbergEnergy hM ha hb hd (by simp))
      (le_rosenbergEnergy hM ha hb hd (by simp))

/-- The sharp uniform threshold for preservation of the cubic minimum is `M ≥ |c|`. -/
theorem min_rosenbergEnergy_eq_iff (c M : ℝ) :
    (∀ a ∈ ({0, 1} : Set ℝ), ∀ b ∈ ({0, 1} : Set ℝ), ∀ d ∈ ({0, 1} : Set ℝ),
      min (rosenbergEnergy c M a b d 0) (rosenbergEnergy c M a b d 1) = c * a * b * d) ↔
      |c| ≤ M := by
  constructor
  · intro h
    have hplus := h 1 (by simp) 1 (by simp) 1 (by simp)
    have hminus := h 1 (by simp) 0 (by simp) 1 (by simp)
    norm_num [rosenbergEnergy_def, rosenbergPenalty_def, min_eq_right_iff] at hplus
    norm_num [rosenbergEnergy_def, rosenbergPenalty_def, min_eq_left_iff] at hminus
    exact abs_le.mpr ⟨by linarith, hplus⟩
  · intro hM a ha b hb d hd
    exact min_rosenbergEnergy hM ha hb hd

/-- Above the strict threshold, the correct auxiliary bit is the only binary minimizer. -/
theorem isMinOn_rosenbergEnergy_iff {c M a b d y : ℝ} (hM : |c| < M)
    (ha : a ∈ ({0, 1} : Set ℝ)) (hb : b ∈ ({0, 1} : Set ℝ))
    (hd : d ∈ ({0, 1} : Set ℝ)) (hy : y ∈ ({0, 1} : Set ℝ)) :
    IsMinOn (rosenbergEnergy c M a b d) {0, 1} y ↔ y = a * b := by
  have hab : a * b ∈ ({0, 1} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  constructor
  · intro hmin
    by_contra hne
    have hle : rosenbergEnergy c M a b d y ≤ rosenbergEnergy c M a b d (a * b) :=
      hmin hab
    rw [rosenbergEnergy_mul c M d ha hb] at hle
    exact (lt_rosenbergEnergy_of_ne hM ha hb hd hy hne).not_ge hle
  · rintro rfl z hz
    rw [rosenbergEnergy_mul c M d ha hb]
    exact le_rosenbergEnergy hM.le ha hb hd hz

/-- The correct auxiliary bit is uniformly the unique binary minimizer exactly when
`M > |c|`. In particular equality of the weights does not suffice for uniqueness. -/
theorem isMinOn_rosenbergEnergy_iff_eq_mul_iff (c M : ℝ) :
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
    exact isMinOn_rosenbergEnergy_iff hM ha hb hd hy

/-- A coefficient matrix for the Rosenberg replacement, in coordinate order `a, b, d, y`.
The matrix uses the ordered-pair convention for QUBO, so each coupling occurs once. -/
def rosenbergQuboMatrix (c M : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, M, 0, -2 * M], ![0, 0, 0, -2 * M], ![0, 0, 0, 0], ![0, 0, c, 3 * M]]

theorem rosenbergQuboMatrix_def (c M : ℝ) :
    rosenbergQuboMatrix c M =
      ![![0, M, 0, -2 * M], ![0, 0, 0, -2 * M], ![0, 0, 0, 0], ![0, 0, c, 3 * M]] :=
  (rfl)

/-- The four-variable QUBO is exactly the quadratic replacement energy. -/
theorem qubo_rosenbergQuboMatrix (c M : ℝ) (x : Fin 4 → Bool) :
    qubo (rosenbergQuboMatrix c M) x =
      rosenbergEnergy c M (bit x 0) (bit x 1) (bit x 2) (bit x 3) := by
  rw [qubo_def]
  simp [rosenbergQuboMatrix_def, Fin.sum_univ_succ, mul_assoc,
    rosenbergEnergy_def, rosenbergPenalty_def]
  ring

/-- A cubic pseudo-Boolean monomial is the minimum of an explicit QUBO with one auxiliary
bit, whenever the Rosenberg penalty weight is at least the absolute coefficient. -/
theorem min_qubo_rosenbergQuboMatrix {c M : ℝ} (hM : |c| ≤ M) (x : Fin 3 → Bool) :
    min (qubo (rosenbergQuboMatrix c M) (Fin.snoc x false))
      (qubo (rosenbergQuboMatrix c M) (Fin.snoc x true)) =
        c * bit x 0 * bit x 1 * bit x 2 := by
  have hbit (i : Fin 3) : bit x i ∈ ({0, 1} : Set ℝ) := by
    cases hx : x i <;> simp [hx]
  have hqubo (y : Bool) : qubo (rosenbergQuboMatrix c M) (Fin.snoc x y) =
      rosenbergEnergy c M (bit x 0) (bit x 1) (bit x 2) (if y then 1 else 0) := by
    rw [qubo_rosenbergQuboMatrix]
    simp only [bit_def]
    rfl
  rw [hqubo, hqubo]
  exact min_rosenbergEnergy hM (hbit 0) (hbit 1) (hbit 2)

end TauCeti
