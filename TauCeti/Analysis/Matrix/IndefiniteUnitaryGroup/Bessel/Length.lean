/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.CosetNorm
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group

/-!
# Bessel length

The Bessel length measures the smallest operator norm obtainable by translating a point by
its Bessel subgroup, with `1` added. For a string of length `2ρ + 1`, the graded form at `N = 1`
has `ρ` hyperbolic planes and a negative unit line, in addition to the positive space indexed
by `X`. The graded Bessel group is the product of its unipotent subgroup and the copy of `U(X)`.
The length is continuous and its closed sublevel condition gives an actual norm-bounded
representative. The scaled length is used to measure decay on the Bessel quotient.

The same lengths on the split model, for the unitary group of `splitGram ϱ T` with `ϱ` hyperbolic
planes and its Bessel subgroup `besselS ϱ T`, are `TauCeti.splitBesselLength` and
`TauCeti.splitScaledBesselLength`; there the frame size is `ϱ + 1`.

The lengths follow `New.besselLength` and `New.scaledBesselLength` in `grh-lean`
(revision `72fead1`, `src/New/Spanning/Bessel/Basic.lean`).
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti

variable {𝕜 X : Type*} [RCLike 𝕜] [Fintype X] [DecidableEq X] {s : ℕ}

/-- The Bessel length of `y` is `1` plus the infimum of `‖h * y‖` over Bessel translates. -/
noncomputable def besselLength (y : unitaryGroupOf (gradedGram X s (1 : 𝕜))) : ℝ :=
  (gradedBesselGroup X s (1 : 𝕜)).rightCosetOpNorm y + 1

/-- Read the Bessel length as a translated coset norm. -/
theorem besselLength_def (y : unitaryGroupOf (gradedGram X s (1 : 𝕜))) :
    besselLength y = (gradedBesselGroup X s (1 : 𝕜)).rightCosetOpNorm y + 1 := (rfl)

/-- Bessel length does not change under left translation by the Bessel subgroup. -/
@[simp] theorem besselLength_mul_left (y : unitaryGroupOf (gradedGram X s (1 : 𝕜)))
    (h : gradedBesselGroup X s (1 : 𝕜)) : besselLength (h.val * y) = besselLength y := by
  simp [besselLength_def]

/-- Bessel length is continuous on the normalized graded unitary group. -/
theorem continuous_besselLength :
    Continuous (besselLength : unitaryGroupOf (gradedGram X s (1 : 𝕜)) → ℝ) := by
  exact ((gradedBesselGroup X s (1 : 𝕜)).continuous_rightCosetOpNorm.add
    (continuous_const (y := (1 : ℝ)))).congr fun y ↦ (besselLength_def y).symm

/-- In positive matrix size, every Bessel length is at least two. -/
theorem two_le_besselLength [Nonempty (X ⊕ Fin s)]
    (y : unitaryGroupOf (gradedGram X s (1 : 𝕜))) : 2 ≤ besselLength y := by
  rw [besselLength_def]
  suffices 1 ≤ (gradedBesselGroup X s (1 : 𝕜)).rightCosetOpNorm y by linarith
  exact (Subgroup.le_rightCosetOpNorm_iff _).mpr fun h ↦
    one_le_norm_val_of_mem_unitaryGroupOf gradedGram_one_mem_unitary (h.val * y).property

/-- The Bessel length is at most `L` precisely when some translate has norm at most `L - 1`. -/
theorem besselLength_le_iff (y : unitaryGroupOf (gradedGram X s (1 : 𝕜))) {L : ℝ} :
    besselLength y ≤ L ↔ ∃ h : gradedBesselGroup X s (1 : 𝕜),
      ‖((h.val * y : GL (X ⊕ Fin s) 𝕜) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜)‖ + 1 ≤ L := by
  rw [besselLength_def]
  constructor
  · intro hy
    obtain ⟨h, hh⟩ := (gradedBesselGroup X s (1 : 𝕜)).exists_norm_eq_rightCosetOpNorm
      (Unitary.isUnit_coe (U := ⟨_, gradedGram_one_mem_unitary⟩)) isClosed_gradedBesselGroup y
    exact ⟨h, hh ▸ hy⟩
  · rintro ⟨h, hh⟩
    exact (add_le_add_left ((gradedBesselGroup X s (1 : 𝕜)).rightCosetOpNorm_le y h) 1).trans hh

/-- The Bessel length at the identity is two in positive matrix size. -/
@[simp] theorem besselLength_one [Nonempty (X ⊕ Fin s)] :
    besselLength (1 : unitaryGroupOf (gradedGram X s (1 : 𝕜))) = 2 := by
  refine le_antisymm ((besselLength_le_iff _).mpr ⟨1, ?_⟩) (two_le_besselLength _)
  norm_num

/-- The Bessel length divided by `b^(6n)` and clipped below at `1`, where `n = (s + 1) / 2`
counts the string vectors of nonnegative grade. For `s = 2ρ + 1`, this is the frame size `ρ + 1`. -/
noncomputable def scaledBesselLength (y : unitaryGroupOf (gradedGram X s (1 : 𝕜)))
    (b : ℝ) : ℝ :=
  max 1 (besselLength y / b ^ (6 * ((s + 1) / 2)))

/-- The scaled length is the rescaled Bessel length clipped below at `1`. -/
theorem scaledBesselLength_def (y : unitaryGroupOf (gradedGram X s (1 : 𝕜))) (b : ℝ) :
    scaledBesselLength y b = max 1 (besselLength y / b ^ (6 * ((s + 1) / 2))) := (rfl)

/-- The scaled Bessel length is continuous in the group variable at every fixed scale. -/
theorem continuous_scaledBesselLength (b : ℝ) :
    Continuous fun y : unitaryGroupOf (gradedGram X s (1 : 𝕜)) ↦ scaledBesselLength y b := by
  simp only [scaledBesselLength_def, div_eq_mul_inv]
  exact continuous_const.max (continuous_besselLength.mul continuous_const)

/-- The scaled Bessel length is constant under left translation by the Bessel subgroup. -/
@[simp] theorem scaledBesselLength_mul_left (y : unitaryGroupOf (gradedGram X s (1 : 𝕜)))
    (h : gradedBesselGroup X s (1 : 𝕜)) (b : ℝ) :
    scaledBesselLength (h.val * y) b = scaledBesselLength y b := by
  simp [scaledBesselLength_def]

/-- The threshold for the scaled length gives a norm cutoff at the original scale. -/
theorem scaledBesselLength_le_iff (y : unitaryGroupOf (gradedGram X s (1 : 𝕜)))
    {b L : ℝ} (hb : 0 < b) : scaledBesselLength y b ≤ L ↔
    1 ≤ L ∧ besselLength y ≤ L * b ^ (6 * ((s + 1) / 2)) := by
  rw [scaledBesselLength_def, max_le_iff, div_le_iff₀ (pow_pos hb _)]

section Split

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) 𝕜}

/-- The **split Bessel length** of `y`: `1` plus the infimum of `‖s * y‖` over the Bessel
subgroup `besselS ϱ T` of the split model. -/
noncomputable def splitBesselLength (y : unitaryGroupOf (splitGram ϱ T)) : ℝ :=
  (besselS ϱ T).rightCosetOpNorm y + 1

/-- Read the split Bessel length as a translated coset norm. -/
theorem splitBesselLength_def (y : unitaryGroupOf (splitGram ϱ T)) :
    splitBesselLength y = (besselS ϱ T).rightCosetOpNorm y + 1 := (rfl)

/-- The split Bessel length does not change under left translation by the Bessel subgroup. -/
@[simp] theorem splitBesselLength_mul_left (y : unitaryGroupOf (splitGram ϱ T))
    (s : besselS ϱ T) : splitBesselLength (s.val * y) = splitBesselLength y := by
  simp [splitBesselLength_def]

/-- The split Bessel length is continuous. -/
theorem continuous_splitBesselLength :
    Continuous (splitBesselLength : unitaryGroupOf (splitGram ϱ T) → ℝ) :=
  (besselS ϱ T).continuous_rightCosetOpNorm.add continuous_const

/-- The split Bessel length is at least one. -/
theorem one_le_splitBesselLength (y : unitaryGroupOf (splitGram ϱ T)) :
    1 ≤ splitBesselLength y := by
  rw [splitBesselLength_def, le_add_iff_nonneg_left]
  exact (Subgroup.le_rightCosetOpNorm_iff _).mpr fun _ ↦ norm_nonneg _

/-- The split Bessel length divided by `b ^ (6 (ϱ + 1))` and clipped below at `1`. -/
noncomputable def splitScaledBesselLength (y : unitaryGroupOf (splitGram ϱ T)) (b : ℝ) : ℝ :=
  max 1 (splitBesselLength y / b ^ (6 * (ϱ + 1)))

/-- The scaled length is the rescaled split Bessel length clipped below at `1`. -/
theorem splitScaledBesselLength_def (y : unitaryGroupOf (splitGram ϱ T)) (b : ℝ) :
    splitScaledBesselLength y b = max 1 (splitBesselLength y / b ^ (6 * (ϱ + 1))) := (rfl)

/-- The split scaled length is at least one. -/
theorem one_le_splitScaledBesselLength (y : unitaryGroupOf (splitGram ϱ T)) (b : ℝ) :
    1 ≤ splitScaledBesselLength y b :=
  le_max_left _ _

/-- The split scaled length does not change under left translation by the Bessel subgroup. -/
@[simp] theorem splitScaledBesselLength_mul_left (y : unitaryGroupOf (splitGram ϱ T))
    (s : besselS ϱ T) (b : ℝ) :
    splitScaledBesselLength (s.val * y) b = splitScaledBesselLength y b := by
  simp [splitScaledBesselLength_def]

/-- If `2 ≤ b` and the length exceeds `b ^ (6 (ϱ + 1) + 2) / 2`, the scaled length is at least
`b`. -/
theorem le_splitScaledBesselLength {y : unitaryGroupOf (splitGram ϱ T)} {b : ℝ} (hb : 2 ≤ b)
    (hy : b ^ (6 * (ϱ + 1) + 2) / 2 < splitBesselLength y) : b ≤ splitScaledBesselLength y b := by
  refine le_max_of_le_right ((le_div_iff₀ (by positivity)).mpr (le_trans ?_ hy.le))
  calc b * b ^ (6 * (ϱ + 1)) = b * b ^ (6 * (ϱ + 1)) * 2 / 2 := by ring
    _ ≤ b * b ^ (6 * (ϱ + 1)) * b / 2 := by gcongr
    _ = b ^ (6 * (ϱ + 1) + 2) / 2 := by ring

end Split
/-- For `2 ≤ b`, if `b ^ (6 * ((s + 1) / 2) + 2) / 2 ≤ besselLength y`, then
`b ≤ scaledBesselLength y b`. -/
theorem le_scaledBesselLength_of_le_besselLength {b : ℝ} (hb : 2 ≤ b)
    {y : unitaryGroupOf (gradedGram X s (1 : 𝕜))}
    (hy : b ^ (6 * ((s + 1) / 2) + 2) / 2 ≤ besselLength y) :
    b ≤ scaledBesselLength y b := by
  have hb0 : 0 < b := by linarith
  have hpow : b * b ^ (6 * ((s + 1) / 2)) ≤ b ^ (6 * ((s + 1) / 2) + 2) / 2 := by
    rw [pow_add, pow_two]
    nlinarith [mul_nonneg hb0.le (pow_nonneg hb0.le (6 * ((s + 1) / 2)))]
  rw [scaledBesselLength_def]
  exact ((le_div_iff₀ (pow_pos hb0 _)).mpr (hpow.trans hy)).trans (le_max_right _ _)

end TauCeti
