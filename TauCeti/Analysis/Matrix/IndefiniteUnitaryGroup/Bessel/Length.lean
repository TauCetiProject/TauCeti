/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.CosetNorm
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group

/-!
# Bessel length

The Bessel length measures the smallest operator norm obtainable by translating a point by
its Bessel subgroup, with `1` added. For a string of length `2ρ + 1`, the graded form at `N = 1`
has `ρ` hyperbolic planes and a negative unit line, in addition to the positive space indexed
by `X`. The graded Bessel group is the product of its unipotent subgroup and the copy of `U(X)`.
The length is continuous and its closed sublevel condition gives an actual norm-bounded
representative. The scaled length is used to measure decay on the Bessel quotient.

The lengths follow `New.besselLength` and `New.scaledBesselLength` in `grh-lean`
(revision `72fead1`, `src/New/Spanning/Bessel/Basic.lean`).

The right coset length `Subgroup.rightCosetLength` adds `1` to the coset norm of any subgroup `H`,
and `Subgroup.scaledRightCosetLength` divides it by a scale and clips it below at `1`. The Bessel
lengths are defined as the case `H = gradedBesselGroup X s 1`, with scale
`b ^ (6 * ((s + 1) / 2))`; for the Bessel subgroup of the split form these lengths measure the
decay of cut pairs.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Subgroup

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {J : Matrix n n 𝕜}
  (H : Subgroup (unitaryGroupOf J))

/-- The right coset length of `g`: `1` plus the least operator norm in the right coset `H g`. -/
noncomputable def rightCosetLength (g : unitaryGroupOf J) : ℝ :=
  H.rightCosetOpNorm g + 1

/-- Read the right coset length as a translated coset norm. -/
theorem rightCosetLength_def (g : unitaryGroupOf J) :
    H.rightCosetLength g = H.rightCosetOpNorm g + 1 := (rfl)

/-- The right coset length does not change under left translation by the subgroup. -/
@[simp] theorem rightCosetLength_mul_left (g : unitaryGroupOf J) (h : H) :
    H.rightCosetLength (h.val * g) = H.rightCosetLength g := by
  simp [rightCosetLength_def]

/-- If the right coset length of `g` is at most `M`, then the right coset `H g` has a representative
of operator norm below `M`. -/
theorem exists_norm_mul_lt_of_rightCosetLength_le {g : unitaryGroupOf J} {M : ℝ}
    (hg : H.rightCosetLength g ≤ M) :
    ∃ h : H, ‖((h.val * g : GL n 𝕜) : Matrix n n 𝕜)‖ < M := by
  rw [rightCosetLength_def, rightCosetOpNorm_def] at hg
  exact exists_lt_of_ciInf_lt (by linarith)

/-- The right coset length is continuous. -/
theorem continuous_rightCosetLength : Continuous H.rightCosetLength :=
  (H.continuous_rightCosetOpNorm.add_const 1).congr fun g ↦ (H.rightCosetLength_def g).symm

/-- The right coset length divided by the scale `s` and clipped below at `1`. -/
noncomputable def scaledRightCosetLength (s : ℝ) (g : unitaryGroupOf J) : ℝ :=
  max 1 (H.rightCosetLength g / s)

/-- The scaled length is the rescaled right coset length clipped below at `1`. -/
theorem scaledRightCosetLength_def (s : ℝ) (g : unitaryGroupOf J) :
    H.scaledRightCosetLength s g = max 1 (H.rightCosetLength g / s) := (rfl)

/-- The scaled right coset length does not change under left translation by the subgroup. -/
@[simp] theorem scaledRightCosetLength_mul_left (s : ℝ) (g : unitaryGroupOf J) (h : H) :
    H.scaledRightCosetLength s (h.val * g) = H.scaledRightCosetLength s g := by
  simp [scaledRightCosetLength_def]

/-- The scaled right coset length is continuous in the group variable at every scale. -/
theorem continuous_scaledRightCosetLength (s : ℝ) : Continuous (H.scaledRightCosetLength s) :=
  (continuous_const.max (H.continuous_rightCosetLength.div_const s)).congr fun g ↦
    (H.scaledRightCosetLength_def s g).symm

/-- The scaled right coset length is at least one. -/
theorem one_le_scaledRightCosetLength (s : ℝ) (g : unitaryGroupOf J) :
    1 ≤ H.scaledRightCosetLength s g := by
  simp [scaledRightCosetLength_def]

/-- For `2 ≤ b` and `0 < s`, where the right coset length is at least half of `s * b ^ 2`, the
length at scale `s` is at least `b`. -/
theorem le_scaledRightCosetLength {b s : ℝ} (hb : 2 ≤ b) (hs : 0 < s) {g : unitaryGroupOf J}
    (hg : s * b ^ 2 / 2 ≤ H.rightCosetLength g) : b ≤ H.scaledRightCosetLength s g := by
  rw [scaledRightCosetLength_def]
  refine ((le_div_iff₀ hs).mpr (le_trans ?_ hg)).trans (le_max_right _ _)
  nlinarith [mul_nonneg hs.le (mul_nonneg (zero_le_two.trans hb) (sub_nonneg.2 hb))]

/-- For `0 < τ`, let the base point `x` have right coset length at most `s / τ`. For
every `h ∈ H` such that `x⁻¹ h y` has operator norm at least `1`, the length of `y` at scale `s` is
at most `max 1 (‖x⁻¹ h y‖ / τ)`. -/
theorem scaledRightCosetLength_le_max {s τ : ℝ} (hτ : 0 < τ) {x y : unitaryGroupOf J}
    (hx : τ * H.rightCosetLength x ≤ s) (h : H)
    (h1 : 1 ≤ ‖((x⁻¹ * (h.val * y) : unitaryGroupOf J).val : Matrix n n 𝕜)‖) :
    H.scaledRightCosetLength s y ≤
      max 1 (‖((x⁻¹ * (h.val * y) : unitaryGroupOf J).val : Matrix n n 𝕜)‖ / τ) := by
  have hs : 0 < s := (mul_pos hτ (by
    rw [rightCosetLength_def]
    exact add_pos_of_nonneg_of_pos (H.le_rightCosetOpNorm_iff.2 fun _ ↦ norm_nonneg _)
      one_pos)).trans_le hx
  set g := x⁻¹ * (h.val * y)
  rw [scaledRightCosetLength_def]
  refine max_le_max le_rfl ((div_le_div_iff₀ hs hτ).2 ?_)
  calc H.rightCosetLength y * τ = H.rightCosetLength (x * g) * τ := by simp [g]
    _ ≤ (H.rightCosetLength x * ‖(g.val : Matrix n n 𝕜)‖) * τ := by
        gcongr
        rw [rightCosetLength_def, rightCosetLength_def, add_one_mul]
        exact add_le_add (H.rightCosetOpNorm_mul_le x g) h1
    _ = ‖(g.val : Matrix n n 𝕜)‖ * (τ * H.rightCosetLength x) := by ring
    _ ≤ ‖(g.val : Matrix n n 𝕜)‖ * s := by gcongr

end Subgroup

namespace TauCeti

variable {𝕜 X : Type*} [RCLike 𝕜] [Fintype X] [DecidableEq X] {s : ℕ}

/-- The Bessel length of `y` is `1` plus the infimum of `‖h * y‖` over Bessel translates. -/
noncomputable def besselLength (y : unitaryGroupOf (gradedGram X s (1 : 𝕜))) : ℝ :=
  (gradedBesselGroup X s (1 : 𝕜)).rightCosetLength y

/-- Read the Bessel length as a translated coset norm. -/
theorem besselLength_def (y : unitaryGroupOf (gradedGram X s (1 : 𝕜))) :
    besselLength y = (gradedBesselGroup X s (1 : 𝕜)).rightCosetOpNorm y + 1 := (rfl)

/-- The Bessel length is the right coset length of the graded Bessel subgroup. -/
theorem besselLength_eq_rightCosetLength (y : unitaryGroupOf (gradedGram X s (1 : 𝕜))) :
    besselLength y = (gradedBesselGroup X s (1 : 𝕜)).rightCosetLength y := (rfl)

/-- Bessel length does not change under left translation by the Bessel subgroup. -/
@[simp] theorem besselLength_mul_left (y : unitaryGroupOf (gradedGram X s (1 : 𝕜)))
    (h : gradedBesselGroup X s (1 : 𝕜)) : besselLength (h.val * y) = besselLength y := by
  simp [besselLength_eq_rightCosetLength]

/-- Bessel length is continuous on the normalized graded unitary group. -/
theorem continuous_besselLength :
    Continuous (besselLength : unitaryGroupOf (gradedGram X s (1 : 𝕜)) → ℝ) :=
  (gradedBesselGroup X s (1 : 𝕜)).continuous_rightCosetLength.congr fun y ↦
    (besselLength_eq_rightCosetLength y).symm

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
  (gradedBesselGroup X s (1 : 𝕜)).scaledRightCosetLength (b ^ (6 * ((s + 1) / 2))) y

/-- The scaled length is the rescaled Bessel length clipped below at `1`. -/
theorem scaledBesselLength_def (y : unitaryGroupOf (gradedGram X s (1 : 𝕜))) (b : ℝ) :
    scaledBesselLength y b = max 1 (besselLength y / b ^ (6 * ((s + 1) / 2))) := (rfl)

/-- The scaled Bessel length is the scaled right coset length of the graded Bessel subgroup, at
the scale `b ^ (6 * ((s + 1) / 2))`. -/
theorem scaledBesselLength_eq_scaledRightCosetLength
    (y : unitaryGroupOf (gradedGram X s (1 : 𝕜))) (b : ℝ) :
    scaledBesselLength y b =
      (gradedBesselGroup X s (1 : 𝕜)).scaledRightCosetLength (b ^ (6 * ((s + 1) / 2))) y := (rfl)

/-- The scaled Bessel length is continuous in the group variable at every fixed scale. -/
theorem continuous_scaledBesselLength (b : ℝ) :
    Continuous fun y : unitaryGroupOf (gradedGram X s (1 : 𝕜)) ↦ scaledBesselLength y b :=
  ((gradedBesselGroup X s (1 : 𝕜)).continuous_scaledRightCosetLength _).congr fun y ↦
    (scaledBesselLength_eq_scaledRightCosetLength y b).symm

/-- The scaled Bessel length is constant under left translation by the Bessel subgroup. -/
@[simp] theorem scaledBesselLength_mul_left (y : unitaryGroupOf (gradedGram X s (1 : 𝕜)))
    (h : gradedBesselGroup X s (1 : 𝕜)) (b : ℝ) :
    scaledBesselLength (h.val * y) b = scaledBesselLength y b := by
  simp [scaledBesselLength_eq_scaledRightCosetLength]

/-- The threshold for the scaled length gives a norm cutoff at the original scale. -/
theorem scaledBesselLength_le_iff (y : unitaryGroupOf (gradedGram X s (1 : 𝕜)))
    {b L : ℝ} (hb : 0 < b) : scaledBesselLength y b ≤ L ↔
    1 ≤ L ∧ besselLength y ≤ L * b ^ (6 * ((s + 1) / 2)) := by
  rw [scaledBesselLength_def, max_le_iff, div_le_iff₀ (pow_pos hb _)]

end TauCeti
