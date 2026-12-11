/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Ring

/-!
# Quadratic forms under linear equality constraints

For a square matrix `K` over a linearly ordered field, with no definiteness or symmetry
assumption, and a matrix `F`, this file characterizes the minimizers of the quadratic form
`v ↦ v ⬝ᵥ K *ᵥ v` on the affine set `Fᵀ *ᵥ v = f₀` by first and second order conditions along
the directions `d` with `Fᵀ *ᵥ d = 0`. For a positive semidefinite real `K` the multiplier form
of the first order condition is `Matrix.PosSemidef.isMinOn_dotProduct_mulVec_sub_iff`.

## Main statements

* `Matrix.isMinOn_dotProduct_mulVec_iff`: a point `w` of the affine set minimizes the quadratic
  form on it if and only if `d ⬝ᵥ (K + Kᵀ) *ᵥ w = 0` and `0 ≤ d ⬝ᵥ K *ᵥ d` for each direction `d`
  with `Fᵀ *ᵥ d = 0`.
-/

public section

namespace Matrix

variable {ι κ R : Type*} [Fintype ι]

/-- The quadratic form `v ↦ v ⬝ᵥ K *ᵥ v` at `w + d`, expanded in `d`. -/
theorem add_dotProduct_mulVec_add [CommSemiring R] (K : Matrix ι ι R) (w d : ι → R) :
    (w + d) ⬝ᵥ K *ᵥ (w + d) = w ⬝ᵥ K *ᵥ w + d ⬝ᵥ (K + Kᵀ) *ᵥ w + d ⬝ᵥ K *ᵥ d := by
  have hsym : w ⬝ᵥ K *ᵥ d = d ⬝ᵥ Kᵀ *ᵥ w := (dotProduct_transpose_mulVec K d w).symm
  simp only [mulVec_add, add_mulVec, add_dotProduct, dotProduct_add, hsym]
  ring

/-- **Minimizers of a quadratic form under linear equality constraints.** For any square matrix
`K` over a linearly ordered field and a point `w` with `Fᵀ *ᵥ w = f₀`, the quadratic form
`v ↦ v ⬝ᵥ K *ᵥ v` is least at `w` on the affine set `Fᵀ *ᵥ v = f₀` if and only if, for each
direction `d` with `Fᵀ *ᵥ d = 0`, `d ⬝ᵥ (K + Kᵀ) *ᵥ w = 0` and `0 ≤ d ⬝ᵥ K *ᵥ d`. -/
theorem isMinOn_dotProduct_mulVec_iff [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (K : Matrix ι ι R) (F : Matrix ι κ R) {f₀ : κ → R} {w : ι → R} (hw : Fᵀ *ᵥ w = f₀) :
    IsMinOn (fun v ↦ v ⬝ᵥ K *ᵥ v) {v | Fᵀ *ᵥ v = f₀} w ↔
      ∀ d, Fᵀ *ᵥ d = 0 → d ⬝ᵥ (K + Kᵀ) *ᵥ w = 0 ∧ 0 ≤ d ⬝ᵥ K *ᵥ d := by
  rw [isMinOn_iff]
  constructor
  · intro hmin d hd
    -- the increment along `t • d` is a nonnegative quadratic polynomial in `t`
    have hq (t : R) : 0 ≤ d ⬝ᵥ K *ᵥ d * (t * t) + d ⬝ᵥ (K + Kᵀ) *ᵥ w * t + 0 := by
      have hle := hmin (w + t • d) (by
        rw [Set.mem_ofPred_eq, mulVec_add, mulVec_smul, hd, smul_zero, add_zero, hw])
      have h := add_dotProduct_mulVec_add K w (t • d)
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
      linarith
    have hdisc := discrim_le_zero hq
    rw [discrim, mul_zero, sub_zero] at hdisc
    have hb : d ⬝ᵥ (K + Kᵀ) *ᵥ w = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hdisc (sq_nonneg _))
    exact ⟨hb, by simpa [hb] using hq 1⟩
  · intro h v hv
    rw [Set.mem_ofPred_eq] at hv
    obtain ⟨h₁, h₂⟩ := h (v - w) (by rw [mulVec_sub, hv, hw, sub_self])
    have hexp := add_dotProduct_mulVec_add K w (v - w)
    rw [add_sub_cancel, h₁] at hexp
    linarith

end Matrix
