/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.Ring.PosPart.Envelope

/-!
# The CROWN relaxation of ReLU for one neuron

Linear relaxation methods for the certification of neural networks replace the ReLU function
`z ↦ max 0 z` on an interval `[l, u]` of pre-activation values by an affine upper bound and an
affine lower bound. The scalar envelopes behind these relaxations (the upper chord and the lower
lines) are in `TauCeti.Algebra.Order.Ring.PosPart.Envelope`.

`TauCeti.crownRelax a l u α` is the slope and the intercept of the affine function that the CROWN
method uses in place of ReLU for one neuron with output coefficient `a` and pre-activation bounds
`l ≤ z ≤ u`: the identity when `0 ≤ l`, zero when `l < 0` and `u ≤ 0`, the lower line of slope
`α` when `l < 0 < u` and `0 ≤ a`, and the upper chord when `l < 0 < u` and `a < 0`. Then `a`
times this affine function is at most `a` times ReLU on `[l, u]`, if `α ∈ [0, 1]` in the case
`l < 0 < u` and `0 < a`, the only case where `α` changes the product.

## Main declarations

* `TauCeti.crownRelax`: the CROWN relaxation of one neuron, with the equation
  `TauCeti.crownRelax_def` and the four case lemmas `TauCeti.crownRelax_of_nonneg`,
  `TauCeti.crownRelax_of_neg_of_nonpos`, `TauCeti.crownRelax_of_neg_of_pos_of_nonneg` and
  `TauCeti.crownRelax_of_neg_of_pos_of_neg`.
* `TauCeti.mul_crownRelax_le`: the soundness of the relaxation of one neuron.

## References

* H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh and L. Daniel, *Efficient neural network
  robustness certification with general activation functions*, NeurIPS 2018, arXiv:1811.00866,
  Section 3.2 and Table 3.
* E. Wong and J. Z. Kolter, *Provable defenses against adversarial examples via the convex outer
  adversarial polytope*, ICML 2018, arXiv:1711.00851, eq. (3), for the upper chord.
-/

public section

open Set

namespace TauCeti

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] {a l u α z : 𝕜}

/-! ### The relaxation of one neuron -/

/-- The slope and the intercept of the CROWN relaxation of ReLU for one neuron with output
coefficient `a`, pre-activation bounds `l ≤ z ≤ u` and lower slope `α`. It is the identity
`(1, 0)` when `0 ≤ l`, zero when `l < 0` and `u ≤ 0`, the lower line `(α, 0)` when `l < 0 < u`
and `0 ≤ a`, and the upper chord through `(l, 0)` and `(u, u)` when `l < 0 < u` and `a < 0`. -/
def crownRelax (a l u α : 𝕜) : 𝕜 × 𝕜 :=
  if 0 ≤ l then (1, 0)
  else if u ≤ 0 then (0, 0)
  else if 0 ≤ a then (α, 0)
  else (u / (u - l), -(u / (u - l)) * l)

/-- The CROWN relaxation of one neuron as a nested case distinction on the signs of `l`, `u`
and `a`. Use this lemma to rewrite `crownRelax` when the signs are not known. -/
theorem crownRelax_def (a l u α : 𝕜) :
    crownRelax a l u α =
      if 0 ≤ l then (1, 0)
      else if u ≤ 0 then (0, 0)
      else if 0 ≤ a then (α, 0)
      else (u / (u - l), -(u / (u - l)) * l) :=
  (rfl)

/-- The CROWN relaxation of a neuron with `0 ≤ l` is the identity. -/
@[simp]
theorem crownRelax_of_nonneg (hl : 0 ≤ l) : crownRelax a l u α = (1, 0) := by
  simp [crownRelax, hl]

/-- The CROWN relaxation of a neuron with `l < 0` and `u ≤ 0` is zero. -/
@[simp]
theorem crownRelax_of_neg_of_nonpos (hl : l < 0) (hu : u ≤ 0) : crownRelax a l u α = (0, 0) := by
  simp [crownRelax, hl.not_ge, hu]

/-- The CROWN relaxation of a neuron with `l < 0 < u` and `0 ≤ a` is the lower line of
slope `α`. -/
@[simp]
theorem crownRelax_of_neg_of_pos_of_nonneg (hl : l < 0) (hu : 0 < u) (ha : 0 ≤ a) :
    crownRelax a l u α = (α, 0) := by
  simp [crownRelax, hl.not_ge, hu.not_ge, ha]

/-- The CROWN relaxation of a neuron with `l < 0 < u` and `a < 0` is the upper chord. -/
@[simp]
theorem crownRelax_of_neg_of_pos_of_neg (hl : l < 0) (hu : 0 < u) (ha : a < 0) :
    crownRelax a l u α = (u / (u - l), -(u / (u - l)) * l) := by
  simp [crownRelax, hl.not_ge, hu.not_ge, ha.not_ge]

/-- The soundness of the CROWN relaxation of one neuron: on `[l, u]`, the output coefficient `a`
times the relaxation `crownRelax a l u α` is at most `a` times ReLU. The slope `α` must lie in
`[0, 1]` only when `l < 0 < u` and `0 < a`; in the other cases the product does not depend on
`α`. -/
theorem mul_crownRelax_le [IsStrictOrderedRing 𝕜] (hα : l < 0 → 0 < u → 0 < a → α ∈ Icc 0 1)
    (hz : z ∈ Icc l u) :
    a * ((crownRelax a l u α).1 * z + (crownRelax a l u α).2) ≤ a * max 0 z := by
  rcases le_or_gt 0 l with hl | hl
  · simp [hl, max_eq_right (hl.trans hz.1)]
  rcases le_or_gt u 0 with hu | hu
  · simp [hl, hu, max_eq_left (hz.2.trans hu)]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · calc a * ((crownRelax a l u α).1 * z + (crownRelax a l u α).2)
        = a * (u / (u - l) * (z - l)) := by
          rw [crownRelax_of_neg_of_pos_of_neg hl hu ha]
          ring
      _ ≤ a * max 0 z := mul_le_mul_of_nonpos_left (max_zero_le_chord hl.le hu.le hz) ha.le
  · simp
  · simpa [hl, hu, ha.le] using
      mul_le_mul_of_nonneg_left (mul_le_max_zero (hα hl hu ha) z) ha.le

/-! ### Examples -/

/-- For `l = -1` and `u = 1` the upper chord is `(z + 1) / 2`. -/
example (z : ℝ) : 1 / (1 - -1) * (z - -1) = (z + 1) / 2 := by ring

/-- The chord for `l = -1` and `u = 1` meets ReLU at `±1` and takes the value `1 / 2` at `0`. -/
example : (1 : ℝ) / (1 - -1) * (-1 - -1) = max 0 (-1) ∧ (1 : ℝ) / (1 - -1) * (1 - -1) = max 0 1 ∧
    (1 : ℝ) / (1 - -1) * (0 - -1) = 1 / 2 := by
  norm_num

/-- The slope `α = 1` gives the lower line `z ≤ max 0 z`. -/
example (z : ℝ) : 1 * z ≤ max 0 z := mul_le_max_zero ⟨zero_le_one, le_rfl⟩ z

/-- The slope `α = 2` gives no lower line of ReLU: it fails at `z = 1`. -/
example : ¬ (2 : ℝ) * 1 ≤ max 0 1 := by norm_num

/-- The relaxation at `l = u = 0` is the identity. -/
example (a α : ℝ) : crownRelax a 0 0 α = (1, 0) := crownRelax_of_nonneg le_rfl

/-- The relaxation of a neuron with `a = -1`, `l = -2 ε` and `u = 2 ε` is `(1 / 2, ε)`. -/
example {ε α : ℝ} (hε : 0 < ε) : crownRelax (-1) (-2 * ε) (2 * ε) α = (1 / 2, ε) := by
  rw [crownRelax_of_neg_of_pos_of_neg (by linarith) (by linarith) (by norm_num)]
  have h : 2 * ε - -2 * ε = 4 * ε := by ring
  rw [h, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

end TauCeti
