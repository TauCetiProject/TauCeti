/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.MonotoneTwist
public import TauCeti.Dynamics.TwistMap.FiberConj
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The billiard lift in the coordinates `(s, y)`, `y = −cos δ`

Let `γ` be a convex table of perimeter `ℓ`, of class `C^k`, with billiard lift
`F(s, δ) = (s₁, δ₁)` (`TauCeti.ConvexTable.billiardLift`). The height `y = −cos δ` is a strictly
increasing change of coordinates from `(0, π)` onto `(−1, 1)`
(`TauCeti.negCosPartialHomeomorph`), and in the coordinates `(s, y)` the lift reads
`(s, y) ↦ (s₁, −cos δ₁)` with `(s₁, δ₁) = F(s, arccos(−y))`
(`TauCeti.ConvexTable.billiardLiftNegCos`). Conjugating the statements in `(s, δ)` by this change
of height (`TauCeti.IsOpenStripTwistLift.openStripFiberConj`,
`TauCeti.IsMonotoneTwistMap.openStripFiberConj`):

* for every table the lift is a positive twist lift of the open strip `ℝ × (−1, 1)`
  (`TauCeti.ConvexTable.isOpenStripTwistLift_billiardLiftNegCos`);
* for `k ≥ 2` it is a monotone twist map of the open strip `ℝ × (−1, 1)`
  (`TauCeti.ConvexTable.isMonotoneTwistMap_billiardLiftNegCos`), with twist
  `∂s₁/∂y = (∂s₁/∂δ) / sin δ`.

In these coordinates the lift is also exact for the primitive `y ds`
(`TauCeti.ConvexTable.isExactForPrimitive_billiardLift_negCos`).

## References

* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press, 1995, Section 9.2.
-/

public section

noncomputable section

open Set

namespace TauCeti

/-- The change of height `δ ↦ −cos δ`, as an open partial homeomorphism from `(0, π)` onto
`(−1, 1)`, with inverse `y ↦ arccos(−y)`. -/
def negCosPartialHomeomorph : OpenPartialHomeomorph ℝ ℝ where
  toFun δ := -Real.cos δ
  invFun y := Real.arccos (-y)
  source := Ioo 0 Real.pi
  target := Ioo (-1) 1
  map_source' δ hδ := by
    have h : Real.cos δ ∈ Ioo (-1) 1 := Real.cosPartialHomeomorph.map_source hδ
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  map_target' y hy :=
    ⟨Real.arccos_pos.2 (by linarith [hy.1]), Real.arccos_lt_pi.2 (by linarith [hy.2])⟩
  left_inv' δ hδ := by simpa using Real.arccos_cos hδ.1.le hδ.2.le
  right_inv' y hy := by
    simp [Real.cos_arccos (by linarith [hy.2] : (-1 : ℝ) ≤ -y) (by linarith [hy.1])]
  open_source := isOpen_Ioo
  open_target := isOpen_Ioo
  continuousOn_toFun := Real.continuous_cos.neg.continuousOn
  continuousOn_invFun := (Real.continuous_arccos.comp continuous_neg).continuousOn

@[simp]
theorem negCosPartialHomeomorph_apply (δ : ℝ) : negCosPartialHomeomorph δ = -Real.cos δ :=
  (rfl)

@[simp]
theorem negCosPartialHomeomorph_symm_apply (y : ℝ) :
    negCosPartialHomeomorph.symm y = Real.arccos (-y) :=
  (rfl)

@[simp]
theorem negCosPartialHomeomorph_source : negCosPartialHomeomorph.source = Ioo 0 Real.pi :=
  (rfl)

@[simp]
theorem negCosPartialHomeomorph_target : negCosPartialHomeomorph.target = Ioo (-1) 1 :=
  (rfl)

/-- The change of height `δ ↦ −cos δ` has derivative `sin δ`, positive on `(0, π)`. -/
theorem deriv_negCosPartialHomeomorph_pos {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    0 < deriv negCosPartialHomeomorph δ := by
  have h : deriv (fun δ : ℝ => -Real.cos δ) δ = Real.sin δ := by simp
  rw [show ⇑negCosPartialHomeomorph = fun δ : ℝ => -Real.cos δ from rfl, h]
  exact Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2

namespace ConvexTable

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- The billiard lift in the coordinates `(s, y)`, `y = −cos δ`: the conjugate of the lift on the
open strip (`TauCeti.ConvexTable.billiardLiftPartialDiffeomorph`, for an admissible smoothness
`n`) by `(s, δ) ↦ (s, −cos δ)`. -/
def billiardLiftNegCos {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  openStripFiberConj negCosPartialHomeomorph
    (T.billiardLiftPartialDiffeomorph hn).toOpenPartialHomeomorph

/-- In the coordinates `(s, y)` the billiard lift is `(s, y) ↦ (s₁, −cos δ₁)` with
`(s₁, δ₁) = F(s, arccos(−y))`. -/
theorem billiardLiftNegCos_apply {n : WithTop ℕ∞} (hn : n + 1 ≤ k) (p : ℝ × ℝ) :
    T.billiardLiftNegCos hn p =
      ((T.billiardLift (p.1, Real.arccos (-p.2))).1,
        -Real.cos (T.billiardLift (p.1, Real.arccos (-p.2))).2) := by
  rw [billiardLiftNegCos, openStripFiberConj_apply,
    PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, coe_billiardLiftPartialDiffeomorph]
  rfl

/-- **The billiard lift is a twist lift in the coordinates `(s, y)`.** For every convex table the
billiard lift read in the coordinates `(s, y)`, `y = −cos δ`, is a positive twist lift with period
`ℓ` of the open strip `ℝ × (−1, 1)`. -/
theorem isOpenStripTwistLift_billiardLiftNegCos {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    IsOpenStripTwistLift ℓ (Ioo (-1) 1) (T.billiardLiftNegCos hn) :=
  (T.isOpenStripTwistLift_billiardLiftPartialDiffeomorph hn).openStripFiberConj
    (φ := negCosPartialHomeomorph) fun _ ha _ hb hab =>
      neg_lt_neg (Real.cos_lt_cos_of_nonneg_of_le_pi ha.1.le hb.2.le hab)

/-- **The billiard map is a monotone twist map in the coordinates `(s, y)`.** For a convex table of
class `C^k`, `k ≥ 2`, the billiard lift read in the coordinates `(s, y)`, `y = −cos δ`, is a
monotone twist map with period `ℓ` of the open strip `ℝ × (−1, 1)`: a `C¹` diffeomorphism of the
strip, a positive twist lift preserving both ends, with `∂s₁/∂y > 0` everywhere
(Katok–Hasselblatt, Section 9.2). -/
theorem isMonotoneTwistMap_billiardLiftNegCos (hk : 2 ≤ k) {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    IsMonotoneTwistMap ℓ (Ioo (-1) 1) (T.billiardLiftNegCos hn) :=
  (T.isMonotoneTwistMap_billiardLiftPartialDiffeomorph hk hn).openStripFiberConj
    (φ := negCosPartialHomeomorph) (Real.contDiff_cos.neg.contDiffOn)
    fun _ hδ => deriv_negCosPartialHomeomorph_pos hδ

end ConvexTable

end TauCeti
