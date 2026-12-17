/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpOrder
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Minimal

/-!
# The projection formula for box constraints in `L²`

For `a ≤ b` in the real Hilbert space `L²(μ)`, the box `{u | a ≤ u ≤ b}` is the admissible set of
a control problem with pointwise bounds on the control. The first-order optimality condition of
such a problem with control cost `(α / 2) ‖u‖²`, `α > 0`, is a variational inequality
`0 ≤ ⟪α • ū + w, u - ū⟫` for all `u` of the box, where `α • ū + w` is the gradient of the reduced
cost at `ū`. This file solves it: the solution is the clamp of `-w / α` to the box,

`ū = b ⊓ (a ⊔ (-α⁻¹) • w)`,

which is `min (b x) (max (a x) (-w x / α))` at almost every point `x`.

The clamp `b ⊓ (a ⊔ z)` of any `z` to the box satisfies the variational inequality
`⟪z - b ⊓ (a ⊔ z), u - b ⊓ (a ⊔ z)⟫ ≤ 0` of a nearest point, because the integrand is nonpositive
almost everywhere (`TauCeti.sub_min_max_mul_sub_min_max_nonpos`). Two solutions of this
variational inequality coincide (`TauCeti.norm_sub_le_norm_sub_of_inner_sub_le_zero`), and the
inequality with the gradient `α • ū + w` is the one with `z = (-α⁻¹) • w`, up to the factor `α`.

## Main results

* `MeasureTheory.L2.inner_sub_inf_sup_sub_inf_sup_nonpos`: the clamp of `z` to the box satisfies
  `⟪z - b ⊓ (a ⊔ z), u - b ⊓ (a ⊔ z)⟫ ≤ 0` for every `u` of the box.
* `MeasureTheory.L2.eq_inf_sup_iff`: a point `p` of the box is the clamp of `z` exactly when
  `⟪z - p, u - p⟫ ≤ 0` for every `u` of the box.
* `MeasureTheory.L2.variationalInequality_box_iff`: the projection formula.

## References

* M. Hinze, R. Pinnau, M. Ulbrich and S. Ulbrich, *Optimization with PDE Constraints*,
  Mathematical Modelling: Theory and Applications 23, Springer, 2009: Lemma 1.12, pp. 71–72.
-/

public section

open scoped InnerProductSpace

namespace MeasureTheory.L2

variable {X : Type*} {m : MeasurableSpace X} {μ : Measure X}

/-- The clamp `b ⊓ (a ⊔ z)` of `z` to a box of real `L²` satisfies the variational inequality of
a nearest point of the box: `⟪z - b ⊓ (a ⊔ z), u - b ⊓ (a ⊔ z)⟫ ≤ 0` for `a ≤ u ≤ b`. -/
theorem inner_sub_inf_sup_sub_inf_sup_nonpos {a b u : Lp ℝ 2 μ} (hau : a ≤ u) (hub : u ≤ b)
    (z : Lp ℝ 2 μ) : ⟪z - b ⊓ (a ⊔ z), u - b ⊓ (a ⊔ z)⟫_ℝ ≤ 0 := by
  rw [L2.inner_def]
  refine integral_nonpos_of_ae ?_
  filter_upwards [Lp.coeFn_sub z (b ⊓ (a ⊔ z)), Lp.coeFn_sub u (b ⊓ (a ⊔ z)),
    Lp.coeFn_inf b (a ⊔ z), Lp.coeFn_sup a z, (Lp.coeFn_le a u).mpr hau,
    (Lp.coeFn_le u b).mpr hub] with x hz hu hinf hsup hau hub
  rw [hz, hu, Pi.sub_apply, Pi.sub_apply, hinf, Pi.inf_apply, hsup, Pi.sup_apply,
    Real.inner_apply, Pi.zero_apply]
  exact TauCeti.sub_min_max_mul_sub_min_max_nonpos hau hub (z x)

/-- A point `p` of a box of real `L²` is the clamp `b ⊓ (a ⊔ z)` of `z` to the box exactly when
it satisfies the variational inequality `⟪z - p, u - p⟫ ≤ 0` for every `u` of the box. -/
theorem eq_inf_sup_iff {a b p : Lp ℝ 2 μ} (hap : a ≤ p) (hpb : p ≤ b) (z : Lp ℝ 2 μ) :
    p = b ⊓ (a ⊔ z) ↔ ∀ u, a ≤ u → u ≤ b → ⟪z - p, u - p⟫_ℝ ≤ 0 := by
  refine ⟨fun h u hau hub ↦ h ▸ inner_sub_inf_sup_sub_inf_sup_nonpos hau hub z, fun h ↦ ?_⟩
  -- The clamp lies in the box, so it is an admissible test point for `p`, and conversely.
  have hle := TauCeti.norm_sub_le_norm_sub_of_inner_sub_le_zero
    (h _ (le_inf (hap.trans hpb) le_sup_left) inf_le_left)
    (inner_sub_inf_sup_sub_inf_sup_nonpos hap hpb z)
  rw [sub_self, norm_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- **The projection formula for box constraints** (Hinze, Pinnau, Ulbrich and Ulbrich,
Lemma 1.12). For `a ≤ b` in real `L²` and `α > 0`, a point `ub` of the box `a ≤ ub ≤ b` satisfies
the variational inequality `0 ≤ ⟪α • ub + w, u - ub⟫` for every `u` of the box if and only if it
is the clamp `b ⊓ (a ⊔ (-α⁻¹) • w)` of `(-α⁻¹) • w` to the box. -/
theorem variationalInequality_box_iff {a b : Lp ℝ 2 μ} (hab : a ≤ b) {α : ℝ} (hα : 0 < α)
    (ub w : Lp ℝ 2 μ) :
    ((a ≤ ub ∧ ub ≤ b) ∧ ∀ u, a ≤ u → u ≤ b → 0 ≤ ⟪α • ub + w, u - ub⟫_ℝ) ↔
      ub = b ⊓ (a ⊔ (-α⁻¹) • w) := by
  -- The gradient `α • ub + w` is `-α` times the residual `(-α⁻¹) • w - ub` of the clamp.
  have hgrad : α • ub + w = (-α) • ((-α⁻¹) • w - ub) := by
    rw [smul_sub, smul_smul, neg_mul_neg, mul_inv_cancel₀ hα.ne', one_smul, neg_smul]
    abel
  have hvi (u : Lp ℝ 2 μ) :
      0 ≤ ⟪α • ub + w, u - ub⟫_ℝ ↔ ⟪(-α⁻¹) • w - ub, u - ub⟫_ℝ ≤ 0 := by
    rw [hgrad, real_inner_smul_left, neg_mul_comm, mul_nonneg_iff_of_pos_left hα, neg_nonneg]
  refine ⟨fun ⟨⟨hau, hub⟩, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact (eq_inf_sup_iff hau hub _).mpr fun u hu hu' ↦ (hvi u).mp (h u hu hu')
  · have hmem : a ≤ ub ∧ ub ≤ b := h ▸ ⟨le_inf hab le_sup_left, inf_le_left⟩
    exact ⟨hmem, fun u hu hu' ↦ (hvi u).mpr ((eq_inf_sup_iff hmem.1 hmem.2 _).mp h u hu hu')⟩

end MeasureTheory.L2
