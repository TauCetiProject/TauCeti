/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Distribution.TemperateGrowth
public import TauCeti.Analysis.PDE.Incompressible.Vorticity.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
# Smooth Coulomb reference data

The potential is zero near the origin and `c / ‖x‖` outside a ball. Taking the negative
gradient through the transition region as well gives a globally curl-free electric
field. The potential and field have temperate growth, so both can be used as multipliers
on Schwartz space. The inverse-square and regularity calculations are independent of
dimension. The flux and source calculations use dimension three.
-/

public section

noncomputable section

open Filter Topology Metric InnerProductSpace
open scoped ContDiff Gradient

namespace TauCeti.Maxwell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b a : ContDiffBump (0 : E)) (c : ℝ)

/-- A scalar potential with Coulomb coefficient `c` and a smooth interior cutoff. -/
def potential (x : E) : ℝ := (1 - b x) * (c / ‖x‖)

theorem potential_apply (x : E) : potential b c x = (1 - b x) * (c / ‖x‖) :=
  (rfl)

@[simp]
theorem potential_zero : potential b 0 = 0 := by
  funext x
  simp [potential_apply]

theorem potential_eq_zero_of_norm_le {x : E} (hx : ‖x‖ ≤ b.rIn) :
    potential b c x = 0 := by
  rw [potential, b.one_of_mem_closedBall (by simpa using hx), sub_self, zero_mul]

theorem potential_eq_of_le_norm {x : E} (hx : b.rOut ≤ ‖x‖) :
    potential b c x = c / ‖x‖ := by
  rw [potential, b.zero_of_le_dist (by simpa using hx), sub_zero, one_mul]

theorem hasCompactSupport_potential_sub [ProperSpace E] :
    HasCompactSupport (potential b c - potential a c) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (max b.rOut a.rOut))
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  by_contra! h
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp h
  exact hx (sub_eq_zero.mpr ((potential_eq_of_le_norm b c h₁.le).trans
    (potential_eq_of_le_norm a c h₂.le).symm))

theorem contDiff_potential : ContDiff ℝ ∞ (potential b c) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : E) b.rIn_pos] with y hy
    exact potential_eq_zero_of_norm_le b c (by simpa using (mem_ball.mp hy).le)
  · exact (contDiffAt_const.sub b.contDiffAt).mul
      (contDiffAt_const.div (contDiffAt_norm ℝ hx) (norm_ne_zero_iff.mpr hx))

theorem hasTemperateGrowth_potential [ProperSpace E] :
    Function.HasTemperateGrowth (potential b c) := by
  refine .of_norm_iteratedFDeriv_le (contDiff_potential b c) fun k ↦ ?_
  have hs : ContDiffOn ℝ k (fun x : E ↦ c / ‖x‖) {0}ᶜ := fun x hx ↦
    (contDiffAt_const.div (contDiffAt_norm ℝ hx) (norm_ne_zero_iff.mpr hx)).contDiffWithinAt
  have hh (t : ℝ) (ht : 0 < t) (x : E) (_ : x ≠ 0) :
      c / ‖t • x‖ = t ^ (-1 : ℤ) • (c / ‖x‖) := by
    rw [norm_smul_of_nonneg ht.le, zpow_neg_one, smul_eq_mul, div_mul_eq_div_div_swap,
      div_eq_inv_mul (c / ‖x‖) t]
  exact exists_norm_iteratedFDeriv_le_of_eq_of_smul_eq (by decide : (-1 : ℤ) ≤ 0)
    ((contDiff_potential b c).of_le (by simp)) hs hh
    (R := b.rOut) (fun _ h ↦ potential_eq_of_le_norm b c h.le) k le_rfl

section

variable [CompleteSpace E]

/-- The reference electric field is the negative gradient of `potential b c`. It equals
`(c / ‖x‖³) • x` outside the cutoff. -/
def electricField : E → E := ∇ (-potential b c)

theorem electricField_eq_gradient : electricField b c = ∇ (-potential b c) := (rfl)

theorem electricField_apply (x : E) : electricField b c x = -∇ (potential b c) x := by
  rw [electricField_eq_gradient, gradient_neg]

@[simp]
theorem electricField_zero : electricField b 0 = 0 := by
  funext x
  simp [electricField_apply, gradient]

/-- Changing the cutoff changes the electric field by a gradient. -/
theorem electricField_sub_eq_gradient :
    electricField b c - electricField a c = ∇ (potential a c - potential b c) := by
  funext x
  rw [Pi.sub_apply, electricField_apply, electricField_apply,
    gradient_sub ((contDiff_potential a c).differentiable (by simp) x)
      ((contDiff_potential b c).differentiable (by simp) x)]
  abel

theorem contDiff_electricField : ContDiff ℝ ∞ (electricField b c) :=
  (contDiff_potential b c).neg.gradient_right le_rfl

/-- The antisymmetric part of the first derivative vanishes even in the cutoff region. -/
@[simp]
theorem vorticity_electricField (x : E) : vorticity (electricField b c) x = 0 :=
  vorticity_gradient (((contDiff_potential b c).neg.of_le (by simp)).contDiffAt)

/-- Beyond the outer radius the electric field has the Coulomb form. -/
theorem electricField_eq_of_lt_norm {x : E} (hx : b.rOut < ‖x‖) :
    electricField b c x = (c / ‖x‖ ^ 3) • x := by
  have h : potential b c =ᶠ[𝓝 x] (fun y ↦ c * ‖y‖ ^ (-1 : ℝ)) := by
    filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds hx)] with y hy
    rw [potential_eq_of_le_norm b c (le_of_lt hy), Real.rpow_neg_one, div_eq_mul_inv]
  rw [electricField_apply, h.gradient_eq, gradient_const_mul, gradient_norm_rpow]
  norm_num [Real.rpow_neg (norm_nonneg x), div_eq_mul_inv, smul_smul]

end

theorem hasCompactSupport_electricField_sub [ProperSpace E] :
    HasCompactSupport (electricField b c - electricField a c) := by
  rw [electricField_sub_eq_gradient]
  exact (hasCompactSupport_potential_sub a b c).gradient

theorem hasTemperateGrowth_electricField [ProperSpace E] :
    Function.HasTemperateGrowth (electricField b c) := by
  rw [electricField_eq_gradient, gradient_eq_toDual_symm_comp_fderiv]
  exact (toDual ℝ E).symm.toContinuousLinearEquiv.hasTemperateGrowth.comp
    (hasTemperateGrowth_potential b c).neg.fderiv

end TauCeti.Maxwell
