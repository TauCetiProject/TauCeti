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

The potential is zero near the origin and `c / ‖x‖` outside a ball. On a complete space,
its negative gradient is a smooth electric field with zero vorticity, including in
the transition region.
On a proper space, both the potential and the field have temperate growth, and changing
the cutoff changes each by a compactly supported function.
`TauCeti.Geometry.Variational.Maxwell.Flux` computes the flux and total divergence
of this field in dimension three.
-/

public section

noncomputable section

open Filter Topology Metric InnerProductSpace
open scoped ContDiff Gradient

namespace TauCeti.Maxwell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b a : ContDiffBump (0 : E)) (c : ℝ)

/-- A scalar potential with Coulomb coefficient `c` and a smooth interior cutoff. -/
def referencePotential (x : E) : ℝ := (1 - b x) * (c / ‖x‖)

theorem referencePotential_apply (x : E) : referencePotential b c x = (1 - b x) * (c / ‖x‖) :=
  (rfl)

@[simp]
theorem referencePotential_zero : referencePotential b 0 = 0 := by
  funext x
  simp [referencePotential_apply]

theorem referencePotential_eq_zero_of_norm_le {x : E} (hx : ‖x‖ ≤ b.rIn) :
    referencePotential b c x = 0 := by
  rw [referencePotential, b.one_of_mem_closedBall (by simpa using hx), sub_self, zero_mul]

theorem referencePotential_eq_of_le_norm {x : E} (hx : b.rOut ≤ ‖x‖) :
    referencePotential b c x = c / ‖x‖ := by
  rw [referencePotential, b.zero_of_le_dist (by simpa using hx), sub_zero, one_mul]

/-- At fixed `c`, the difference between two cutoff potentials has compact support. -/
theorem hasCompactSupport_referencePotential_sub [ProperSpace E] :
    HasCompactSupport (referencePotential b c - referencePotential a c) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (max b.rOut a.rOut))
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  by_contra! h
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp h
  exact hx (sub_eq_zero.mpr ((referencePotential_eq_of_le_norm b c h₁.le).trans
    (referencePotential_eq_of_le_norm a c h₂.le).symm))

theorem contDiff_referencePotential : ContDiff ℝ ∞ (referencePotential b c) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : E) b.rIn_pos] with y hy
    exact referencePotential_eq_zero_of_norm_le b c (by simpa using (mem_ball.mp hy).le)
  · exact (contDiffAt_const.sub b.contDiffAt).mul
      (contDiffAt_const.div (contDiffAt_norm ℝ hx) (norm_ne_zero_iff.mpr hx))

/-- The reference potential and all its derivatives have at most polynomial growth. -/
theorem hasTemperateGrowth_referencePotential [ProperSpace E] :
    Function.HasTemperateGrowth (referencePotential b c) := by
  refine .of_norm_iteratedFDeriv_le (contDiff_referencePotential b c) fun k ↦ ?_
  have hs : ContDiffOn ℝ k (fun x : E ↦ c / ‖x‖) {0}ᶜ := fun x hx ↦
    (contDiffAt_const.div (contDiffAt_norm ℝ hx) (norm_ne_zero_iff.mpr hx)).contDiffWithinAt
  have hh (t : ℝ) (ht : 0 < t) (x : E) (_ : x ≠ 0) :
      c / ‖t • x‖ = t ^ (-1 : ℤ) • (c / ‖x‖) := by
    rw [norm_smul_of_nonneg ht.le, zpow_neg_one, smul_eq_mul, div_mul_eq_div_div_swap,
      div_eq_inv_mul (c / ‖x‖) t]
  exact exists_norm_iteratedFDeriv_le_of_eq_of_smul_eq (by decide : (-1 : ℤ) ≤ 0)
    ((contDiff_referencePotential b c).of_le (by simp)) hs hh
    (R := b.rOut) (fun _ h ↦ referencePotential_eq_of_le_norm b c h.le) k le_rfl

section

variable [CompleteSpace E]

/-- The reference electric field is the negative gradient of `referencePotential b c`. It equals
`(c / ‖x‖³) • x` outside the cutoff. -/
def referenceField : E → E := ∇ (-referencePotential b c)

theorem referenceField_eq_gradient : referenceField b c = ∇ (-referencePotential b c) := (rfl)

theorem referenceField_apply (x : E) : referenceField b c x = -∇ (referencePotential b c) x := by
  rw [referenceField_eq_gradient, gradient_neg]

@[simp]
theorem referenceField_zero : referenceField b 0 = 0 := by
  funext x
  simp [referenceField_apply, gradient]

/-- Changing the cutoff changes the electric field by a gradient. -/
theorem referenceField_sub_eq_gradient :
    referenceField b c - referenceField a c =
      ∇ (referencePotential a c - referencePotential b c) := by
  funext x
  rw [Pi.sub_apply, referenceField_apply, referenceField_apply,
    gradient_sub ((contDiff_referencePotential a c).differentiable (by simp) x)
      ((contDiff_referencePotential b c).differentiable (by simp) x)]
  abel

theorem contDiff_referenceField : ContDiff ℝ ∞ (referenceField b c) :=
  (contDiff_referencePotential b c).neg.gradient_right le_rfl

/-- The antisymmetric part of the first derivative vanishes even in the cutoff region. -/
@[simp]
theorem vorticity_referenceField (x : E) : vorticity (referenceField b c) x = 0 :=
  vorticity_gradient (((contDiff_referencePotential b c).neg.of_le (by simp)).contDiffAt)

/-- Beyond the outer radius the electric field has the Coulomb form. -/
theorem referenceField_eq_of_lt_norm {x : E} (hx : b.rOut < ‖x‖) :
    referenceField b c x = (c / ‖x‖ ^ 3) • x := by
  have h : referencePotential b c =ᶠ[𝓝 x] (fun y ↦ c * ‖y‖ ^ (-1 : ℝ)) := by
    filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds hx)] with y hy
    rw [referencePotential_eq_of_le_norm b c (le_of_lt hy), Real.rpow_neg_one, div_eq_mul_inv]
  rw [referenceField_apply, h.gradient_eq, gradient_const_mul, gradient_norm_rpow]
  norm_num [Real.rpow_neg (norm_nonneg x), div_eq_mul_inv, smul_smul]

end

/-- At fixed `c`, the difference between two reference electric fields has compact support. -/
theorem hasCompactSupport_referenceField_sub [ProperSpace E] :
    HasCompactSupport (referenceField b c - referenceField a c) := by
  rw [referenceField_sub_eq_gradient]
  exact (hasCompactSupport_referencePotential_sub a b c).gradient

/-- The reference electric field and all its derivatives have at most polynomial growth. -/
theorem hasTemperateGrowth_referenceField [ProperSpace E] :
    Function.HasTemperateGrowth (referenceField b c) := by
  rw [referenceField_eq_gradient, gradient_eq_toDual_symm_comp_fderiv]
  exact (toDual ℝ E).symm.toContinuousLinearEquiv.hasTemperateGrowth.comp
    (hasTemperateGrowth_referencePotential b c).neg.fderiv

end TauCeti.Maxwell
