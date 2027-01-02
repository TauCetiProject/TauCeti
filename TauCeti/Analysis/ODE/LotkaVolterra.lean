/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Contour.Winding.Return
import TauCeti.Analysis.Convex.Function.Along
import TauCeti.Analysis.ODE.APrioriBound
import TauCeti.Analysis.ODE.ExistUnique
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.Analysis.SpecialFunctions.Log.SubMulLog

/-!
# The Lotka–Volterra predator–prey system

In the Lotka–Volterra model a population of prey `x` grows at rate `α` and is eaten at rate
`β y` by a population of predators `y`, which die at rate `γ` and grow at rate `δ x` by eating:

  `x' = x (α - β y)`,  `y' = y (δ x - γ)`.

This file states the model as the vector field `TauCeti.lotkaVolterraField α β γ δ` on `ℝ × ℝ`,
whose solutions (in the sense of Mathlib's `IsIntegralCurveOn`, with one-sided derivatives at the
ends of the set of times that belong to it) enter every statement as hypotheses, and proves:

* along a solution on any interval of times the coordinates are `x(t) = exp (∫ (α - β y)) x(t₀)`
  and `y(t) = exp (∫ (δ x - γ)) y(t₀)`, so a solution that starts in the open quadrant stays
  there, and the function `δ x - γ log x + β y - α log y` is constant along it;
* for positive parameters this first integral has its strict minimum on the open quadrant at the
  equilibrium `(γ / δ, α / β)`, and its sublevel sets in the open quadrant are compact;
* consequently, for positive parameters, from every point of the open quadrant there is exactly
  one solution defined for all times. It is periodic: off the equilibrium, the angular speed is
  bounded below by a positive constant and strict convexity makes the initial ray meet the
  energy level only once;
* Volterra's principle: if a solution whose coordinates are both nonzero at time `0` returns to its
  starting point at a time `T ≠ 0`, the averages of `x` and `y` over `[0, T]` are the equilibrium
  values `γ / δ` and `α / β`.

The coordinate and conservation formulas hold for all real parameters (Volterra's principle needs
`β ≠ 0` and `δ ≠ 0`), and on every order-connected set of times, such as `[0, ∞)`, `[0, T)` or
`(-T, 0]`; this is what lets the a priori bound `ContDiff.exists_isIntegralCurve_of_isCompact`
produce the global solutions.

## Main definitions

* `TauCeti.lotkaVolterraField α β γ δ`: the field `(x, y) ↦ (x (α - β y), y (δ x - γ))`.
* `TauCeti.lotkaVolterraIntegral α β γ δ`: the function `(x, y) ↦ δ x - γ log x + β y - α log y`.

## Main results

* `TauCeti.lotkaVolterra_fst_eq_exp`, `TauCeti.lotkaVolterra_snd_eq_exp`: the explicit forms of
  the two coordinates, with the positivity statements `TauCeti.lotkaVolterra_fst_pos` and
  `TauCeti.lotkaVolterra_snd_pos`.
* `TauCeti.lotkaVolterraIntegral_eq`: the first integral is constant along every solution whose
  coordinates do not vanish at one time.
* `TauCeti.fderiv_lotkaVolterraIntegral_lotkaVolterraField`: the derivative of the first integral
  along the field vanishes wherever both coordinates are nonzero.
* `TauCeti.lotkaVolterraIntegral_div_div_le`: the minimum of the first integral at the equilibrium,
  strict away from it (`TauCeti.lotkaVolterraIntegral_div_div_lt`).
* `TauCeti.isCompact_setOf_lotkaVolterraIntegral_le`: the sublevel sets of the first integral in
  the open quadrant are compact.
* `TauCeti.existsUnique_isIntegralCurve_lotkaVolterraField`: global existence and uniqueness from
  every point of the open quadrant.
* `TauCeti.strictConvexOn_lotkaVolterraIntegral`: strict convexity on the open quadrant.
* `TauCeti.exists_periodic_lotkaVolterra`: periodicity of every positive global solution.
* `TauCeti.integral_lotkaVolterra_of_eq`: Volterra's principle.

## References

* G. Teschl, *Ordinary differential equations and dynamical systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, Section 7.1 and Problem 7.2.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- The Lotka–Volterra predator–prey field for prey `x = z.1` and predators `y = z.2`:
`(x, y) ↦ (x (α - β y), y (δ x - γ))`. The prey grow at rate `α` and are eaten at rate `β y`; the
predators die at rate `γ` and grow at rate `δ x`. -/
def lotkaVolterraField (α β γ δ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (α - β * z.2), z.2 * (δ * z.1 - γ))

@[simp]
theorem lotkaVolterraField_fst (α β γ δ : ℝ) (z : ℝ × ℝ) :
    (lotkaVolterraField α β γ δ z).1 = z.1 * (α - β * z.2) := (rfl)

@[simp]
theorem lotkaVolterraField_snd (α β γ δ : ℝ) (z : ℝ × ℝ) :
    (lotkaVolterraField α β γ δ z).2 = z.2 * (δ * z.1 - γ) := (rfl)

/-- The first integral `δ x - γ log x + β y - α log y` of the Lotka–Volterra predator–prey system,
for prey `x = z.1` and predators `y = z.2`. It is constant along the solutions in the open quadrant
(`TauCeti.lotkaVolterraIntegral_eq`). Off the open quadrant it uses Mathlib's junk value
`Real.log 0 = 0` and `Real.log x = Real.log |x|`. -/
noncomputable def lotkaVolterraIntegral (α β γ δ : ℝ) (z : ℝ × ℝ) : ℝ :=
  δ * z.1 - γ * Real.log z.1 + β * z.2 - α * Real.log z.2

theorem lotkaVolterraIntegral_def (α β γ δ : ℝ) (z : ℝ × ℝ) :
    lotkaVolterraIntegral α β γ δ z = δ * z.1 - γ * Real.log z.1 + β * z.2 - α * Real.log z.2 :=
  (rfl)

variable {α β γ δ : ℝ}

/-- The Lotka–Volterra field vanishes at the equilibrium `(γ / δ, α / β)`. -/
theorem lotkaVolterraField_div_div (hβ : β ≠ 0) (hδ : δ ≠ 0) :
    lotkaVolterraField α β γ δ (γ / δ, α / β) = 0 := by
  have e1 : β * (α / β) = α := by field_simp
  have e2 : δ * (γ / δ) = γ := by field_simp
  simp only [lotkaVolterraField, e1, e2, sub_self, mul_zero, Prod.mk_zero_zero]

/-- The Lotka–Volterra field is a polynomial map, hence smooth. -/
theorem contDiff_lotkaVolterraField {n : WithTop ℕ∞} :
    ContDiff ℝ n (lotkaVolterraField α β γ δ) :=
  (contDiff_fst.mul (contDiff_const.sub (contDiff_const.mul contDiff_snd))).prodMk
    (contDiff_snd.mul ((contDiff_const.mul contDiff_fst).sub contDiff_const))

variable {z : ℝ → ℝ × ℝ} {s : Set ℝ} {t t₀ : ℝ}

/-- The prey coordinate of a solution solves `x' = x (α - β y)`. -/
private theorem hasDerivWithinAt_lotkaVolterra_fst
    (hz : IsIntegralCurveOn z (fun _ ↦ lotkaVolterraField α β γ δ) s) (ht : t ∈ s) :
    HasDerivWithinAt (fun u ↦ (z u).1) ((z t).1 * (α - β * (z t).2)) s t :=
  (hasFDerivAt_fst.comp_hasDerivWithinAt t (hz t ht)).congr_deriv (by simp)

/-- The predator coordinate of a solution solves `y' = y (δ x - γ)`. -/
private theorem hasDerivWithinAt_lotkaVolterra_snd
    (hz : IsIntegralCurveOn z (fun _ ↦ lotkaVolterraField α β γ δ) s) (ht : t ∈ s) :
    HasDerivWithinAt (fun u ↦ (z u).2) ((z t).2 * (δ * (z t).1 - γ)) s t :=
  (hasFDerivAt_snd.comp_hasDerivWithinAt t (hz t ht)).congr_deriv (by simp)

/-- Along a solution of the Lotka–Volterra system on an order-connected set of times `s`, the prey
coordinate is `x t = exp (∫_{t₀}^t (α - β y)) x t₀` for all `t₀, t ∈ s`. -/
theorem lotkaVolterra_fst_eq_exp (hs : s.OrdConnected)
    (hz : IsIntegralCurveOn z (fun _ ↦ lotkaVolterraField α β γ δ) s) (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) :
    (z t).1 = Real.exp (∫ u in t₀..t, (α - β * (z u).2)) * (z t₀).1 := by
  have h := eq_exp_integral_smul_of_hasDerivWithinAt_smul hs (g := fun u ↦ α - β * (z u).2)
    (continuousOn_const.sub (continuousOn_const.mul
      (continuous_snd.comp_continuousOn hz.continuousOn)))
    (fun u hu ↦ (hasDerivWithinAt_lotkaVolterra_fst hz hu).congr_deriv
      (by simp only [smul_eq_mul]; ring)) ht₀ ht
  rwa [smul_eq_mul] at h

/-- Along a solution of the Lotka–Volterra system on an order-connected set of times `s`, the
predator coordinate is `y t = exp (∫_{t₀}^t (δ x - γ)) y t₀` for all `t₀, t ∈ s`. -/
theorem lotkaVolterra_snd_eq_exp (hs : s.OrdConnected)
    (hz : IsIntegralCurveOn z (fun _ ↦ lotkaVolterraField α β γ δ) s) (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) :
    (z t).2 = Real.exp (∫ u in t₀..t, (δ * (z u).1 - γ)) * (z t₀).2 := by
  have h := eq_exp_integral_smul_of_hasDerivWithinAt_smul hs (g := fun u ↦ δ * (z u).1 - γ)
    ((continuousOn_const.mul (continuous_fst.comp_continuousOn hz.continuousOn)).sub
      continuousOn_const)
    (fun u hu ↦ (hasDerivWithinAt_lotkaVolterra_snd hz hu).congr_deriv
      (by simp only [smul_eq_mul]; ring)) ht₀ ht
  rwa [smul_eq_mul] at h

/-- Along a solution of the Lotka–Volterra system on an order-connected set of times, the prey
coordinate stays positive if it is positive at one time. -/
theorem lotkaVolterra_fst_pos (hs : s.OrdConnected)
    (hz : IsIntegralCurveOn z (fun _ ↦ lotkaVolterraField α β γ δ) s) (ht₀ : t₀ ∈ s)
    (h : 0 < (z t₀).1) (ht : t ∈ s) : 0 < (z t).1 := by
  rw [lotkaVolterra_fst_eq_exp hs hz ht₀ ht]
  positivity

/-- Along a solution of the Lotka–Volterra system on an order-connected set of times, the predator
coordinate stays positive if it is positive at one time. -/
theorem lotkaVolterra_snd_pos (hs : s.OrdConnected)
    (hz : IsIntegralCurveOn z (fun _ ↦ lotkaVolterraField α β γ δ) s) (ht₀ : t₀ ∈ s)
    (h : 0 < (z t₀).2) (ht : t ∈ s) : 0 < (z t).2 := by
  rw [lotkaVolterra_snd_eq_exp hs hz ht₀ ht]
  positivity

/-- Along a solution of the Lotka–Volterra system on an order-connected set of times, the prey
coordinate never vanishes if it is nonzero at one time. -/
theorem lotkaVolterra_fst_ne_zero (hs : s.OrdConnected)
    (hz : IsIntegralCurveOn z (fun _ ↦ lotkaVolterraField α β γ δ) s) (ht₀ : t₀ ∈ s)
    (h : (z t₀).1 ≠ 0) (ht : t ∈ s) : (z t).1 ≠ 0 := by
  rw [lotkaVolterra_fst_eq_exp hs hz ht₀ ht]
  exact mul_ne_zero (Real.exp_pos _).ne' h

/-- Along a solution of the Lotka–Volterra system on an order-connected set of times, the predator
coordinate never vanishes if it is nonzero at one time. -/
theorem lotkaVolterra_snd_ne_zero (hs : s.OrdConnected)
    (hz : IsIntegralCurveOn z (fun _ ↦ lotkaVolterraField α β γ δ) s) (ht₀ : t₀ ∈ s)
    (h : (z t₀).2 ≠ 0) (ht : t ∈ s) : (z t).2 ≠ 0 := by
  rw [lotkaVolterra_snd_eq_exp hs hz ht₀ ht]
  exact mul_ne_zero (Real.exp_pos _).ne' h

/-- The first integral `δ x - γ log x + β y - α log y` of the Lotka–Volterra system is
differentiable at every point whose two coordinates are nonzero. -/
theorem differentiableAt_lotkaVolterraIntegral {z : ℝ × ℝ} (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) :
    DifferentiableAt ℝ (lotkaVolterraIntegral α β γ δ) z := by
  rw [show lotkaVolterraIntegral α β γ δ = fun z ↦
    δ * z.1 - γ * Real.log z.1 + β * z.2 - α * Real.log z.2 from
    funext (lotkaVolterraIntegral_def α β γ δ)]
  fun_prop (disch := assumption)

/-- **The first integral is constant along the field.** At every point whose two coordinates are
nonzero, the derivative of the first integral `δ x - γ log x + β y - α log y` of the
Lotka–Volterra system along the Lotka–Volterra field vanishes. -/
theorem fderiv_lotkaVolterraIntegral_lotkaVolterraField {z : ℝ × ℝ} (h1 : z.1 ≠ 0)
    (h2 : z.2 ≠ 0) :
    fderiv ℝ (lotkaVolterraIntegral α β γ δ) z (lotkaVolterraField α β γ δ z) = 0 := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  rw [show lotkaVolterraIntegral α β γ δ = fun z ↦
    δ * z.1 - γ * Real.log z.1 + β * z.2 - α * Real.log z.2 from
    funext (lotkaVolterraIntegral_def α β γ δ)]
  rw [((((hx.const_mul δ).fun_sub ((hx.log h1).const_mul γ)).fun_add (hy.const_mul β)).fun_sub
    ((hy.log h2).const_mul α)).fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
    ContinuousLinearMap.coe_snd', lotkaVolterraField_fst, lotkaVolterraField_snd]
  field_simp
  ring

/-- **The first integral of the Lotka–Volterra system.** Along a solution on an order-connected set
of times `s` whose two coordinates are nonzero at a time `t₀ ∈ s` (for instance a solution that
starts in the open quadrant), the function `δ x - γ log x + β y - α log y` takes the same value at
every `t ∈ s` as at `t₀`. This holds for all real parameters. -/
theorem lotkaVolterraIntegral_eq (hs : s.OrdConnected)
    (hz : IsIntegralCurveOn z (fun _ ↦ lotkaVolterraField α β γ δ) s) (ht₀ : t₀ ∈ s)
    (h1 : (z t₀).1 ≠ 0) (h2 : (z t₀).2 ≠ 0) (ht : t ∈ s) :
    lotkaVolterraIntegral α β γ δ (z t) = lotkaVolterraIntegral α β γ δ (z t₀) := by
  refine hs.isPreconnected.eq_of_hasDerivWithinAt_zero
    (f := fun u ↦ lotkaVolterraIntegral α β γ δ (z u)) (fun u hu ↦ ?_) ht ht₀
  have hx := lotkaVolterra_fst_ne_zero hs hz ht₀ h1 hu
  have hy := lotkaVolterra_snd_ne_zero hs hz ht₀ h2 hu
  exact ((differentiableAt_lotkaVolterraIntegral hx hy).hasFDerivAt.comp_hasDerivWithinAt u
    (hz u hu)).congr_deriv (fderiv_lotkaVolterraIntegral_lotkaVolterraField hx hy)

/-- For `β, δ ≠ 0` the first integral splits as `δ (x - (γ / δ) log x) + β (y - (α / β) log y)`,
a sum of two functions of the form `u ↦ u - ρ log u`. -/
private theorem lotkaVolterraIntegral_split (hβ : β ≠ 0) (hδ : δ ≠ 0) (z : ℝ × ℝ) :
    lotkaVolterraIntegral α β γ δ z =
      δ * (z.1 - γ / δ * Real.log z.1) + β * (z.2 - α / β * Real.log z.2) := by
  rw [lotkaVolterraIntegral_def]
  field_simp
  ring

/-- **The minimum of the first integral.** For `α, γ ≥ 0` and `β, δ > 0`, the value of the first
integral `δ x - γ log x + β y - α log y` of the Lotka–Volterra system at the equilibrium
`(γ / δ, α / β)` is a lower bound for it on the open quadrant; when `α, γ > 0` the equilibrium lies
in the open quadrant, so this is the minimum there. -/
theorem lotkaVolterraIntegral_div_div_le (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    {z : ℝ × ℝ} (h1 : 0 < z.1) (h2 : 0 < z.2) :
    lotkaVolterraIntegral α β γ δ (γ / δ, α / β) ≤ lotkaVolterraIntegral α β γ δ z := by
  rw [lotkaVolterraIntegral_split hβ.ne' hδ.ne', lotkaVolterraIntegral_split hβ.ne' hδ.ne']
  have hx := Real.sub_mul_log_le_sub_mul_log (div_nonneg hγ hδ.le) h1
  have hy := Real.sub_mul_log_le_sub_mul_log (div_nonneg hα hβ.le) h2
  gcongr

/-- **The strict minimum of the first integral.** For `α, γ ≥ 0` and `β, δ > 0`, the first
integral `δ x - γ log x + β y - α log y` of the Lotka–Volterra system is strictly larger at every
point of the open quadrant other than the equilibrium `(γ / δ, α / β)` than at the equilibrium. -/
theorem lotkaVolterraIntegral_div_div_lt (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    {z : ℝ × ℝ} (h1 : 0 < z.1) (h2 : 0 < z.2) (hz : z ≠ (γ / δ, α / β)) :
    lotkaVolterraIntegral α β γ δ (γ / δ, α / β) < lotkaVolterraIntegral α β γ δ z := by
  rw [lotkaVolterraIntegral_split hβ.ne' hδ.ne', lotkaVolterraIntegral_split hβ.ne' hδ.ne']
  have hρ : 0 ≤ γ / δ := div_nonneg hγ hδ.le
  have hσ : 0 ≤ α / β := div_nonneg hα hβ.le
  -- Each term is at least its value at the equilibrium, and one of them strictly.
  have hx := mul_le_mul_of_nonneg_left (Real.sub_mul_log_le_sub_mul_log hρ h1) hδ.le
  have hy := mul_le_mul_of_nonneg_left (Real.sub_mul_log_le_sub_mul_log hσ h2) hβ.le
  by_cases h1' : z.1 = γ / δ
  · have h2' : z.2 ≠ α / β := fun h ↦ hz (Prod.ext h1' h)
    linarith [mul_lt_mul_of_pos_left (Real.sub_mul_log_lt_sub_mul_log hσ h2 h2') hβ]
  · linarith [mul_lt_mul_of_pos_left (Real.sub_mul_log_lt_sub_mul_log hρ h1 h1') hδ]

/-- **Compact sublevel sets.** For positive parameters, every sublevel set of the first integral
`δ x - γ log x + β y - α log y` of the Lotka–Volterra system in the open quadrant is compact. -/
theorem isCompact_setOf_lotkaVolterraIntegral_le (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) (c : ℝ) :
    IsCompact {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ lotkaVolterraIntegral α β γ δ z ≤ c} := by
  have hρ : 0 < γ / δ := div_pos hγ hδ
  have hσ : 0 < α / β := div_pos hα hβ
  -- Each of the two terms of `δ (x - (γ / δ) log x) + β (y - (α / β) log y)` is at least its
  -- minimum, so the sublevel set lies in a product of two compact sublevel sets of
  -- `u ↦ u - ρ log u`, on which the first integral is continuous.
  set box := {x : ℝ | 0 < x ∧
      x - γ / δ * Real.log x ≤ (c - β * (α / β - α / β * Real.log (α / β))) / δ} ×ˢ
    {y : ℝ | 0 < y ∧
      y - α / β * Real.log y ≤ (c - δ * (γ / δ - γ / δ * Real.log (γ / δ))) / β}
  have hset : {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ lotkaVolterraIntegral α β γ δ z ≤ c} =
      box ∩ lotkaVolterraIntegral α β γ δ ⁻¹' Iic c := by
    ext z
    refine ⟨fun ⟨h1, h2, hc⟩ ↦ ⟨⟨⟨h1, ?_⟩, ⟨h2, ?_⟩⟩, hc⟩,
      fun ⟨⟨h1, h2⟩, hc⟩ ↦ ⟨h1.1, h2.1, hc⟩⟩ <;>
    · rw [lotkaVolterraIntegral_split hβ.ne' hδ.ne'] at hc
      rw [le_div_iff₀ (by positivity), mul_comm]
      linarith [mul_le_mul_of_nonneg_left (Real.sub_mul_log_le_sub_mul_log hρ.le h1) hδ.le,
        mul_le_mul_of_nonneg_left (Real.sub_mul_log_le_sub_mul_log hσ.le h2) hβ.le]
  have hbox : IsCompact box := (Real.isCompact_setOf_sub_mul_log_le hρ _).prod
    (Real.isCompact_setOf_sub_mul_log_le hσ _)
  have hcont : ContinuousOn (fun z ↦ lotkaVolterraIntegral α β γ δ z) box := fun z hz ↦
    (differentiableAt_lotkaVolterraIntegral hz.1.1.ne' hz.2.1.ne').continuousAt.continuousWithinAt
  rw [hset]
  exact hbox.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hbox.isClosed isClosed_Iic)
    inter_subset_left

/-- **Global existence and uniqueness for the Lotka–Volterra system.** For positive parameters,
from every point of the open quadrant there is exactly one solution of the predator–prey system
defined for all times. -/
theorem existsUnique_isIntegralCurve_lotkaVolterraField (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) {z₀ : ℝ × ℝ} (h1 : 0 < z₀.1) (h2 : 0 < z₀.2) :
    ∃! z : ℝ → ℝ × ℝ, IsIntegralCurve z (fun _ ↦ lotkaVolterraField α β γ δ) ∧ z 0 = z₀ := by
  set K := {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧
    lotkaVolterraIntegral α β γ δ z ≤ lotkaVolterraIntegral α β γ δ z₀}
  -- Every solution through `z₀` on an interval of times containing `0` stays in the compact
  -- sublevel set `K` of the first integral, which is the a priori bound in both directions.
  have hmaps {s : Set ℝ} (hs : s.OrdConnected) (h0 : (0 : ℝ) ∈ s) (w : ℝ → ℝ × ℝ)
      (hw : IsIntegralCurveOn w (fun _ ↦ lotkaVolterraField α β γ δ) s) (hw0 : w 0 = z₀) :
      MapsTo w s K := by
    subst hw0
    exact fun t ht ↦ ⟨lotkaVolterra_fst_pos hs hw h0 h1 ht, lotkaVolterra_snd_pos hs hw h0 h2 ht,
      (lotkaVolterraIntegral_eq hs hw h0 h1.ne' h2.ne' ht).le⟩
  obtain ⟨w, hw0, hw⟩ :=
    (contDiff_lotkaVolterraField (n := 1)).exists_isIntegralCurve_of_isCompact
      (isCompact_setOf_lotkaVolterraIntegral_le hα hβ hγ hδ _)
      (fun _ hT ↦ hmaps ordConnected_Ico ⟨le_rfl, hT⟩)
      (fun _ hT ↦ hmaps ordConnected_Ioc ⟨hT, le_rfl⟩)
  refine ⟨w, ⟨hw, hw0⟩, fun w' hw' ↦ funext fun t ↦ ?_⟩
  exact IsIntegralCurveOn.eqOn_of_contDiffAt (hw'.1.isIntegralCurveOn univ)
    (hw.isIntegralCurveOn univ) isPreconnected_univ
    (fun _ _ ↦ contDiff_lotkaVolterraField.contDiffAt) (mem_univ 0) (hw'.2.trans hw0.symm)
    (mem_univ t)

/-- **Volterra's principle.** If a solution of the Lotka–Volterra system on `[0, T]` (or `[T, 0]`)
whose two coordinates are nonzero at `0` returns to its starting point at time `T`, then the
integrals of the prey and of the predators over `[0, T]` are `T γ / δ` and `T α / β`: their
averages over a period are the equilibrium values. Only `β ≠ 0` and `δ ≠ 0` are needed. -/
theorem integral_lotkaVolterra_of_eq (hβ : β ≠ 0) (hδ : δ ≠ 0) {T : ℝ}
    (hz : IsIntegralCurveOn z (fun _ ↦ lotkaVolterraField α β γ δ) (uIcc 0 T))
    (h1 : (z 0).1 ≠ 0) (h2 : (z 0).2 ≠ 0) (hT : z T = z 0) :
    ∫ t in (0 : ℝ)..T, (z t).1 = T * (γ / δ) ∧ ∫ t in (0 : ℝ)..T, (z t).2 = T * (α / β) := by
  have hint1 : IntervalIntegrable (fun t ↦ (z t).1) MeasureTheory.volume 0 T :=
    (continuous_fst.comp_continuousOn hz.continuousOn).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t ↦ (z t).2) MeasureTheory.volume 0 T :=
    (continuous_snd.comp_continuousOn hz.continuousOn).intervalIntegrable
  -- A coordinate that returns to its nonzero initial value has exponential factor `1`.
  have hexp {I a : ℝ} (ha : a ≠ 0) (h : a = Real.exp I * a) : I = 0 := by
    rw [← Real.exp_eq_one_iff]
    exact (mul_eq_right₀ ha).1 h.symm
  have hx := lotkaVolterra_fst_eq_exp ordConnected_uIcc hz left_mem_uIcc right_mem_uIcc
  have hy := lotkaVolterra_snd_eq_exp ordConnected_uIcc hz left_mem_uIcc right_mem_uIcc
  rw [hT] at hx hy
  have hIx := hexp h1 hx
  have hIy := hexp h2 hy
  simp only [intervalIntegral.integral_sub intervalIntegrable_const (hint2.const_mul β),
    intervalIntegral.integral_sub (hint1.const_mul δ) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero] at hIx hIy
  constructor
  · field_simp
    linarith
  · field_simp
    linarith

/-- The first integral is strictly convex throughout the open quadrant. Only the coefficients
of the logarithms matter for strict convexity. -/
theorem strictConvexOn_lotkaVolterraIntegral (hα : 0 < α) (hγ : 0 < γ) :
    StrictConvexOn ℝ (Ioi 0 ×ˢ Ioi 0) (lotkaVolterraIntegral α β γ δ) := by
  refine ⟨(convex_Ioi _).prod (convex_Ioi _), ?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [lotkaVolterraIntegral_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  by_cases he : x.1 = y.1
  · have h₁ := mul_le_mul_of_nonneg_left
      (strictConcaveOn_log_Ioi.concaveOn.2 hx.1 hy.1 ha.le hb.le hab) hγ.le
    have h₂ := mul_lt_mul_of_pos_left
      (strictConcaveOn_log_Ioi.2 hx.2 hy.2 (fun h ↦ hxy (Prod.ext he h)) ha hb hab) hα
    simp only [smul_eq_mul] at h₁ h₂
    linarith only [h₁, h₂]
  · have h₁ := mul_lt_mul_of_pos_left (strictConcaveOn_log_Ioi.2 hx.1 hy.1 he ha hb hab) hγ
    have h₂ := mul_le_mul_of_nonneg_left
      (strictConcaveOn_log_Ioi.concaveOn.2 hx.2 hy.2 ha.le hb.le hab) hα.le
    simp only [smul_eq_mul] at h₁ h₂
    linarith only [h₁, h₂]

open Contour in
/-- Away from the equilibrium the angular speed is a weighted average of the two interaction
rates. Writing the field in terms of the equilibrium avoids division by its parameters. -/
private theorem min_le_lotkaVolterra_angular_speed {p e : ℝ × ℝ} (hp : p ≠ e) :
    min (δ * p.2) (β * p.1) ≤
      realWindingIntegrand (Complex.equivRealProdCLM.symm (p - e))
        (Complex.equivRealProdCLM.symm (lotkaVolterraField (β * e.2) β (δ * e.1) δ p)) := by
  have hn : Complex.equivRealProdCLM.symm (p - e) ≠ 0 := by
    rw [map_sub, sub_ne_zero]
    exact Complex.equivRealProdCLM.symm.injective.ne hp
  rw [realWindingIntegrand_eq_div, le_div_iff₀ (Complex.normSq_pos.mpr hn)]
  simp only [Complex.normSq_apply, Complex.equivRealProdCLM_symm_apply_re,
    Complex.equivRealProdCLM_symm_apply_im, Prod.fst_sub, Prod.snd_sub, lotkaVolterraField_fst,
    lotkaVolterraField_snd]
  nlinarith only [
    mul_le_mul_of_nonneg_right (min_le_left (δ * p.2) (β * p.1)) (sq_nonneg (p.1 - e.1)),
    mul_le_mul_of_nonneg_right (min_le_right (δ * p.2) (β * p.1)) (sq_nonneg (p.2 - e.2))]

open Contour in
/-- The angular speed has a uniform positive lower bound on a nonequilibrium orbit. After a
full turn, conservation and strict increase along the initial ray fix the radius. -/
private theorem exists_pos_lotkaVolterra_eq (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) (hz : IsIntegralCurve z (fun _ ↦ lotkaVolterraField α β γ δ))
    (h1 : 0 < (z 0).1) (h2 : 0 < (z 0).2) : ∃ T : ℝ, 0 < T ∧ z T = z 0 := by
  let e := (γ / δ, α / β)
  have h := hz.isIntegralCurveOn univ
  have hx t := lotkaVolterra_fst_pos ordConnected_univ h (mem_univ 0) h1 (mem_univ t)
  have hy t := lotkaVolterra_snd_pos ordConnected_univ h (mem_univ 0) h2 (mem_univ t)
  have hF t := lotkaVolterraIntegral_eq ordConnected_univ h (mem_univ 0) h1.ne' h2.ne' (mem_univ t)
  by_cases he : z 0 = e
  · refine ⟨1, one_pos, ?_⟩
    rw [he]
    by_contra hn
    have hl := lotkaVolterraIntegral_div_div_lt hα.le hβ hγ.le hδ (hx 1) (hy 1) hn
    exact hl.ne ((hF 1).trans (congrArg _ he)).symm
  have hn (t) : z t ≠ e := fun ht ↦
    (lotkaVolterraIntegral_div_div_lt hα.le hβ hγ.le hδ h1 h2 he).ne
      ((congrArg _ ht.symm).trans (hF t))
  obtain ⟨m, hm, hmin⟩ := (isCompact_setOf_lotkaVolterraIntegral_le hα hβ hγ hδ
    (lotkaVolterraIntegral α β γ δ (z 0))).exists_forall_le'
      (f := fun p ↦ min (δ * p.2) (β * p.1)) (by fun_prop)
      (fun _ hp ↦ lt_min (mul_pos hδ hp.2.1) (mul_pos hβ hp.1))
  let C := Complex.equivRealProdCLM.symm
  let w := fun t ↦ C (z t - e)
  let v := fun t ↦ C (lotkaVolterraField α β γ δ (z t))
  have hw (t) : HasDerivAt w (v t) t := C.hasFDerivAt.comp_hasDerivAt t ((hz t).sub_const e)
  have hv : Continuous v :=
    C.continuous.comp ((contDiff_lotkaVolterraField (n := 1)).continuous.comp hz.continuous)
  have hwne (t) : w t ≠ 0 := (map_sub C (z t) e).trans_ne
    (sub_ne_zero.mpr (C.injective.ne (hn t)))
  have hc := ((continuous_iff_continuousAt.mpr fun t ↦ (hw t).continuousAt).inv₀ hwne).mul hv
  have hA (t) := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  obtain ⟨T, hT, -, hr⟩ := exists_pos_eq_smul_of_le_realWindingIntegrand hm hw hA (fun t ↦ by
    refine (hmin (z t) ⟨hx t, hy t, (hF t).le⟩).trans ?_
    simpa only [e, mul_div_cancel₀ _ hβ.ne', mul_div_cancel₀ _ hδ.ne'] using
      min_le_lotkaVolterra_angular_speed (β := β) (δ := δ) (hn t))
  obtain ⟨r, hrpos, hs⟩ : ∃ r : ℝ, 0 < r ∧ w T = r • w 0 := ⟨_, Real.exp_pos _, hr⟩
  have hray : e + r • (z 0 - e) = z T := by
    rw [← eq_sub_iff_add_eq', ← C.injective.eq_iff, map_smul]
    exact hs.symm
  have hsc := strictConvexOn_lotkaVolterraIntegral (β := β) (δ := δ) hα hγ
  have hmono := hsc.strictMonoOn_add_smul_of_isMinOn (x := e) ⟨div_pos hγ hδ, div_pos hα hβ⟩
      (fun _ hp ↦ lotkaVolterraIntegral_div_div_le hα.le hβ hγ.le hδ hp.1 hp.2)
      (sub_ne_zero.mpr he)
  have hstart : e + (1 : ℝ) • (z 0 - e) = z 0 := by rw [one_smul, add_sub_cancel]
  have hr1 : r = 1 := hmono.injOn ⟨hrpos.le, hray.symm ▸ ⟨hx T, hy T⟩⟩
    ⟨zero_le_one, hstart.symm ▸ ⟨h1, h2⟩⟩
    ((congrArg _ hray).trans ((hF T).trans (congrArg _ hstart.symm)))
  exact ⟨T, hT, hray.symm.trans (hr1.symm ▸ hstart)⟩

/-- **Periodicity of positive Lotka–Volterra solutions** (Teschl, Theorem 7.1).
The equilibrium solution is included. -/
theorem exists_periodic_lotkaVolterra (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hz : IsIntegralCurve z (fun _ ↦ lotkaVolterraField α β γ δ))
    (h1 : 0 < (z 0).1) (h2 : 0 < (z 0).2) : ∃ T : ℝ, 0 < T ∧ Function.Periodic z T := by
  obtain ⟨T, hT, hr⟩ := exists_pos_lotkaVolterra_eq hα hβ hγ hδ hz h1 h2
  have hu := existsUnique_isIntegralCurve_lotkaVolterraField hα hβ hγ hδ h1 h2
  have heq : (z ∘ (· + T)) = z := hu.unique ⟨hz.comp_add T, by simpa using hr⟩ ⟨hz, rfl⟩
  exact ⟨T, hT, fun t ↦ congrFun heq t⟩

end TauCeti
