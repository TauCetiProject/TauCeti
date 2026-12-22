/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral

/-!
# Infinitesimal invariance of left-invariant measures

Let `μ` be a finite left-invariant measure on a group `G` and let `γ : ℝ → G` be a one-parameter
subgroup. For an integrable function `F` on `G` the integral `∫ F (γ t * g) ∂μ` does not depend on
`t`. When `F` is differentiable along the flow `g ↦ γ t * g`, with a bounded derivative `F'`,
differentiating under the integral sign gives `∫ F' ∂μ = 0`.

This is the infinitesimal form of invariance from which the Schwinger–Dyson equations of a compact
matrix group are derived.

## Main results

* `MeasureTheory.integral_eq_zero_of_hasDerivAt_mul_left`: the derivative of an integrable
  function along a one-parameter group of left translations has integral zero.
-/

public section

open Filter Topology

namespace MeasureTheory

/-- **Infinitesimal left invariance.** Let `μ` be a finite left-invariant measure on a group and
let `γ` be a one-parameter subgroup. If `F` is integrable and has the bounded derivative `F' g` at
`t = 0` along `t ↦ γ t * g`, for every `g`, then `∫ F' ∂μ = 0`. -/
theorem integral_eq_zero_of_hasDerivAt_mul_left {G E : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure G}
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] {γ : ℝ → G} (hγ : ∀ s t, γ (s + t) = γ s * γ t)
    {F F' : G → E} (hF : Integrable F μ) (hF'm : AEStronglyMeasurable F' μ) {C : ℝ}
    (hF' : ∀ g, ‖F' g‖ ≤ C) (hd : ∀ g, HasDerivAt (fun t ↦ F (γ t * g)) (F' g) 0) :
    ∫ g, F' g ∂μ = 0 := by
  -- By the group law, the derivative at time `t` is the derivative at time `0` at `γ t * g`.
  have hd' (g : G) (t : ℝ) : HasDerivAt (fun s ↦ F (γ s * g)) (F' (γ t * g)) t := by
    have h := hd (γ t * g)
    rw [← sub_self t] at h
    simpa only [← mul_assoc, ← hγ, sub_add_cancel] using HasDerivAt.comp_sub_const t t h
  have hmeas {f : G → E} (hf : AEStronglyMeasurable f μ) (t : ℝ) :
      AEStronglyMeasurable (fun g ↦ f (γ t * g)) μ :=
    hf.comp_measurePreserving (measurePreserving_mul_left μ (γ t))
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
    (F := fun t g ↦ F (γ t * g)) (F' := fun t g ↦ F' (γ t * g)) (bound := fun _ ↦ C)
    univ_mem (.of_forall fun t ↦ hmeas hF.1 t) (hF.comp_mul_left (γ 0)) (hmeas hF'm 0)
    (.of_forall fun g t _ ↦ hF' _) (integrable_const C)
    (.of_forall fun g t _ ↦ hd' g t)).2
  simp only [integral_mul_left_eq_self] at key
  exact key.unique (hasDerivAt_const _ _)

end MeasureTheory
