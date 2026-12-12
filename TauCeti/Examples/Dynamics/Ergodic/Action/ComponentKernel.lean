/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.ComponentKernel
public import Mathlib.Probability.UniformOn

/-!
# Checks for the component kernel of an action

For an action of `M` on the two points of `Bool` in which every parameter acts as the identity,
with the uniform law, every set is invariant. The component of each point is its Dirac mass
(`TauCeti.Examples.ActionComponentKernel.actionComponentKernel_eq_dirac`), so the constant kernel
`x ↦ μ`, which is also invariant and averages to `μ`, is not the component kernel
(`TauCeti.Examples.ActionComponentKernel.not_ae_actionComponentKernel_eq_const`): the
component must be tied to its point.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Examples.ActionComponentKernel

variable {M : Type*} [SMul M Bool]

/-- Each point of `Bool` has mass `1 / 2` under the uniform law. -/
theorem uniformOn_univ_singleton (b : Bool) :
    (uniformOn univ : Measure Bool) {b} = 2⁻¹ := by
  rw [uniformOn_univ]
  simp

/-- Under a trivial action on two equiprobable points, the component of every point is its Dirac
mass. -/
theorem actionComponentKernel_eq_dirac (htriv : ∀ (c : M) (b : Bool), c • b = b) (b : Bool) :
    actionComponentKernel M (uniformOn univ : Measure Bool) b = Measure.dirac b := by
  have h := ae_actionComponentKernel_eq_dirac_of_forall_smul_eq
    (μ := (uniformOn univ : Measure Bool)) htriv
  by_contra hb
  have h0 := measure_mono_null (singleton_subset_iff.2 hb) (ae_iff.1 h)
  rw [uniformOn_univ_singleton] at h0
  exact ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top h0

/-- **The constant kernel is not the component kernel.** Under a trivial action on two
equiprobable points, the components are not almost everywhere the uniform law. -/
theorem not_ae_actionComponentKernel_eq_const (htriv : ∀ (c : M) (b : Bool), c • b = b) :
    ¬ ∀ᵐ b ∂(uniformOn univ : Measure Bool),
      actionComponentKernel M (uniformOn univ : Measure Bool) b = uniformOn univ := by
  intro h
  obtain ⟨b, hb⟩ := h.exists
  have h1 := congrArg (fun ν : Measure Bool ↦ ν {b}) hb
  simp only [actionComponentKernel_eq_dirac htriv b, Measure.dirac_apply_of_mem (mem_singleton b),
    uniformOn_univ_singleton] at h1
  exact (ENNReal.inv_lt_one.2 (by norm_num : (1 : ℝ≥0∞) < 2)).ne' h1

end TauCeti.Examples.ActionComponentKernel
