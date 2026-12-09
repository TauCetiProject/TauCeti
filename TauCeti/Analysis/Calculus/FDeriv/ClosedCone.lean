/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Derivatives of maps whose increments lie in a closed cone

Let `C` be a closed subset of a real normed space, stable under multiplication by positive
scalars. If the increments `ψ y - ψ z` of a map `ψ` lie in `C` for `y` near `z`, then every value
`ψ' v` of the derivative `ψ'` of `ψ` at `z` lies in `C`: it is the limit of the difference
quotients `t⁻¹ • (ψ (z + t • v) - ψ z)` as `t → 0⁺`.

For example, a map whose image is a Lipschitz graph over a subspace has a derivative with values
in the corresponding cone. For a closed subspace in place of a cone this is
`HasFDerivAt.apply_mem_of_eventually_sub_mem`.

## Main results

* `HasFDerivAt.apply_mem_of_eventually_sub_mem_of_smul_mem`: the derivative takes values in the
  cone.
-/

public section

open Filter Set
open scoped Topology

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The derivative of a map with increments in a closed cone.** Let `C` be a closed set stable
under multiplication by positive scalars. If `ψ y - ψ z ∈ C` for `y` near `z` and `ψ` has
derivative `ψ'` at `z`, then `ψ' v ∈ C` for every `v`. -/
theorem HasFDerivAt.apply_mem_of_eventually_sub_mem_of_smul_mem {ψ : G → F} {ψ' : G →L[ℝ] F} {z : G}
    (hψ : HasFDerivAt ψ ψ' z) {C : Set F} (hC : IsClosed C)
    (hsmul : ∀ t : ℝ, 0 < t → ∀ w ∈ C, t • w ∈ C) (h : ∀ᶠ y in 𝓝 z, ψ y - ψ z ∈ C) (v : G) :
    ψ' v ∈ C := by
  have h1 : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h2 : HasDerivAt (fun t : ℝ ↦ ψ (z + t • v)) (ψ' v) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hψ) h1
  have hc : Tendsto (fun t : ℝ ↦ z + t • v) (𝓝[>] 0) (𝓝 z) := by
    have := h1.continuousAt.tendsto
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hC.mem_of_tendsto h2.tendsto_slope_zero_right ?_
  filter_upwards [hc.eventually h, self_mem_nhdsWithin] with t ht ht0
  simpa using hsmul t⁻¹ (inv_pos.2 ht0) _ ht
