/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Derivatives of maps whose increments lie in a closed cone

Let `C` be a closed subset of a real topological vector space, stable under multiplication by
positive scalars. If the increments `ψ y - ψ z` of a map `ψ` lie in `C` for `y` near `z`, then
every value `ψ' v` of the derivative `ψ'` of `ψ` at `z` lies in `C`: it is the limit of the
difference quotients `t⁻¹ • (ψ (z + t • v) - ψ z)` as `t → 0⁺`.

Within a set `s`, the derivative takes positive tangent directions of `s` into `C` when the
increments lie in `C` near `z` within `s`.

For example, a differentiable map whose image is a Lipschitz graph over a subspace has derivative
values in the corresponding cone. The proofs adapt the closed-subspace results
`HasFDerivWithinAt.apply_mem_of_eventually_sub_mem` and
`HasFDerivAt.apply_mem_of_eventually_sub_mem` to closed cones.

## Main results

* `HasFDerivWithinAt.apply_mem_of_eventually_sub_mem_of_smul_mem`: the derivative maps positive
  tangent directions into the cone.
* `HasFDerivAt.apply_mem_of_eventually_sub_mem_of_smul_mem`: the derivative takes values in the
  cone.
-/

public section

open Filter Set
open scoped Topology

variable {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  [ContinuousAdd G] [ContinuousSMul ℝ G]
  {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [ContinuousAdd F] [ContinuousSMul ℝ F]

/-- If a map has derivative `ψ'` within `s` at `z` and its increments lie in a closed set `C`
stable under positive scaling near `z` within `s`, then `ψ'` maps positive tangent directions
of `s` at `z` into `C`. -/
theorem HasFDerivWithinAt.apply_mem_of_eventually_sub_mem_of_smul_mem {ψ : G → F}
    {ψ' : G →L[ℝ] F} {s : Set G} {z v : G} (hψ : HasFDerivWithinAt ψ ψ' s z)
    {C : Set F} (hC : IsClosed C) (h : ∀ᶠ y in 𝓝[s] z, ψ y - ψ z ∈ C)
    (hsmul : ∀ t : ℝ, 0 < t → ∀ w ∈ C, t • w ∈ C) (hv : v ∈ posTangentConeAt s z) : ψ' v ∈ C := by
  have hsmul₀ {t : ℝ} (ht : 0 ≤ t) {w : F} (hw : w ∈ C) : t • w ∈ C :=
    closure_minimal (s := Ioi (0 : ℝ)) (fun r hr ↦ hsmul r hr w hw)
      (hC.preimage (continuous_id.smul continuous_const)) (by simpa [closure_Ioi] using ht)
  obtain ⟨_, l, _, c, d, hd₀, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  have hd : Tendsto (fun n ↦ z + d n) l (𝓝[s] z) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.add hd₀, hds⟩
  refine hC.mem_of_tendsto (hψ.lim hd₀ hds hcd) ?_
  exact (hd.eventually h).mono fun n hn ↦ hsmul₀ (c n).coe_nonneg hn

/-- **The derivative of a map with increments in a closed cone.** Let `C` be a closed set stable
under multiplication by positive scalars. If `ψ y - ψ z ∈ C` for `y` near `z` and `ψ` has
derivative `ψ'` at `z`, then `ψ' v ∈ C` for every `v`. -/
theorem HasFDerivAt.apply_mem_of_eventually_sub_mem_of_smul_mem {ψ : G → F} {ψ' : G →L[ℝ] F} {z : G}
    (hψ : HasFDerivAt ψ ψ' z) {C : Set F} (hC : IsClosed C)
    (h : ∀ᶠ y in 𝓝 z, ψ y - ψ z ∈ C) (hsmul : ∀ t : ℝ, 0 < t → ∀ w ∈ C, t • w ∈ C) (v : G) :
    ψ' v ∈ C :=
  (hψ.hasFDerivWithinAt (s := univ)).apply_mem_of_eventually_sub_mem_of_smul_mem hC
    (nhdsWithin_le_nhds h) hsmul (by simp [posTangentConeAt, tangentConeAt_univ])
