/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.GraphFlattening.Extension
import TauCeti.Analysis.Holder.FaaDiBruno
import TauCeti.Analysis.Holder.HalfSpace.Reflection

/-!
# Extension of `C^{1,β}` functions across a `C²` graph

Let `γ` be `C²` and invariant along a unit vector `ν`, and let `R = {γ ≤ ⟪·, ν⟫}` be the closed
region on or above its graph. A function that is `C¹` on `R` near a point `z` of the graph, with
`β`-Hölder derivative within `R`, agrees on `R` near `z` with a function that is `C¹` on a
neighbourhood of `z` with `β`-Hölder derivative
(`TauCeti.exists_contDiffOn_holderOnWith_fderiv_eqOn_setOf_le_inner`). This is the `C^{1,β}`
counterpart of `TauCeti.exists_contDiff_eventually_eq_of_contDiffOn_setOf_le_inner`, and the local
step of the extension of `C^{1,β}` functions across a `C^{2,α}` boundary.

The region is flattened to the closed upper half-space by the flattening coordinates of
`TauCeti.exists_contDiff_flattening`, the two-term reflection extends across the flattened
boundary (`TauCeti.HalfSpaceExtension.exists_local_contDiff_holderOnWith_extension_halfSpace`), and
since the flattening maps are `C²`, composing with them and their derivatives keeps the Hölder
bounds (`TauCeti.exists_holderOnWith_comp_comp_fderiv`).
-/

public section

open Filter Metric Set
open scoped Topology InnerProductSpace NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Local `C^{1,β}` extension across a `C²` graph.** Let `γ` be `C²` and invariant along the
unit vector `ν`, let `R = {γ ≤ ⟪·, ν⟫}` be the closed region on or above its graph, and let
`z ∈ V` lie on the graph, `V` open. If `u` is `C¹` on `V ∩ R`, with derivative `D x` within `R`
and `D` `β`-Hölder on `V ∩ R`, then near `z` the function `u` agrees on `R` with a function that
is `C¹` near `z` with `β`-Hölder derivative. The region is flattened by the shear
`y ↦ y + γ y ν`, and the two-term reflection extends across the flattened boundary
(`TauCeti.HalfSpaceExtension.exists_local_contDiff_holderOnWith_extension_halfSpace`). -/
theorem exists_contDiffOn_holderOnWith_fderiv_eqOn_setOf_le_inner [FiniteDimensional ℝ E]
    {ν : E} {γ : E → ℝ} (hν : ‖ν‖ = 1) (hγ : ContDiff ℝ 2 γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) {V : Set E} (hV : IsOpen V) {u : E → F}
    {D : E → E →L[ℝ] F} (hu : ContDiffOn ℝ 1 u (V ∩ {x | γ x ≤ ⟪x, ν⟫_ℝ}))
    (hD : ∀ x ∈ V ∩ {x | γ x ≤ ⟪x, ν⟫_ℝ}, HasFDerivWithinAt u (D x) {x | γ x ≤ ⟪x, ν⟫_ℝ} x)
    {β C : ℝ≥0} (hβ : β ≤ 1) (hH : HolderOnWith C β D (V ∩ {x | γ x ≤ ⟪x, ν⟫_ℝ})) {z : E}
    (hzV : z ∈ V) (hz : ⟪z, ν⟫_ℝ = γ z) :
    ∃ U ∈ 𝓝 z, ∃ g : E → F, ContDiffOn ℝ 1 g U ∧ (∃ K, HolderOnWith K β (fderiv ℝ g) U) ∧
      EqOn g u (U ∩ {x | γ x ≤ ⟪x, ν⟫_ℝ}) := by
  obtain ⟨χ, ψ, hχc, hψc, hχψ, hψ1, hχ1⟩ := exists_contDiff_flattening hν hγ hγν
  have hχR (y) (hy : 0 ≤ y.1) : γ (χ y) ≤ ⟪χ y, ν⟫_ℝ := by linarith [hχ1 y]
  set p := ψ z
  have hp : p.1 = 0 := by rw [hψ1, hz, sub_self]
  have hχp : χ p = z := hχψ z
  -- The flattened function `u ∘ χ` and its derivative within the upper half-space.
  set Up := HalfSpaceExtension.upperHalfSpace
    (LinearMap.ker ((innerSL ℝ ν : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ))
  have hmaps : MapsTo χ (Up ∩ χ ⁻¹' V) (V ∩ {x | γ x ≤ ⟪x, ν⟫_ℝ}) := fun y hy =>
    ⟨hy.2, hχR y (HalfSpaceExtension.mem_upperHalfSpace.1 hy.1)⟩
  have hv : ContDiffOn ℝ 1 (u ∘ χ) (Up ∩ χ ⁻¹' V) :=
    hu.comp (hχc.of_le (by norm_num)).contDiffOn hmaps
  have hv' (y) (hy : y ∈ Up ∩ χ ⁻¹' V) :
      HasFDerivWithinAt (u ∘ χ) ((D (χ y)).comp (fderiv ℝ χ y)) Up y :=
    (hD _ (hmaps hy)).comp y ((hχc.differentiable (by norm_num) y).hasFDerivAt.hasFDerivWithinAt)
      fun y' hy' => hχR y' (HalfSpaceExtension.mem_upperHalfSpace.1 hy')
  have hχV : ∀ᶠ y in 𝓝[Up] p, χ y ∈ V ∩ {x | γ x ≤ ⟪x, ν⟫_ℝ} := by
    filter_upwards [nhdsWithin_le_nhds (hχc.continuous.continuousAt.preimage_mem_nhds
      (hχp ▸ hV.mem_nhds hzV)), self_mem_nhdsWithin] with y hy hyU
    exact ⟨hy, hχR y (HalfSpaceExtension.mem_upperHalfSpace.1 hyU)⟩
  obtain ⟨ρ₁, hρ₁, K₁, hK₁⟩ :=
    exists_holderOnWith_comp_comp_fderiv hχc.contDiffAt hβ hH hχV
  obtain ⟨δ, hδ, G, hG, ⟨K₂, hK₂⟩, hGv⟩ :=
    HalfSpaceExtension.exists_local_contDiff_holderOnWith_extension_halfSpace
      (hV.preimage hχc.continuous) hv hv' hp (by rw [mem_preimage, hχp]; exact hzV) hρ₁
      (hK₁.mono fun y hy => ⟨hy.2, hy.1⟩)
  -- Back in `E`, the extension is `G ∘ ψ`.
  have hψp : ∀ᶠ x in 𝓝[univ] z, ψ x ∈ ball p δ := by
    rw [nhdsWithin_univ]
    exact hψc.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds p hδ)
  obtain ⟨ρ₂, hρ₂, K₃, hK₃⟩ :=
    exists_holderOnWith_comp_comp_fderiv hψc.contDiffAt hβ hK₂ hψp
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds z hρ₂)
    (hψc.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds p hδ)))
  have hGψ : ContDiff ℝ 1 (G ∘ ψ) := hG.comp (hψc.of_le (by norm_num))
  refine ⟨ball z ρ, ball_mem_nhds z hρ, G ∘ ψ, hGψ.contDiffOn, ⟨K₃, ?_⟩, fun x hx => ?_⟩
  · refine (hK₃.mono fun x hx => ⟨(hρs hx).1, mem_univ x⟩).congr fun x _ => ?_
    exact (fderiv_comp x (hG.differentiable one_ne_zero _)
      (hψc.differentiable (by norm_num) x)).symm
  · have hψU : ψ x ∈ Up ∩ ball p δ :=
      ⟨HalfSpaceExtension.mem_upperHalfSpace.2 (by rw [hψ1]; linarith [hx.2.out]),
        (hρs hx.1).2⟩
    simpa only [Function.comp_apply, hχψ] using hGv hψU

end TauCeti
