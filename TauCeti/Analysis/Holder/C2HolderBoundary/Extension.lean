/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ExtendFrom
public import TauCeti.Analysis.Holder.C2HolderBoundary.Basic
public import TauCeti.Analysis.Holder.OpenSet.Frontier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.GraphFlattening.Extension
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Holder.FaaDiBruno
import TauCeti.Analysis.Holder.HalfSpace
import TauCeti.Analysis.Holder.LipschitzDomain
import TauCeti.Analysis.Holder.PartitionOfUnity
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Topology.ClusterSet
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Topology.UniformSpace.Complete

/-!
# `C²` functions on a domain with `C^{2,α}` boundary extend to the whole space

Let `Ω` be a set with `C^{2,α}` boundary (`Set.HasC2HolderBoundary Ω α`) in a finite-dimensional
real inner product space `E`. This file proves that a `C²` function on `Ω` whose value and first and
second derivatives have limits at every frontier point is the restriction to `Ω` of a `C²` function
on all of `E`. In particular every element of `C^{2,α}(Ω)` is such a restriction when `Ω` is
bounded and `α > 0`. This is the qualitative form of Gilbarg–Trudinger's extension lemma for
`C^{k,α}` domains.

For `C¹` functions with Hölder derivative the extension keeps the Hölder bound: if `u` is `C¹` on
`Ω`, has limits at the frontier and its derivative is `β`-Hölder on `Ω` near every point of
`closure Ω`, `0 < β ≤ 1`, then `u` is the restriction to `Ω` of a `C¹` function on the whole space
whose derivative is `β`-Hölder on a ball around every point. This is the form in which a
coefficient field such as `x ↦ A(x, u(x))`, built from a solution `u` that is `C^{1,β}` up to the
boundary, becomes a `C^{1,β}` field on a neighbourhood of `closure Ω`.

Its use is to apply estimates proved for functions that are `C²` on a neighbourhood of
`closure Ω`, such as the global Schauder estimate on a bounded domain with `C^{2,α}` boundary in
`TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.BoundedDomain`, to functions that are only
known on `Ω`, such as the elements of `C^{2,α}(Ω)`.

## Main declarations

* `Set.HasC2HolderBoundary.hasFDerivWithinAt_closure`: if `f` has derivative `f'` on `Ω` and both
  are continuous on `closure Ω`, then `f` has derivative `f' x` within `closure Ω` at every point
  `x` of `closure Ω`.
* `Set.HasC2HolderBoundary.exists_contDiff_eqOn_closure`: for `k ≤ 2`, a function that is `Cᵏ` on
  `closure Ω` agrees there with a function that is `Cᵏ` on `E`.
* `Set.HasC2HolderBoundary.exists_contDiff_eqOn_of_tendsto`: a function `C²` on `Ω` whose value and
  first and second derivatives have limits at every frontier point agrees on `Ω` with a function
  that is `C²` on `E`.
* `Set.HasC2HolderBoundary.exists_contDiff_eqOn_and_holderOnWith_fderiv`: a function `C¹` on `Ω`
  with limits at the frontier and `β`-Hölder derivative near every point of `closure Ω` agrees on
  `Ω` with a function that is `C¹` on `E` with `β`-Hölder derivative near every point.
* `TauCeti.CkHolderSpaceOn.exists_contDiff_eq`: on a bounded `Ω` and for `α > 0`, every element of
  `C^{2,α}(Ω)` is the restriction of a function that is `C²` on `E`.
* `TauCeti.CkHolderSpaceOn.exists_contDiff_eq_of_mem_vanishingOnFrontierSubmodule`: if the element
  vanishes on the frontier of `Ω`, so does the extension, and its second derivative is `α`-Hölder on
  `closure Ω`.

## The argument

Near a frontier point, `Ω` is the region above the graph of a `C^{2,α}` function `γ` over a
hyperplane, and the shear `y ↦ y + γ y ν` flattens it to a half-space.

* **Up to the boundary.** In the half-space, Mathlib's `hasFDerivWithinAt_closure_of_tendsto_fderiv`
  on a convex half-ball turns limits of the derivative into a derivative within the closure
  (`TauCeti.hasFDerivWithinAt_setOf_le_inner_of_hasFDerivAt`). Applied to the continuous extensions
  `extendFrom Ω u` and `extendFrom Ω (fderiv ℝ u)`, this makes `extendFrom Ω u` a `C²` function on
  `closure Ω`.
* **Across the boundary.** In the half-space, Hestenes' higher-order reflection extends a `Cᵏ`
  function from the closed half-space
  (`TauCeti.exists_contDiff_eventually_eq_of_contDiffOn_setOf_le_inner`). On `Ω` the function
  extends itself. A smooth partition of unity glues these local extensions
  (`IsClosed.exists_contMDiffMap_eqOn`).
* **Hölder derivatives.** For a `C¹` function the two-term reflection suffices, and its derivative
  is `β`-Hölder near the flattened boundary when that of the flattened function is
  (`TauCeti.HalfSpaceExtension.exists_local_contDiff_holderOnWith_extension_halfSpace`). The
  flattening shear and its inverse are `C²`, so composing with them and with their derivatives keeps
  the Hölder bounds, and the partition of unity of
  `IsClosed.exists_contDiff_eqOn_and_holderOnWith_fderiv` glues the local extensions.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 6.37.
* M. R. Hestenes, *Extension of the range of a differentiable function*, Duke Math. J. 8 (1941),
  183–192.
-/

public section

open Filter Metric Set
open scoped Topology InnerProductSpace NNReal Manifold

namespace Set.HasC2HolderBoundary

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Ω : Set E} {α : ℝ≥0}

/-- A frontier point of a set with `C^{2,α}` boundary has a graph patch: a ball about it in
which the closure of `Ω` is the closed region on or above the graph of `γ`, and the point lies on
the graph. -/
private theorem exists_patch (h : Ω.HasC2HolderBoundary α) {z : E} (hz : z ∈ frontier Ω) :
    ∃ (ν : E) (γ : E → ℝ) (r : ℝ), ‖ν‖ = 1 ∧ ContDiff ℝ 2 γ ∧ (∀ x (t : ℝ), γ (x + t • ν) = γ x) ∧
      0 < r ∧ ball z r ∩ Ω = ball z r ∩ {x | γ x < ⟪x, ν⟫_ℝ} ∧
      ball z r ∩ closure Ω = ball z r ∩ {x | γ x ≤ ⟪x, ν⟫_ℝ} ∧ ⟪z, ν⟫_ℝ = γ z := by
  obtain ⟨ν, γ, -, r, hν, hγ, hγν, -, -, -, hr, hpatch⟩ := hasC2HolderBoundary_iff.1 h z hz
  have hν0 : ν ≠ 0 := ne_zero_of_norm_ne_zero (hν.trans_ne one_ne_zero)
  have hΩ : ball z r ∩ Ω = ball z r ∩ {x | γ x < ⟪x, ν⟫_ℝ} := by
    rw [inter_comm, hpatch, inter_comm]
  have hfr := Set.ext_iff.1 (TauCeti.inter_frontier_eq_inter_setOf_inner_eq isOpen_ball hν0
    hγ.continuous.continuousOn hγν hΩ) z
  exact ⟨ν, γ, r, hν, hγ, hγν, hr, hΩ, TauCeti.inter_closure_eq_inter_setOf_le_inner isOpen_ball
    hν0 hγ.continuous.continuousOn hγν hΩ, (hfr.1 ⟨mem_ball_self hr, hz⟩).2⟩

/-- **Differentiability up to a `C^{2,α}` boundary.** If `f` has derivative `f' x` at every point
`x` of a set `Ω` with `C^{2,α}` boundary, and `f` and `f'` are continuous on `closure Ω`, then `f`
has derivative `f' x` within `closure Ω` at every point `x` of `closure Ω`. -/
theorem hasFDerivWithinAt_closure (h : Ω.HasC2HolderBoundary α) {f : E → F}
    {f' : E → E →L[ℝ] F} (hf : ContinuousOn f (closure Ω)) (hf' : ContinuousOn f' (closure Ω))
    (hd : ∀ x ∈ Ω, HasFDerivAt f (f' x) x) {x : E} (hx : x ∈ closure Ω) :
    HasFDerivWithinAt f (f' x) (closure Ω) x := by
  rcases (closure_eq_self_union_frontier Ω).subset hx with hxΩ | hxf
  · exact (hd x hxΩ).hasFDerivWithinAt
  obtain ⟨ν, γ, r, hν, hγ, hγν, hr, hΩ, hcl, -⟩ := h.exists_patch hxf
  have hsub : ball x r ∩ {y | γ y ≤ ⟪y, ν⟫_ℝ} ⊆ closure Ω := fun y hy => (hcl.symm.subset hy).2
  have hR := TauCeti.hasFDerivWithinAt_setOf_le_inner_of_hasFDerivAt hν (hγ.of_le (by norm_num))
    hγν isOpen_ball (hf.mono hsub) (hf'.mono hsub)
    (fun y hy hyγ => hd y (hΩ.symm.subset ⟨hy, hyγ⟩).2)
    (mem_ball_self hr) (hcl.subset ⟨mem_ball_self hr, hx⟩).2
  rw [← hasFDerivWithinAt_inter (isOpen_ball.mem_nhds (mem_ball_self hr)), inter_comm, hcl]
  exact hR.mono inter_subset_right

/-- **Extension of `Cᵏ` functions from the closure of a domain with `C^{2,α}` boundary.** In a
finite-dimensional space, every function that is `Cᵏ` on the closure of a set with `C^{2,α}`
boundary, `k ≤ 2`, is the restriction to `closure Ω` of a function that is `Cᵏ` on the whole
space. -/
theorem exists_contDiff_eqOn_closure [FiniteDimensional ℝ E] (h : Ω.HasC2HolderBoundary α)
    {k : ℕ} (hk : k ≤ 2) {u : E → F} (hu : ContDiffOn ℝ k u (closure Ω)) :
    ∃ w : E → F, ContDiff ℝ k w ∧ EqOn w u (closure Ω) := by
  -- Near each point of `closure Ω`, `u` agrees on `closure Ω` with a `Cᵏ` function.
  have hloc : ∀ x ∈ closure Ω, ∃ V ∈ 𝓝 x, ∃ g : E → F,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) k g V ∧ EqOn g u (closure Ω ∩ V) := by
    intro x hx
    rcases (closure_eq_self_union_frontier Ω).subset hx with hxΩ | hxf
    -- On `Ω`, `u` extends itself.
    · exact ⟨Ω, h.isOpen.mem_nhds hxΩ, u, contMDiffOn_iff_contDiffOn.2 (hu.mono subset_closure),
        fun _ _ => rfl⟩
    -- At the frontier, reflect across the graph.
    obtain ⟨ν, γ, r, hν, hγ, hγν, hr, -, hcl, hxγ⟩ := h.exists_patch hxf
    obtain ⟨g, hg, hgu⟩ := TauCeti.exists_contDiff_eventually_eq_of_contDiffOn_setOf_le_inner hν
      (hγ.of_le (by exact_mod_cast hk)) hγν isOpen_ball
      (hu.mono fun y hy => (hcl.symm.subset hy).2) (mem_ball_self hr) hxγ
    refine ⟨_, inter_mem hgu (isOpen_ball.mem_nhds (mem_ball_self hr)), g,
      contMDiffOn_iff_contDiffOn.2 hg.contDiffOn, fun y hy => hy.2.1 ?_⟩
    exact (hcl.subset ⟨hy.2.2, hy.1⟩).2
  -- A smooth partition of unity glues the local extensions.
  obtain ⟨G, hG, -⟩ := isClosed_closure.exists_contMDiffMap_eqOn isOpen_univ (subset_univ _) hloc
  exact ⟨G, contMDiff_iff_contDiff.1 G.contMDiff, hG⟩

/-- The continuous extension `extendFrom Ω u` of a `C²` function on a set with `C^{2,α}` boundary,
whose value and first and second derivatives have limits at every frontier point, is `C²` on
`closure Ω`. -/
private theorem contDiffOn_extendFrom (h : Ω.HasC2HolderBoundary α) {u : E → F}
    (hu : ContDiffOn ℝ 2 u Ω) (h₀ : ∀ x ∈ frontier Ω, ∃ L, Tendsto u (𝓝[Ω] x) (𝓝 L))
    (h₁ : ∀ x ∈ frontier Ω, ∃ L, Tendsto (fderiv ℝ u) (𝓝[Ω] x) (𝓝 L))
    (h₂ : ∀ x ∈ frontier Ω, ∃ L, Tendsto (fderiv ℝ (fderiv ℝ u)) (𝓝[Ω] x) (𝓝 L)) :
    ContDiffOn ℝ 2 (extendFrom Ω u) (closure Ω) := by
  have hΩ := h.isOpen
  have hu₁ : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hu₂ : ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω :=
    (hu₁.fderiv_of_isOpen hΩ (by norm_num) : ContDiffOn ℝ 0 _ Ω).continuousOn
  have hc₀ := hu.continuousOn.continuousOn_extendFrom_closure h₀
  have hc₁ := hu₁.continuousOn.continuousOn_extendFrom_closure h₁
  have hc₂ := hu₂.continuousOn_extendFrom_closure h₂
  have he₀ (x : E) (hx : x ∈ Ω) : extendFrom Ω u =ᶠ[𝓝 x] u :=
    eventually_of_mem (hΩ.mem_nhds hx) (extendFrom_extends hu.continuousOn)
  have he₁ (x : E) (hx : x ∈ Ω) : extendFrom Ω (fderiv ℝ u) =ᶠ[𝓝 x] fderiv ℝ u :=
    eventually_of_mem (hΩ.mem_nhds hx) (extendFrom_extends hu₁.continuousOn)
  have he₂ (x : E) (hx : x ∈ Ω) :
      extendFrom Ω (fderiv ℝ (fderiv ℝ u)) =ᶠ[𝓝 x] fderiv ℝ (fderiv ℝ u) :=
    eventually_of_mem (hΩ.mem_nhds hx) (extendFrom_extends hu₂)
  -- Inside `Ω` the extensions have the derivatives of `u`.
  have hd₀ (x : E) (hx : x ∈ Ω) : HasFDerivAt (extendFrom Ω u) (extendFrom Ω (fderiv ℝ u) x) x := by
    rw [(he₁ x hx).eq_of_nhds]
    exact ((hu.differentiableOn (by norm_num) x hx).differentiableAt
      (hΩ.mem_nhds hx)).hasFDerivAt.congr_of_eventuallyEq (he₀ x hx)
  have hd₁ (x : E) (hx : x ∈ Ω) :
      HasFDerivAt (extendFrom Ω (fderiv ℝ u)) (extendFrom Ω (fderiv ℝ (fderiv ℝ u)) x) x := by
    rw [(he₂ x hx).eq_of_nhds]
    exact ((hu₁.differentiableOn one_ne_zero x hx).differentiableAt
      (hΩ.mem_nhds hx)).hasFDerivAt.congr_of_eventuallyEq (he₁ x hx)
  -- Up to the boundary, by the graph patches.
  rw [← one_add_one_eq_two, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  refine fun x hx => ⟨closure Ω, by rw [insert_eq_of_mem hx]; exact self_mem_nhdsWithin,
    by simp, _, fun y hy => h.hasFDerivWithinAt_closure hc₀ hc₁ hd₀ hy, ?_⟩
  rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  refine fun x hx => ⟨closure Ω, by rw [insert_eq_of_mem hx]; exact self_mem_nhdsWithin,
    by simp, _, fun y hy => h.hasFDerivWithinAt_closure hc₁ hc₂ hd₁ hy, ?_⟩
  exact contDiffOn_zero.2 hc₂

/-- **Extension of `C²` functions from a domain with `C^{2,α}` boundary.** In a finite-dimensional
space, let `u` be `C²` on a set `Ω` with `C^{2,α}` boundary, and suppose that `u`, its derivative
and its second derivative have limits at every point of the frontier of `Ω`. Then `u` is the
restriction to `Ω` of a function that is `C²` on the whole space. This is the qualitative form of
the extension lemma for `C^{2,α}` domains (Gilbarg–Trudinger, Lemma 6.37). -/
theorem exists_contDiff_eqOn_of_tendsto [FiniteDimensional ℝ E] (h : Ω.HasC2HolderBoundary α)
    {u : E → F} (hu : ContDiffOn ℝ 2 u Ω) (h₀ : ∀ x ∈ frontier Ω, ∃ L, Tendsto u (𝓝[Ω] x) (𝓝 L))
    (h₁ : ∀ x ∈ frontier Ω, ∃ L, Tendsto (fderiv ℝ u) (𝓝[Ω] x) (𝓝 L))
    (h₂ : ∀ x ∈ frontier Ω, ∃ L, Tendsto (fderiv ℝ (fderiv ℝ u)) (𝓝[Ω] x) (𝓝 L)) :
    ∃ w : E → F, ContDiff ℝ 2 w ∧ EqOn w u Ω := by
  obtain ⟨w, hw, hwu⟩ := h.exists_contDiff_eqOn_closure le_rfl (h.contDiffOn_extendFrom hu h₀ h₁ h₂)
  exact ⟨w, hw, fun x hx => (hwu (subset_closure hx)).trans
    (extendFrom_extends hu.continuousOn x hx)⟩

/-- **Local `C^{1,β}` extension across a `C²` graph.** Let `γ` be `C²` and invariant along the
unit vector `ν`, let `R = {γ ≤ ⟪·, ν⟫}` be the closed region on or above its graph, and let
`z ∈ V` lie on the graph, `V` open. If `u` is `C¹` on `V ∩ R`, with derivative `D x` within `R`
and `D` `β`-Hölder on `V ∩ R`, then near `z` the function `u` agrees on `R` with a function that
is `C¹` near `z` with `β`-Hölder derivative. The region is flattened by the shear
`y ↦ y + γ y ν`, and the two-term reflection extends across the flattened boundary
(`TauCeti.HalfSpaceExtension.exists_local_contDiff_holderOnWith_extension_halfSpace`). -/
private theorem exists_contDiffOn_holderOnWith_fderiv_eqOn_setOf_le_inner [FiniteDimensional ℝ E]
    {ν : E} {γ : E → ℝ} (hν : ‖ν‖ = 1) (hγ : ContDiff ℝ 2 γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) {V : Set E} (hV : IsOpen V) {u : E → F}
    {D : E → E →L[ℝ] F} (hu : ContDiffOn ℝ 1 u (V ∩ {x | γ x ≤ ⟪x, ν⟫_ℝ}))
    (hD : ∀ x ∈ V ∩ {x | γ x ≤ ⟪x, ν⟫_ℝ}, HasFDerivWithinAt u (D x) {x | γ x ≤ ⟪x, ν⟫_ℝ} x)
    {β C : ℝ≥0} (hβ : β ≤ 1) (hH : HolderOnWith C β D (V ∩ {x | γ x ≤ ⟪x, ν⟫_ℝ})) {z : E}
    (hzV : z ∈ V) (hz : ⟪z, ν⟫_ℝ = γ z) :
    ∃ U ∈ 𝓝 z, ∃ g : E → F, ContDiffOn ℝ 1 g U ∧ (∃ K, HolderOnWith K β (fderiv ℝ g) U) ∧
      EqOn g u (U ∩ {x | γ x ≤ ⟪x, ν⟫_ℝ}) := by
  obtain ⟨χ, ψ, hχc, hψc, hχψ, hψ1, hχ1⟩ := TauCeti.exists_contDiff_flattening hν hγ hγν
  have hχR (y) (hy : 0 ≤ y.1) : γ (χ y) ≤ ⟪χ y, ν⟫_ℝ := by linarith [hχ1 y]
  set p := ψ z
  have hp : p.1 = 0 := by rw [hψ1, hz, sub_self]
  have hχp : χ p = z := hχψ z
  -- The flattened function `u ∘ χ` and its derivative within the upper half-space.
  set Up := TauCeti.HalfSpaceExtension.upperHalfSpace
    (LinearMap.ker ((innerSL ℝ ν : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ))
  have hmaps : MapsTo χ (Up ∩ χ ⁻¹' V) (V ∩ {x | γ x ≤ ⟪x, ν⟫_ℝ}) := fun y hy =>
    ⟨hy.2, hχR y (TauCeti.HalfSpaceExtension.mem_upperHalfSpace.1 hy.1)⟩
  have hv : ContDiffOn ℝ 1 (u ∘ χ) (Up ∩ χ ⁻¹' V) :=
    hu.comp (hχc.of_le (by norm_num)).contDiffOn hmaps
  have hv' (y) (hy : y ∈ Up ∩ χ ⁻¹' V) :
      HasFDerivWithinAt (u ∘ χ) ((D (χ y)).comp (fderiv ℝ χ y)) Up y :=
    (hD _ (hmaps hy)).comp y ((hχc.differentiable (by norm_num) y).hasFDerivAt.hasFDerivWithinAt)
      fun y' hy' => hχR y' (TauCeti.HalfSpaceExtension.mem_upperHalfSpace.1 hy')
  have hχV : ∀ᶠ y in 𝓝[Up] p, χ y ∈ V ∩ {x | γ x ≤ ⟪x, ν⟫_ℝ} := by
    filter_upwards [nhdsWithin_le_nhds (hχc.continuous.continuousAt.preimage_mem_nhds
      (hχp ▸ hV.mem_nhds hzV)), self_mem_nhdsWithin] with y hy hyU
    exact ⟨hy, hχR y (TauCeti.HalfSpaceExtension.mem_upperHalfSpace.1 hyU)⟩
  obtain ⟨ρ₁, hρ₁, K₁, hK₁⟩ :=
    TauCeti.exists_holderOnWith_comp_comp_fderiv hχc.contDiffAt hβ hH hχV
  obtain ⟨δ, hδ, G, hG, ⟨K₂, hK₂⟩, hGv⟩ :=
    TauCeti.HalfSpaceExtension.exists_local_contDiff_holderOnWith_extension_halfSpace
      (hV.preimage hχc.continuous) hv hv' hp (by rw [mem_preimage, hχp]; exact hzV) hρ₁
      (hK₁.mono fun y hy => ⟨hy.2, hy.1⟩)
  -- Back in `E`, the extension is `G ∘ ψ`.
  have hψp : ∀ᶠ x in 𝓝[univ] z, ψ x ∈ ball p δ := by
    rw [nhdsWithin_univ]
    exact hψc.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds p hδ)
  obtain ⟨ρ₂, hρ₂, K₃, hK₃⟩ :=
    TauCeti.exists_holderOnWith_comp_comp_fderiv hψc.contDiffAt hβ hK₂ hψp
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds z hρ₂)
    (hψc.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds p hδ)))
  have hGψ : ContDiff ℝ 1 (G ∘ ψ) := hG.comp (hψc.of_le (by norm_num))
  refine ⟨ball z ρ, ball_mem_nhds z hρ, G ∘ ψ, hGψ.contDiffOn, ⟨K₃, ?_⟩, fun x hx => ?_⟩
  · refine (hK₃.mono fun x hx => ⟨(hρs hx).1, mem_univ x⟩).congr fun x _ => ?_
    exact (fderiv_comp x (hG.differentiable one_ne_zero _)
      (hψc.differentiable (by norm_num) x)).symm
  · have hψU : ψ x ∈ Up ∩ ball p δ :=
      ⟨TauCeti.HalfSpaceExtension.mem_upperHalfSpace.2 (by rw [hψ1]; linarith [hx.2.out]),
        (hρs hx.1).2⟩
    simpa only [Function.comp_apply, hχψ] using hGv hψU

/-- A function that is `C¹` on a set `Ω` with `C^{2,α}` boundary, with limits at the frontier and
derivative `β`-Hölder on `Ω` near every point of `closure Ω`, `0 < β`, extends to a `C¹` function
on `closure Ω`: its continuous extension `extendFrom Ω u` has derivative `extendFrom Ω (fderiv ℝ u)`
within `closure Ω`, and that derivative is `β`-Hölder on `closure Ω` near every point of it. -/
private theorem contDiffOn_extendFrom_and_holderOnWith [CompleteSpace F]
    (h : Ω.HasC2HolderBoundary α) {β : ℝ≥0} (hβ0 : 0 < β) {u : E → F}
    (hu : ContDiffOn ℝ 1 u Ω) (h₀ : ∀ x ∈ frontier Ω, ∃ L, Tendsto u (𝓝[Ω] x) (𝓝 L))
    (hH : ∀ x ∈ closure Ω, ∃ r > 0, ∃ C, HolderOnWith C β (fderiv ℝ u) (ball x r ∩ Ω)) :
    ContDiffOn ℝ 1 (extendFrom Ω u) (closure Ω) ∧ (∀ x ∈ closure Ω,
      HasFDerivWithinAt (extendFrom Ω u) (extendFrom Ω (fderiv ℝ u) x) (closure Ω) x) ∧
      ∀ x ∈ closure Ω, ∃ r > 0, ∃ C,
        HolderOnWith C β (extendFrom Ω (fderiv ℝ u)) (ball x r ∩ closure Ω) := by
  have hΩ := h.isOpen
  set D := extendFrom Ω (fderiv ℝ u)
  have hu₁ : ContinuousOn (fderiv ℝ u) Ω := hu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have heq₀ : EqOn (extendFrom Ω u) u Ω := extendFrom_extends hu.continuousOn
  have heq₁ : EqOn D (fderiv ℝ u) Ω := extendFrom_extends hu₁
  -- The Hölder bounds give limits of the derivative at the frontier.
  have h₁ (x : E) (hx : x ∈ frontier Ω) : ∃ L, Tendsto (fderiv ℝ u) (𝓝[Ω] x) (𝓝 L) := by
    obtain ⟨r, hr, C, hC⟩ := hH x (frontier_subset_closure hx)
    have := hC.tendsto_extendFrom hβ0
      (isOpen_ball.inter_closure ⟨mem_ball_self hr, frontier_subset_closure hx⟩)
    exact ⟨_, by rwa [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds x hr))] at this⟩
  have hc₀ := hu.continuousOn.continuousOn_extendFrom_closure h₀
  have hc₁ := hu₁.continuousOn_extendFrom_closure h₁
  have hd₀ (x : E) (hx : x ∈ Ω) : HasFDerivAt (extendFrom Ω u) (D x) x := by
    rw [heq₁ hx]
    exact ((hu.differentiableOn one_ne_zero x hx).differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
      |>.congr_of_eventuallyEq (eventually_of_mem (hΩ.mem_nhds hx) heq₀)
  have hderiv (x : E) (hx : x ∈ closure Ω) :
      HasFDerivWithinAt (extendFrom Ω u) (D x) (closure Ω) x :=
    h.hasFDerivWithinAt_closure hc₀ hc₁ hd₀ hx
  refine ⟨?_, hderiv, fun x hx => ?_⟩
  · rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    exact fun x hx => ⟨closure Ω, by rw [insert_eq_of_mem hx]; exact self_mem_nhdsWithin,
      by simp, _, hderiv, contDiffOn_zero.2 hc₁⟩
  -- `D` is `β`-Hölder near every point of `closure Ω`, up to the frontier.
  obtain ⟨r, hr, C, hC⟩ := hH x hx
  exact ⟨r, hr, C, (hC.congr (heq₁.symm.mono inter_subset_right)).of_subset_closure
    isOpen_ball.inter_closure fun y hy => (hc₁ y hy.2).mono (inter_subset_right.trans
      subset_closure)⟩

/-- **Extension of `C^{1,β}` functions from a domain with `C^{2,α}` boundary.** In a
finite-dimensional space, let `u` be `C¹` on a set `Ω` with `C^{2,α}` boundary, with a limit at
every frontier point, and suppose that near every point of `closure Ω` the derivative of `u` is
`β`-Hölder on `Ω`, where `0 < β ≤ 1`. Then `u` is the restriction to `Ω` of a function `w` that is
`C¹` on the whole space and whose derivative is `β`-Hölder on a ball around every point. This is
the extension lemma for `C^{1,β}` functions on `C^{2,α}` domains (Gilbarg–Trudinger, Lemma 6.37,
for `k = 1`), with local Hölder bounds. -/
theorem exists_contDiff_eqOn_and_holderOnWith_fderiv [FiniteDimensional ℝ E] [CompleteSpace F]
    (h : Ω.HasC2HolderBoundary α) {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {u : E → F}
    (hu : ContDiffOn ℝ 1 u Ω) (h₀ : ∀ x ∈ frontier Ω, ∃ L, Tendsto u (𝓝[Ω] x) (𝓝 L))
    (hH : ∀ x ∈ closure Ω, ∃ r > 0, ∃ C, HolderOnWith C β (fderiv ℝ u) (ball x r ∩ Ω)) :
    ∃ w : E → F, ContDiff ℝ 1 w ∧ EqOn w u Ω ∧
      ∀ x, ∃ r > 0, ∃ C, HolderOnWith C β (fderiv ℝ w) (ball x r) := by
  have hΩ := h.isOpen
  obtain ⟨hū, hderiv, hDH⟩ := h.contDiffOn_extendFrom_and_holderOnWith hβ0 hu h₀ hH
  have heq₀ : EqOn (extendFrom Ω u) u Ω := extendFrom_extends hu.continuousOn
  -- Near every point of `closure Ω`, `extendFrom Ω u` has a local `C^{1,β}` extension.
  have hloc (x : E) (hx : x ∈ closure Ω) : ∃ U ∈ 𝓝 x, ∃ g : E → F, ContDiffOn ℝ 1 g U ∧
      (∃ C, HolderOnWith C β (fderiv ℝ g) U) ∧ EqOn g (extendFrom Ω u) (closure Ω ∩ U) := by
    rcases (closure_eq_self_union_frontier Ω).subset hx with hxΩ | hxf
    -- On `Ω`, `u` extends itself.
    · obtain ⟨r, hr, C, hC⟩ := hH x hx
      exact ⟨ball x r ∩ Ω, inter_mem (ball_mem_nhds x hr) (hΩ.mem_nhds hxΩ), u,
        hu.mono inter_subset_right, ⟨C, hC⟩, fun y hy => (heq₀ hy.2.2).symm⟩
    -- At the frontier, extend across the graph of a boundary patch.
    obtain ⟨ν, γ, r, hν, hγ, hγν, hr, -, hcl, hxγ⟩ := h.exists_patch hxf
    obtain ⟨r', hr', C, hC⟩ := hDH x hx
    have hVcl : ball x (min r r') ∩ {y | γ y ≤ ⟪y, ν⟫_ℝ} ⊆ ball x r ∩ closure Ω := fun y hy =>
      hcl.symm.subset ⟨ball_subset_ball (min_le_left _ _) hy.1, hy.2⟩
    have hDR (y : E) (hy : y ∈ ball x (min r r') ∩ {y | γ y ≤ ⟪y, ν⟫_ℝ}) :
        HasFDerivWithinAt (extendFrom Ω u) (extendFrom Ω (fderiv ℝ u) y)
          {y | γ y ≤ ⟪y, ν⟫_ℝ} y := by
      have hyb : ball x r ∈ 𝓝 y := isOpen_ball.mem_nhds (ball_subset_ball (min_le_left _ _) hy.1)
      rw [← hasFDerivWithinAt_inter hyb, inter_comm, ← hcl, inter_comm,
        hasFDerivWithinAt_inter hyb]
      exact hderiv y (hVcl hy).2
    obtain ⟨U, hU, g, hg, hgH, hgu⟩ := exists_contDiffOn_holderOnWith_fderiv_eqOn_setOf_le_inner
      hν hγ hγν isOpen_ball (hū.mono fun y hy => (hVcl hy).2) hDR hβ1
      (hC.mono fun y hy => ⟨ball_subset_ball (min_le_right _ _) hy.1, (hVcl hy).2⟩)
      (mem_ball_self (lt_min hr hr')) hxγ
    exact ⟨U ∩ ball x r, inter_mem hU (ball_mem_nhds x hr), g, hg.mono inter_subset_left,
      hgH.imp fun K hK => hK.mono inter_subset_left,
      fun y hy => hgu ⟨hy.2.1, (hcl.subset ⟨hy.2.2, hy.1⟩).2⟩⟩
  obtain ⟨w, hw, hwu, hwH⟩ :=
    isClosed_closure.exists_contDiff_eqOn_and_holderOnWith_fderiv hβ1 hloc
  exact ⟨w, hw, fun y hy => (hwu (subset_closure hy)).trans (heq₀ hy), hwH⟩

end Set.HasC2HolderBoundary

namespace TauCeti.CkHolderSpaceOn

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Elements of `C^{2,α}(Ω)` extend to the whole space.** Let `Ω` be a bounded open set with
`C^{2,β}` boundary in a finite-dimensional real inner product space and let `0 < α`. Every element
of `C^{2,α}(Ω)` with values in a Banach space is the restriction to `Ω` of a function that is `C²`
on the whole space. -/
theorem exists_contDiff_eq [FiniteDimensional ℝ E] [CompleteSpace F] {α β : ℝ≥0}
    {Ω : TopologicalSpace.Opens E}
    (hΩ : (Ω : Set E).HasC2HolderBoundary β) (hb : Bornology.IsBounded (Ω : Set E)) (hα : 0 < α)
    (f : CkHolderSpaceOn 2 α Ω F) : ∃ w : E → F, ContDiff ℝ 2 w ∧ ∀ x : Ω, w x = f x := by
  have hg : ContDiffOn ℝ 2 f.extend Ω := f.contDiffOn_extend
  -- The value and the first two derivatives are bounded by the norm of `f`.
  have hbd (i : ℕ) (hi : i ≤ 2) (x : E) (hx : x ∈ (Ω : Set E)) :
      ‖_root_.iteratedFDeriv ℝ i f.extend x‖ ≤ ‖f‖₊ := f.norm_iteratedFDeriv_extend_le hi ⟨x, hx⟩
  have hΩo := hΩ.isOpen
  have hg₁ : ContDiffOn ℝ 1 (fderiv ℝ f.extend) Ω := hg.fderiv_of_isOpen hΩo (by norm_num)
  -- The value and the first derivative are uniformly continuous: nearby points of the Lipschitz
  -- domain `Ω` are joined inside it by short chains of segments.
  have huc : UniformContinuousOn f.extend Ω ∧ UniformContinuousOn (fderiv ℝ f.extend) Ω := by
    rcases Nat.eq_zero_or_eq_succ_pred (Module.finrank ℝ E) with hE | hE
    -- In dimension zero, every function is constant.
    · have : Subsingleton E := Module.finrank_zero_iff.1 hE
      exact ⟨(uniformContinuous_of_const fun a b =>
          congrArg f.extend (Subsingleton.elim a b)).uniformContinuousOn,
        (uniformContinuous_of_const fun a b =>
          congrArg (fderiv ℝ f.extend) (Subsingleton.elim a b)).uniformContinuousOn⟩
    have hL := hΩ.hasLipschitzGraphBoundary.isLipschitzDomain hE
    -- The constant quantifies over codomains in one universe, so it is obtained once for `F` and
    -- once for `E →L[ℝ] F`.
    obtain ⟨C₀, hC₀⟩ := hL.exists_holderOnWith_of_norm_fderiv_le hb (α := 1) le_rfl
    obtain ⟨C₁, hC₁⟩ := hL.exists_holderOnWith_of_norm_fderiv_le hb (α := 1) le_rfl
    exact ⟨(hC₀ (g := f.extend) (M := ‖f‖₊) (L := ‖f‖₊)
        (fun x hx => (hg.differentiableOn (by norm_num) x hx).differentiableAt (hΩo.mem_nhds hx))
        (fun x hx => by simpa using hbd 0 (by norm_num) x hx)
        (fun x hx => by simpa using hbd 1 (by norm_num) x hx)).uniformContinuousOn one_pos,
      (hC₁ (g := fderiv ℝ f.extend) (M := ‖f‖₊) (L := ‖f‖₊)
        (fun x hx => (hg₁.differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx))
        (fun x hx => by simpa using hbd 1 (by norm_num) x hx)
        (fun x hx => by simpa [norm_fderiv_fderiv] using hbd 2 le_rfl x hx)).uniformContinuousOn
        one_pos⟩
  obtain ⟨huc₀, huc₁⟩ := huc
  -- The second derivative is `α`-Hölder.
  have huc₂ : UniformContinuousOn (fderiv ℝ (fderiv ℝ f.extend)) Ω :=
    ((holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).2
      f.holderOnWith_iteratedFDeriv_extend).uniformContinuousOn hα
  obtain ⟨w, hw, hwf⟩ := hΩ.exists_contDiff_eqOn_of_tendsto hg
    (fun x hx => huc₀.exists_tendsto_nhdsWithin (frontier_subset_closure hx))
    (fun x hx => huc₁.exists_tendsto_nhdsWithin (frontier_subset_closure hx))
    (fun x hx => huc₂.exists_tendsto_nhdsWithin (frontier_subset_closure hx))
  exact ⟨w, hw, fun x => (hwf x.property).trans (f.extend_apply x)⟩

/-- **Elements of `C^{2,α}(Ω)` vanishing on `∂Ω` extend to the whole space.** Let `Ω` be a bounded
open set with `C^{2,β}` boundary in a finite-dimensional real inner product space and let `0 < α`.
Every element `f` of `C^{2,α}(Ω)` vanishing on the frontier of `Ω` is the restriction to `Ω` of a
function `w` that is `C²` on the whole space, vanishes on the frontier of `Ω`, and whose second
derivative is `α`-Hölder on `closure Ω` with constant the Hölder seminorm of the second derivative
field of `f`. These are the hypotheses of global estimates for the Dirichlet problem stated for
functions `C²` near `closure Ω`. -/
theorem exists_contDiff_eq_of_mem_vanishingOnFrontierSubmodule [FiniteDimensional ℝ E]
    [CompleteSpace F] {α β : ℝ≥0} {Ω : TopologicalSpace.Opens E}
    (hΩ : (Ω : Set E).HasC2HolderBoundary β) (hb : Bornology.IsBounded (Ω : Set E)) (hα : 0 < α)
    {f : CkHolderSpaceOn 2 α Ω F} (hf : f ∈ vanishingOnFrontierSubmodule 2 α Ω F) :
    ∃ w : E → F, ContDiff ℝ 2 w ∧ (∀ x : Ω, w x = f x) ∧ (∀ z ∈ frontier (Ω : Set E), w z = 0) ∧
      HolderOnWith (nnHolderNorm α (f.iteratedFDeriv (Fin.last 2) : Ω → E [×2]→L[ℝ] F)) α
        (_root_.iteratedFDeriv ℝ 2 w) (closure Ω) := by
  obtain ⟨w, hw, hwf⟩ := exists_contDiff_eq hΩ hb hα f
  refine ⟨w, hw, hwf, fun z hz => ?_, ?_⟩
  · -- `w` and the extension by zero of `f` agree on `Ω` and are continuous on `closure Ω`.
    have hEq : Set.EqOn w f.extend (closure Ω) :=
      Set.EqOn.of_subset_closure (fun y hy => by rw [hwf ⟨y, hy⟩, f.extend_apply_of_mem hy])
        hw.continuous.continuousOn (continuousOn_extend_closure hf) subset_closure le_rfl
    exact (hEq (frontier_subset_closure hz)).trans (f.extend_apply_of_mem_frontier hz)
  · exact (f.holderOnWith_iteratedFDeriv hwf).of_subset_closure le_rfl fun z _ =>
      (hw.continuous_iteratedFDeriv le_rfl).continuousWithinAt

end TauCeti.CkHolderSpaceOn
