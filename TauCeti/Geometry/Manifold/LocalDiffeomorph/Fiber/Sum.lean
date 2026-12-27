/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Sums over the fibres of a local diffeomorphism

Let `p : M → N` be a `C^n` local diffeomorphism of Hausdorff manifolds with weakly locally compact
base, and let `f` be a function on `M` whose topological support meets the preimage of each compact
set in a compact set. Near each point `x₀` of `N`, the sum of `f` over the fibres of `p` is a fixed
finite sum of `f` composed with local inverses of `p`
(`IsLocalHomeomorph.eventually_finsum_mem_preimage_singleton_eq_sum`). So the fibre sum is `C^n` at
`x₀` as soon as `f` is `C^n` at every point of the fibre over `x₀`
(`IsLocalDiffeomorph.contMDiffAt_finsum_mem_preimage_singleton`). This is the smooth counterpart of
`IsLocalHomeomorph.continuous_finsum_mem_preimage_singleton`.
-/

public section

open Set Topology
open scoped Manifold ContDiff

namespace IsLocalDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners 𝕜 E'' H''}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H' M] [TopologicalSpace N] [ChartedSpace H N]
  [T2Space M] [T2Space N] [WeaklyLocallyCompactSpace N] {n : ℕ∞ω}
  {G : Type*} [AddCommMonoid G] [TopologicalSpace G] [ChartedSpace H'' G] [ContMDiffAdd I'' n G]

/-- **Sums over the fibres of a local diffeomorphism are `C^n`.** Let `p` be a `C^n` local
diffeomorphism of Hausdorff manifolds with weakly locally compact base, and let `f` be a function
whose topological support meets the preimage of each compact set in a compact set. If `f` is `C^n`
at every point of the fibre over `x₀`, then its sum over the fibres of `p` is `C^n` at `x₀`. The
values lie in any additive monoid with `C^n` addition. -/
theorem contMDiffAt_finsum_mem_preimage_singleton {p : M → N} (hp : IsLocalDiffeomorph J I n p)
    {f : M → G} (hf : ∀ ⦃K : Set N⦄, IsCompact K → IsCompact (p ⁻¹' K ∩ tsupport f)) {x₀ : N}
    (hfx : ∀ a, p a = x₀ → ContMDiffAt J I'' n f a) :
    ContMDiffAt I I'' n (fun y ↦ ∑ᶠ a ∈ p ⁻¹' {y}, f a) x₀ := by
  -- Near `x₀`, the fibre sum is a fixed finite sum of `f` composed with local inverses of `p`.
  obtain ⟨S, hS, hev⟩ := hp.isLocalHomeomorph.eventually_finsum_mem_preimage_singleton_eq_sum hf
    (σ := fun a ↦ (hp a).localInverse) (fun a ↦ (hp a).continuousAt_localInverse)
    (fun a ↦ (hp a).localInverse_left_inv (hp a).localInverse_mem_target)
    (fun a ↦ (hp a).localInverse_eventuallyEq_right) x₀
  refine (ContMDiffAt.sum fun a ha ↦ ?_).congr_of_eventuallyEq hev
  rw [← hS a ha]
  exact (hfx a (hS a ha)).comp_of_eq (hp a).contMDiffAt_localInverse
    ((hp a).localInverse_left_inv (hp a).localInverse_mem_target)

end IsLocalDiffeomorph
