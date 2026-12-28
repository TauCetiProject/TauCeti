/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Meromorphic
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Sections of a line bundle with meromorphic coordinates

Let `s` be a section of a holomorphic line bundle `L` on a Riemann surface whose coordinate in the
trivialization at a point `x` is meromorphic at `x`. Then `s` is holomorphic on a punctured
neighbourhood of `x` (`TauCeti.RiemannSurface.eventually_contMDiffAt_mk_of_meromorphicAt`) and,
if that coordinate has finite order at `x`, nonzero there
(`TauCeti.RiemannSurface.eventually_ne_zero_of_meromorphicOrderAt_ne_top`). The order is `⊤`
exactly when `s` vanishes on a punctured neighbourhood of `x`
(`TauCeti.RiemannSurface.meromorphicOrderAt_trivializationAt_eq_top_iff`), and it is `0` where `s`
is continuous and nonzero (`TauCeti.RiemannSurface.meromorphicOrderAt_trivializationAt_eq_zero`).
-/

public section

open Bundle Filter Topology
open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {L : X → Type*} [TopologicalSpace (TotalSpace ℂ L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle ℂ L] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [VectorBundle ℂ ℂ L]
  {s : ∀ x, L x} {x : X}

/-- A section of `L` whose coordinate in the trivialization at `x` is meromorphic at `x` is
holomorphic on a punctured neighbourhood of `x`. -/
theorem eventually_contMDiffAt_mk_of_meromorphicAt [IsManifold 𝓘(ℂ) 1 X]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ)]
    (hs : MeromorphicAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x) :
    ∀ᶠ y in 𝓝[≠] x,
      ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ)) ω (fun z ↦ TotalSpace.mk' ℂ z (s z)) y := by
  filter_upwards [hs.eventually_contMDiffAt, nhdsWithin_le_nhds
    ((trivializationAt ℂ L x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ L x))]
    with y hy hyb
  exact ((trivializationAt ℂ L x).contMDiffAt_section_iff hyb).2 hy

/-- A section of `L` whose coordinate in the trivialization at `x` is meromorphic at `x`, of finite
order, does not vanish on a punctured neighbourhood of `x`. -/
theorem eventually_ne_zero_of_meromorphicOrderAt_ne_top
    (hs : MeromorphicAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x)
    (ho : meromorphicOrderAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x ≠ ⊤) :
    ∀ᶠ y in 𝓝[≠] x, s y ≠ 0 := by
  filter_upwards [hs.eventually_ne_zero ho, nhdsWithin_le_nhds
    ((trivializationAt ℂ L x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ L x))]
    with y hy hyb h
  exact hy ((Trivialization.snd_apply_eq_zero_iff ℂ _ hyb).2 h)

/-- The coordinate of a section of `L` in the trivialization at `x` has order `⊤` at `x` exactly
when the section vanishes on a punctured neighbourhood of `x`. -/
theorem meromorphicOrderAt_trivializationAt_eq_top_iff :
    meromorphicOrderAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x = ⊤ ↔
      ∀ᶠ y in 𝓝[≠] x, s y = 0 := by
  rw [meromorphicOrderAt_eq_top_iff]
  refine eventually_congr ?_
  filter_upwards [nhdsWithin_le_nhds
    ((trivializationAt ℂ L x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ L x))]
    with y hyb
  exact Trivialization.snd_apply_eq_zero_iff ℂ _ hyb

/-- A section of `L` which is continuous and nonzero at `x` has a coordinate of order `0` at `x` in
the trivialization at `x`. -/
theorem meromorphicOrderAt_trivializationAt_eq_zero
    (hs : ContinuousAt (fun z ↦ TotalSpace.mk' ℂ z (s z)) x) (hx : s x ≠ 0) :
    meromorphicOrderAt (fun z ↦ (trivializationAt ℂ L x ⟨z, s z⟩).2) x = 0 :=
  meromorphicOrderAt_eq_zero_of_continuousAt ((FiberBundle.continuousAt_totalSpace ℂ _).1 hs).2
    fun h ↦ hx ((Trivialization.snd_apply_eq_zero_iff ℂ _
      (mem_baseSet_trivializationAt ℂ L x)).1 h)

end TauCeti.RiemannSurface
