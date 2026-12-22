/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Locally uniform convergence on the upper half-plane

Every point of the open upper half-plane `{z | 0 < Im z}` has a neighbourhood inside a closed
half-plane `{z | η ≤ Im z}` with `η > 0`. So a family of functions that converges uniformly on each
such closed half-plane converges locally uniformly on the open upper half-plane
(`TauCeti.tendstoLocallyUniformlyOn_of_forall_tendstoUniformlyOn_le_im`).
-/

public section

open Complex Filter Set

namespace TauCeti

/-- A family converging uniformly on every half-plane `{z | η ≤ Im z}` with `η > 0` converges
locally uniformly on the open upper half-plane. -/
theorem tendstoLocallyUniformlyOn_of_forall_tendstoUniformlyOn_le_im {ι β : Type*}
    [UniformSpace β] {l : Filter ι} {F : ι → ℂ → β} {f : ℂ → β}
    (h : ∀ η > 0, TendstoUniformlyOn F f l {z | η ≤ z.im}) :
    TendstoLocallyUniformlyOn F f l {z | 0 < z.im} := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun z (hz : 0 < z.im) ↦
    ⟨{w | z.im / 2 ≤ w.im}, mem_nhdsWithin_of_mem_nhds ?_, h _ (half_pos hz)⟩
  exact mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds (half_lt_self hz))
    fun _ hw ↦ le_of_lt hw

end TauCeti
