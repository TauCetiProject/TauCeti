/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Simultaneous geometric bands of positive functions

For `r > 1`, every positive element of an archimedean ordered semifield lies in exactly one
geometric band `(r ^ n, r ^ (n + 1)]` with `n : ℤ` (Mathlib's `exists_mem_Ioc_zpow`). Since there
are only countably many pairs of bands, two functions that are positive on a set of positive
measure lie simultaneously in a fixed pair of bands on a subset of positive measure
(`TauCeti.MeasureTheory.exists_measure_inter_preimage_Ioc_zpow_ne_zero`). No measurability is
needed, since the bands cover the set and null sets are closed under countable unions.
-/

public section

open MeasureTheory Set

namespace TauCeti

namespace MeasureTheory

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Simultaneous geometric bands.** If `f` and `g` are positive on a set `U` of positive measure
and `r > 1`, then for some integers `n` and `l` the points `x ∈ U` with
`f x ∈ (r ^ n, r ^ (n + 1)]` and `g x ∈ (r ^ l, r ^ (l + 1)]` form a set of positive measure. -/
theorem exists_measure_inter_preimage_Ioc_zpow_ne_zero {K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] [ExistsAddOfLE K] {U : Set Ω} {f g : Ω → K}
    (hU : μ U ≠ 0) (hf : ∀ x ∈ U, 0 < f x) (hg : ∀ x ∈ U, 0 < g x) {r : K} (hr : 1 < r) :
    ∃ n l : ℤ, μ (U ∩ f ⁻¹' Ioc (r ^ n) (r ^ (n + 1)) ∩ g ⁻¹' Ioc (r ^ l) (r ^ (l + 1))) ≠ 0 := by
  by_contra! hB
  refine hU (measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null fun k : ℤ × ℤ ↦ hB k.1 k.2))
  obtain ⟨n, hn⟩ := exists_mem_Ioc_zpow (hf x hx) hr
  obtain ⟨l, hl⟩ := exists_mem_Ioc_zpow (hg x hx) hr
  exact mem_iUnion.2 ⟨(n, l), ⟨hx, hn⟩, hl⟩

end MeasureTheory

end TauCeti
