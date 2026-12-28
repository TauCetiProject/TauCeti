/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Field

/-!
# Remainders are negligible against a divergent denominator

For a nonzero modulus `m`, the remainders `k i % m` of natural numbers are bounded, so their
quotients by any `g i → ∞` tend to `0`. Mathlib's `tendsto_mod_div_atTop_nhds_zero_nat` is the case
`k n = g n = n` in `ℝ`.

## Main results

* `Filter.Tendsto.natCast_mod_div_nhds_zero`: if `g i → ∞` and `m ≠ 0`, then `(k i % m) / g i → 0`.
-/

public section

open Filter Topology

/-- If `g i → ∞`, then the remainders of any natural numbers `k i` modulo a fixed `m ≠ 0` satisfy
`(k i % m) / g i → 0`. -/
theorem Filter.Tendsto.natCast_mod_div_nhds_zero {ι 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {l : Filter ι} {g : ι → 𝕜}
    (hg : Tendsto g l atTop) (k : ι → ℕ) {m : ℕ} (hm : m ≠ 0) :
    Tendsto (fun i ↦ ((k i % m : ℕ) : 𝕜) / g i) l (𝓝 0) :=
  tendsto_bdd_div_atTop_nhds_zero (.of_forall fun _ ↦ Nat.cast_nonneg _)
    (.of_forall fun i ↦ Nat.cast_le.2 (Nat.mod_lt (k i) (Nat.pos_of_ne_zero hm)).le) hg
