/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Germs with an expansion `z + a z ^ (n + 1) + ⋯`

Let `g` be a self-map of a nontrivially normed field with an expansion
`g z = z + a z ^ (n + 1) + o(z ^ (n + 1))` at `0`. This file collects what follows from the
expansion alone, and is shared by the local theory of parabolic fixed points.

## Main results

* `TauCeti.map_zero_of_isLittleO_sub_add_mul_pow`: `g` fixes `0`.
* `TauCeti.tendsto_sub_div_pow_of_isLittleO_sub_add_mul_pow`: the coefficient `a` is the limit of
  `(g z - z) / z ^ (n + 1)`.
* `TauCeti.hasDerivAt_one_of_isLittleO_sub_add_mul_pow`: if `n ≠ 0`, then `g` has derivative `1`
  at `0`.
* `TauCeti.map_nhds_zero_of_isLittleO_sub_add_mul_pow`: if moreover `g` is strictly differentiable
  at `0`, then it maps the neighbourhoods of `0` onto the neighbourhoods of `0`.
-/

public section

open Asymptotics Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ} {a : 𝕜} {g : 𝕜 → 𝕜}

/-- A germ `g z = z + a z ^ (n + 1) + ⋯` fixes `0`. -/
theorem map_zero_of_isLittleO_sub_add_mul_pow
    (hg : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) : g 0 = 0 := by
  simpa using (hg.bound one_pos).self_of_nhds

/-- The coefficient `a` of a germ `g z = z + a z ^ (n + 1) + ⋯` is the limit of
`(g z - z) / z ^ (n + 1)` at `0`. -/
theorem tendsto_sub_div_pow_of_isLittleO_sub_add_mul_pow
    (hg : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) :
    Tendsto (fun z => (g z - z) / z ^ (n + 1)) (𝓝[≠] 0) (𝓝 a) := by
  have h := (hg.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds).add_const a (x := 𝓝[≠] 0)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  field_simp
  ring

/-- A germ `g z = z + a z ^ (n + 1) + ⋯` with `n ≠ 0` has derivative `1` at `0`. -/
theorem hasDerivAt_one_of_isLittleO_sub_add_mul_pow (hn : n ≠ 0)
    (hg : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) :
    HasDerivAt g 1 0 := by
  have hpow : (fun z : 𝕜 => z ^ (n + 1)) =o[𝓝 0] fun z => z := by
    simpa using isLittleO_pow_pow (𝕜 := 𝕜) (show 1 < n + 1 by lia)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine ((hg.trans hpow).add (hpow.const_mul_left a)).congr_left fun z => ?_
  simp [map_zero_of_isLittleO_sub_add_mul_pow hg]
  ring

/-- A germ `g z = z + a z ^ (n + 1) + ⋯` with `n ≠ 0` that is strictly differentiable at `0` maps
the neighbourhoods of `0` onto the neighbourhoods of `0`. -/
theorem map_nhds_zero_of_isLittleO_sub_add_mul_pow [CompleteSpace 𝕜] (hn : n ≠ 0)
    (hg' : HasStrictDerivAt g (deriv g 0) 0)
    (hg : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) :
    map g (𝓝 0) = 𝓝 0 := by
  have h := hg'.map_nhds_eq
    (by simp [(hasDerivAt_one_of_isLittleO_sub_add_mul_pow hn hg).deriv])
  rwa [map_zero_of_isLittleO_sub_add_mul_pow hg] at h

end TauCeti
