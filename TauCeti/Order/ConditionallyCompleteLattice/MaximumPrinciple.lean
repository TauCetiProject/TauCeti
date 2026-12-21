/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Basic.Real.Pointwise

/-!
# A maximum principle for weighted averages of translates

Let `v` be a real function on a set `G`, bounded above, and suppose that for some `l` and finitely
many maps `r_i : G → G` with nonnegative weights `w_i` of total less than `l`,
`l · v(g) ≤ Σ_i w_i · v(r_i(g))` for every `g`. Then `v ≤ 0`: taking the supremum on both sides
gives `l · sup v ≤ (Σ_i w_i) · sup v`.

This is the maximum principle used for Hecke operators at a split place, where the weights are the
absolute values of the coefficients of the operator.

## Main results

* `TauCeti.nonpos_of_mul_le_sum_mul`: the maximum principle for nonnegative real weights.
* `TauCeti.nonpos_of_mul_le_sum_norm_mul`: the same with the weights `‖a_i‖` of elements `a_i` of a
  normed group.

## Provenance

Adapted from `New.SiegelWeil.maximum_principle` in `grh/src/Lib/Weil/Unramified/HeckeTransfer.lean`
of `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC). There the
weights are the norms of complex numbers; here they are any nonnegative reals.
-/

public section

open Finset

namespace TauCeti

variable {G ι : Type*} [Fintype ι] {v : G → ℝ} {l : ℝ}

/-- **Maximum principle.** Let `v` be a real function bounded above, and let finitely many maps
`r_i` and nonnegative weights `w_i` with `Σ_i w_i < l` satisfy `l · v(g) ≤ Σ_i w_i · v(r_i(g))`
for every `g`. Then `v ≤ 0`. -/
theorem nonpos_of_mul_le_sum_mul (hv : BddAbove (Set.range v)) (w : ι → ℝ) (r : ι → G → G)
    (hw : ∀ i, 0 ≤ w i) (hl : ∑ i, w i < l) (hle : ∀ g, l * v g ≤ ∑ i, w i * v (r i g))
    (g : G) : v g ≤ 0 := by
  have : Nonempty G := ⟨g⟩
  have hl₀ : 0 ≤ l := (sum_nonneg fun i _ ↦ hw i).trans hl.le
  -- Taking the supremum over `g` gives `l · sup v ≤ (Σ_i w_i) · sup v`, so `sup v ≤ 0`.
  have hsup : l * ⨆ g, v g ≤ (∑ i, w i) * ⨆ g, v g := by
    rw [Real.mul_iSup_of_nonneg hl₀, sum_mul]
    refine ciSup_le fun g ↦ (hle g).trans (sum_le_sum fun i _ ↦ ?_)
    exact mul_le_mul_of_nonneg_left (le_ciSup hv (r i g)) (hw i)
  nlinarith [le_ciSup hv g]

/-- **Maximum principle** with the weights `‖a_i‖`: if `v` is bounded above,
`Σ_i ‖a_i‖ < l` and `l · v(g) ≤ Σ_i ‖a_i‖ · v(r_i(g))` for every `g`, then `v ≤ 0`. -/
theorem nonpos_of_mul_le_sum_norm_mul {A : Type*} [SeminormedAddCommGroup A]
    (hv : BddAbove (Set.range v)) (a : ι → A) (r : ι → G → G) (hl : ∑ i, ‖a i‖ < l)
    (hle : ∀ g, l * v g ≤ ∑ i, ‖a i‖ * v (r i g)) (g : G) : v g ≤ 0 :=
  nonpos_of_mul_le_sum_mul hv (fun i ↦ ‖a i‖) r (fun _ ↦ norm_nonneg _) hl hle g

end TauCeti
