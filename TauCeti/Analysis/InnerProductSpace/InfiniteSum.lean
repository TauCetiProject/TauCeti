/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Inner products of infinite sums

The inner product is continuous and additive in each variable, so it commutes with convergent sums
in either variable. The index types and the summation filters are arbitrary, so conditionally
convergent series are covered, and no completeness is needed.

## Main results

* `HasSum.inner_right`, `HasSum.inner_left`: summing in one variable of the inner product.
* `Summable.inner_tsum_tsum`: the inner product of two sums as an iterated sum.
-/

public section

open scoped InnerProductSpace

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The inner product commutes with a convergent sum in its second variable. -/
theorem HasSum.inner_right {L : SummationFilter ι} {f : ι → E} {w : E} (hf : HasSum f w L) (x : E) :
    HasSum (fun i ↦ ⟪x, f i⟫_𝕜) ⟪x, w⟫_𝕜 L := by
  simpa only [innerSL_apply_apply] using hf.mapL (innerSL 𝕜 x)

/-- The inner product commutes with a convergent sum in its first variable. -/
theorem HasSum.inner_left {L : SummationFilter ι} {f : ι → E} {w : E} (hf : HasSum f w L) (x : E) :
    HasSum (fun i ↦ ⟪f i, x⟫_𝕜) ⟪w, x⟫_𝕜 L := by
  simpa only [innerSLFlip_apply_apply] using hf.mapL (innerSLFlip 𝕜 x)

/-- The inner product of two sums is the iterated sum of the inner products. -/
theorem Summable.inner_tsum_tsum {L : SummationFilter ι} {M : SummationFilter κ} [L.NeBot]
    [M.NeBot] {f : ι → E} {g : κ → E} (hf : Summable f L) (hg : Summable g M) :
    ⟪∑'[L] i, f i, ∑'[M] j, g j⟫_𝕜 = ∑'[L] i, ∑'[M] j, ⟪f i, g j⟫_𝕜 :=
  (hf.hasSum.inner_left _).tsum_eq.symm.trans <|
    tsum_congr fun i ↦ (hg.hasSum.inner_right (f i)).tsum_eq.symm
