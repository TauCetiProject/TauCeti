/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Holder.Interpolation

/-!
# Interpolation of the first derivative along a complex segment

If a function `f` of a complex variable is bounded by `A` and its second derivative by `B` on a
segment of length `δ` starting at `r`, then `‖f' r‖ ≤ 2 A / h + B h` for every step `h ≤ δ / 2`
(`TauCeti.norm_deriv_le_of_segment`). This is the interpolation inequality
`HolderOnWith.norm_le_of_hasDerivWithinAt_Icc` for the restriction of `f` to the segment. Choosing
`h` to balance the two terms bounds the first derivative of a small function with a controlled
second derivative; this is how decay of a family of functions passes to its derivatives in a
complex parameter.
-/

public section

open Set
open scoped NNReal

namespace TauCeti

/-- **Interpolation along a segment of parameters.** If `‖f‖ ≤ A` and `‖f''‖ ≤ B` on a segment of
length `δ` starting at `r`, then `‖f' r‖ ≤ 2 A / h + B h` for every step `h ≤ δ / 2`. -/
theorem norm_deriv_le_of_segment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f f' f'' : ℂ → F} {r v : ℂ} (hv : ‖v‖ = 1) {δ A B h : ℝ}
    (hf : ∀ t ∈ Icc 0 δ, HasDerivAt f (f' (r + t * v)) (r + t * v))
    (hf' : ∀ t ∈ Icc 0 δ, HasDerivAt f' (f'' (r + t * v)) (r + t * v))
    (hA : ∀ t ∈ Icc 0 δ, ‖f (r + t * v)‖ ≤ A) (hB : ∀ t ∈ Icc 0 δ, ‖f'' (r + t * v)‖ ≤ B)
    (hh : 0 < h) (hδ : 2 * h ≤ δ) : ‖f' r‖ ≤ 2 * A / h + B * h := by
  have hline (t : ℝ) : HasDerivAt (fun t : ℝ ↦ r + t * v) v t := by
    simpa using ((HasDerivAt.ofReal_comp (hasDerivAt_id t)).mul_const v).const_add r
  have hd {g g' : ℂ → F} (hg : ∀ t ∈ Icc 0 δ, HasDerivAt g (g' (r + t * v)) (r + t * v)) (t : ℝ)
      (ht : t ∈ Icc 0 δ) : HasDerivWithinAt (fun t : ℝ ↦ g (r + t * v)) (v • g' (r + t * v))
        (Icc 0 δ) t := ((hg t ht).scomp t (hline t)).hasDerivWithinAt
  have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, by linarith⟩
  lift B to ℝ≥0 using (norm_nonneg _).trans (hB 0 h0)
  have hL : LipschitzOnWith B (fun t : ℝ ↦ v • f' (r + t * v)) (Icc 0 δ) := by
    refine (convex_Icc 0 δ).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun t : ℝ ↦ v • v • f'' (r + t * v)) (fun t ht ↦ (hd hf' t ht).const_smul v)
      fun t ht ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, norm_smul, norm_smul, hv, one_mul, one_mul]
    exact hB t ht
  have key := HolderOnWith.norm_le_of_hasDerivWithinAt_Icc (holderOnWith_one.2 hL) (hd hf) hA hh
    (by simpa using hδ) h0
  simpa [norm_smul, hv] using key

end TauCeti
