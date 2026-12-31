/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Barrier.Basic
public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Newton.Decrement

/-!
# Dual local norms for self-concordant barriers

Let `F` be a `ν`-self-concordant barrier for `U` and let `x ∈ U`. The barrier condition
`DF(x)[v] ^ 2 ≤ ν * D²F(x)[v, v]` bounds the Newton decrement of `F` at `x`, that is, the dual local
norm of `DF(x)`, by `√ν`. It follows that, for a continuous linear functional `c` and `t > 0`, if
the Newton decrement of `t c + F` at `x` is at most `β`, then the dual local norm of `c` satisfies
`|c|⋆ₓ ≤ (β + √ν) / t`. In path-following methods this bounds from below the growth of the parameter
`t` in a step from `x`.

Where the second derivative of `F` is not invertible, the Newton decrements and the dual local norms
are `0` by convention, and the bounds are trivial.

## Main results

* `TauCeti.IsSelfConcordantBarrier.newtonDecrement_le_sqrt`: `λ(F, x) ≤ √ν`.
* `TauCeti.IsSelfConcordantBarrier.dualLocalNorm_le_div`: `|c|⋆ₓ ≤ (β + √ν) / t`.

## References

* Yu. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer Optimization and Its
  Applications 137, Springer, 2018: Definition 5.3.2, p. 369, and Lemma 5.3.2, (5.3.27), p. 380.
-/

public section

namespace TauCeti.IsSelfConcordantBarrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {U : Set E} {ν : ℝ}
  {x : E}

/-- The Newton decrement of a `ν`-self-concordant barrier is at most `√ν` at every point of `U`. -/
theorem newtonDecrement_le_sqrt (h : IsSelfConcordantBarrier F U ν) (hx : x ∈ U) :
    newtonDecrement F x ≤ √ν := by
  rw [newtonDecrement_eq_dualLocalNorm]
  refine dualLocalNorm_le_of_forall_abs_le (Real.sqrt_nonneg ν) fun v ↦ ?_
  rw [localNorm_def, ← Real.sqrt_mul' ν (h.fderiv_fderiv_self_nonneg hx v)]
  exact Real.abs_le_sqrt (h.sq_fderiv_le x hx v)

/-- **The dual local norm of the objective near the central path** (Nesterov, Lemma 5.3.2). Let `F`
be a `ν`-self-concordant barrier for `U`, let `x ∈ U`, and let `c` be a continuous linear functional
and `t > 0`. If the Newton decrement of `t c + F` at `x` is at most `β`, then the dual local norm
of `c` at `x` is at most `(β + √ν) / t`. -/
theorem dualLocalNorm_le_div (h : IsSelfConcordantBarrier F U ν) (hx : x ∈ U) {c : E →L[ℝ] ℝ}
    {t β : ℝ} (ht : 0 < t) (hβ : newtonDecrement (fun y ↦ t * c y + F y) x ≤ β) :
    dualLocalNorm F x c ≤ (β + √ν) / t := by
  have hF : ∀ᶠ y in nhds x, DifferentiableAt ℝ F y :=
    (h.isOpen.eventually_mem hx).mono fun y hy ↦
      (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hdec : newtonDecrement (fun y ↦ t * c y + F y) x =
      dualLocalNorm F x (t • c + fderiv ℝ F x) := by
    simpa using newtonDecrement_clm_add hF (t • c)
  rw [le_div_iff₀' ht]
  -- `t c = (t c + DF(x)) - DF(x)`, and the dual local norm of `DF(x)` is at most `√ν`.
  calc t * dualLocalNorm F x c = dualLocalNorm F x (t • c) := by
        rw [dualLocalNorm_smul, abs_of_pos ht]
    _ = dualLocalNorm F x (t • c + fderiv ℝ F x + -fderiv ℝ F x) := by rw [add_neg_cancel_right]
    _ ≤ dualLocalNorm F x (t • c + fderiv ℝ F x) + dualLocalNorm F x (-fderiv ℝ F x) :=
        dualLocalNorm_add_le (h.fderiv_fderiv_self_nonneg hx) _ _
    _ ≤ β + √ν := by
        rw [dualLocalNorm_neg, ← newtonDecrement_eq_dualLocalNorm, ← hdec]
        exact add_le_add hβ (h.newtonDecrement_le_sqrt hx)

end TauCeti.IsSelfConcordantBarrier
