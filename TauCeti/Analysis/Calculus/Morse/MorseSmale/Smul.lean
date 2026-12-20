/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import TauCeti.Analysis.Calculus.Gradient

/-!
# Rescaling a function by a constant

Multiplying a function `f` on a real Hilbert space by a constant `c` multiplies its gradient by
`c`, so the negative gradient flow of `c • f` runs along the orbits of the negative gradient flow
of `f` at speed `c`: its value at time `t` is the value of the flow of `f` at time `c * t`
(`TauCeti.negativeGradientFlow_const_smul_apply`). For `c > 0` this reparametrization keeps the
direction of time, so the two flows have the same stable and unstable sets
(`TauCeti.stableSet_negativeGradientFlow_const_smul`,
`TauCeti.unstableSet_negativeGradientFlow_const_smul`); for `c < 0` it reverses time and exchanges
them. Since `c • f` and `f` also have the same nondegenerate critical points for `c ≠ 0`
(`TauCeti.isNondegenerateCriticalPoint_const_smul_iff`), the Morse–Smale condition does not see the
rescaling (`TauCeti.isMorseSmale_const_smul_iff`). For instance `x² - y²` on the plane is
Morse–Smale because the split quadratic model `(x² - y²) / 2` is, and `-f` is Morse–Smale exactly
when `f` is.

This is the Euclidean counterpart of `TauCeti.IsAdaptedPseudoGradient.isMorseSmale_smul_iff` for
pseudo-gradients on manifolds.

## Main results

* `TauCeti.negativeGradientFlow_const_smul_apply`: the flow of `c • f` at time `t` is the flow of
  `f` at time `c * t`.
* `TauCeti.stableSet_negativeGradientFlow_const_smul`,
  `TauCeti.unstableSet_negativeGradientFlow_const_smul`: for `c > 0` the stable and unstable sets
  do not change.
* `TauCeti.stableSet_negativeGradientFlow_const_smul_of_neg`,
  `TauCeti.unstableSet_negativeGradientFlow_const_smul_of_neg`: for `c < 0` they are exchanged.
* `TauCeti.isMorseSmale_const_smul_iff`: for `c ≠ 0`, `c • f` is Morse–Smale exactly when `f` is.
-/

public section

open Filter
open scoped Gradient NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {K K' : ℝ≥0} {c : ℝ}

/-- **Rescaling the function rescales time.** The negative gradient flow of `c • f` at time `t`
is the negative gradient flow of `f` at time `c * t`: the orbits are the same curves, run at
speed `c`. -/
theorem negativeGradientFlow_const_smul_apply (c : ℝ) (hf : LipschitzWith K (∇ f))
    (hcf : LipschitzWith K' (∇ (c • f))) (t : ℝ) (x : E) :
    negativeGradientFlow (c • f) hcf t x = negativeGradientFlow f hf (c * t) x := by
  have hγ : IsIntegralCurve (fun s ↦ negativeGradientFlow f hf (c * s) x)
      fun _ y ↦ -∇ (c • f) y := fun s ↦ by
    have h := ((isNegativeGradient_negativeGradientFlow f hf).isIntegralCurve x (c * s)).scomp s
      ((hasDerivAt_id s).const_mul c)
    simpa [gradient_const_smul, Function.comp_def] using h
  simpa using (eq_negativeGradientFlow (c • f) hcf hγ t).symm

/-- **A positive rescaling keeps the stable sets.** For `c > 0` the negative gradient flows of
`c • f` and of `f` have the same stable set at every point. -/
theorem stableSet_negativeGradientFlow_const_smul (hc : 0 < c) (hf : LipschitzWith K (∇ f))
    (hcf : LipschitzWith K' (∇ (c • f))) (p : E) :
    Flow.stableSet (negativeGradientFlow (c • f) hcf) p =
      Flow.stableSet (negativeGradientFlow f hf) p := by
  ext x
  simp only [Flow.mem_stableSet, negativeGradientFlow_const_smul_apply c hf hcf]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_id.const_mul_atTop hc)⟩
  simpa [Function.comp_def, mul_inv_cancel_left₀ hc.ne'] using
    h.comp (tendsto_id.const_mul_atTop (inv_pos.2 hc))

/-- **A positive rescaling keeps the unstable sets.** For `c > 0` the negative gradient flows of
`c • f` and of `f` have the same unstable set at every point. -/
theorem unstableSet_negativeGradientFlow_const_smul (hc : 0 < c) (hf : LipschitzWith K (∇ f))
    (hcf : LipschitzWith K' (∇ (c • f))) (p : E) :
    Flow.unstableSet (negativeGradientFlow (c • f) hcf) p =
      Flow.unstableSet (negativeGradientFlow f hf) p := by
  ext x
  simp only [Flow.mem_unstableSet, negativeGradientFlow_const_smul_apply c hf hcf]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_id.const_mul_atBot hc)⟩
  simpa [Function.comp_def, mul_inv_cancel_left₀ hc.ne'] using
    h.comp (tendsto_id.const_mul_atBot (inv_pos.2 hc))

/-- **A negative rescaling exchanges the stable and unstable sets.** For `c < 0` the stable set of
the negative gradient flow of `c • f` at a point is the unstable set of the flow of `f` there. -/
theorem stableSet_negativeGradientFlow_const_smul_of_neg (hc : c < 0)
    (hf : LipschitzWith K (∇ f)) (hcf : LipschitzWith K' (∇ (c • f))) (p : E) :
    Flow.stableSet (negativeGradientFlow (c • f) hcf) p =
      Flow.unstableSet (negativeGradientFlow f hf) p := by
  ext x
  simp only [Flow.mem_stableSet, Flow.mem_unstableSet,
    negativeGradientFlow_const_smul_apply c hf hcf]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_id.const_mul_atTop_of_neg hc)⟩
  simpa [Function.comp_def, mul_inv_cancel_left₀ hc.ne] using
    h.comp (tendsto_id.const_mul_atBot_of_neg (inv_lt_zero.2 hc))

/-- **A negative rescaling exchanges the stable and unstable sets.** For `c < 0` the unstable set
of the negative gradient flow of `c • f` at a point is the stable set of the flow of `f` there. -/
theorem unstableSet_negativeGradientFlow_const_smul_of_neg (hc : c < 0)
    (hf : LipschitzWith K (∇ f)) (hcf : LipschitzWith K' (∇ (c • f))) (p : E) :
    Flow.unstableSet (negativeGradientFlow (c • f) hcf) p =
      Flow.stableSet (negativeGradientFlow f hf) p := by
  ext x
  simp only [Flow.mem_stableSet, Flow.mem_unstableSet,
    negativeGradientFlow_const_smul_apply c hf hcf]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_id.const_mul_atBot_of_neg hc)⟩
  simpa [Function.comp_def, mul_inv_cancel_left₀ hc.ne] using
    h.comp (tendsto_id.const_mul_atTop_of_neg (inv_lt_zero.2 hc))

/-- **The Morse–Smale condition is invariant under rescaling.** For `c ≠ 0`, the function `c • f`
is Morse–Smale exactly when `f` is. The two have the same nondegenerate critical points. For
`c > 0` their negative gradient flows have the same stable and unstable sets; for `c < 0` the
rescaling exchanges the stable and the unstable sets, and the Morse–Smale condition for the pair
`(p, q)` becomes the condition for `(q, p)`. -/
theorem isMorseSmale_const_smul_iff (hc : c ≠ 0) (hf : LipschitzWith K (∇ f))
    (hcf : LipschitzWith K' (∇ (c • f))) : IsMorseSmale (c • f) hcf ↔ IsMorseSmale f hf := by
  have hnd := fun {z : E} ↦ isNondegenerateCriticalPoint_const_smul_iff (f := f) (x := z) hc
  rcases hc.lt_or_gt with hc | hc
  · have hs := stableSet_negativeGradientFlow_const_smul_of_neg hc hf hcf
    have hu := unstableSet_negativeGradientFlow_const_smul_of_neg hc hf hcf
    refine ⟨fun h ↦ .of_forall fun p q y hp hq hy ↦ ?_,
      fun h ↦ .of_forall fun p q y hp hq hy ↦ ?_⟩
    · rw [← hs, ← hu] at hy ⊢
      rw [sup_comm]
      exact h.transverse_at (hnd.2 hq) (hnd.2 hp) ⟨hy.2, hy.1⟩
    · rw [hs, hu] at hy ⊢
      rw [sup_comm]
      exact h.transverse_at (hnd.1 hq) (hnd.1 hp) ⟨hy.2, hy.1⟩
  · have hs := stableSet_negativeGradientFlow_const_smul hc hf hcf
    have hu := unstableSet_negativeGradientFlow_const_smul hc hf hcf
    refine ⟨fun h ↦ .of_forall fun p q y hp hq hy ↦ ?_,
      fun h ↦ .of_forall fun p q y hp hq hy ↦ ?_⟩
    · rw [← hs, ← hu] at hy ⊢
      exact h.transverse_at (hnd.2 hp) (hnd.2 hq) hy
    · rw [hs, hu] at hy ⊢
      exact h.transverse_at (hnd.1 hp) (hnd.1 hq) hy

end TauCeti
