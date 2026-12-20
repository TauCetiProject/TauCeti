/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Basic

/-!
# Rescaling a function by a constant

Multiplying a function `f` on a real Hilbert space by a constant `c` multiplies its gradient by
`c`, so the negative gradient flow of `c • f` is the time change by `c` of the negative gradient
flow of `f` (`TauCeti.negativeGradientFlow_const_smul`). For `c > 0` this reparametrization keeps
the direction of time, so the two flows have the same stable and unstable sets
(`Flow.stableSet_timeChange`, `Flow.unstableSet_timeChange`); for `c < 0` it reverses time and
exchanges them (`Flow.stableSet_timeChange_of_neg`, `Flow.unstableSet_timeChange_of_neg`). Since
`c • f` and `f` also have the same nondegenerate critical points for `c ≠ 0`
(`TauCeti.isNondegenerateCriticalPoint_const_smul_iff`), the Morse–Smale condition does not see the
rescaling (`TauCeti.isMorseSmale_const_smul_iff`). For instance `x² - y²` on the plane is
Morse–Smale because the split quadratic model `(x² - y²) / 2` is, and `-f` is Morse–Smale exactly
when `f` is.

This is the Euclidean counterpart of `TauCeti.IsAdaptedPseudoGradient.isMorseSmale_smul_iff` for
pseudo-gradients on manifolds.

## Main results

* `TauCeti.isMorseSmale_const_smul_iff`: for `c ≠ 0`, `c • f` is Morse–Smale exactly when `f` is.
-/

public section

open scoped Gradient NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {K K' : ℝ≥0} {c : ℝ}

/-- **The Morse–Smale condition is invariant under rescaling.** For `c ≠ 0`, the function `c • f`
is Morse–Smale exactly when `f` is. The two have the same nondegenerate critical points. For
`c > 0` their negative gradient flows have the same stable and unstable sets; for `c < 0` the
rescaling exchanges the stable and the unstable sets, and the Morse–Smale condition for the pair
`(p, q)` becomes the condition for `(q, p)`. -/
theorem isMorseSmale_const_smul_iff (hc : c ≠ 0) (hf : LipschitzWith K (∇ f))
    (hcf : LipschitzWith K' (∇ (c • f))) : IsMorseSmale (c • f) hcf ↔ IsMorseSmale f hf := by
  have hnd := fun {z : E} ↦ isNondegenerateCriticalPoint_const_smul_iff (f := f) (x := z) hc
  have hφ := negativeGradientFlow_const_smul c hf hcf
  rcases hc.lt_or_gt with hc | hc
  · have hs := hφ ▸ Flow.stableSet_timeChange_of_neg (negativeGradientFlow f hf) hc
    have hu := hφ ▸ Flow.unstableSet_timeChange_of_neg (negativeGradientFlow f hf) hc
    refine ⟨fun h ↦ .of_forall fun p q y hp hq hy ↦ ?_,
      fun h ↦ .of_forall fun p q y hp hq hy ↦ ?_⟩
    · rw [← hs, ← hu] at hy ⊢
      rw [sup_comm]
      exact h.transverse_at (hnd.2 hq) (hnd.2 hp) ⟨hy.2, hy.1⟩
    · rw [hs, hu] at hy ⊢
      rw [sup_comm]
      exact h.transverse_at (hnd.1 hq) (hnd.1 hp) ⟨hy.2, hy.1⟩
  · have hs := hφ ▸ Flow.stableSet_timeChange (negativeGradientFlow f hf) hc
    have hu := hφ ▸ Flow.unstableSet_timeChange (negativeGradientFlow f hf) hc
    refine ⟨fun h ↦ .of_forall fun p q y hp hq hy ↦ ?_,
      fun h ↦ .of_forall fun p q y hp hq hy ↦ ?_⟩
    · rw [← hs, ← hu] at hy ⊢
      exact h.transverse_at (hnd.2 hp) (hnd.2 hq) hy
    · rw [hs, hu] at hy ⊢
      exact h.transverse_at (hnd.1 hp) (hnd.1 hq) hy

end TauCeti
