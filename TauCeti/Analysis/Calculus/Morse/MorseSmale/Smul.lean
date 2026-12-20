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
  -- Restate `IsMorseSmale` through its introduction and elimination rules, so that the stable and
  -- unstable sets inside it can be rewritten.
  have key {g : E → ℝ} {L : ℝ≥0} (hg : LipschitzWith L (∇ g)) : IsMorseSmale g hg ↔
      ∀ ⦃p q y : E⦄, IsNondegenerateCriticalPoint g p → IsNondegenerateCriticalPoint g q →
        y ∈ Flow.unstableSet (negativeGradientFlow g hg) p ∩
          Flow.stableSet (negativeGradientFlow g hg) q →
        Submodule.span ℝ (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow g hg) p) y) ⊔
          Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow g hg) q) y) = ⊤ :=
    ⟨fun h _ _ _ hp hq hy ↦ h.transverse_at hp hq hy, .of_forall⟩
  rw [key, key, negativeGradientFlow_const_smul c hf hcf]
  simp only [isNondegenerateCriticalPoint_const_smul_iff hc]
  rcases hc.lt_or_gt with hc | hc
  · -- A negative time change exchanges the stable and unstable sets, hence the roles of `p`, `q`.
    simp only [Flow.stableSet_timeChange_of_neg _ hc, Flow.unstableSet_timeChange_of_neg _ hc]
    constructor <;>
      exact fun h p q y hp hq hy ↦ (sup_comm _ _).trans (h hq hp ⟨hy.2, hy.1⟩)
  · simp only [Flow.stableSet_timeChange _ hc, Flow.unstableSet_timeChange _ hc]

end TauCeti
