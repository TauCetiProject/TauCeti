/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity

import TauCeti.NumberTheory.LFunctions.DedekindZeta.InfinitelyManyZeros
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Rat

/-!
# The completed Riemann zeta function has infinitely many zeros

The zero multiset `TauCeti.LFunctions.zetaZeroMult` of the completed Riemann zeta function `Λ`
has infinite support (`TauCeti.LFunctions.infinite_support_zetaZeroMult`). Sums over the zeros
whose terms are nonnegative, such as the Li coefficients under the Riemann hypothesis, are then
positive as soon as the terms vanish at only finitely many zeros.

## Proof outline

Specialize the number-field infinitude theorem to the rationals. The zeros lie in the
open critical strip, away from both poles, where the completed functions agree.

## References

* E. C. Titchmarsh, rev. D. R. Heath-Brown, *The Theory of the Riemann Zeta-Function*, 2nd ed.,
  §2.12.
* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 12.
-/

public section

namespace TauCeti.LFunctions

/-- **The zeros of the completed Riemann zeta function are infinite in number.** The zero
multiset `zetaZeroMult` has infinite support. -/
theorem infinite_support_zetaZeroMult : (Function.support zetaZeroMult).Infinite := by
  refine (infinite_setOf_completedDedekindZeta_eq_zero ℚ).mono ?_
  rintro s ⟨⟨hs₀, hs₁⟩, hs⟩
  have h₀ : s ≠ 0 := Complex.ne_zero_of_re_pos hs₀
  have h₁ : s ≠ 1 := by rintro rfl; simp at hs₁
  apply zetaZeroMult_ne_zero_iff_completedRiemannZeta_eq_zero.mpr
  rwa [← completedDedekindZeta_rat_eq_completedRiemannZeta h₀ h₁]

end TauCeti.LFunctions
