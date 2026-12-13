/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
import TauCeti.Probability.Martingale.PaleyWalsh.Hilbert

/-!
# The optimal Hilbert-space cube constant at exponent two

Every deterministic phase transform on a Hilbert-valued finite binary path preserves
the terminal L² seminorm under uniform probability on the finite Boolean cube. Thus the
optimal finite-test constant is at most one, and is exactly one on every inner product
space with nonzero seminorm. These statements also hold without completeness.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, p. 291.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Every real or complex inner product space admits cube bound one at exponent two. -/
@[simp]
theorem cubeBound_one_at_two : CubeBound 𝕜 E 2 1 := by
  rw [cubeBound_iff]
  intro n v c hc
  simpa only [one_smul, ENNReal.coe_one, one_mul] using
    (eLpNorm_paleyWalshCube_smul_two (0 : E) v n (c₀ := 1) (c := fun k _ ↦ c k)
      norm_one (fun k _ _ ↦ hc k)).le

/-- The optimal cube constant of a real or complex inner product space with nonzero
seminorm is one at exponent two. -/
@[simp]
theorem beta_two [NontrivialTopology E] : beta 𝕜 E 2 = 1 :=
  le_antisymm cubeBound_one_at_two.beta_le (one_le_beta two_ne_zero)

end TauCeti.UMD
