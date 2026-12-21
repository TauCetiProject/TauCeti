/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.QiuIterate.Basic
public import TauCeti.Analysis.Normed.Lp.Reflexive

/-!
# Reflexivity of sums of iterated mixed norms

An ℓʳ sum of finite binary mixed-norm iterates of a finite-dimensional real or complex
space is reflexive whenever `1 < r < ∞`. The two exponents inside each iterate can be
any exponents at least one, including infinity. In particular, the ℓᵖ sum of the scalar
spaces obtained by iterating `X ↦ ℓ^p_2(ℓ^q_2(X))` is reflexive. This conclusion requires no
uniform comparison of the finite-dimensional summands with Euclidean spaces.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Theorem 3.10.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 4.3.17, pp. 318–319.
-/

public section

open Function NormedSpace
open scoped ENNReal

namespace TauCeti.QiuIterate

/-- The ℓʳ sum of all finite binary mixed-norm iterates of a finite-dimensional fibre
is reflexive for `1 < r < ∞`. This includes the scalar iterates over both ℝ and ℂ,
with no restriction on the two inner exponents beyond being at least one. -/
theorem surjective_inclusionInDoubleDual_lp {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (hr : 1 < r) (hrtop : r ≠ ∞) :
    Surjective (inclusionInDoubleDual 𝕜 (lp (fun n : ℕ ↦ QiuIterate p q E n) r)) := by
  exact lp.surjective_inclusionInDoubleDual hr hrtop fun _ ↦
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional

end TauCeti.QiuIterate
