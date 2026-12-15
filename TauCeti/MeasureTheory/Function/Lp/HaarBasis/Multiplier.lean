/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.UMD
import TauCeti.MeasureTheory.Function.Lp.HaarBasis.PaleyWalsh

/-!
# The exact finite Haar multiplier bound

For real or complex normed fibres, a constant is admissible for the Paley–Walsh cube
tests exactly when it bounds all finite Haar multipliers on the unit interval with
coefficients in the scalar unit disk. The constant component is included. Thus the
least finite Haar multiplier bound is the UMD cube constant, with the same convention
when no finite bound exists.

The upper estimate uses the general martingale-transform bound with its initial value.
For the converse, embed a finite binary cube as cancellative Haar components of one
interval. Neither direction requires completeness of the fibre.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 287–290.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal unitInterval

namespace TauCeti.UMD

open TauCeti.unitInterval

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} {C : ℝ≥0}

/-- The admissible UMD cube bounds are exactly the bounds on finite contractive Haar
multipliers, including the mean component. In particular these two tests have the
same optimal constant. -/
theorem cubeBound_iff_haar_multiplier_bound (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    CubeBound 𝕜 E p C ↔
      ∀ (s : Finset ℕ) (v : ℕ → E) (a : ℕ → 𝕜), (∀ k ∈ s, ‖a k‖ ≤ 1) →
        eLpNorm (fun x : I ↦ ∑ k ∈ s, haarFun k x • a k • v k) p volume ≤
          C * eLpNorm (fun x : I ↦ ∑ k ∈ s, haarFun k x • v k) p volume :=
  ⟨fun h s v a ha ↦ h.eLpNorm_sum_haarFun_smul_le hp1 hp s v a ha,
    fun h ↦ cubeBound_of_haar_multiplier_bound fun s _ v a ha ↦
      h s v a (fun k hk ↦ (ha k hk).le)⟩

end TauCeti.UMD
