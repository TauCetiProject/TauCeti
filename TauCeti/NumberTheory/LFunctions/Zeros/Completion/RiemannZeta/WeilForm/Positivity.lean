/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.WeilForm
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Li.WeilForm
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Uniqueness

/-!
# Strict positivity of Weil's form

Under the Riemann hypothesis, the real part of Weil's form is strictly positive on the
diagonal for every function that is `C¹` on `(0, ∞)`, has compact support there and is nonzero
somewhere on that ray. For smooth test functions,
`TauCeti.LFunctions.riemannHypothesis_iff_weilForm_pos` gives the converse as well.

The Mellin transform is entire of exponential type and uniqueness on a vertical line shows
it is nonzero. The uniqueness theorem in `RiemannZeta.Uniqueness` then gives a nontrivial
zeta zero at which the transform does not vanish. This uses distinct zeros because even a
multiple zero of zeta would force only one zero of the transform. Under the Riemann hypothesis
the diagonal is a convergent sum of squares with this strictly positive term.

## References

* E. Bombieri, *Remarks on Weil's quadratic functional in the theory of prime numbers, I*,
  Rend. Mat. Acc. Lincei s. 9 v. 11 (2000), 183–233, Theorem 1, p. 191. We separate the
  uniqueness argument from the hypothesis on the zeros and use the nonnegative criterion
  `riemannHypothesis_iff_weilForm_nonneg` for the converse.
-/

public section

open Complex Set
open scoped ContDiff

namespace TauCeti.LFunctions

/-- Under the Riemann hypothesis, Weil's form is strictly positive on the diagonal for a
function that is `C¹` on the positive ray, has compact support there and is nonzero somewhere
on that ray. -/
theorem _root_.RiemannHypothesis.re_weilForm_self_pos (hRH : RiemannHypothesis) (g : ℝ → ℂ)
    (hg : ContDiffOn ℝ 1 g (Ioi 0)) (hc : IsCompact (tsupport g ∩ Ioi 0))
    (hne : ∃ x ∈ Ioi (0 : ℝ), g x ≠ 0) :
    0 < (weilForm g g).re := by
  obtain ⟨ρ, hm, hρ⟩ := hg.continuousOn.exists_zetaZeroMult_ne_zero_mellin_ne_zero hc hne
  rw [weilForm_self_eq_tsum_of_riemannHypothesis hRH, ofReal_re]
  exact (hg.summable_zetaZeroMult_mul_norm_mellin_sq hc).tsum_pos
    (fun _ ↦ by positivity) ρ (by positivity)

/-- Under the Riemann hypothesis, the real part of Weil's form is strictly positive on the
diagonal for every nonzero smooth test function compactly supported in the positive ray. This is
the smooth case of `RiemannHypothesis.re_weilForm_self_pos` and the forward direction of
`riemannHypothesis_iff_weilForm_pos`. -/
theorem _root_.RiemannHypothesis.weilForm_pos (hRH : RiemannHypothesis) (g : ℝ → ℂ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ioi 0) (hg0 : g ≠ 0) :
    0 < (weilForm g g).re := by
  obtain ⟨x, hx⟩ := Function.support_nonempty_iff.mpr hg0
  refine hRH.re_weilForm_self_pos g (hg.of_le (by simp)).contDiffOn ?_
    ⟨x, hgs (subset_tsupport g hx), Function.mem_support.mp hx⟩
  simpa only [inter_eq_left.mpr hgs] using hgc.isCompact

/-- **Weil's criterion in strict form** (Bombieri, Theorem 1). The Riemann hypothesis is
equivalent to strict positivity on every nonzero smooth test function compactly supported
in the positive ray. -/
theorem riemannHypothesis_iff_weilForm_pos :
    RiemannHypothesis ↔ ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ Ioi 0 → g ≠ 0 → 0 < (weilForm g g).re := by
  refine ⟨RiemannHypothesis.weilForm_pos,
    fun h ↦ riemannHypothesis_iff_weilForm_nonneg.mpr fun g hg hc hs ↦ ?_⟩
  rcases eq_or_ne g 0 with rfl | hn
  · simp
  exact (h g hg hc hs hn).le

end TauCeti.LFunctions
