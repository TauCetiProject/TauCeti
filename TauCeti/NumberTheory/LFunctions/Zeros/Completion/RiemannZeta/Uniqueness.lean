/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
import TauCeti.Analysis.MellinTransform.Uniqueness
import TauCeti.Analysis.Meromorphic.Counting.Jensen
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.OrdinateGaps

/-!
# Uniqueness for entire functions of exponential type at the zeta zeros

A nonzero entire function of exponential type cannot vanish at every nontrivial zero of
the Riemann zeta function. Jensen's bound on concentric discs gives an affine upper bound
in the radius for the number of zeros of the entire function.

Vanishing at a multiple zeta zero forces only one zero of the entire function there.
We therefore compare with the number of distinct zeta zeros, which exceeds any prescribed affine
function of the radius on some disc by Littlewood's gap theorem
(`Complex.exists_lt_ncard_closedBall_inter_support_zetaZeroMult`).
This argument is independent of the Riemann hypothesis.

For a continuous function on the positive ray with compact support there, a nonzero value
on the ray therefore gives a nonzero Mellin transform at some nontrivial zeta zero
(`ContinuousOn.exists_zetaZeroMult_ne_zero_mellin_ne_zero`).

## References

* J. E. Littlewood, *Two notes on the Riemann zeta-function*, Proc. Cambridge Philos. Soc.
  22 (1924), 234–242. We use the gap theorem as stated in E. C. Titchmarsh,
  *The Theory of the Riemann Zeta-function*, 2nd ed., 1986, Theorem 9.11, p. 223.
-/

public section

open Complex Metric Set

namespace TauCeti.LFunctions

/-- A nonzero entire function of exponential type is nonzero at some nontrivial zero of the
Riemann zeta function. No hypothesis on the real parts of the zeros is needed. -/
theorem _root_.Differentiable.exists_zetaZeroMult_ne_zero_and_ne_zero_of_exp_bound
    {F : ℂ → ℂ} (hf : Differentiable ℂ F) (hne : F ≠ 0) {A C : ℝ}
    (hb : ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (A * ‖s‖)) :
    ∃ ρ : ℂ, zetaZeroMult ρ ≠ 0 ∧ F ρ ≠ 0 := by
  obtain ⟨B, K, hbound⟩ := hf.exists_ncard_zeros_le_of_exp_bound hne 0 hb
  obtain ⟨R, hR, hcount⟩ := exists_lt_ncard_closedBall_inter_support_zetaZeroMult 0 B K
  obtain ⟨hfin, hle⟩ := hbound R hR
  obtain ⟨ρ, hρ, hn⟩ :=
    exists_mem_notMem_of_ncard_lt_ncard (Nat.cast_lt.mp (hle.trans_lt hcount)) hfin
  exact ⟨ρ, hρ.2, fun hz ↦ hn ⟨hρ.1, hz⟩⟩

/-- If a continuous function on the positive ray has compact support there and is nonzero
somewhere on the ray, its Mellin transform is nonzero at some nontrivial zeta zero. -/
theorem _root_.ContinuousOn.exists_zetaZeroMult_ne_zero_mellin_ne_zero {g : ℝ → ℂ}
    (hg : ContinuousOn g (Ioi 0)) (hc : IsCompact (tsupport g ∩ Ioi 0))
    (hne : ∃ x ∈ Ioi (0 : ℝ), g x ≠ 0) :
    ∃ ρ : ℂ, zetaZeroMult ρ ≠ 0 ∧ mellin g ρ ≠ 0 := by
  obtain ⟨A, C, hA, hC, hb⟩ := hc.exists_norm_mellin_le_mul_exp_of_tsupport_inter_Ioi
  have hd := hc.differentiable_mellin_of_tsupport_inter_Ioi
  have hi := (hg.locallyIntegrableOn
    measurableSet_Ioi).mellinConvergent_of_isCompact_tsupport_inter_Ioi hc (↑(0 : ℝ))
  exact hd.exists_zetaZeroMult_ne_zero_and_ne_zero_of_exp_bound (hg.mellin_ne_zero hi hne)
    fun s ↦ (hb s).trans (by gcongr; exact abs_re_le_norm s)

end TauCeti.LFunctions
