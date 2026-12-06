/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.RateReversal
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Time reversal of the forward equation

For time-dependent rates `Q`, marginal masses `p` and horizon `T`, `reversedRate Q p T s`
is the rate matrix at reversed time `s`. Its off-diagonal entries are
`p (T - s) j * Q (T - s) j i / p (T - s) i`, and its diagonal makes the rows sum to zero.

If `p` is a positive solution of the forward equation `p' = p ᵥ* Q` on `[0, T]`, then
`s ↦ p (T - s)` solves the forward equation for these reversed rates, including one-sided
derivatives at the endpoints. No normalization of the masses is needed. Q-matrix validity
follows from `Matrix.IsMetzler.isQMatrix_reversedRate`. If the original rates and masses are
continuous on `[0, T]` and the masses do not vanish there, the reversed rates are continuous
on `[0, T]`.

## References

* A. Campbell et al., *A continuous time framework for discrete denoising models*,
  NeurIPS 2022, arXiv:2205.14987v2, Proposition 1 and Appendix B.1.
-/

public section

open Matrix Set

namespace TauCeti.Probability

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The time-dependent reversed rates at horizon `T`, with the diagonal adjusted to give
zero row sums. The marginal masses must be positive for the interpretation as jump rates. -/
noncomputable def reversedRate (Q : ℝ → Matrix S S ℝ) (p : ℝ → S → ℝ) (T s : ℝ) :
    Matrix S S ℝ :=
  (Q (T - s)).reversedRate (p (T - s))

/-- Time-dependent reversal is matrix rate reversal evaluated at the reflected time. -/
theorem reversedRate_def (Q : ℝ → Matrix S S ℝ) (p : ℝ → S → ℝ) (T s : ℝ) :
    reversedRate Q p T s = (Q (T - s)).reversedRate (p (T - s)) := (rfl)

/-- Reversing time turns a solution of the forward equation into a solution for the reversed
rates. This pointwise form requires only nonzero masses and zero row sums at `T - s`. -/
theorem hasDerivWithinAt_timeReverse {Q : ℝ → Matrix S S ℝ} {p : ℝ → S → ℝ}
    {T s : ℝ} (hQ : ∀ i, ∑ j, Q (T - s) i j = 0) (hp : ∀ i, p (T - s) i ≠ 0)
    (hd : HasDerivWithinAt p (p (T - s) ᵥ* Q (T - s)) (Icc 0 T) (T - s)) :
    HasDerivWithinAt (fun t ↦ p (T - t))
      (p (T - s) ᵥ* reversedRate Q p T s) (Icc 0 T) s := by
  have hmaps : MapsTo (fun t : ℝ ↦ T - t) (Icc 0 T) (Icc 0 T) :=
    fun _ ht ↦ sub_mem_Icc_zero_iff_right.mpr ht
  have h := hd.scomp s ((hasDerivAt_const s T).sub (hasDerivAt_id s)).hasDerivWithinAt hmaps
  simpa only [reversedRate_def, vecMul_reversedRate _ hQ hp, sub_self, zero_sub,
    one_smul, neg_smul, Function.comp_def] using h

/-- Positive solutions of a Q-matrix forward equation reverse to solutions of a Q-matrix
forward equation on the same closed interval. The statement includes both endpoints. -/
theorem isQMatrix_reversedRate_and_hasDerivWithinAt {Q : ℝ → Matrix S S ℝ}
    {p : ℝ → S → ℝ} {T s : ℝ}
    (hQ : ∀ t ∈ Icc 0 T, (Q t).IsQMatrix)
    (hp : ∀ t ∈ Icc 0 T, ∀ i, 0 < p t i)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt p (p t ᵥ* Q t) (Icc 0 T) t)
    (hs : s ∈ Icc 0 T) :
    (reversedRate Q p T s).IsQMatrix ∧
      HasDerivWithinAt (fun t ↦ p (T - t))
        (p (T - s) ᵥ* reversedRate Q p T s) (Icc 0 T) s := by
  have ht : T - s ∈ Icc 0 T := sub_mem_Icc_zero_iff_right.mpr hs
  refine ⟨?_, hasDerivWithinAt_timeReverse (hQ _ ht).sum_apply_eq_zero
    (fun i ↦ (hp _ ht i).ne') (hd _ ht)⟩
  rw [reversedRate_def]
  exact (hQ _ ht).isMetzler.isQMatrix_reversedRate fun i ↦ (hp _ ht i).le

/-- Continuous rates and continuous, nonvanishing marginal masses give continuous reversed
rates on the closed time interval. Positivity is not needed for continuity. -/
theorem continuousOn_reversedRate {Q : ℝ → Matrix S S ℝ} {p : ℝ → S → ℝ} {T : ℝ}
    (hQ : ∀ i j, ContinuousOn (fun t ↦ Q t i j) (Icc 0 T))
    (hp : ∀ i, ContinuousOn (fun t ↦ p t i) (Icc 0 T))
    (hpnz : ∀ t ∈ Icc 0 T, ∀ i, p t i ≠ 0) :
    ContinuousOn (reversedRate Q p T) (Icc 0 T) := by
  have hmaps : MapsTo (fun t : ℝ ↦ T - t) (Icc 0 T) (Icc 0 T) :=
    fun _ ht ↦ sub_mem_Icc_zero_iff_right.mpr ht
  have hc (i j : S) : ContinuousOn
      (fun t ↦ p (T - t) j * Q (T - t) j i / p (T - t) i) (Icc 0 T) :=
    (((hp j).comp (continuous_const.sub continuous_id).continuousOn hmaps).mul
      ((hQ j i).comp (continuous_const.sub continuous_id).continuousOn hmaps)).div
        ((hp i).comp (continuous_const.sub continuous_id).continuousOn hmaps)
        (fun t ht ↦ hpnz _ (hmaps ht) i)
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  rcases eq_or_ne i j with rfl | hij
  · simpa only [reversedRate_def, Matrix.reversedRate_apply_self] using
      (continuousOn_finsetSum (Finset.univ.erase i) fun j _ ↦ hc i j).fun_neg
  · simpa only [reversedRate_def, Matrix.reversedRate_apply_of_ne _ _ hij] using hc i j

end TauCeti.Probability
