/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Data.RiemannZeta
public import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Basic
public import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannSiegelTheta.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannSiegelTheta.Asymptotics

/-!
# Recorded bounds for the argument of the Riemann zeta function

`TauCeti.ZetaArgumentBoundUpTo H C` records a uniform bound on the discrepancy between
the one-sided zero count of `riemannZetaData` and `riemannSiegelTheta / π + 1`.
The count includes zeros at the upper endpoint with full multiplicity, so this uses the
right-hand convention at zero ordinates.

`TauCeti.ZetaArgumentBoundUpTo.abs_zeroCountingFunction_sub_log_sub_le` uses
`abs_riemannSiegelTheta_div_pi_add_one_sub_sub_le` to convert the record to an explicit error for
the logarithmic main term of the Riemann–von Mangoldt formula, with an arbitrary constant shift.

## References

* C. Bellotti and P.-J. Wong, *Improved estimates for the argument and zero-counting function
  of the Riemann zeta-function*, (1.2), arXiv:2412.15470.
* T. S. Trudgian, *An improved upper bound for the argument of the Riemann zeta-function on
  the critical line II*, (1.2), J. Number Theory 134 (2014), 280–292.
-/

public section

open Real Set TauCeti.LFunctions

namespace TauCeti

/-- A bound `C` for `|N(T) - ϑ(T)/π - 1|` for `0 ≤ T ≤ H`, with `N(T)` counting
zeros with `0 < Im ρ ≤ T` with multiplicity. The recorded bounds of Bellotti–Wong and
Trudgian supply the parameters `(30610046000, 2.5167)` and `(6800000, 2)`, respectively.

The cited bounds are for the argument function `S(T)` of the zeta function. At a height `T > 0`
where `ζ` has no zero `σ + iT` with `1/2 ≤ σ < 1`, the quantity here is `S(T)`, by
`TauCeti.LFunctions.zeroCountingFunction_eq_riemannSiegelTheta_div_pi_add_one_add_riemannZetaS`. The
other heights `T > 0` are isolated, and there the quantity is the limit of `S` from the right. The
published numerical bounds on `S(T)` are not proved here. -/
def ZetaArgumentBoundUpTo (H C : ℝ) : Prop :=
  ∀ T ∈ Icc 0 H,
    |(riemannZetaData.zeroCountingFunction T : ℝ) - riemannSiegelTheta T / π - 1| ≤ C

/-- The defining equation for the zeta argument record on `[0, H]`. -/
theorem zetaArgumentBoundUpTo_def (H C : ℝ) :
    ZetaArgumentBoundUpTo H C = ∀ T ∈ Icc 0 H,
      |(riemannZetaData.zeroCountingFunction T : ℝ) - riemannSiegelTheta T / π - 1| ≤ C :=
  (rfl)

/-- Apply the zeta argument record at a height `T` with `0 ≤ T ≤ H`. -/
theorem ZetaArgumentBoundUpTo.abs_sub_le {H C T : ℝ} (h : ZetaArgumentBoundUpTo H C)
    (hT0 : 0 ≤ T) (hTH : T ≤ H) :
    |(riemannZetaData.zeroCountingFunction T : ℝ) - riemannSiegelTheta T / π - 1| ≤ C :=
  Eq.mp (zetaArgumentBoundUpTo_def H C) h T ⟨hT0, hTH⟩

/-- A zeta argument record persists when the height decreases and the error bound increases. -/
theorem ZetaArgumentBoundUpTo.mono {H H' C C' : ℝ} (h : ZetaArgumentBoundUpTo H' C)
    (hH : H ≤ H') (hC : C ≤ C') : ZetaArgumentBoundUpTo H C' := by
  rw [zetaArgumentBoundUpTo_def]
  exact fun _ hT ↦ (h.abs_sub_le hT.1 (hT.2.trans hH)).trans hC

/-- For `H < 0`, the zeta argument record holds for any error bound because `[0, H]` is empty. -/
theorem zetaArgumentBoundUpTo_of_neg {H : ℝ} (hH : H < 0) (C : ℝ) : ZetaArgumentBoundUpTo H C := by
  simp only [zetaArgumentBoundUpTo_def, Icc_eq_empty_of_lt hH, Set.notMem_empty, false_implies,
    implies_true]

/-- At height zero the zero count and theta both vanish, so the discrepancy has modulus one. -/
@[simp] theorem zetaArgumentBoundUpTo_zero_iff {C : ℝ} : ZetaArgumentBoundUpTo 0 C ↔ 1 ≤ C := by
  rw [zetaArgumentBoundUpTo_def, Icc_self]
  simp

/-- On the positive heights covered by the record, the zero count differs from the logarithmic
main term with constant shift `κ` by at most `C + 1/(π*T) + |7/8 - κ|`. In particular,
`κ = 7/8` keeps just the Stirling error in addition to the recorded error. -/
theorem ZetaArgumentBoundUpTo.abs_zeroCountingFunction_sub_log_sub_le {H C T : ℝ}
    (h : ZetaArgumentBoundUpTo H C) (hT : T ∈ Ioc 0 H) (κ : ℝ) :
    |(riemannZetaData.zeroCountingFunction T : ℝ) -
        T / (2 * π) * log (T / (2 * π * exp 1)) - κ| ≤ C + 1 / (π * T) + |7 / 8 - κ| := by
  have hrecord := h.abs_sub_le hT.1.le hT.2
  have htheta := abs_riemannSiegelTheta_div_pi_add_one_sub_sub_le hT.1
  grind

end TauCeti
