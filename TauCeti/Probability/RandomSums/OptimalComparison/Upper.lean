/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm.SupremumComparison
public import TauCeti.Probability.RandomSums.Symmetry
import TauCeti.Analysis.Normed.Module.RademacherSum.ComplexSignHull
import TauCeti.Probability.RandomSums.Norm.EssentialSupremum

/-!
# Necessary upper multipliers for circular coefficients versus signs

If the `p`-moment of a sum with circular scalar coefficients is at most `K` times its real-sign
moment in every complex Banach space, then `K ≥ (π / 2) ‖Z‖∞`. It suffices to test finite complex
supremum-norm spaces, and every nonzero extended exponent is allowed. In particular, unbounded
circular laws admit no finite universal upper multiplier.

The tests put roots of unity on disjoint blocks of coordinates. Independent maxima recover the
essential supremum, while every signed root-of-unity sum is bounded by `2n / π + 2π`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open TauCeti.Probability (rademacherMeasure)
open scoped ENNReal NNReal Topology Real

namespace MeasureTheory.Measure

/-- If `n t ≤ K (2n / π + 2π)` for every positive integer `n`, then `(π / 2) t ≤ K`. Divide by
`n` and let `n` tend to infinity. -/
private theorem pi_div_two_mul_le_of_forall_nat {t K : ℝ}
    (h : ∀ n : ℕ, 0 < n → (n : ℝ) * t ≤ K * (2 * n / π + 2 * π)) : π / 2 * t ≤ K := by
  have hn (n : ℕ) (hn : 0 < n) : t ≤ K * (2 / π + 2 * π / n) := by
    have hfactor : 2 * (n : ℝ) / π + 2 * π = n * (2 / π + 2 * π / n) := by
      field_simp
    have hh := h n hn
    rw [hfactor] at hh
    nlinarith [(Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
  have hlim : t ≤ K * (2 / π + 0) := ge_of_tendsto
    ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (2 * π))).const_mul K)
    (eventually_gt_atTop 0 |>.mono hn)
  have hK : K * (2 / π + 0) = 2 * K / π := by ring
  rw [hK, le_div_iff₀ Real.pi_pos] at hlim
  linarith

/-- A circular scalar law can satisfy a universal upper comparison with real signs only with
multiplier at least `(π / 2) ‖Z‖∞`. Finite complex supremum-norm spaces already force the bound,
including for unbounded laws, positive moment exponents below one and infinity. -/
theorem pi_div_two_mul_eLpNorm_top_le_of_forall_lawNorm_le_mul_rademacherMeasure (ν : Measure ℂ)
    [IsProbabilityMeasure ν] (hν : TauCeti.SymmetricLaw ℂ id ν) {p : ℝ≥0∞} (hp : p ≠ 0) {K : ℝ≥0}
    (h : ∀ (m n : ℕ) (x : Fin n → Fin m → ℂ),
      ν.lawNorm p x ≤ K * rademacherMeasure.lawNorm p x) :
    ENNReal.ofReal (π / 2) * eLpNorm id ∞ ν ≤ K := by
  -- test the comparison on the `n`-th roots of unity, whose moduli add up to `n`
  have hbound (n : ℕ) : eLpNorm id ∞ ν * n ≤
      (K * NNReal.mk (2 * n / π + 2 * π) (by positivity) : ℝ≥0) := by
    let c : Fin n → ℂ := fun j ↦ Complex.exp ((2 * π * j / n : ℝ) * Complex.I)
    have hc (j : Fin n) : ‖c j‖ₑ = 1 := by
      rw [← ofReal_norm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one]
    have hb := ν.lawNorm_top_le_mul_of_forall_lawNorm_le_mul_rademacherMeasure hp h c
      (B := NNReal.mk (2 * n / π + 2 * π) (by positivity)) TauCeti.norm_sum_units_smul_exp_le
    rw [lawNorm_top_eq_mul_sum_eNorm_of_symmetricLaw hν] at hb
    simpa [hc] using hb
  have htop : eLpNorm id ∞ ν ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (by simpa only [Nat.cast_one, mul_one] using hbound 1)
  lift eLpNorm id ∞ ν to ℝ≥0 using htop with M
  -- let the number of roots of unity tend to infinity
  have hM := pi_div_two_mul_le_of_forall_nat (t := M) (K := K) fun n _ ↦ by
    have hn : M * (n : ℝ≥0) ≤ K * NNReal.mk (2 * n / π + 2 * π) (by positivity) := by
      exact_mod_cast hbound n
    simpa only [mul_comm (n : ℝ), NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_mk] using
      NNReal.coe_le_coe.2 hn
  rw [← ENNReal.ofReal_coe_nnreal (p := M), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_coe.2 hM

end MeasureTheory.Measure
