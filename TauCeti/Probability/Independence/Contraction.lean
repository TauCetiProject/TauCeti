/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.Sign
import TauCeti.MeasureTheory.Function.LpSeminorm.ComplexSign

/-!
# Contraction of independent symmetric vector summands

For independent random vectors in a complex normed space, all but one of whose laws are
invariant under negation, multiplying the summands by complex scalars of modulus at most `M`
increases the extended `Lᵖ` norm by at most `(π / 2) * M`, for `1 ≤ p ≤ ∞`.
The exceptional summand may have an arbitrary law, and no moment assumption is needed.

The key identity is invariance of the norm of the sum under deterministic sign changes.
Normalize the signs by the sign at the exceptional coordinate: its multiplier becomes one,
the other marginal laws are unchanged, and the remaining common sign preserves the norm.
The deterministic complex sign-hull estimate then gives the contraction bound.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II:
  Probabilistic Methods and Operator Theory*, §6.1, pp. 5–10 (contraction with one
  nonsymmetric summand).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal Real

namespace ProbabilityTheory

variable {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure Ω} {Z : ι → Ω → E}

/-- **Complex contraction with one arbitrary summand.** For independent random vectors whose
laws, except possibly at `j`, are invariant under negation, coefficients bounded by `M` give
an extended `Lᵖ` bound with factor `(π / 2) * M`, for `1 ≤ p ≤ ∞`. The exceptional coefficient
is subject to the same modulus bound; its random vector need not be symmetric. -/
theorem iIndepFun.eLpNorm_sum_smul_le_pi_div_two_mul_of_isNegInvariant_of_ne
    [NormedSpace ℂ E] (hind : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (j : ι)
    (hsymm : ∀ i, i ≠ j → (μ.map (Z i)).IsNegInvariant)
    {c : ι → ℂ} {M : ℝ≥0} (hc : ∀ i, ‖c i‖ ≤ M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i, c i • Z i ω) p μ ≤
      ENNReal.ofReal (π / 2) * M * eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ := by
  classical
  by_cases hM : M = 0
  · subst M
    have hz : ∀ i, c i = 0 := fun i ↦ norm_le_zero_iff.mp (hc i)
    simp [hz]
  have hMpos : 0 < (M : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hM)
  have hnormalized : ∀ i ∈ (Finset.univ : Finset ι), ‖(M : ℂ)⁻¹ * c i‖ ≤ 1 := by
    intro i _
    simpa [norm_mul, norm_inv, Complex.norm_real, abs_of_nonneg M.coe_nonneg,
      inv_mul_le_iff₀ hMpos] using hc i
  have hbound := TauCeti.eLpNorm_sum_smul_le_pi_div_two_mul_of_forall_units_smul_le
    (s := Finset.univ) hp Z
    (fun ε ↦ by
      simpa only [Finset.sum_fn, Pi.smul_apply] using
        (hind.eLpNorm_sum_units_smul_eq_of_isNegInvariant_of_ne hZ j ε
          (fun i hi ↦ hsymm i (by rintro rfl; exact hi rfl)) p).le)
    hnormalized
  have hfactor : (fun ω ↦ ∑ i, c i • Z i ω) =
      (M : ℂ) • (∑ i, ((M : ℂ)⁻¹ * c i) • Z i) := by
    ext ω
    simp [Finset.smul_sum, smul_smul, ne_of_gt hMpos]
  rw [hfactor, eLpNorm_const_smul]
  calc
    _ ≤ (M : ℝ≥0∞) * (ENNReal.ofReal (π / 2) * eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ) := by
      simpa [← ofReal_norm] using mul_le_mul' (le_refl ‖(M : ℂ)‖ₑ) hbound
    _ = _ := by ring

end ProbabilityTheory
