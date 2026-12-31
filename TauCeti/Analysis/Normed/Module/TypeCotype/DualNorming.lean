/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Module.RademacherSum.Dual.Norming
import TauCeti.Analysis.Normed.Module.TypeCotype.RademacherProjection
import TauCeti.Probability.Process.JohnNirenberg.UnitSum
import TauCeti.Probability.RandomSums.Norm.Realification

/-!
# Random norms and dual tuples on spaces of nontrivial type

Let `u` be a unit probability law on `𝕜 = ℝ` or `ℂ`, such as uniform signs or phases, and let `q`
and `r` be conjugate exponents with `1 < q < ∞`. If a normed space `E` has type `p > 1` for `u`,
then the pairings `∑ i, fᵢ(xᵢ)` of a finite tuple of vectors with tuples of functionals control its
random norm: if `|∑ i, fᵢ(xᵢ)| ≤ A ‖∑ i, uᵢ fᵢ‖_r` for all tuples of functionals, then
`‖∑ i, uᵢ xᵢ‖_q ≤ K A`, with one constant `K` for all finite tuples
(`TauCeti.TypeCotype.exists_forall_lawNorm_le_mul_of_tau_lt_top`).

The first-order Rademacher projections on finite cubes are uniformly bounded on such a space
(`TauCeti.TypeCotype.exists_uniform_rademacherProjection_bound_of_tau_lt_top`), and a projection
bound gives the estimate on each cube
(`MeasureTheory.Measure.IsUnitLaw.lawNorm_le_mul_of_forall_enorm_sum_apply_le`). Neither
completeness nor reflexivity of `E` is needed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.4, pp. 111–129.
-/

public section

open MeasureTheory MeasureTheory.Measure TauCeti.Probability
open scoped ENNReal NNReal Real

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {u : Measure 𝕜} [IsProbabilityMeasure u] {p q r s : ℝ≥0∞}

/-- **Dual tuples norm random sums on spaces of nontrivial type.** Let `u` be a unit probability
law, let `E` have finite type constant for `u` at some sequence exponent `p > 1` and some random
moment `s ≠ 0`, and let `q` and `r` be conjugate exponents with `1 < q < ∞`. Then there is a finite
constant `K` such that every finite tuple `x` in `E`, whose pairing with each tuple `f` of
functionals is at most `A` times the random norm of `f` of order `r`, has random norm of order `q`
at most `K A`. This is a form of K-convexity of spaces of nontrivial type. -/
theorem exists_forall_lawNorm_le_mul_of_tau_lt_top [q.HolderConjugate r] (hu : IsUnitLaw u)
    (hp : 1 < p) (hs : s ≠ 0) (ht : tau E u p s < ∞) (hq : 1 < q) (hq' : q ≠ ∞) :
    ∃ K : ℝ≥0, ∀ (n : ℕ) (x : Fin n → E) (A : ℝ≥0∞),
      (∀ f : Fin n → StrongDual 𝕜 E, ‖∑ i, f i (x i)‖ₑ ≤ A * lawNorm u r f) →
        lawNorm u q x ≤ K * A := by
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  -- Pass to the first moment, and compare with real signs there.
  obtain ⟨M, hM⟩ := hu.exists_forall_momentBound ENNReal.one_ne_top hs
  have ht₁ : tau E u p 1 < ∞ :=
    (tau_le_mul_of_lawNorm_le fun _ x ↦ by
      simpa only [lawNorm_def] using (hM E).eLpNorm_sum_smul_le x).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ht)
  have ht' : tau E rademacherMeasure p 1 < ∞ :=
    (tau_le_mul_of_lawNorm_le fun _ ↦
      hu.lawNorm_rademacherMeasure_le_pi_div_two_mul le_rfl).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht₁)
  obtain ⟨C, hC⟩ :=
    exists_uniform_rademacherProjection_bound_of_tau_lt_top hp one_ne_zero ht' hq hq'
  exact ⟨(π / 2).toNNReal * C, fun n x A h ↦ by
    simpa only [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal] using
      hu.lawNorm_le_mul_of_forall_enorm_sum_apply_le (hC n) h⟩

end TauCeti.TypeCotype
