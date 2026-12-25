/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.Probability.RandomSums.Norm.Orthogonal
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.Probability.RandomSums.Gaussian.Maximum

/-!
# Lower Gaussian bounds for coordinate functionals

On the finite supremum space `ι → 𝕜`, the Gaussian bound of the coordinate functionals
weighted by `c` is at least `‖c‖₂ / √(2 log (card ι) + 1)`. Testing on the coordinate vectors
gives the Euclidean norm of the weights on the output, while the input is the maximum of
independent standard Gaussian moduli. The estimate holds for both real standard Gaussians
and normalized circular complex Gaussians.

In particular, for `n ≥ 1`, the unweighted coordinate family has Gaussian bound at least
`√(n / (4 log (2n)))`. Together with the exact R-bound `√n`, these coordinate tests form
the finite-dimensional model for comparing the two notions on supremum spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.6.b, pp. 237–240.
* S. Kwapień, M. Veraar and L. Weis, *R-boundedness versus γ-boundedness*,
  Ark. Mat. 54 (2016), 125–145.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace TauCeti.RBounded

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
  {ν : Measure 𝕜}

/-- **Weighted Gaussian coordinate lower bound.** The Gaussian bound of the coordinate
functionals weighted by `c` is at least their Euclidean weight norm divided by
`√(2 log (card ι) + 1)`. Empty index types and zero weights are allowed. -/
theorem div_sqrt_log_le_familyBound_range_smul_proj (hν : IsStandardGaussianLaw ν)
    (c : ι → 𝕜) :
    ENNReal.ofReal (‖WithLp.toLp 2 c‖ / √(2 * Real.log (Fintype.card ι) + 1)) ≤
      familyBound ν 2 2
        (range fun i ↦ c i • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜) i) := by
  classical
  have := hν.isProbabilityMeasure
  let b : ι → ι → 𝕜 := fun i ↦ Pi.single i 1
  have hout : lawNorm ν 2 (fun i ↦
      (c i • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜) i) (b i)) =
      ENNReal.ofReal ‖WithLp.toLp 2 c‖ := by
    have heq : (fun i ↦ (c i • ContinuousLinearMap.proj (R := 𝕜)
        (φ := fun _ : ι ↦ 𝕜) i) (b i)) = c := by ext i; simp [b]
    rw [heq, lawNorm_two_eq_ofReal_sqrt hν.integral_id hν.integral_norm_sq,
      PiLp.norm_eq_of_L2]
  calc
    ENNReal.ofReal (‖WithLp.toLp 2 c‖ / √(2 * Real.log (Fintype.card ι) + 1)) =
        lawNorm ν 2 (fun i ↦ (c i • ContinuousLinearMap.proj (R := 𝕜)
          (φ := fun _ : ι ↦ 𝕜) i) (b i)) /
            ENNReal.ofReal √(2 * Real.log (Fintype.card ι) + 1) := by
      rw [hout, ENNReal.ofReal_div_of_pos (by positivity)]
    _ ≤ lawNorm ν 2 (fun i ↦ (c i • ContinuousLinearMap.proj (R := 𝕜)
          (φ := fun _ : ι ↦ 𝕜) i) (b i)) / lawNorm ν 2 b :=
      ENNReal.div_le_div_left hν.lawNorm_two_pi_single_le _
    _ ≤ _ := div_le_familyBound_of_fintype (fun i ↦ mem_range_self i) b

/-- **Gaussian coordinate lower bound.** The Gaussian bound of the coordinate functionals
on `ℓ∞ⁿ` is at least `√(n / (4 log (2n)))`, over either scalar field. At `n = 0` the
displayed lower bound is zero under the convention `0 / 0 = 0`. -/
theorem sqrt_div_log_le_familyBound_range_proj (hν : IsStandardGaussianLaw ν) :
    ENNReal.ofReal √((Fintype.card ι : ℝ) / (4 * Real.log (2 * Fintype.card ι))) ≤
      familyBound ν 2 2 (range (ContinuousLinearMap.proj (R := 𝕜)
        (φ := fun _ : ι ↦ 𝕜))) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  have hn' : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := ι))
  have hlog : 0 ≤ Real.log (Fintype.card ι) := Real.log_nonneg hn'
  have htwo : (1 : ℝ) / 2 ≤ Real.log 2 := Real.one_half_le_log_of_two_le le_rfl
  have hden : 2 * Real.log (Fintype.card ι) + 1 ≤
      4 * Real.log (2 * Fintype.card ι) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have h := div_sqrt_log_le_familyBound_range_smul_proj hν (1 : ι → 𝕜)
  simp only [Pi.one_apply, one_smul, PiLp.norm_eq_of_L2, norm_one, one_pow,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
  rw [Real.sqrt_div (by positivity)]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
    (Real.sqrt_le_sqrt hden)

end TauCeti.RBounded
