/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Coordinate.Basic
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.Probability.RandomSums.Gaussian.Maximum
import TauCeti.Probability.RandomSums.Norm.Coordinate
import TauCeti.Probability.RandomSums.Norm.Gaussian

/-!
# Gaussian bounds for coordinate functionals

The Gaussian bound of the coordinate functionals on the finite supremum space `ι → 𝕜` is exactly
`√n / ‖maxᵢ |gᵢ|‖₂`, where `n = card ι` and the `gᵢ` are independent standard Gaussians
(`TauCeti.RBounded.familyBound_range_proj_eq_sqrt_card_div_lawNorm`). The basis vectors attain
it. For the upper bound, take a test that applies the coordinate functional `σ j` to the vector
`x j`, where the `σ j` may repeat. Replacing the other coordinates of `x j` by zero does not
increase the random norm of the input. The remaining Gaussian terms at each coordinate combine into
one Gaussian, weighted by their Euclidean norm, and averaging over permutations of the coordinates
compares these weights with constant ones.

Logarithmic bounds for Gaussian maxima turn the formula into the order `√(n / log n)`, with
explicit constants: the bound lies between `√(n / (4 log (2n)))` for all `n`
(`TauCeti.RBounded.sqrt_div_log_le_familyBound_range_proj`) and `√(4n / log n)` for `n ≥ 2`
(`TauCeti.RBounded.familyBound_range_proj_le_sqrt_div_log`). The R-bound of the same family is
`√n`, so it exceeds the Gaussian bound by at least the factor `√(log n) / 2`
(`TauCeti.RBounded.ofReal_sqrt_log_mul_familyBound_range_proj_le`). These coordinate tests are the
finite-dimensional reason why Gaussian bounds do not control R-bounds on supremum spaces.

For coordinate functionals weighted by `c`, the Gaussian bound is at least
`‖c‖₂ / √(log (card ι) / ((1 + ‖I‖) / 2) + 1)`
(`TauCeti.RBounded.div_sqrt_log_le_familyBound_range_smul_proj`). The denominator is
`√(2 log (card ι) + 1)` for real standard Gaussians and `√(log (card ι) + 1)` for normalized
circular complex Gaussians. Testing on the coordinate vectors gives the Euclidean norm of the
weights on the output, while the input is the maximum of independent standard Gaussian moduli.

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
`√(log (card ι) / ((1 + ‖I‖) / 2) + 1)`, which is `√(2 log (card ι) + 1)` over `ℝ` and
`√(log (card ι) + 1)` over `ℂ`. Empty index types and zero weights are allowed. -/
theorem div_sqrt_log_le_familyBound_range_smul_proj (hν : IsStandardGaussianLaw ν)
    (c : ι → 𝕜) :
    ENNReal.ofReal (‖WithLp.toLp 2 c‖ /
        √(Real.log (Fintype.card ι) / ((1 + ‖(RCLike.I : 𝕜)‖) / 2) + 1)) ≤
      familyBound ν 2 2
        (range fun i ↦ c i • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜) i) := by
  classical
  have := hν.isProbabilityMeasure
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  exact (ENNReal.div_le_div_left hν.lawNorm_two_pi_single_le _).trans
    (div_lawNorm_pi_single_le_familyBound_range_smul_proj hν.integral_id hν.integral_norm_sq c)

/-- **Gaussian coordinate lower bound.** The Gaussian bound of the coordinate functionals
on `ℓ∞ⁿ` is at least `√(n / (4 log (2n)))`, over either scalar field. At `n = 0` the
displayed lower bound is zero under the convention `0 / 0 = 0`. -/
theorem sqrt_div_log_le_familyBound_range_proj (hν : IsStandardGaussianLaw ν) :
    ENNReal.ofReal √((Fintype.card ι : ℝ) / (4 * Real.log (2 * Fintype.card ι))) ≤
      familyBound ν 2 2 (range (ContinuousLinearMap.proj (R := 𝕜)
        (φ := fun _ : ι ↦ 𝕜))) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  have hlog : 0 ≤ Real.log (Fintype.card ι) := Real.log_natCast_nonneg _
  have htwo : (1 : ℝ) / 2 ≤ Real.log 2 := Real.one_half_le_log_of_two_le le_rfl
  have hden : Real.log (Fintype.card ι) / ((1 + ‖(RCLike.I : 𝕜)‖) / 2) + 1 ≤
      4 * Real.log (2 * Fintype.card ι) := by
    have hdiv : Real.log (Fintype.card ι) / ((1 + ‖(RCLike.I : 𝕜)‖) / 2) ≤
        Real.log (Fintype.card ι) / (1 / 2) := by
      gcongr
      linarith [norm_nonneg (RCLike.I : 𝕜)]
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have h := div_sqrt_log_le_familyBound_range_smul_proj hν (1 : ι → 𝕜)
  simp only [Pi.one_apply, one_smul, PiLp.norm_eq_of_L2, norm_one, one_pow,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
  rw [Real.sqrt_div (by positivity)]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
    (Real.sqrt_le_sqrt hden)

/-- The estimate behind the upper bound in `familyBound_range_proj_eq_sqrt_card_div_lawNorm`: the
Euclidean norm of the entries `x j (σ j)` selected from a tuple, times the random norm of the
basis vectors, is at most `√(card ι)` times the random norm of the tuple. -/
private theorem ofReal_norm_toLp_apply_mul_lawNorm_pi_single_one_le [DecidableEq ι]
    (hν : IsStandardGaussianLaw ν) {k : ℕ} (σ : Fin k → ι) (x : Fin k → ι → 𝕜) :
    ENNReal.ofReal ‖WithLp.toLp 2 fun j ↦ x j (σ j)‖ *
        lawNorm ν 2 (fun i ↦ (Pi.single i 1 : ι → 𝕜)) ≤
      ENNReal.ofReal √(Fintype.card ι) * lawNorm ν 2 x := by
  have := hν.isProbabilityMeasure
  have := hν.symmetricLaw.isNegInvariant
  -- Merge the selected entries at each coordinate `i` into one weight `a i`.
  let a (i : ι) : 𝕜 := ‖WithLp.toLp 2 fun j : {j // σ j = i} ↦ x j (σ j)‖
  have ha : ‖WithLp.toLp 2 a‖ = ‖WithLp.toLp 2 fun j ↦ x j (σ j)‖ := by
    simp only [a, PiLp.norm_eq_of_L2, RCLike.norm_ofReal, sq_abs,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [Fintype.sum_fiberwise σ fun j ↦ ‖x j (σ j)‖ ^ 2]
  rw [← ha]
  calc
    _ ≤ (Fintype.card ι : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal) *
        lawNorm ν 2 fun i ↦ (Pi.single i (a i) : ι → 𝕜) :=
      ofReal_norm_toLp_mul_lawNorm_pi_single_one_le ENNReal.ofNat_ne_top a
    _ = ENNReal.ofReal √(Fintype.card ι) *
        lawNorm ν 2 fun j ↦ (Pi.single (σ j) (x j (σ j)) : ι → 𝕜) := by
      have h := hν.lawNorm_smul_comp 2 σ (fun j ↦ x j (σ j)) fun i ↦ (Pi.single i 1 : ι → 𝕜)
      simp only [← Pi.single_smul, smul_eq_mul, mul_one] at h
      rw [h, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ENNReal.ofReal_natCast, ENNReal.toReal_ofNat]
    _ ≤ _ := by
      gcongr
      exact lawNorm_pi_single_apply_le one_le_two σ x

/-- **Gaussian bound of the coordinate functionals.** The Gaussian bound of the coordinate
functionals on `ℓ∞ⁿ` is exactly `√n` divided by the random norm of the basis vectors, which is the
second moment norm of the maximum of `n` independent standard Gaussian moduli. For `n = 0` both
sides are zero. -/
theorem familyBound_range_proj_eq_sqrt_card_div_lawNorm [DecidableEq ι]
    (hν : IsStandardGaussianLaw ν) :
    familyBound ν 2 2 (range (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜))) =
      ENNReal.ofReal √(Fintype.card ι) / lawNorm ν 2 (fun i ↦ (Pi.single i 1 : ι → 𝕜)) := by
  have := hν.isProbabilityMeasure
  have := hν.symmetricLaw.isNegInvariant
  apply le_antisymm
  · refine familyBound_le_of_forall fun k T hT x ↦ ?_
    choose σ hσ using hT
    obtain rfl : T = fun j ↦ ContinuousLinearMap.proj (σ j) := funext fun j ↦ (hσ j).symm
    rcases isEmpty_or_nonempty ι with _ | _
    · have : IsEmpty (Fin k) := σ.isEmpty
      simp
    have hout : lawNorm ν 2 (fun j ↦ ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜) (σ j)
        (x j)) = ENNReal.ofReal ‖WithLp.toLp 2 fun j ↦ x j (σ j)‖ := by
      simp [lawNorm_two_eq_ofReal_sqrt hν.integral_id hν.integral_norm_sq, PiLp.norm_eq_of_L2]
    rw [hout, ← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (.inl ?_)
      (.inl ((hν.memLp_id ENNReal.ofNat_ne_top).lawNorm_ne_top _))]
    · exact ofReal_norm_toLp_apply_mul_lawNorm_pi_single_one_le hν σ x
    · rw [Ne, lawNorm_eq_zero_iff (by simp [hν.eLpNorm_id_two])]
      intro h
      simpa using congrFun₂ h (Classical.arbitrary ι) (Classical.arbitrary ι)
  · have h := div_lawNorm_pi_single_le_familyBound_range_smul_proj hν.integral_id
      hν.integral_norm_sq (1 : ι → 𝕜)
    simpa [PiLp.norm_eq_of_L2] using h

/-- **Gaussian bounds and R-bounds of the coordinate functionals.** The Gaussian bound of the
coordinate functionals on `ℓ∞ⁿ`, multiplied by `√(log n) / 2`, is at most `√n`. By
`familyBound_range_proj` the right-hand side is the R-bound of the same family. -/
theorem ofReal_sqrt_log_mul_familyBound_range_proj_le (hν : IsStandardGaussianLaw ν) :
    ENNReal.ofReal (√(Real.log (Fintype.card ι)) / 2) *
        familyBound ν 2 2 (range (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜))) ≤
      ENNReal.ofReal √(Fintype.card ι) := by
  classical
  rw [familyBound_range_proj_eq_sqrt_card_div_lawNorm hν]
  exact (mul_le_mul_left (hν.sqrt_log_card_div_two_le_lawNorm_pi_single one_le_two) _).trans
    ENNReal.mul_div_le

/-- **Gaussian coordinate upper bound.** For `n ≥ 2`, the Gaussian bound of the coordinate
functionals on `ℓ∞ⁿ` is at most `√(4n / log n)`, over either scalar field. For `n = 1` the
Gaussian bound is one, while the displayed upper bound is zero under the convention `4 / 0 = 0`. -/
theorem familyBound_range_proj_le_sqrt_div_log [Nontrivial ι] (hν : IsStandardGaussianLaw ν) :
    familyBound ν 2 2 (range (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜))) ≤
      ENNReal.ofReal √(4 * Fintype.card ι / Real.log (Fintype.card ι)) := by
  have hlog : 0 < Real.log (Fintype.card ι) :=
    Real.log_pos (Nat.one_lt_cast.2 Fintype.one_lt_card)
  have h : √(4 * Fintype.card ι / Real.log (Fintype.card ι)) =
      √(Fintype.card ι) / (√(Real.log (Fintype.card ι)) / 2) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    field_simp
  rw [h, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.le_div_iff_mul_le (.inl (by simpa using hlog)) (.inl ENNReal.ofReal_ne_top), mul_comm]
  exact ofReal_sqrt_log_mul_familyBound_range_proj_le hν

end TauCeti.RBounded
