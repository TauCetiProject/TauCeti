/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Analytic.MultiIndex.Coeff
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Multivariate generating functions of laws on `ℕᵐ`

For a finite measure `Q` on `ι → ℕ`, `ι` finite, the generating function
`z ↦ ∫ ∏ⱼ z j ^ a j dQ(a)` on the closed unit polydisc `‖z j‖ ≤ 1` of `𝕜 = ℝ` or `ℂ` is the power
series `∑ₐ Q {a} ∏ⱼ z j ^ a j` of the masses of `Q`
(`MeasureTheory.hasSum_measureReal_singleton_mul_prod_pow`). By the identity theorem for
multi-index power series (`TauCeti.eq_of_forall_mem_ball_tsum_prod_pow_smul_eq`), the masses of `Q`
are the coefficients of any absolutely convergent expansion of its generating function on the
open unit polydisc (`MeasureTheory.measureReal_singleton_eq_of_integral_prod_pow_eq_tsum`), so a
finite measure on `ι → ℕ` is determined by its generating function there
(`MeasureTheory.Measure.ext_of_integral_prod_pow`). This is the multivariate form of the
uniqueness of a law on `ℕ` given its probability-generating function
(`TauCeti.Probability.measure_eq_of_pgf_eqOn`); joint laws of counts of point processes are
identified this way.
-/

public section

namespace MeasureTheory

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- **The generating function of a finite measure on `ℕᵐ` is the series of its masses.** On the
closed unit polydisc `‖z j‖ ≤ 1`, `∫ ∏ⱼ z j ^ a j dQ(a) = ∑ₐ Q {a} ∏ⱼ z j ^ a j`, the series
converging absolutely. -/
theorem hasSum_measureReal_singleton_mul_prod_pow (Q : Measure (ι → ℕ)) [IsFiniteMeasure Q]
    {z : ι → 𝕜} (hz : ∀ j, ‖z j‖ ≤ 1) :
    HasSum (fun a ↦ (Q.real {a} : 𝕜) * ∏ j, z j ^ a j) (∫ a, ∏ j, z j ^ a j ∂Q) := by
  have hint : Integrable (fun a : ι → ℕ ↦ ∏ j, z j ^ a j) Q := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun a ↦ ?_)
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hz j)
  simp only [integral_countable hint, RCLike.real_smul_eq_coe_mul]
  refine (Summable.of_norm ?_).hasSum
  simpa only [norm_mul, RCLike.norm_ofReal, abs_of_nonneg measureReal_nonneg] using
    summable_measureReal_mul_norm_of_integrable hint

/-- The masses of a finite measure on a space with measurable singletons are absolutely
summable. -/
private theorem summable_norm_measureReal_singleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (Q : Measure X) [IsFiniteMeasure Q] :
    Summable fun a : X ↦ ‖(Q.real {a} : 𝕜)‖ := by
  simpa [abs_of_nonneg measureReal_nonneg] using
    summable_measureReal_mul_norm_of_integrable (integrable_const (1 : ℝ)) (ν := Q)

/-- **The masses of a finite measure on `ℕᵐ` are the coefficients of its generating function.**
If the coefficients `d a` are absolutely summable and
`∫ ∏ⱼ z j ^ a j dQ(a) = ∑ₐ d a ∏ⱼ z j ^ a j` whenever `‖z j‖ < 1` for every `j`, then
`Q {a} = d a` for every `a`. -/
theorem measureReal_singleton_eq_of_integral_prod_pow_eq_tsum (Q : Measure (ι → ℕ))
    [IsFiniteMeasure Q] {d : (ι → ℕ) → 𝕜} (hd : Summable fun a ↦ ‖d a‖)
    (h : ∀ z : ι → 𝕜, (∀ j, ‖z j‖ < 1) → ∫ a, ∏ j, z j ^ a j ∂Q = ∑' a, d a * ∏ j, z j ^ a j)
    (a : ι → ℕ) : (Q.real {a} : 𝕜) = d a := by
  refine congrFun (TauCeti.eq_of_forall_mem_ball_tsum_prod_pow_smul_eq (𝕜 := 𝕜)
    (c := fun a ↦ (Q.real {a} : 𝕜)) one_pos
    (by simpa using summable_norm_measureReal_singleton (𝕜 := 𝕜) Q) (by simpa using hd)
    fun z hz ↦ ?_) a
  have hz' (j : ι) : ‖z j‖ < 1 := (norm_le_pi_norm z j).trans_lt (mem_ball_zero_iff.1 hz)
  simp only [smul_eq_mul, mul_comm (∏ j, z j ^ _)]
  rw [(hasSum_measureReal_singleton_mul_prod_pow Q fun j ↦ (hz' j).le).tsum_eq, h z hz']

/-- **A finite measure on `ℕᵐ` is determined by its generating function** on the open unit
polydisc: if `∫ ∏ⱼ z j ^ a j dQ(a) = ∫ ∏ⱼ z j ^ a j dQ'(a)` whenever `‖z j‖ < 1` for every `j`,
then `Q = Q'`. -/
theorem Measure.ext_of_integral_prod_pow {Q Q' : Measure (ι → ℕ)} [IsFiniteMeasure Q]
    [IsFiniteMeasure Q']
    (h : ∀ z : ι → 𝕜, (∀ j, ‖z j‖ < 1) → ∫ a, ∏ j, z j ^ a j ∂Q = ∫ a, ∏ j, z j ^ a j ∂Q') :
    Q = Q' :=
  Measure.ext_of_measureReal_singleton fun a ↦ by
    exact_mod_cast measureReal_singleton_eq_of_integral_prod_pow_eq_tsum Q
      (summable_norm_measureReal_singleton Q') (fun z hz ↦ (h z hz).trans
        (hasSum_measureReal_singleton_mul_prod_pow Q' fun j ↦ (hz j).le).tsum_eq.symm) a

end MeasureTheory
