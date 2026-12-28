/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.SmallJumpLaw
import TauCeti.MeasureTheory.Integral.Bochner.Dirac
import TauCeti.Probability.Distributions.Affine

/-!
# Examples: the law of the compensated sum of small marks

Let `N` be a Poisson random measure on `ℝ≥0 × ℝ` of intensity `Leb ⊗ ν`, and `M` the compensated
sum of its marks of size at most `1`. The law of `M_t` has the characteristic function
`exp (t ∫_{|x| ≤ 1} (e^{iux} - 1 - iux) dν)` and the second moment `t ∫_{|x| ≤ 1} x² dν`. This file
evaluates both formulas in two cases.

* All marks are equal to `a`, that is, `ν = r δ_a`. If `|a| ≤ 1`, then `M_t` has the law of
  `a (K - r t)`, where `K` is Poisson of mean `r t`, and `E M_t² = r t a²`. For `a = r = 1` this is
  the law of the compensated Poisson process, with characteristic function
  `exp (t (e^{iu} - 1 - iu))` and second moment `t`: the mark `1` lies on the threshold and is
  counted. If `|a| > 1`, then `M_t = 0` almost surely.
* The measure `ν` gets additional mass at `0`. Both integrands vanish at `x = 0`, so the law of
  `M_t` does not change. The additional mass may be infinite, although `N` then almost surely gives
  infinite mass to every window `(0, t] × ℝ` with `t > 0`.

## References

* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2,
  Corollaries 9.10 and 9.11 and the proof of Theorem 9.12.
-/

public section

open MeasureTheory ProbabilityTheory Set Complex TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.Examples.SmallJumpLaw

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  {N : Ω → Measure (ℝ≥0 × ℝ)} {N' : Ω' → Measure (ℝ≥0 × ℝ)}

/-! ### Marks of one size -/

section Dirac

variable {r : ℝ≥0} {a : ℝ}

/-- For `ν = r δ_a`, the marks of size at most `1` have a finite second moment. -/
private theorem setLIntegral_sq_smul_dirac_lt_top (r : ℝ≥0) (a : ℝ) :
    ∫⁻ x in {x : ℝ | |x| ≤ 1}, ENNReal.ofReal (x ^ 2) ∂(r • Measure.dirac a) < ∞ := by
  refine (setLIntegral_le_lintegral _ _).trans_lt ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (by fun_prop)]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

/-- **Marks of one size.** If all marks are equal to `a`, with `|a| ≤ 1`, and arrive at rate `r`,
then the compensated sum `M_t` has the law of `a (K - r t)`, where `K` is Poisson of mean `r t`. -/
theorem map_compensatedSmallJumps_of_smul_dirac (ha : |a| ≤ 1)
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod (r • Measure.dirac a))) (t : ℝ≥0) :
    P.map (compensatedSmallJumps N (r • Measure.dirac a) t) =
      (poissonMeasure (r * t)).map fun k : ℕ ↦ a * ((k : ℝ) - r * t) := by
  classical
  have := hN.isProbabilityMeasure
  have hmap : (poissonMeasure (r * t)).map (fun k : ℕ ↦ a * ((k : ℝ) - r * t)) =
      ((poissonMeasure (r * t)).map (Nat.cast : ℕ → ℝ)).map fun x ↦ -(a * (r * t)) + a * x := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1 with k
    simp only [Function.comp_apply]
    ring
  rw [hmap]
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [hN.charFun_map_compensatedSmallJumps (setLIntegral_sq_smul_dirac_lt_top r a),
    charFun_map_affine, charFun_map_cast_poissonMeasure, ← Complex.exp_add,
    Measure.restrict_smul, integral_smul_nnreal_measure, setIntegral_dirac,
    ite_eq_left (by exact ha), NNReal.smul_def, Complex.real_smul]
  congr 1
  push_cast
  ring_nf

/-- The second moment of the compensated sum of marks equal to `a`, with `|a| ≤ 1`, arriving at rate
`r`: `E M_t² = r t a²`. -/
theorem integral_compensatedSmallJumps_sq_of_smul_dirac (ha : |a| ≤ 1)
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod (r • Measure.dirac a))) (t : ℝ≥0) :
    ∫ ω, compensatedSmallJumps N (r • Measure.dirac a) t ω ^ 2 ∂P = r * t * a ^ 2 := by
  classical
  rw [hN.integral_compensatedSmallJumps_sq (setLIntegral_sq_smul_dirac_lt_top r a),
    Measure.restrict_smul, integral_smul_nnreal_measure, setIntegral_dirac,
    ite_eq_left (by exact ha), NNReal.smul_def, smul_eq_mul]
  ring

/-- **The compensated Poisson process.** For marks equal to `1` arriving at rate `1`,
`E e^{iuM_t} = exp (t (e^{iu} - 1 - iu))`. -/
example (hN : IsPoissonRandomMeasure P N (nnvolume.prod (Measure.dirac 1))) (t : ℝ≥0) (u : ℝ) :
    charFun (P.map (compensatedSmallJumps N (Measure.dirac 1) t)) u =
      cexp (t * (cexp (u * I) - 1 - u * I)) := by
  classical
  rw [hN.charFun_map_compensatedSmallJumps
    (by simpa using setLIntegral_sq_smul_dirac_lt_top 1 1), setIntegral_dirac,
    ite_eq_left (by simp), mul_one]

/-- This is the characteristic function of `K - t` for `K` Poisson of mean `t`. -/
example (hN : IsPoissonRandomMeasure P N (nnvolume.prod (Measure.dirac 1))) (t : ℝ≥0) :
    P.map (compensatedSmallJumps N (Measure.dirac 1) t) =
      (poissonMeasure t).map fun k : ℕ ↦ (k : ℝ) - t := by
  simpa using map_compensatedSmallJumps_of_smul_dirac (r := 1) (a := 1) (by simp) (by simpa) t

/-- Its second moment is `E M_t² = t`. -/
example (hN : IsPoissonRandomMeasure P N (nnvolume.prod (Measure.dirac 1))) (t : ℝ≥0) :
    ∫ ω, compensatedSmallJumps N (Measure.dirac 1) t ω ^ 2 ∂P = t := by
  simpa using
    integral_compensatedSmallJumps_sq_of_smul_dirac (r := 1) (a := 1) (by simp) (by simpa) t

/-- **Beyond the threshold.** Marks of one size `|a| > 1` do not contribute: `M_t = 0` almost
surely. -/
example (ha : 1 < |a|)
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod (r • Measure.dirac a))) (t : ℝ≥0) :
    compensatedSmallJumps N (r • Measure.dirac a) t =ᵐ[P] 0 := by
  classical
  have hν := setLIntegral_sq_smul_dirac_lt_top r a
  have h := hN.integral_compensatedSmallJumps_sq hν t
  rw [Measure.restrict_smul, integral_smul_nnreal_measure, setIntegral_dirac,
    ite_eq_right (by simpa using ha), smul_zero, mul_zero, integral_eq_zero_iff_of_nonneg
    (fun _ ↦ sq_nonneg _) (hN.memLp_two_compensatedSmallJumps hν t).integrable_sq] at h
  filter_upwards [h] with ω hω
  simpa using hω

end Dirac

/-! ### Mass at `0` -/

section MassAtZero

variable {ν : Measure ℝ} {c : ℝ≥0∞}

/-- Additional mass of `ν` at `0` keeps the second moment of the marks of size at most `1`
finite. -/
private theorem setLIntegral_sq_add_smul_dirac_zero_lt_top
    (hν : ∫⁻ x in {x : ℝ | |x| ≤ 1}, ENNReal.ofReal (x ^ 2) ∂ν < ∞) :
    ∫⁻ x in {x : ℝ | |x| ≤ 1}, ENNReal.ofReal (x ^ 2) ∂(ν + c • Measure.dirac 0) < ∞ := by
  classical
  rw [Measure.restrict_add, lintegral_add_measure, Measure.restrict_smul, lintegral_smul_measure,
    setLIntegral_dirac]
  simpa

variable [SFinite ν]

/-- **Mass at `0` does not matter for the characteristic function.** If `N` has the intensity
`Leb ⊗ (ν + c δ₀)`, then `E e^{iuM_t}` is given by the formula for `ν`. The mass `c` may be
infinite. -/
theorem charFun_map_compensatedSmallJumps_of_add_smul_dirac_zero
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod (ν + c • Measure.dirac 0)))
    (hν : ∫⁻ x in {x : ℝ | |x| ≤ 1}, ENNReal.ofReal (x ^ 2) ∂ν < ∞) (t : ℝ≥0) (u : ℝ) :
    charFun (P.map (compensatedSmallJumps N (ν + c • Measure.dirac 0) t)) u =
      cexp ((t : ℂ) *
        ∫ x in {x : ℝ | |x| ≤ 1}, (cexp ((u * x : ℝ) * I) - 1 - (u * x : ℝ) * I) ∂ν) := by
  rw [hN.charFun_map_compensatedSmallJumps (setLIntegral_sq_add_smul_dirac_zero_lt_top hν),
    setIntegral_add_smul_dirac_of_eq_zero c (by simp)]

/-- **Mass at `0` does not matter for the second moment**: if `N` has the intensity
`Leb ⊗ (ν + c δ₀)`, then `E M_t² = t ∫_{|x| ≤ 1} x² dν`. -/
theorem integral_compensatedSmallJumps_sq_of_add_smul_dirac_zero
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod (ν + c • Measure.dirac 0)))
    (hν : ∫⁻ x in {x : ℝ | |x| ≤ 1}, ENNReal.ofReal (x ^ 2) ∂ν < ∞) (t : ℝ≥0) :
    ∫ ω, compensatedSmallJumps N (ν + c • Measure.dirac 0) t ω ^ 2 ∂P =
      t * ∫ x in {x : ℝ | |x| ≤ 1}, x ^ 2 ∂ν := by
  rw [hN.integral_compensatedSmallJumps_sq (setLIntegral_sq_add_smul_dirac_zero_lt_top hν),
    setIntegral_add_smul_dirac_of_eq_zero c (by simp)]

/-- **Mass at `0` does not matter for the law**: the compensated sums for the intensities
`Leb ⊗ (ν + c δ₀)` and `Leb ⊗ ν` have the same law at every time. -/
example (hN : IsPoissonRandomMeasure P N (nnvolume.prod (ν + c • Measure.dirac 0)))
    (hN' : IsPoissonRandomMeasure P' N' (nnvolume.prod ν))
    (hν : ∫⁻ x in {x : ℝ | |x| ≤ 1}, ENNReal.ofReal (x ^ 2) ∂ν < ∞) (t : ℝ≥0) :
    P.map (compensatedSmallJumps N (ν + c • Measure.dirac 0) t) =
      P'.map (compensatedSmallJumps N' ν t) := by
  have := hN.isProbabilityMeasure
  have := hN'.isProbabilityMeasure
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_map_compensatedSmallJumps_of_add_smul_dirac_zero hN hν,
    hN'.charFun_map_compensatedSmallJumps hν]

/-- **Infinite mass at `0`.** If `N` has the intensity `Leb ⊗ (∞ δ₀)`, then almost surely it gives
infinite mass to the window `(0, t] × ℝ` with `t > 0`, and yet `M_t = 0`. -/
example (hN : IsPoissonRandomMeasure P N (nnvolume.prod ((∞ : ℝ≥0∞) • Measure.dirac 0)))
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, N ω (Ioc 0 t ×ˢ univ) = ∞ ∧
      compensatedSmallJumps N ((∞ : ℝ≥0∞) • Measure.dirac 0) t ω = 0 := by
  have hN' : IsPoissonRandomMeasure P N
      (nnvolume.prod ((0 : Measure ℝ) + (∞ : ℝ≥0∞) • Measure.dirac 0)) := by rwa [zero_add]
  have hν := setLIntegral_sq_add_smul_dirac_zero_lt_top (ν := 0) (c := ∞) (by simp)
  have h := integral_compensatedSmallJumps_sq_of_add_smul_dirac_zero hN' (by simp) t
  simp only [Measure.restrict_zero, integral_zero_measure, mul_zero] at h
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (hN'.memLp_two_compensatedSmallJumps hν t).integrable_sq] at h
  have htop : nnvolume.prod ((∞ : ℝ≥0∞) • Measure.dirac (0 : ℝ)) (Ioc 0 t ×ˢ univ) = ∞ := by
    rw [Measure.nnvolume_prod_Ioc]
    simp [ENNReal.mul_top, ht.ne']
  filter_upwards [h, hN.ae_eq_top (measurableSet_Ioc.prod .univ) htop] with ω hω hω'
  exact ⟨hω', by simpa using hω⟩

end MassAtZero

end TauCeti.Examples.SmallJumpLaw
