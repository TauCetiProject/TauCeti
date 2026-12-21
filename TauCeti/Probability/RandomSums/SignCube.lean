/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.SignCube
public import TauCeti.Probability.RandomSums.AngularProfile
public import TauCeti.Probability.RandomSums.Realization
import Mathlib.Probability.Independence.InfinitePi

/-!
# Circular sums tested on the complex sign cube

The coordinate signs, regarded as vectors in the complex supremum-norm space of
functions on a finite sign cube, have every positive Rademacher moment equal to the number
of coordinates. With independent circular coefficients instead, the moment norm
divided by that number tends to the mean absolute real projection of the law.
Thus a lower comparison multiplier valid in all complex Banach spaces cannot
exceed that mean. All finite exponents at least one are covered, and the circular
law may be unbounded or have an atom at zero.

The moment limit combines the angular maximum identity for sign sums with the
Banach-valued law of large numbers for continuous angular profiles.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 10–14 (comparison of circular and real-sign sums).
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {ν : Measure ℂ} [IsProbabilityMeasure ν]

/-- For a circular law, the moment norm of the normalized coordinate-sign synthesis tends
to the mean absolute real projection. The supremum over the sign cube is taken before
the moment norm. -/
theorem tendsto_lawNorm_intCast_apply_average (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hν : MemLp id p ν) (hs : SymmetricLaw ℂ id ν) :
    Tendsto (fun n : ℕ ↦ ν.lawNorm p
      (fun i ↦ (n : ℝ)⁻¹ • (fun ε : Fin n → ℤˣ ↦ (((ε i : ℤ) : ℂ)))))
      atTop (𝓝 (ENNReal.ofReal (∫ z, |z.re| ∂ν))) := by
  -- Realize every finite product law on one independent sequence.
  let μ := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hlaw (i : ℕ) : HasLaw (fun ω : ℕ → ℂ ↦ ω i) ν μ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).hasLaw
  have hid (i : ℕ) : IdentDistrib (fun ω : ℕ → ℂ ↦ ω i) id μ ν :=
    (hlaw i).identDistrib (MeasurePreserving.id ν).hasLaw
  have hi : iIndepFun (fun i (ω : ℕ → ℂ) ↦ ω i) μ :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (z : ℂ) ↦ z) (fun _ ↦ measurable_id)
  have hc : Continuous Complex.angularProfile :=
    Complex.lipschitzWith_angularProfile.continuous
  have hlim := tendsto_eLpNorm_angularProfile_average hp hp'
    ((hid 0).symm.memLp_snd hν) (fun i j hij ↦ hi.indepFun hij)
    (fun i ↦ (hid i).trans (hid 0).symm) (SymmetricLaw.of_identDistrib (hid 0) hs)
  have heq (n : ℕ) : ν.lawNorm p
      (fun i ↦ (n : ℝ)⁻¹ • (fun ε : Fin n → ℤˣ ↦ (((ε i : ℤ) : ℂ)))) =
      eLpNorm (fun ω : ℕ → ℂ ↦ (n : ℝ)⁻¹ •
        ∑ j ∈ Finset.range n, Complex.angularProfile (ω j)) p μ := by
    -- The angular maximum computes the supremum norm on the sign cube.
    rw [← (hi.precomp Fin.val_injective).eLpNorm_sum_smul_eq_lawNorm
      (fun i ↦ hlaw i) p]
    apply eLpNorm_congr_norm_ae
      ((by fun_prop : Continuous (fun ω : ℕ → ℂ ↦ ∑ i : Fin n,
        ω i • ((n : ℝ)⁻¹ • (fun ε : Fin n → ℤˣ ↦ (((ε i : ℤ) : ℂ)))))).aestronglyMeasurable)
      ((by fun_prop : Continuous (fun ω : ℕ → ℂ ↦ (n : ℝ)⁻¹ •
        ∑ j ∈ Finset.range n, Complex.angularProfile (ω j))).aestronglyMeasurable)
    filter_upwards [] with ω
    simp_rw [smul_comm _ ((n : ℝ)⁻¹), ← Finset.smul_sum, norm_smul]
    rw [norm_sum_smul_intCast_apply_eq_norm_sum_angularProfile,
      Fin.sum_univ_eq_sum_range (fun j ↦ Complex.angularProfile (ω j)) n]
  have hmean : (∫ ω : ℕ → ℂ, |(ω 0).re| ∂μ) = ∫ z : ℂ, |z.re| ∂ν :=
    ((hid 0).comp (by fun_prop : Measurable fun z : ℂ ↦ |z.re|)).integral_eq
  simpa only [← heq, hmean] using hlim

/-- Any lower circular-to-sign multiplier that works for all finite families in the
complex sign-cube spaces is at most the mean absolute real projection of the circular law.
In particular this is necessary for a multiplier valid on all complex Banach spaces. -/
theorem le_integral_abs_re_of_forall_rademacherMoment_le_lawNorm
    {p : ℝ} (hp : 1 ≤ p) (hν : MemLp id (.ofReal p) ν)
    (hs : SymmetricLaw ℂ id ν) {C : ℝ≥0}
    (hC : ∀ (n : ℕ) (x : Fin n → (Fin n → ℤˣ) → ℂ),
      (C : ℝ≥0∞) * ENNReal.ofReal (rademacherMoment p x) ≤ ν.lawNorm (.ofReal p) x) :
    (C : ℝ) ≤ ∫ z, |z.re| ∂ν := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hlim := tendsto_lawNorm_intCast_apply_average (.ofReal p)
    (by simpa using ENNReal.ofReal_le_ofReal hp) ENNReal.ofReal_ne_top hν hs
  have hbound : ∀ᶠ n : ℕ in atTop, (C : ℝ≥0∞) ≤ ν.lawNorm (.ofReal p)
      (fun i ↦ (n : ℝ)⁻¹ • (fun ε : Fin n → ℤˣ ↦ (((ε i : ℤ) : ℂ)))) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h := hC n (fun i ↦ (n : ℝ)⁻¹ • (fun ε : Fin n → ℤˣ ↦ (((ε i : ℤ) : ℂ))))
    simpa [rademacherMoment_smul hp0,
      rademacherMoment_intCast_apply_eq_card hp0, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹), hn.ne'] using h
  exact ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun z : ℂ ↦ abs_nonneg z.re) |>.mp
    (by simpa only [ENNReal.ofReal_coe_nnreal] using ge_of_tendsto hlim hbound)

end TauCeti
