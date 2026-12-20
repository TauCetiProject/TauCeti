/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.LpSpan
import TauCeti.Analysis.SpecialFunctions.Airy.Coefficients
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Scalar real and circular Gaussian moment comparison

The ratio of the moment norm of a standard real Gaussian to that of a standard
circular complex Gaussian tends to `√2` as the exponent tends to infinity.
Consequently, a comparison valid at every finite exponent at least one must have
factor at least `√2`, already for a single scalar coefficient. This supplies the
obstruction to improving the real-to-circular comparison uniformly in the exponent.
It does not assert optimality at any one fixed exponent.

Both Gaussian laws have second absolute moment one. The calculation uses their
absolute-moment formulas and the large-argument asymptotic of the Gamma quotient
`Real.airyChi`, a consequence of Wendel's inequalities.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace TauCeti.Probability

/-- The ratio of real to circular scalar Gaussian moment norms, expressed as a rooted
Gamma quotient. Both norms use the variance-one normalization. -/
theorem toReal_eLpNorm_id_gaussianReal_div_properComplexGaussianScalar {p : ℝ} (hp : 0 < p) :
    (eLpNorm id (ENNReal.ofReal p) (gaussianReal 0 1)).toReal /
        (eLpNorm id (ENNReal.ofReal p) properComplexGaussianScalar).toReal =
      Real.sqrt 2 /
        (Real.sqrt Real.pi * Real.Gamma (1 + p / 2) / Real.Gamma ((p + 1) / 2)) ^ p⁻¹ := by
  have hΓ₁ : 0 < Real.Gamma ((p + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ₂ : 0 < Real.Gamma (1 + p / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  rw [eLpNorm_id_gaussianReal 1 (by positivity) (by simp),
    eLpNorm_id_properComplexGaussianScalar (by positivity) (by simp)]
  simp only [ENNReal.toReal_ofReal hp.le, NNReal.coe_one, mul_one]
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    Real.div_rpow hΓ₁.le hπ.le,
    Real.div_rpow (mul_pos hπ hΓ₂).le hΓ₁.le,
    Real.mul_rpow hπ.le hΓ₂.le]
  field_simp

/-- The real-to-circular scalar Gaussian moment-norm ratio tends to `√2` as the finite
exponent tends to infinity. -/
theorem tendsto_toReal_eLpNorm_id_gaussianReal_div_properComplexGaussianScalar :
    Tendsto (fun p : ℝ ↦
      (eLpNorm id (ENNReal.ofReal p) (gaussianReal 0 1)).toReal /
        (eLpNorm id (ENNReal.ofReal p) properComplexGaussianScalar).toReal)
      atTop (𝓝 (Real.sqrt 2)) := by
  have hquot : Tendsto (fun p : ℝ ↦ Real.airyChi p / Real.sqrt (Real.pi * p / 2))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
      positivity)).1 Real.isEquivalent_airyChi
  have hsqrt : Tendsto (fun p : ℝ ↦
      (Real.pi / 2 * p) ^ (Real.pi / 4 / (1 * (Real.pi / 2 * p) + 0))) atTop (𝓝 1) :=
    (tendsto_rpow_div_mul_add (Real.pi / 4) 1 0 one_ne_zero.symm).comp
      (tendsto_id.const_mul_atTop (by positivity))
  have hroot : Tendsto (fun p : ℝ ↦ Real.airyChi p ^ p⁻¹) atTop (𝓝 1) := by
    have h := (hquot.rpow tendsto_inv_atTop_zero (Or.inl one_ne_zero)).mul hsqrt
    rw [Real.one_rpow, one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hs : 0 < Real.sqrt (Real.pi * p / 2) := by positivity
    have hχ : 0 ≤ Real.airyChi p := by
      rw [Real.airyChi_def]
      have := Real.Gamma_pos_of_pos (by positivity : 0 < p / 2 + 1)
      have := Real.Gamma_pos_of_pos (by positivity : 0 < p / 2 + 1 / 2)
      positivity
    -- The power `(πp/2)^(π/(4 · πp/2))` is the `p`-th root of `√(πp/2)`.
    have hexp : (Real.pi / 2 * p) ^ (Real.pi / 4 / (1 * (Real.pi / 2 * p) + 0)) =
        Real.sqrt (Real.pi * p / 2) ^ p⁻¹ := by
      have hb : Real.pi / 2 * p = Real.pi * p / 2 := by ring
      have he : Real.pi / 4 / (1 * (Real.pi / 2 * p) + 0) = 1 / 2 * p⁻¹ := by
        field_simp
        ring
      rw [he, hb, Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow]
    rw [hexp, ← Real.mul_rpow (div_nonneg hχ hs.le) hs.le, div_mul_cancel₀ _ hs.ne']
  have hlim := (tendsto_const_nhds (x := Real.sqrt 2)).div hroot one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  -- The Gamma quotient of the exact ratio is `Real.airyChi p`.
  have hΓ : Real.sqrt Real.pi * Real.Gamma (1 + p / 2) / Real.Gamma ((p + 1) / 2) =
      Real.airyChi p := by
    rw [Real.airyChi_def, add_comm 1, add_div]
  rw [Pi.div_apply, toReal_eLpNorm_id_gaussianReal_div_properComplexGaussianScalar hp, hΓ]

/-- Any real-to-circular Gaussian comparison factor valid at every finite exponent
at least one is at least `√2`, even if only scalar Gaussian variables are tested. -/
theorem sqrt_two_le_of_forall_toReal_eLpNorm_id_gaussianReal_le {C : ℝ}
    (hC : ∀ p : ℝ, 1 ≤ p →
      (eLpNorm id (ENNReal.ofReal p) (gaussianReal 0 1)).toReal ≤
        C * (eLpNorm id (ENNReal.ofReal p) properComplexGaussianScalar).toReal) :
    Real.sqrt 2 ≤ C := by
  apply le_of_tendsto tendsto_toReal_eLpNorm_id_gaussianReal_div_properComplexGaussianScalar
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hpos := toReal_eLpNorm_id_properComplexGaussianScalar_pos
    (p := ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr hp₀).ne' (by simp)
  exact (div_le_iff₀ hpos).2 (hC p hp)

end TauCeti.Probability
