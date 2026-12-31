/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Moments.Tilted

/-!
# Generating functions of exponentially tilted measures

Tilting a measure `μ` along a real statistic `X` with parameter `t` reweights it by
`exp (t * X) / mgf X μ t`. Its moment-generating function in the variable `s` is therefore the
moment-generating function of `μ` shifted by `t` and renormalized:
`mgf X (μ.tilted (t * X ·)) s = mgf X μ (t + s) / mgf X μ t`. When `exp (t * X)` is
`μ`-integrable, its exponential-integrability domain is the domain of `μ` translated by `-t`, and
its cumulant-generating function is `s ↦ cgf X μ (t + s) - cgf X μ t` there.

Mathlib's `ProbabilityTheory.integral_tilted_mul_self` and
`ProbabilityTheory.variance_tilted_mul` give the first two derivatives of the cumulant-generating
function; the results here describe the whole transform.

## Main results

* `TauCeti.mgf_tilted_mul`: the shifted and renormalized moment-generating function;
* `TauCeti.moment_tilted_mul`: the moments of the tilt as ratios of integrals against `μ`;
* `TauCeti.integrableExpSet_tilted_mul`: the translated exponential-integrability domain;
* `TauCeti.integrable_pow_tilted_mul`: the powers of `X` are integrable under a tilt by a
  parameter in the interior of the exponential-integrability domain;
* `TauCeti.cgf_tilted_mul`: the shifted and recentred cumulant-generating function;
* `TauCeti.complexMGF_tilted_mul`: the shifted and renormalized complex moment-generating
  function, and `MeasureTheory.Measure.charFun_tilted_mul`: the characteristic function
  `t ↦ complexMGF id P (s + t * I) / mgf id P s` of a tilted law on `ℝ`.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {t s : ℝ}

/-- **The moment-generating function of an exponential tilt.** No integrability hypothesis is
needed: when `exp (t * X)` is not integrable both sides vanish. -/
theorem mgf_tilted_mul (X : Ω → ℝ) (μ : Measure Ω) (t s : ℝ) :
    mgf X (μ.tilted (t * X ·)) s = mgf X μ (t + s) / mgf X μ t := by
  simp [mgf, integral_tilted_mul_eq_mgf, div_mul_eq_mul_div, ← exp_add, ← add_mul, integral_div]

/-- **The moments of an exponential tilt** as ratios of integrals against `μ`. No integrability
hypothesis is needed: when `exp (t * X)` is not integrable both sides vanish. -/
theorem moment_tilted_mul (X : Ω → ℝ) (μ : Measure Ω) (t : ℝ) (n : ℕ) :
    moment X n (μ.tilted (t * X ·)) = μ[fun ω ↦ X ω ^ n * exp (t * X ω)] / mgf X μ t := by
  simp_rw [moment_def, Pi.pow_apply, integral_tilted_mul_eq_mgf, smul_eq_mul, ← integral_div]
  congr with ω
  ring

/-- When `exp (t * X)` is `μ`-integrable, the exponential-integrability domain of the tilt
`μ.tilted (t * X ·)` is that of `μ` translated by `-t`. Without this hypothesis the tilt is the
zero measure, whose domain is all of `ℝ`. -/
theorem integrableExpSet_tilted_mul (ht : Integrable (fun ω ↦ exp (t * X ω)) μ) :
    integrableExpSet X (μ.tilted (t * X ·)) = (t + ·) ⁻¹' integrableExpSet X μ := by
  ext s
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_preimage,
    integrable_tilted_iff ht, smul_eq_mul, ← exp_add, ← add_mul]

/-- The powers of `X` are integrable under a tilt by a parameter in the interior of the
exponential-integrability domain. -/
theorem integrable_pow_tilted_mul (ht : t ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    Integrable (fun ω ↦ X ω ^ n) (μ.tilted (t * X ·)) := by
  rw [integrable_tilted_iff (interior_subset (s := integrableExpSet X μ) ht)]
  simpa only [smul_eq_mul, mul_comm] using
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht n

/-- **The cumulant-generating function of an exponential tilt.** When the exponential moments at
`t` and `t + s` are both finite, tilting by `t` shifts the cumulant-generating function by `t` and
recentres it at zero. For the zero measure both sides vanish. -/
theorem cgf_tilted_mul (ht : Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hts : Integrable (fun ω ↦ exp ((t + s) * X ω)) μ) :
    cgf X (μ.tilted (t * X ·)) s = cgf X μ (t + s) - cgf X μ t := by
  obtain rfl | hμ := eq_or_ne μ 0
  · simp
  rw [cgf, mgf_tilted_mul, log_div (mgf_pos' hμ hts).ne' (mgf_pos' hμ ht).ne', cgf, cgf]

/-- **The complex moment-generating function of an exponential tilt.** No integrability
hypothesis is needed: when `exp (t * X)` is not integrable both sides vanish. -/
theorem complexMGF_tilted_mul (X : Ω → ℝ) (μ : Measure Ω) (t : ℝ) (z : ℂ) :
    complexMGF X (μ.tilted (t * X ·)) z = complexMGF X μ (t + z) / mgf X μ t := by
  simp only [complexMGF, integral_tilted_mul_eq_mgf, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_exp, Complex.ofReal_mul, div_mul_eq_mul_div, ← Complex.exp_add, ← add_mul,
    integral_div]

end TauCeti

namespace MeasureTheory.Measure

/-- **The characteristic function of an exponential tilt** of a measure on `ℝ`:
`charFun (P.tilted (s * ·)) t = complexMGF id P (s + t * I) / mgf id P s`. No integrability
hypothesis is needed: when `exp (s * x)` is not integrable both sides vanish. -/
theorem charFun_tilted_mul (P : Measure ℝ) (s t : ℝ) :
    charFun (P.tilted (s * ·)) t = complexMGF id P (s + t * Complex.I) / mgf id P s := by
  simpa only [complexMGF_id_mul_I, id_eq] using
    TauCeti.complexMGF_tilted_mul id P s (t * Complex.I)

end MeasureTheory.Measure
