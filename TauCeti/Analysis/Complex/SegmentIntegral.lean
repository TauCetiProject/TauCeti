/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Analytic dependence of integrals along the segment `[0, z]`

If `f` is holomorphic on a set `U` that is star-convex about `0`, then the segment from `0` to any
`z ∈ U` lies in `U`, and averaging `f` along it against a weight integrable on `[0, 1]` gives a
holomorphic function of `z`:

```text
z ↦ ∫₀¹ g(t) f(z t) dt.
```

The weight may be singular at the endpoints, as the Beta weight `t^{a-1} (1 - t)^{b-a-1}` of
Euler's integral for the hypergeometric functions is. This is the compact-parameter theorem
`TauCeti.analyticAt_integral_smul` applied to the kernel `(z, y) ↦ f (z y)` on the compact set
`[0, 1] ⊆ ℂ`.

## Main results

* `TauCeti.analyticOnNhd_intervalIntegral_smul_comp_mul_ofReal`: `z ↦ ∫₀¹ g(t) • f(z t) dt` is
  analytic on `U`.
-/

public section

open Complex MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Analytic dependence of an integral along the segment `[0, z]`.** If `f` is analytic on a set
`U` that is star-convex about `0`, then for every weight `g` integrable on `[0, 1]` the integral
`z ↦ ∫₀¹ g(t) • f(z t) dt` is analytic on `U`. -/
theorem analyticOnNhd_intervalIntegral_smul_comp_mul_ofReal {f : ℂ → E} {U : Set ℂ}
    (hU : StarConvex ℝ 0 U) (hf : AnalyticOnNhd ℂ f U) {g : ℝ → ℂ}
    (hg : IntervalIntegrable g volume 0 1) :
    AnalyticOnNhd ℂ (fun z => ∫ t in 0..1, g t • f (z * t)) U := by
  intro z hz
  -- Clamp the integration variable to `[0, 1]`, which does not change the integral, so that the
  -- compact-parameter theorem applies with the compact set `K = [0, 1] ⊆ ℂ`.
  let φ : ℝ → ℂ := fun t => ((projIcc 0 1 zero_le_one t : ℝ) : ℂ)
  have hφ : Continuous φ := continuous_ofReal.comp (continuous_subtypeVal.comp continuous_projIcc)
  have hφK (t : ℝ) : φ t ∈ ofReal '' Icc (0 : ℝ) 1 :=
    ⟨_, (projIcc 0 1 zero_le_one t).property, rfl⟩
  have hkernel : ∀ y ∈ ofReal '' Icc (0 : ℝ) 1,
      AnalyticAt ℂ (fun q : ℂ × ℂ => f (q.1 * q.2)) (z, y) := by
    rintro _ ⟨t, ht, rfl⟩
    have hmem : z * t ∈ U := by
      simpa [real_smul, mul_comm] using hU.smul_mem hz ht.1 ht.2
    exact (hf _ hmem).comp_of_eq (analyticAt_fst.mul analyticAt_snd) rfl
  have h := analyticAt_integral_smul (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (isCompact_Icc.image continuous_ofReal) hφ hφK hkernel
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg)
  convert h using 2 with w
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [φ, projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht)]

end TauCeti
