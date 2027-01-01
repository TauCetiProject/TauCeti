/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Potential.Basic
import TauCeti.Analysis.Convolution.ConjugateExponent
import TauCeti.Data.ENNReal.ExponentAboveDimension
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Continuity of Riesz gas potentials with `Lᵖ` densities

Let `E` be a real normed space of finite dimension `d` with an additive Haar measure `ρ`, and let
`s < d`. Let `f ∈ Lᵖ(ρ)` be a real function with compact support, and suppose that the measure with
density `ENNReal.ofReal ∘ f`, the positive part of `f`, with respect to `ρ` is finite. If
`p > d / (d - s)`, then the Riesz gas potential of this measure converges absolutely at every point
and is continuous. The result includes the logarithmic kernel `s = 0` and the exponent `p = ∞`.

The potential is the convolution of the positive part of `f` with the kernel. For `0 ≤ s < d` the
condition on `p` says that the kernel is locally in the conjugate space `L^q`. For `s < 0` the
kernel is continuous, so it is locally bounded, and the positive part of `f` is integrable because
the source is finite. In both cases
`HasCompactSupport.continuous_convolution_of_memLpLoc` applies. Since the potential converges
absolutely at every point, the extended-real potential defined by lower truncation agrees with the
real one and is continuous as well.

## Main statements

* `TauCeti.integrable_toReal_gasKernel_sub_withDensity_of_memLp`: absolute convergence at every
  point.
* `TauCeti.continuous_gasKernelPotential_of_memLp`: continuity of the real potential.
* `TauCeti.gasPotential_eq_coe_gasKernelPotential_of_memLp`: the extended-real potential is the
  real one at every point.
* `TauCeti.continuous_gasPotential_of_memLp`: continuity of the extended-real potential.

## References

* S. Serfaty, *Lectures on Coulomb and Riesz gases*, 2024, arXiv:2407.21194, §1.1.
* The result is the analogue for gas kernels of `TauCeti.continuous_cauchyTransform_of_memLp` in
  `TauCeti.Analysis.Complex.Pompeiu.Pointwise`.
-/

public section
noncomputable section

open Function MeasureTheory Module Set
open scoped ENNReal Convolution

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} [ρ.IsAddHaarMeasure]
  {s : ℝ} {p : ℝ≥0∞} {f : E → ℝ}

/-- In the supercritical range, the positive part of the density and the real kernel have
conjugate exponents, locally for the kernel: these are `p` and its conjugate for `0 ≤ s`, and `1`
and `∞` for `s < 0`. -/
private theorem exists_holderConjugate_memLp_max_zero_memLpLoc_gasKernel
    (hs : s < (finrank ℝ E : ℝ))
    (hp : ENNReal.ofReal ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - s)) < p) (hf : MemLp f p ρ)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))] :
    ∃ a b : ℝ≥0∞, a.HolderConjugate b ∧ MemLp (fun x ↦ max (f x) 0) a ρ ∧
      MemLpLoc b univ (fun x : E ↦ (gasKernel s x).toReal) ρ := by
  rcases lt_or_ge s 0 with hs0 | hs0
  · exact ⟨1, ∞, inferInstance, memLp_one_iff_integrable.2
      (MeasureTheory.integrable_max_zero_of_isFiniteMeasure_withDensity_ofReal hf.aemeasurable),
      (continuous_toReal_gasKernel_of_neg hs0).memLpLoc⟩
  · have hp1 : 1 < p := (ENNReal.one_le_ofReal.2
      ((one_le_div (sub_pos.2 hs)).2 (by linarith))).trans_lt hp
    have hpq : p.HolderConjugate p.conjExponent := .conjExponent hp1.le
    exact ⟨p, p.conjExponent, hpq, hf.pos_part, memLpLoc_iff.2 fun K _ hK ↦
      memLp_toReal_gasKernel_restrict (ENNReal.conjExponent_ne_top hp1)
        (hpq.mul_toReal_lt_of_ofReal_div_sub_lt (hs0.trans_lt hs) hs hp) hK.isBounded⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasCompactSupport_max_zero (hfc : HasCompactSupport f) :
    HasCompactSupport fun x ↦ max (f x) 0 :=
  hfc.comp_left (g := fun t ↦ max t 0) (max_self 0)

/-- Let `d = dim E`, `s < d` and `p > d / (d - s)`, and let `f ∈ Lᵖ(ρ)` have compact support, for
an additive Haar measure `ρ`. If the measure with density `ENNReal.ofReal ∘ f` (the positive part
of `f`) with respect to `ρ` is finite, then its Riesz gas potential converges absolutely at every
point. -/
theorem integrable_toReal_gasKernel_sub_withDensity_of_memLp (hs : s < (finrank ℝ E : ℝ))
    (hp : ENNReal.ofReal ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - s)) < p)
    (hf : MemLp f p ρ) (hfc : HasCompactSupport f)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))] (x : E) :
    Integrable (fun y ↦ (gasKernel s (x - y)).toReal)
      (ρ.withDensity fun y ↦ ENNReal.ofReal (f y)) := by
  obtain ⟨a, b, _, hfa, hkb⟩ :=
    exists_holderConjugate_memLp_max_zero_memLpLoc_gasKernel hs hp hf
  rw [integrable_withDensity_iff_integrable_smul₀' hf.aemeasurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simpa only [ConvolutionExistsAt, ContinuousLinearMap.mul_apply', ENNReal.toReal_ofReal',
    smul_eq_mul] using
    (hasCompactSupport_max_zero hfc).convolutionExists_of_memLpLoc (.mul ℝ ℝ) hfa hkb x

/-- Let `d = dim E`, `s < d` and `p > d / (d - s)`, and let `f ∈ Lᵖ(ρ)` have compact support, for
an additive Haar measure `ρ`. If the measure with density `ENNReal.ofReal ∘ f` (the positive part
of `f`) with respect to `ρ` is finite, then its real Riesz gas potential is continuous. -/
theorem continuous_gasKernelPotential_of_memLp (hs : s < (finrank ℝ E : ℝ))
    (hp : ENNReal.ofReal ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - s)) < p)
    (hf : MemLp f p ρ) (hfc : HasCompactSupport f)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))] :
    Continuous (gasKernelPotential s (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))) := by
  obtain ⟨a, b, _, hfa, hkb⟩ :=
    exists_holderConjugate_memLp_max_zero_memLpLoc_gasKernel hs hp hf
  refine ((hasCompactSupport_max_zero hfc).continuous_convolution_of_memLpLoc
    (.mul ℝ ℝ) hfa hkb).congr fun x ↦ ?_
  simp only [gasKernelPotential_apply, convolution_mul, smul_eq_mul,
    MeasureTheory.integral_withDensity_ofReal_eq_integral_max_smul hf.aemeasurable]

/-- Let `d = dim E`, `s < d` and `p > d / (d - s)`, and let `f ∈ Lᵖ(ρ)` have compact support, for
an additive Haar measure `ρ`. If the measure with density `ENNReal.ofReal ∘ f` (the positive part
of `f`) with respect to `ρ` is finite, then its extended-real Riesz gas potential is finite at
every point and agrees there with the real potential. -/
theorem gasPotential_eq_coe_gasKernelPotential_of_memLp (hs : s < (finrank ℝ E : ℝ))
    (hp : ENNReal.ofReal ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - s)) < p)
    (hf : MemLp f p ρ) (hfc : HasCompactSupport f)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))] (x : E) :
    gasPotential s (ρ.withDensity fun y ↦ ENNReal.ofReal (f y)) x =
      (gasKernelPotential s (ρ.withDensity fun y ↦ ENNReal.ofReal (f y)) x : EReal) := by
  refine gasPotential_eq_coe_gasKernelPotential s _ x
    (integrable_toReal_gasKernel_sub_withDensity_of_memLp hs hp hf hfc x) fun hs0 ↦ ?_
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    exact_mod_cast hs0.trans_lt hs)
  exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

/-- Let `d = dim E`, `s < d` and `p > d / (d - s)`, and let `f ∈ Lᵖ(ρ)` have compact support, for
an additive Haar measure `ρ`. If the measure with density `ENNReal.ofReal ∘ f` (the positive part
of `f`) with respect to `ρ` is finite, then its extended-real Riesz gas potential is continuous. -/
theorem continuous_gasPotential_of_memLp (hs : s < (finrank ℝ E : ℝ))
    (hp : ENNReal.ofReal ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - s)) < p)
    (hf : MemLp f p ρ) (hfc : HasCompactSupport f)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))] :
    Continuous (gasPotential s (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))) :=
  (continuous_coe_real_ereal.comp (continuous_gasKernelPotential_of_memLp hs hp hf hfc)).congr
    fun x ↦ (gasPotential_eq_coe_gasKernelPotential_of_memLp hs hp hf hfc x).symm

end TauCeti
