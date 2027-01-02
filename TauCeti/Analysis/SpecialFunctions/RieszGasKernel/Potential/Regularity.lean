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
`s < d`. Let `f ∈ Lᵖ(ρ)` be a real function, and suppose that the measure with density
`ENNReal.ofReal ∘ f`, the positive part of `f`, with respect to `ρ` is finite and has compact
support. If `p > d / (d - s)`, then the Riesz gas potential of this measure converges absolutely at
every point and is continuous. The result includes the logarithmic kernel `s = 0` and the exponent
`p = ∞`.

The potential is the convolution of the positive part of `f` with the kernel. The positive part
vanishes almost everywhere outside the support of the measure, so it may be cut off there. For
`0 ≤ s < d` the condition on `p` says that the kernel is locally in the conjugate space `L^q`. For
`s < 0` the kernel is continuous, so it is locally bounded, and the positive part of `f` is
integrable because the source is finite. In both cases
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

/-- In the supercritical range, if the measure with density `ENNReal.ofReal ∘ f` has compact
support, then the positive part of `f` agrees almost everywhere with a compactly supported function
`g`, and `g` and the real kernel have conjugate exponents, locally for the kernel: these are `p` and
its conjugate for `0 ≤ s`, and `1` and `∞` for `s < 0`. -/
private theorem exists_holderConjugate_memLp_memLpLoc_gasKernel
    (hs : s < (finrank ℝ E : ℝ))
    (hp : ENNReal.ofReal ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - s)) < p) (hf : MemLp f p ρ)
    (hK : IsCompact (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)).support)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))] :
    ∃ (a b : ℝ≥0∞) (g : E → ℝ), a.HolderConjugate b ∧ (fun x ↦ max (f x) 0) =ᵐ[ρ] g ∧
      HasCompactSupport g ∧ MemLp g a ρ ∧
      MemLpLoc b univ (fun x : E ↦ (gasKernel s x).toReal) ρ := by
  set K := (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)).support
  have hg : (fun x ↦ max (f x) 0) =ᵐ[ρ] K.indicator fun x ↦ max (f x) 0 := by
    have h := (withDensity_apply_eq_zero' hf.aemeasurable.ennreal_ofReal).1
      (Measure.measure_compl_support (μ := ρ.withDensity fun x ↦ ENNReal.ofReal (f x)))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
    · rw [indicator_of_notMem hxK, max_eq_right]
      by_contra! hfx
      exact hx ⟨(ENNReal.ofReal_pos.2 hfx).ne', hxK⟩
  have hgc : HasCompactSupport (K.indicator fun x ↦ max (f x) 0) :=
    .of_support_subset_isCompact hK support_indicator_subset
  rcases lt_or_ge s 0 with hs0 | hs0
  · exact ⟨1, ∞, _, inferInstance, hg, hgc, (memLp_one_iff_integrable.2
      (MeasureTheory.integrable_max_zero_of_isFiniteMeasure_withDensity_ofReal
        hf.aemeasurable)).ae_eq hg, (continuous_toReal_gasKernel_of_neg hs0).memLpLoc⟩
  · have hp1 : 1 < p := (ENNReal.one_le_ofReal.2
      ((one_le_div (sub_pos.2 hs)).2 (by linarith))).trans_lt hp
    have hpq : p.HolderConjugate p.conjExponent := .conjExponent hp1.le
    exact ⟨p, p.conjExponent, _, hpq, hg, hgc, hf.pos_part.ae_eq hg, memLpLoc_iff.2 fun S _ hS ↦
      memLp_toReal_gasKernel_restrict (ENNReal.conjExponent_ne_top hp1)
        (hpq.mul_toReal_lt_of_ofReal_div_sub_lt (hs0.trans_lt hs) hs hp) hS.isBounded⟩

/-- Let `d = dim E`, `s < d` and `p > d / (d - s)`, and let `f ∈ Lᵖ(ρ)` for an additive Haar
measure `ρ`. If the measure with density `ENNReal.ofReal ∘ f` (the positive part of `f`) with
respect to `ρ` is finite and has compact support, then its Riesz gas potential converges
absolutely at every point. -/
theorem integrable_toReal_gasKernel_sub_withDensity_of_memLp (hs : s < (finrank ℝ E : ℝ))
    (hp : ENNReal.ofReal ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - s)) < p)
    (hf : MemLp f p ρ) (hK : IsCompact (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)).support)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))] (x : E) :
    Integrable (fun y ↦ (gasKernel s (x - y)).toReal)
      (ρ.withDensity fun y ↦ ENNReal.ofReal (f y)) := by
  obtain ⟨a, b, g, _, hfg, hgc, hga, hkb⟩ :=
    exists_holderConjugate_memLp_memLpLoc_gasKernel hs hp hf hK
  rw [integrable_withDensity_iff_integrable_smul₀' hf.aemeasurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (hgc.convolutionExists_of_memLpLoc (.mul ℝ ℝ) hga hkb x).congr ?_
  filter_upwards [hfg] with y hy
  rw [ContinuousLinearMap.mul_apply', ENNReal.toReal_ofReal', smul_eq_mul, hy]

/-- Let `d = dim E`, `s < d` and `p > d / (d - s)`, and let `f ∈ Lᵖ(ρ)` for an additive Haar
measure `ρ`. If the measure with density `ENNReal.ofReal ∘ f` (the positive part of `f`) with
respect to `ρ` is finite and has compact support, then its real Riesz gas potential is
continuous. -/
theorem continuous_gasKernelPotential_of_memLp (hs : s < (finrank ℝ E : ℝ))
    (hp : ENNReal.ofReal ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - s)) < p)
    (hf : MemLp f p ρ) (hK : IsCompact (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)).support)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))] :
    Continuous (gasKernelPotential s (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))) := by
  obtain ⟨a, b, g, _, hfg, hgc, hga, hkb⟩ :=
    exists_holderConjugate_memLp_memLpLoc_gasKernel hs hp hf hK
  refine (hgc.continuous_convolution_of_memLpLoc (.mul ℝ ℝ) hga hkb).congr fun x ↦ ?_
  rw [gasKernelPotential_apply, convolution_mul,
    MeasureTheory.integral_withDensity_ofReal_eq_integral_max_smul hf.aemeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hfg] with y hy
  rw [smul_eq_mul, hy]

/-- Let `d = dim E`, `s < d` and `p > d / (d - s)`, and let `f ∈ Lᵖ(ρ)` for an additive Haar
measure `ρ`. If the measure with density `ENNReal.ofReal ∘ f` (the positive part of `f`) with
respect to `ρ` is finite and has compact support, then its extended-real Riesz gas
potential is finite at every point and agrees there with the real potential. -/
theorem gasPotential_eq_coe_gasKernelPotential_of_memLp (hs : s < (finrank ℝ E : ℝ))
    (hp : ENNReal.ofReal ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - s)) < p)
    (hf : MemLp f p ρ) (hK : IsCompact (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)).support)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))] (x : E) :
    gasPotential s (ρ.withDensity fun y ↦ ENNReal.ofReal (f y)) x =
      (gasKernelPotential s (ρ.withDensity fun y ↦ ENNReal.ofReal (f y)) x : EReal) := by
  refine gasPotential_eq_coe_gasKernelPotential s _ x
    (integrable_toReal_gasKernel_sub_withDensity_of_memLp hs hp hf hK x) fun hs0 ↦ ?_
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    exact_mod_cast hs0.trans_lt hs)
  exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

/-- Let `d = dim E`, `s < d` and `p > d / (d - s)`, and let `f ∈ Lᵖ(ρ)` for an additive Haar
measure `ρ`. If the measure with density `ENNReal.ofReal ∘ f` (the positive part of `f`) with
respect to `ρ` is finite and has compact support, then its extended-real Riesz gas
potential is continuous. -/
theorem continuous_gasPotential_of_memLp (hs : s < (finrank ℝ E : ℝ))
    (hp : ENNReal.ofReal ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - s)) < p)
    (hf : MemLp f p ρ) (hK : IsCompact (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)).support)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))] :
    Continuous (gasPotential s (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))) :=
  (continuous_coe_real_ereal.comp (continuous_gasKernelPotential_of_memLp hs hp hf hK)).congr
    fun x ↦ (gasPotential_eq_coe_gasKernelPotential_of_memLp hs hp hf hK x).symm

end TauCeti
