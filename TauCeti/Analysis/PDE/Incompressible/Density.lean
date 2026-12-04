/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Divergence
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.Analysis.PDE.Incompressible.Sobolev
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Derivative
import TauCeti.Analysis.Distribution.TestFunction.Mollify
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.PDE.Incompressible.Annihilator
import TauCeti.Analysis.PDE.Incompressible.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Dual

/-!
# Density of solenoidal test fields

The **solenoidal test fields** `𝓓_σ(E)` (`TestFunction.solenoidalSubmodule`) are the smooth
compactly supported vector fields with zero divergence. They are the test fields of the weak
formulations of the Navier–Stokes and Euler equations, from which the pressure has been
eliminated. This file shows that they are dense in the solenoidal spaces, for an additive Haar
measure on a finite-dimensional real inner product space `E` of any dimension and `1 < p < ∞`:

* in `Lᵖ_σ(E)`, whose closed subspace `TauCeti.solenoidalLp` is therefore the closure of
  `𝓓_σ(E)`;
* in `W^{1,p}_σ(E)`, and so in `H¹_σ(E)` for `p = 2`: a solenoidal field with a weak derivative is
  approximated in `Lᵖ` together with its derivative.

## The argument

*Density in `Lᵖ_σ`* is proved by duality. A functional on `Lᵖ` vanishing on `𝓓_σ` is the pairing
with some `w ∈ Lᵠ`, where `q` is the conjugate exponent. The curls `∂_b φ • a - ∂_a φ • b` of
test functions lie in `𝓓_σ` (`TestFunction.curlCLM_mem_solenoidalSubmodule`), so `w` is curl free.
Hence `w` annihilates all of `Lᵖ_σ`
(`TauCeti.integral_inner_eq_zero_of_mem_solenoidalLp_of_mem_curlFreeLp`).

*Density in `W^{1,p}_σ`* follows by mollification. For a bump function `ρ`, the field `ρ ⋆ u` is
close to `u` in `W^{1,p}`. For fixed `ρ`, the map `f ↦ ρ ⋆ f` is bounded from `Lᵖ` to `W^{1,p}`
and preserves `𝓓_σ`, so `ρ ⋆ ψ` is close to `ρ ⋆ u` in `W^{1,p}` when `ψ ∈ 𝓓_σ` is close to `u`
in `Lᵖ`.

## Main declarations

* `TauCeti.topologicalClosure_map_solenoidalSubmodule`: the closure of `𝓓_σ` in `Lᵖ` is `Lᵖ_σ`.
* `TauCeti.exists_mem_solenoidalSubmodule_eLpNorm_sub_le`: approximation in `Lᵖ` by solenoidal
  test fields.
* `TauCeti.HasWeakFDerivOn.exists_mem_solenoidalSubmodule_eLpNorm_sub_le`: simultaneous
  approximation in `Lᵖ` of a solenoidal field and its weak derivative.
* `TauCeti.SolenoidalW1p.IsTestField`: an element of `W^{1,p}_σ(E)` given by a test field.
* `TauCeti.SolenoidalW1p.dense_setOf_exists_mem_solenoidalSubmodule`: the same density in the
  space `W^{1,p}_σ(E)` itself. So a continuous linear functional on `H¹_σ(E)` is determined by its
  values on solenoidal test fields.

## References

* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier–Stokes Equations*,
  2nd ed., Springer, 2011, Sections III.2 and III.4.
-/

public section

open MeasureTheory TopologicalSpace ContinuousLinearMap Filter
open scoped Convolution Distributions ENNReal RealInnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **Solenoidal test fields are dense in `Lᵖ_σ`.** For `1 < p < ∞`, the closure in `Lᵖ(μ; E)` of
the smooth compactly supported solenoidal fields is the space of all solenoidal fields. -/
theorem topologicalClosure_map_solenoidalSubmodule (hp1 : 1 < p) (hp : p ≠ ∞) :
    ((TestFunction.solenoidalSubmodule (⊤ : Opens E)).map
      (TestFunction.ambientToLp ℝ p μ).toLinearMap).topologicalClosure =
      (solenoidalLp E p μ).toSubmodule := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ ?_ (solenoidalLp E p μ).isClosed)
    fun u hu ↦ ?_
  · rintro _ ⟨φ, hφ, rfl⟩
    exact ambientToLp_mem_solenoidalLp_iff.2 hφ
  have hconj : p.HolderConjugate p.conjExponent := .conjExponent Fact.out
  have : p.conjExponent.HolderConjugate p := hconj.symm
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  -- A functional vanishing on the solenoidal test fields is the pairing with some `w`.
  refine (Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero _ u).2 fun Λ hΛ ↦ ?_
  obtain ⟨w, rfl⟩ := Lp.exists_innerLpCLM_eq (p := p.conjExponent) hp1 hp Λ
  -- The curls of test functions are solenoidal, so `w` is curl free.
  have hw : w ∈ curlFreeLp E p.conjExponent μ :=
    mem_curlFreeLp_iff_integral_inner_curlCLM_eq_zero.2 fun φ a b ↦ by
      have h := hΛ _ (Submodule.mem_map_of_mem
        (TestFunction.curlCLM_mem_solenoidalSubmodule a b φ))
      rw [MemLp.innerLpCLM_apply] at h
      rw [← h]
      refine integral_congr_ae ?_
      filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := p) (ν := μ)
        (TestFunction.curlCLM a b φ)] with x hx
      rw [coe_coe, hx, real_inner_comm]
  rw [MemLp.innerLpCLM_apply]
  simp_rw [real_inner_comm]
  exact integral_inner_eq_zero_of_mem_solenoidalLp_of_mem_curlFreeLp hp
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ p).2 hp1).ne hu hw

/-- **Approximation in `Lᵖ` by solenoidal test fields.** For `1 < p < ∞`, a solenoidal field in
`Lᵖ` is approximated in `Lᵖ` by smooth compactly supported solenoidal fields. -/
theorem exists_mem_solenoidalSubmodule_eLpNorm_sub_le (hp1 : 1 < p) (hp : p ≠ ∞) {u : E → E}
    (hu : IsSolenoidalOn μ ⊤ u) (hup : MemLp u p μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ φ ∈ TestFunction.solenoidalSubmodule (⊤ : Opens E), eLpNorm (⇑φ - u) p μ ≤ ε := by
  have hmem : hup.toLp u ∈ (solenoidalLp E p μ).toSubmodule :=
    mem_solenoidalLp_iff.2 (hu.congr_ae (ae_restrict_of_ae hup.coeFn_toLp.symm))
  rw [← topologicalClosure_map_solenoidalSubmodule hp1 hp] at hmem
  obtain ⟨_, ⟨φ, hφ, rfl⟩, h⟩ := EMetric.mem_closure_iff.1 hmem ε (pos_iff_ne_zero.2 hε)
  refine ⟨φ, hφ, ?_⟩
  rw [coe_coe, TestFunction.ambientToLp_apply, edist_comm, Lp.edist_toLp_toLp] at h
  exact h.le

/-- **Solenoidal test fields are dense in `W^{1,p}_σ`.** Let `1 < p < ∞`. A solenoidal field
`u ∈ Lᵖ` with weak derivative `U ∈ Lᵖ` is approximated by smooth compactly supported solenoidal
fields `φ`, with `φ` close to `u` and `Dφ` close to `U` in `Lᵖ`. For `p = 2` this is density in
`H¹_σ`. -/
theorem HasWeakFDerivOn.exists_mem_solenoidalSubmodule_eLpNorm_sub_le (hp1 : 1 < p) (hp : p ≠ ∞)
    {u : E → E} {U : E → E →L[ℝ] E} (hU : HasWeakFDerivOn μ ⊤ u U) (hu : IsSolenoidalOn μ ⊤ u)
    (hup : MemLp u p μ) (hUp : MemLp U p μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ φ ∈ TestFunction.solenoidalSubmodule (⊤ : Opens E),
      eLpNorm (⇑φ - u) p μ ≤ ε ∧ eLpNorm (fderiv ℝ φ - U) p μ ≤ ε := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε
  have hul : LocallyIntegrable u μ := hup.locallyIntegrable Fact.out
  -- Mollify: `ρ ⋆ u` is close to `u`, and its derivative `ρ ⋆ U` is close to `U`.
  have hshrink := ContDiffBump.tendsto_rOut_shrinking (c := (0 : E)) one_pos
  obtain ⟨n, hn, hn'⟩ := ((ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_normed_convolution_sub hp hshrink hup) _ hε2).and
    (ENNReal.tendsto_nhds_zero.1
      (tendsto_eLpNorm_normed_convolution_sub hp hshrink hUp) _ hε2)).exists
  generalize ContDiffBump.shrinking (c := (0 : E)) one_pos n = ρ at hn hn'
  -- Approximate `u` by a solenoidal test field `ψ` so well that `D(ρ ⋆ ψ)` is close to `D(ρ ⋆ u)`.
  have hρc : HasCompactSupport (ρ.normed μ) := ρ.hasCompactSupport_normed
  obtain ⟨K, hK⟩ := hρc.exists_eLpNorm_fderiv_convolution_left_le (E' := E) (p := p) (μ := μ)
    (lsmul ℝ ℝ) ρ.contDiff_normed Fact.out
  obtain ⟨ψ, hψ, hψu⟩ := TauCeti.exists_mem_solenoidalSubmodule_eLpNorm_sub_le hp1 hp hu
    hup (lt_min hε2 (ENNReal.div_pos hε2.ne' (ENNReal.coe_ne_top (r := K)))).ne'
  have hψl : LocallyIntegrable ψ μ := ψ.continuous.locallyIntegrable
  have hfp : MemLp (⇑ψ - u) p μ :=
    (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).sub hup
  -- Split off the errors `ρ ⋆ u - u` and `ρ ⋆ U - U`, leaving `ρ ⋆ (ψ - u)` and its derivative.
  refine ⟨TestFunction.mollifyCLM μ ρ ψ,
    TestFunction.mollifyCLM_mem_solenoidalSubmodule ρ hψ, ?_, ?_⟩ <;>
    rw [funext (TestFunction.mollifyCLM_apply μ ρ ψ), ← ENNReal.add_halves ε]
  · have h : ρ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ - u =
        (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] u - u) + ρ.normed μ ⋆[lsmul ℝ ℝ, μ] (⇑ψ - u) := by
      rw [(hρc.convolutionExists_left _ ρ.continuous_normed hψl).distrib_sub
        (hρc.convolutionExists_left _ ρ.continuous_normed hul), add_comm, sub_add_sub_cancel]
    rw [h]
    exact (eLpNorm_add_le Fact.out).trans <| add_le_add hn <|
      (eLpNorm_normed_convolution_le hp ρ hfp).trans (hψu.trans (min_le_left _ _))
  · have h : fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ) - U =
        (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] U - U) +
          fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] (⇑ψ - u)) := by
      ext1 x
      rw [Pi.add_apply, hU.fderiv_convolution_left_sub hul (hUp.locallyIntegrable Fact.out) hψl _
        ρ.contDiff_normed hρc x fun _ _ ↦ trivial, add_comm, Pi.sub_apply, Pi.sub_apply,
        sub_add_sub_cancel]
    rw [h]
    exact (eLpNorm_add_le Fact.out).trans <| add_le_add hn' <| (hK _ hfp).trans <|
      (mul_le_mul_right (hψu.trans (min_le_right _ _)) _).trans ENNReal.mul_div_le

/-- An element `v` of `W^{1,p}_σ(E)` *is given by the test field* `φ` when its field and its weak
derivative are the classes in `Lᵖ` of `φ` and of the derivative of `φ`. -/
structure SolenoidalW1p.IsTestField (v : SolenoidalW1p E p μ) (φ : 𝓓((⊤ : Opens E), E)) :
    Prop where
  /-- The field of `v` is the class of `φ`. -/
  toLpL_eq : (SolenoidalW1p.toLpL E p μ v : Lp E p μ) = TestFunction.ambientToLp ℝ p μ φ
  /-- The weak derivative of `v` is the class of the derivative of `φ`. -/
  weakFDerivL_eq : SolenoidalW1p.weakFDerivL E p μ v =
    TestFunction.ambientToLp ℝ p μ (TestFunction.fderivCLM ℝ ⊤ ⊤ φ)

/-- **Solenoidal test fields are dense in `W^{1,p}_σ(E)`.** For `1 < p < ∞`, the elements of
`W^{1,p}_σ(E)` given by a solenoidal test field (`TauCeti.SolenoidalW1p.IsTestField`) are dense.
For `p = 2` this is density in `H¹_σ(E)`. -/
theorem SolenoidalW1p.dense_setOf_exists_mem_solenoidalSubmodule (hp1 : 1 < p) (hp : p ≠ ∞) :
    Dense {v : SolenoidalW1p E p μ |
      ∃ φ ∈ TestFunction.solenoidalSubmodule (⊤ : Opens E), v.IsTestField φ} := by
  open SolenoidalW1p in
  refine Metric.dense_iff.2 fun v ε hε ↦ ?_
  -- Approximate the field of `v` and its weak derivative by a solenoidal test field `φ`.
  obtain ⟨φ, hφ, h₁, h₂⟩ := (hasWeakFDerivOn v).exists_mem_solenoidalSubmodule_eLpNorm_sub_le hp1
    hp (mem_solenoidalLp_iff.1 (toLpL E p μ v).property) (Lp.memLp _) (Lp.memLp _)
    (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  -- The test field `φ` is itself an element `w` of `W^{1,p}_σ(E)`.
  have hD : HasWeakFDerivOn μ ⊤ (TestFunction.ambientToLp ℝ p μ φ)
      (TestFunction.ambientToLp ℝ p μ (TestFunction.fderivCLM ℝ ⊤ ⊤ φ)) :=
    ((φ.contDiff.of_le (by simp)).contDiffOn.hasWeakFDerivOn_fderiv).congr_ae
      (ae_restrict_of_ae (TestFunction.coeFn_ambientToLp φ).symm) |>.congr_ae_deriv
      (ae_restrict_of_ae (TestFunction.coeFn_ambientToLp_fderivCLM (k := ⊤) le_top φ).symm)
  obtain ⟨w, hw, hw'⟩ := exists_toLpL_eq_and_weakFDerivL_eq
    (ambientToLp_mem_solenoidalLp_iff.2 hφ) hD
  refine ⟨w, ?_, φ, hφ, hw, hw'⟩
  -- The squared norm of `w - v` is the sum of two squares, each at most `(ε / 2)²`.
  have e₁ : ‖toLpL E p μ (w - v)‖ ≤ ε / 2 := by
    rw [map_sub, ← Submodule.norm_coe, Submodule.coe_sub, hw, TestFunction.norm_ambientToLp_sub]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le h₁
  have e₂ : ‖weakFDerivL E p μ (w - v)‖ ≤ ε / 2 := by
    rw [map_sub, hw', TestFunction.norm_ambientToLp_sub,
      TestFunction.fderivCLM_apply_of_le φ le_top]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le h₂
  have e := norm_sq_eq_norm_toLpL_sq_add_norm_weakFDerivL_sq (w - v)
  rw [Metric.mem_ball, dist_eq_norm]
  nlinarith [norm_nonneg (w - v), norm_nonneg (toLpL E p μ (w - v)),
    norm_nonneg (weakFDerivL E p μ (w - v))]

end TauCeti
