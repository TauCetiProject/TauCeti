/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Divergence
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.Analysis.PDE.Incompressible.Solenoidal
import TauCeti.Analysis.Calculus.ContDiff.Convolution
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

* `TauCeti.ambientToLp_mem_solenoidalLp_iff`: a test field is solenoidal exactly when its class in
  `Lᵖ` is.
* `TauCeti.topologicalClosure_map_solenoidalSubmodule`: the closure of `𝓓_σ` in `Lᵖ` is `Lᵖ_σ`.
* `TauCeti.exists_mem_solenoidalSubmodule_eLpNorm_sub_le`: approximation in `Lᵖ` by solenoidal
  test fields.
* `TauCeti.HasWeakFDerivOn.exists_mem_solenoidalSubmodule_eLpNorm_sub_le`: simultaneous
  approximation in `Lᵖ` of a solenoidal field and its weak derivative.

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

/-- The class in `Lᵖ` of a test field is solenoidal exactly when the test field is. -/
theorem ambientToLp_mem_solenoidalLp_iff {φ : 𝓓((⊤ : Opens E), E)} :
    TestFunction.ambientToLp ℝ p μ φ ∈ solenoidalLp E p μ ↔
      φ ∈ TestFunction.solenoidalSubmodule ⊤ := by
  have h := ae_restrict_of_ae (s := ((⊤ : Opens E) : Set E))
    (TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := p) (ν := μ) φ)
  rw [mem_solenoidalLp_iff, TestFunction.mem_solenoidalSubmodule_iff_isSolenoidalOn (μ := μ)]
  exact ⟨fun hφ ↦ hφ.congr_ae h, fun hφ ↦ hφ.congr_ae (.symm h)⟩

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

/-- Mollification preserves solenoidal test fields. -/
private theorem mollifyCLM_mem_solenoidalSubmodule (ρ : ContDiffBump (0 : E))
    {φ : 𝓓((⊤ : Opens E), E)} (hφ : φ ∈ TestFunction.solenoidalSubmodule ⊤) :
    TestFunction.mollifyCLM μ ρ φ ∈ TestFunction.solenoidalSubmodule ⊤ := by
  rw [TestFunction.mem_solenoidalSubmodule_iff_isSolenoidalOn (μ := μ)]
  have h := isSolenoidalOn_convolution ENNReal.one_ne_top ρ.integrable_normed
    (ambientToLp_mem_solenoidalLp_iff (p := 1) (μ := μ).2 hφ)
  rw [convolution_congr _ .rfl (TestFunction.coeFn_ambientToLp φ)] at h
  exact (funext (TestFunction.mollifyCLM_apply (μ := μ) (ρ := ρ) φ)) ▸ h

/-- Convolution with a fixed bump function maps `Lᵖ` boundedly into functions with derivative in
`Lᵖ`. -/
private theorem exists_eLpNorm_fderiv_normed_convolution_le (ρ : ContDiffBump (0 : E)) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ f : E → E, MemLp f p μ →
      eLpNorm (fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] f)) p μ ≤ K * eLpNorm f p μ := by
  have hρ : ContDiff ℝ 1 (ρ.normed μ) := ρ.contDiff_normed
  exact ⟨_, ENNReal.mul_ne_top eNorm_ne_top ((hρ.continuous_fderiv
    one_ne_zero).memLp_of_hasCompactSupport (ρ.hasCompactSupport_normed.fderiv ℝ)).eLpNorm_ne_top,
    fun f hf ↦ ρ.hasCompactSupport_normed.eLpNorm_fderiv_convolution_left_le _ hρ Fact.out hf⟩

/-- Mollification is additive: `ρ ⋆ f = ρ ⋆ u + ρ ⋆ (f - u)`. -/
private theorem normed_convolution_eq_add_sub (ρ : ContDiffBump (0 : E)) {u f : E → E}
    (hu : LocallyIntegrable u μ) (hf : LocallyIntegrable (f - u) μ) :
    ρ.normed μ ⋆[lsmul ℝ ℝ, μ] f =
      ρ.normed μ ⋆[lsmul ℝ ℝ, μ] u + ρ.normed μ ⋆[lsmul ℝ ℝ, μ] (f - u) := by
  rw [← ConvolutionExists.distrib_add
    (ρ.hasCompactSupport_normed.convolutionExists_left _ ρ.continuous_normed hu)
    (ρ.hasCompactSupport_normed.convolutionExists_left _ ρ.continuous_normed hf),
    add_sub_cancel]

/-- If `U` is the weak derivative of `u`, then `D(ρ ⋆ f) = ρ ⋆ U + D(ρ ⋆ (f - u))`. -/
private theorem fderiv_normed_convolution_eq_add_sub (ρ : ContDiffBump (0 : E)) {u f : E → E}
    {U : E → E →L[ℝ] E} (hU : HasWeakFDerivOn μ ⊤ u U) (hu : LocallyIntegrable u μ)
    (hUl : LocallyIntegrable U μ) (hf : LocallyIntegrable (f - u) μ) :
    fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] f) = ρ.normed μ ⋆[lsmul ℝ ℝ, μ] U +
      fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] (f - u)) := by
  have hD {g : E → E} (hg : LocallyIntegrable g μ) :
      Differentiable ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) :=
    (ρ.hasCompactSupport_normed.contDiff_convolution_left _
      (ρ.contDiff_normed (n := 1)) hg).differentiable one_ne_zero
  have hDu (x : E) : fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] u) x =
      (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] U) x := by
    rw [← convolution_flip, ← convolution_flip (L := lsmul ℝ ℝ), hU.fderiv_convolution_right hu
      hUl _ ρ.contDiff_normed ρ.hasCompactSupport_normed x fun _ _ ↦ trivial]
  ext1 x
  rw [normed_convolution_eq_add_sub ρ hu hf, fderiv_add (hD hu x) (hD hf x), hDu, Pi.add_apply]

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
  have hloc : LocallyIntegrable u μ := hup.locallyIntegrable Fact.out
  -- Mollify: `ρ ⋆ u` is close to `u`, and its derivative `ρ ⋆ U` is close to `U`.
  have hshrink := ContDiffBump.tendsto_rOut_shrinking (c := (0 : E)) one_pos
  obtain ⟨n, hn, hn'⟩ := ((ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_normed_convolution_sub hp hshrink hup) _ hε2).and
    (ENNReal.tendsto_nhds_zero.1
      (tendsto_eLpNorm_normed_convolution_sub hp hshrink hUp) _ hε2)).exists
  generalize ContDiffBump.shrinking (c := (0 : E)) one_pos n = ρ at hn hn'
  -- Approximate `u` by a solenoidal test field `ψ` so well that `D(ρ ⋆ ψ)` is close to `D(ρ ⋆ u)`.
  obtain ⟨K, hK, hKle⟩ := exists_eLpNorm_fderiv_normed_convolution_le (p := p) (μ := μ) ρ
  obtain ⟨ψ, hψ, hψu⟩ := TauCeti.exists_mem_solenoidalSubmodule_eLpNorm_sub_le hp1 hp hu
    hup (lt_min hε2 (ENNReal.div_pos hε2.ne' hK)).ne'
  have hfp : MemLp (⇑ψ - u) p μ :=
    (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).sub hup
  have hf : LocallyIntegrable (⇑ψ - u) μ := hfp.locallyIntegrable Fact.out
  have hcoe : ⇑(TestFunction.mollifyCLM μ ρ ψ) = ρ.normed μ ⋆[lsmul ℝ ℝ, μ] ⇑ψ :=
    funext (TestFunction.mollifyCLM_apply μ ρ ψ)
  refine ⟨TestFunction.mollifyCLM μ ρ ψ, mollifyCLM_mem_solenoidalSubmodule ρ hψ, ?_, ?_⟩
  · rw [hcoe, normed_convolution_eq_add_sub ρ hloc hf, add_sub_right_comm, ← ENNReal.add_halves ε]
    exact (eLpNorm_add_le Fact.out).trans <| add_le_add hn <|
      (eLpNorm_normed_convolution_le hp ρ hfp).trans (hψu.trans (min_le_left _ _))
  · rw [hcoe, fderiv_normed_convolution_eq_add_sub ρ hU hloc (hUp.locallyIntegrable Fact.out) hf,
      add_sub_right_comm, ← ENNReal.add_halves ε]
    exact (eLpNorm_add_le Fact.out).trans <| add_le_add hn' <| (hKle _ hfp).trans <|
      (mul_le_mul_right (hψu.trans (min_le_right _ _)) K).trans ENNReal.mul_div_le

end TauCeti
