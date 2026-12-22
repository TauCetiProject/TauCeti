/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.Distribution.TemperedDistribution.MulLeft
public import TauCeti.Analysis.Pseudodifferential.Lp.GlobalEllipticRegularity
public import TauCeti.Analysis.Pseudodifferential.Symbol.Differential
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution

/-!
# Differential operators with bounded coefficients on `H^{s,p}(ℝⁿ)`

Let `P u = ∑ i ∈ s, bᵢ(x) (∂^{vᵢ} u)(x)` be a differential operator of order `m` on `ℝⁿ` whose
coefficients `bᵢ : ℝⁿ → (V →L[ℂ] W)` are smooth with all their derivatives bounded, between
finite-dimensional complex inner product spaces `V` and `W`. Its classical symbol
`TauCeti.ClassicalSymbol.ofDifferentialSymbol` satisfies its estimates uniformly in the position
(`TauCeti.ClassicalSymbol.isUniform_toSymbol_ofDifferentialSymbol`), so for `1 < p < ∞` its
quantization is a bounded operator `H^{r,p}(ℝⁿ; V) → H^{r - m,p}(ℝⁿ; W)` between Bessel-potential
spaces for every real `r` (`TauCeti.Symbol.quantizeUniformBesselPotentialSpace`).

This file identifies that operator with `P` acting on tempered distributions:
for every `u ∈ H^{r,p}` the quantization of the symbol of `P` at `u` is the tempered distribution
`∑ i ∈ s, bᵢ ∂^{vᵢ} u`, with the distributional derivatives of `u` and the products
`TemperedDistribution.mulLeftCLM` by the matrix-valued coefficients
(`TauCeti.ClassicalSymbol.toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol`).
For compactly supported coefficients of the form `βᵢ Aᵢ`, with scalar `βᵢ` and constant `Aᵢ`, this
is `TauCeti.ClassicalSymbol.toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol_smul`,
which needs no inner product on `V` and `W`.

So the uniform pseudodifferential calculus on `H^{s,p}(ℝⁿ)` applies to differential operators whose
coefficients are bounded with all their derivatives, not only to those with compactly supported
coefficients. In particular, **global elliptic regularity** holds for a uniformly elliptic `P`, one
whose top-order part `σ(x, ξ) = ∑_{k i = m} (∏ⱼ i ⟪ξ, vᵢⱼ⟫) bᵢ(x)` is invertible at unit frequencies
with `‖σ(x, ξ)⁻¹‖` bounded independently of the position: if `u ∈ H^{t,p}` and `P u ∈ H^{r - m,p}`,
then `u ∈ H^{r,p}`, for all real `r` and `t`
(`TauCeti.ClassicalSymbol.memSobolev_toDistr_of_memSobolev_sum_mulLeftCLM`).

## The argument

Both sides of the identification are continuous in `u ∈ H^{r,p}`. The quantization extends `Op(a)`
from Schwartz functions (`TauCeti.Symbol.IsUniform.hasBesselPotentialSpaceExtension`), and on a
Schwartz function `w` the quantization of the symbol of `P` is `P w` itself
(`TauCeti.ClassicalSymbol.quantizeSchwartzValue_ofDifferentialSymbol`), whose tempered distribution
is `∑ i ∈ s, bᵢ ∂^{vᵢ} w` (`TemperedDistribution.mulLeftCLM_toTemperedDistributionCLM_eq`). The
Schwartz functions are dense in `H^{r,p}`.

For regularity, the symbol of a uniformly elliptic `P` is uniformly elliptic above some radius
(`TauCeti.ClassicalSymbol.exists_isUniformlyEllipticAbove_toSymbol_ofDifferentialSymbol`), so the
global regularity of uniformly elliptic symbols on `H^{s,p}`
(`memSobolev_toDistr_of_memSobolev_quantizeUniformBesselPotentialSpace` in the namespace
`TauCeti.Symbol.IsUniformlyEllipticAbove`) applies to its quantization, which the identification
above turns into `P u`.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (1.1)–(1.4), and Lecture II, (3.1)–(3.8).
-/

public section

noncomputable section

open MeasureTheory LineDeriv
open scoped BesselPotentialSpace ENNReal SchwartzMap ContDiff

namespace TauCeti

namespace ClassicalSymbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ι : Type*} {k : ι → ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Differential operators with bounded coefficients on `H^{r,p}`.** Let `1 < p < ∞`. For a
differential operator `u ↦ ∑ i ∈ s, bᵢ ∂^{vᵢ} u` of order `m` whose smooth coefficients
`bᵢ : ℝⁿ → (V →L[ℂ] W)` have bounded coordinate derivatives of every order, the operator
`H^{r,p} → H^{r - m,p}` given by the quantization of its classical symbol is the differential
operator acting on tempered distributions. -/
theorem toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → CoordinateSpace n) (b : ι → CoordinateSpace n → V →L[ℂ] W)
    (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) (hk : ∀ i ∈ s, k i ≤ m)
    (hbd : ∀ i ∈ s, ∀ α : List (Fin n), ∃ C, ∀ x, ‖coordinateDeriv α (b i) x‖ ≤ C) (r : ℝ)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : H^{r, p}(CoordinateSpace n, V)) :
    ((ofDifferentialSymbol m s v b hb hk).toSymbol.quantizeUniformBesselPotentialSpace
        (isUniform_toSymbol_ofDifferentialSymbol m s v b hb hk hbd) r p u).toDistr =
      ∑ i ∈ s, TemperedDistribution.mulLeftCLM (b i) (∂^{v i} u.toDistr) := by
  have ha := isUniform_toSymbol_ofDifferentialSymbol m s v b hb hk hbd
  have hgr (i : ι) (hi : i ∈ s) : (b i).HasTemperateGrowth := by
    simpa using ((Symbol.isUniform_ofSpatial_iff (hb i hi)).2
      (hbd i hi)).hasTemperateGrowth_coefficient_slice 0
  refine ((ha.hasBesselPotentialSpaceExtension hp
    hp_top).toDistr_quantizeUniformBesselPotentialSpace_eq_of_forall hp_top
    ((∑ i ∈ s, TemperedDistribution.mulLeftCLM (b i) ∘L
      iteratedLineDerivOpCLM ℂ 𝓢'(CoordinateSpace n, V) (v i)) ∘L
      BesselPotentialSpace.toDistrCLM _ V r p) (fun w ↦ ?_) u).trans (by simp)
  -- On a Schwartz function `w`, both sides are `∑ i ∈ s, bᵢ ∂^{vᵢ} w`, tested against `φ`.
  ext φ
  have hterm (i : ι) (hi : i ∈ s) :
      TemperedDistribution.mulLeftCLM (b i) (∂^{v i} (w : 𝓢'(CoordinateSpace n, V))) φ =
        ∫ x, φ x • b i x (∂^{v i} w x) := by
    rw [TemperedDistribution.iteratedLineDerivOp_toTemperedDistributionCLM_eq,
      TemperedDistribution.mulLeftCLM_toTemperedDistributionCLM_eq (hgr i hi)]
    simp [SchwartzMap.toTemperedDistributionCLM_apply_apply, SchwartzMap.bilinLeftCLM_apply]
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistrCLM_apply,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM, sum_apply, iteratedLineDerivOpCLM_apply,
    SchwartzMap.toTemperedDistributionCLM_apply_apply]
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum s fun i hi ↦ ?_]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [Symbol.quantizeUniformCLM_apply, quantizeSchwartzValue_ofDifferentialSymbol,
      Finset.smul_sum]
  · -- The integrand is `φ` times the Schwartz function `bᵢ ∂^{vᵢ} w`.
    have h := (SchwartzMap.integrable (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.apply ℂ W)
      (hgr i hi) (∂^{v i} w))).smul_of_top_right (φ.memLp ⊤ ENNReal.top_ne_zero)
    rw [SchwartzMap.bilinLeftCLM_apply] at h
    exact h

/-- **Global elliptic regularity for differential operators with bounded coefficients.** Let
`1 < p < ∞` and let `P u = ∑ i ∈ s, bᵢ ∂^{vᵢ} u` be a differential operator of order `m` whose
coefficients have bounded coordinate derivatives of every order and which is uniformly elliptic:
its top-order part `σ(x, ξ) = ∑_{k i = m} (∏ⱼ i ⟪ξ, vᵢⱼ⟫) bᵢ(x)` is invertible at every position and
every unit frequency, with `‖σ(x, ξ)⁻¹‖ ≤ C₀` uniformly. If `u ∈ H^{t,p}(ℝⁿ; V)` and
`P u ∈ H^{r - m,p}`, then `u ∈ H^{r,p}`, for all real `r` and `t`. -/
theorem memSobolev_toDistr_of_memSobolev_sum_mulLeftCLM (m : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → CoordinateSpace n) (b : ι → CoordinateSpace n → V →L[ℂ] W)
    (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) (hk : ∀ i ∈ s, k i ≤ m)
    (hbd : ∀ i ∈ s, ∀ α : List (Fin n), ∃ C, ∀ x, ‖coordinateDeriv α (b i) x‖ ≤ C)
    (hσ : ∃ C₀, ∀ x ξ, ‖ξ‖ = 1 →
      (differentialSymbol {i ∈ s | k i = m} v b (x, ξ)).IsInvertible ∧
        ‖(differentialSymbol {i ∈ s | k i = m} v b (x, ξ)).inverse‖ ≤ C₀)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {r t : ℝ} {u : H^{t, p}(CoordinateSpace n, V)}
    (hu : (∑ i ∈ s, TemperedDistribution.mulLeftCLM (b i) (∂^{v i} u.toDistr)).MemSobolev
      (r - m) p) :
    u.toDistr.MemSobolev r p := by
  obtain ⟨R, hR⟩ := exists_isUniformlyEllipticAbove_toSymbol_ofDifferentialSymbol m s v b hb hk
    (fun i hi _ ↦ by simpa using hbd i hi []) hσ
  refine hR.memSobolev_toDistr_of_memSobolev_quantizeUniformBesselPotentialSpace
    (isUniform_toSymbol_ofDifferentialSymbol m s v b hb hk hbd) hp hp_top ?_
  rwa [toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol m s v b hb hk hbd t hp
    hp_top]

end ClassicalSymbol

end TauCeti
