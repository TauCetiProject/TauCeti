/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Distribution.SchwartzSpace.KernelMoment
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Holder

/-!
# The commutator of a Bessel potential with a Lipschitz function at a fixed frequency

The commutator of the Bessel potential `J^t` with multiplication by a Lipschitz function `a` is of
order `t - 1`, one less than the order of `J^t`. This file proves it at frequencies of size `2^j`:
if `u` and `a u` both have frequencies in an annulus `2^j α ≤ ‖ξ‖ ≤ 2^j β`, then for `1 ≤ p ≤ ∞`

`‖J^t (a u) - a J^t u‖_p ≤ C 2^{j(t-1)} K ‖u‖_p`,

where `K` is the Lipschitz constant of `a`
(`TemperedDistribution.exists_norm_besselPotential_smul_sub_smul_le`). Compare
`TemperedDistribution.exists_besselPotential_eq_and_norm_le_of_isVanishingOn`, the bound
`‖J^t u‖_p ≤ C 2^{jt} ‖u‖_p`. The size of `a` does not enter the constant. Summed over the terms
`S_{j-N} a · Δⱼ v` of a paraproduct, this is the part of the Kato–Ponce commutator estimate in
which the derivative falls on `a`.

On both `u` and `a u`, `J^t` is convolution with the same kernel, that of the Bessel symbol cut off
to frequencies of size `2^j`. The estimate is then the commutator estimate
`TemperedDistribution.eLpNorm_sub_smul_le_of_fourierMultiplierCLM_eq`, and the first moment of the
kernel is `O(2^{j(t-1)})`
(`TauCeti.exists_schwartzMap_eq_comp_inv_smul_mul_one_add_norm_sq_rpow_and_integral_le`).

## References

* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Lemma 2.97.
-/

public section

open MeasureTheory Set Metric ContinuousLinearMap
open scoped ENNReal NNReal FourierTransform SchwartzMap ContDiff Convolution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TemperedDistribution

omit [MeasurableSpace E] [BorelSpace E] in
/-- A smooth cutoff supported away from the origin that is `1` near the annulus
`α ≤ ‖ξ‖ ≤ β`. -/
private theorem exists_contDiff_eq_one_near_annulus {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ (θ : E → ℝ) (b : ℝ), ContDiff ℝ ∞ θ ∧
      (∀ ξ ∈ tsupport θ, α / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b) ∧
      ∀ ξ, α / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ |β| + 1 → θ ξ = 1 := by
  let ψ₁ : ContDiffBump (0 : E) := ⟨|β| + 1, 2 * (|β| + 1), by positivity, by
    linarith [abs_nonneg β]⟩
  let ψ₂ : ContDiffBump (0 : E) := ⟨α / 4, α / 2, by positivity, by linarith⟩
  refine ⟨fun ξ ↦ ψ₁ ξ * (1 - ψ₂ ξ), 2 * (|β| + 1), ψ₁.contDiff.mul (contDiff_const.sub
    ψ₂.contDiff), fun ξ hξ ↦ ⟨?_, ?_⟩, fun ξ h₁ h₂ ↦ ?_⟩
  · refine closure_minimal (fun ζ hζ ↦ not_lt.1 fun h : ‖ζ‖ < α / 4 ↦
      Function.mem_support.1 hζ ?_)
      (isClosed_le continuous_const continuous_norm) hξ
    rw [ψ₂.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h.le), sub_self, mul_zero]
  · refine closure_minimal (fun ζ hζ ↦ not_lt.1 fun h : 2 * (|β| + 1) < ‖ζ‖ ↦
      Function.mem_support.1 hζ ?_)
      (isClosed_le continuous_norm continuous_const) hξ
    rw [ψ₁.zero_of_le_dist (by simpa using h.le), zero_mul]
  · dsimp only
    rw [ψ₁.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h₂),
      ψ₂.zero_of_le_dist (by simpa using h₁), sub_zero, mul_one]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The dilate by `R` of a function that is `1` near the annulus `α ≤ ‖ξ‖ ≤ β` is `1` near the
annulus `R α ≤ ‖ξ‖ ≤ R β`. -/
private theorem tsupport_comp_inv_smul_sub_one_subset [NormedSpace ℝ E] {θ : E → ℝ}
    {α β R : ℝ} (hα : 0 < α) (hR : 0 < R)
    (hθ : ∀ ξ, α / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ |β| + 1 → θ ξ = 1) :
    tsupport ((fun ξ ↦ (θ (R⁻¹ • ξ) : ℂ)) - 1) ⊆
      (closedBall (0 : E) (R * β) \ ball 0 (R * α))ᶜ := by
  have hU : IsOpen {ξ : E | R * (α / 2) < ‖ξ‖ ∧ ‖ξ‖ < R * (|β| + 1)} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsub : tsupport ((fun ξ ↦ (θ (R⁻¹ • ξ) : ℂ)) - 1) ⊆
      {ξ : E | R * (α / 2) < ‖ξ‖ ∧ ‖ξ‖ < R * (|β| + 1)}ᶜ := by
    refine closure_minimal (fun ξ hξ hξU ↦ hξ ?_) hU.isClosed_compl
    have h := hθ (R⁻¹ • ξ)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_eq_div, le_div_iff₀' hR,
      div_le_iff₀' hR] at h
    simp [h hξU.1.le hξU.2.le]
  refine hsub.trans (compl_subset_compl.2 fun ξ hξ ↦ ⟨?_, ?_⟩)
  · nlinarith [not_lt.1 (mt mem_ball_zero_iff.2 hξ.2), mul_pos hR hα]
  · exact (mem_closedBall_zero_iff.1 hξ.1).trans_lt
      (mul_lt_mul_of_pos_left (by linarith [le_abs_self β]) hR)

omit [CompleteSpace F] in
/-- On functions with frequencies in the annulus `2^j α ≤ ‖ξ‖ ≤ 2^j β`, the Bessel potential `J^t`
is the multiplier by a Schwartz symbol whose kernel has first moment `O(2^{j(t-1)})`. -/
private theorem exists_besselPotential_eq_fourierMultiplierCLM_and_integral_le (t : ℝ) {α : ℝ}
    (hα : 0 < α) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∃ σ : 𝓢(E, ℂ),
      (∀ u : 𝓢'(E, F), Distribution.IsVanishingOn (𝓕 u : 𝓢'(E, F))
          (closedBall 0 (2 ^ j * β) \ ball 0 (2 ^ j * α))ᶜ →
        besselPotential E F t u = fourierMultiplierCLM F σ u) ∧
      ∫ x, ‖x‖ * ‖𝓕⁻ (σ : E → ℂ) x‖ ≤ C * 2 ^ ((t - 1) * j) := by
  obtain ⟨θ, b, hθ, hθs, hθ1⟩ := exists_contDiff_eq_one_near_annulus (E := E) hα β
  obtain ⟨C, hC, hCσ⟩ :=
    TauCeti.exists_schwartzMap_eq_comp_inv_smul_mul_one_add_norm_sq_rpow_and_integral_le t hθ
      (by positivity : 0 < α / 4) hθs
  refine ⟨C, hC, fun j ↦ ?_⟩
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  obtain ⟨σ, hσ, -, hσ₁⟩ := hCσ (2 ^ j) (one_le_pow₀ one_le_two)
  refine ⟨σ, fun u hu ↦ ?_, hσ₁.trans_eq ?_⟩
  · -- `J^t u` does not change when `u` is first cut off by `χ = θ (2^{-j} ·)`.
    have hθc : HasCompactSupport θ := (isCompact_closedBall (0 : E) b).of_isClosed_subset
      (isClosed_tsupport θ) fun ξ hξ ↦ mem_closedBall_zero_iff.2 (hθs ξ hξ).2
    have hχ : (fun ξ ↦ (θ ((2 ^ j : ℝ)⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_ofReal.comp
        ((hθc.comp_smul (inv_ne_zero hj.ne')).hasTemperateGrowth
          (hθ.comp (contDiff_const_smul _)))
    have hself := fourierMultiplierCLM_eq_self_of_isVanishingOn hu hχ
      (tsupport_comp_inv_smul_sub_one_subset hα hj hθ1)
    conv_lhs => rw [← hself]
    rw [besselPotential, fourierMultiplierCLM_fourierMultiplierCLM_apply hχ (by fun_prop)]
    congr 2
    exact funext fun ξ ↦ (hσ ξ).symm
  · rw [← Real.rpow_natCast_mul zero_le_two, mul_comm (j : ℝ)]

/-- **The commutator of a Bessel potential with a Lipschitz function at frequencies of size
`2^j`.** Let `t` and `β` be real and `α > 0`. There is `C ≥ 0` with the following property. Let
`1 ≤ p ≤ ∞` and `j : ℕ`, let `a'` be a bounded function almost everywhere equal to a `K`-Lipschitz
function `a`, and let `u ∈ Lᵖ`. If `u` and `a' u` both have frequencies in the annulus
`2^j α ≤ ‖ξ‖ ≤ 2^j β`, and `J^t u` and `J^t (a' u)` are the `Lᵖ` functions `w` and `w'`, then

`‖w' - a' w‖_p ≤ C 2^{j(t-1)} K ‖u‖_p`.

The constant `C` depends neither on `p` and `j` nor on `a` and its size. -/
theorem exists_norm_besselPotential_smul_sub_smul_le (t : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) {a : E → ℂ} {K : ℝ≥0},
      LipschitzWith K a → ∀ a' : Lp ℂ ∞ (volume : Measure E), a' =ᵐ[volume] a →
      ∀ u w w' : Lp F p (volume : Measure E),
      Distribution.IsVanishingOn (𝓕 (u : 𝓢'(E, F)) : 𝓢'(E, F))
        (closedBall 0 (2 ^ j * β) \ ball 0 (2 ^ j * α))ᶜ →
      Distribution.IsVanishingOn (𝓕 ((a' • u : Lp F p (volume : Measure E)) : 𝓢'(E, F)) :
        𝓢'(E, F)) (closedBall 0 (2 ^ j * β) \ ball 0 (2 ^ j * α))ᶜ →
      besselPotential E F t u = w →
      besselPotential E F t ((a' • u : Lp F p (volume : Measure E)) : 𝓢'(E, F)) = w' →
      ‖w' - a' • w‖ ≤ C * 2 ^ ((t - 1) * j) * K * ‖u‖ := by
  obtain ⟨C, hC, hCσ⟩ := exists_besselPotential_eq_fourierMultiplierCLM_and_integral_le
    (E := E) (F := F) t hα β
  refine ⟨C, hC, fun {p} _ j a K ha a' ha' u w w' hu hau hw hw' ↦ ?_⟩
  obtain ⟨σ, hσ, hσ₁⟩ := hCσ j
  rw [hσ _ hu] at hw
  rw [hσ _ hau] at hw'
  have hau' : (a' • u : Lp F p (volume : Measure E)) =ᵐ[volume] fun x ↦ a x • u x := by
    filter_upwards [Lp.coeFn_lpSMul (r := p) a' u, ha'] with x h₁ h₂
    rw [h₁, Pi.smul_apply', h₂]
  have key := eLpNorm_sub_smul_le_of_fourierMultiplierCLM_eq ha hau' hw hw'
  have hae : (w' - a' • w : Lp F p (volume : Measure E)) =ᵐ[volume] fun x ↦ w' x - a x • w x := by
    filter_upwards [Lp.coeFn_sub w' (a' • w), Lp.coeFn_lpSMul (r := p) a' w, ha'] with x h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply', h₃]
  rw [← eLpNorm_congr_ae hae] at key
  have h := (ENNReal.toReal_mono (by finiteness) key)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (integral_nonneg fun x ↦ by positivity), ENNReal.coe_toReal, ← Lp.norm_def,
    ← Lp.norm_def] at h
  calc ‖w' - a' • w‖ ≤ K * (∫ x, ‖x‖ * ‖𝓕⁻ (σ : E → ℂ) x‖) * ‖u‖ := h
    _ ≤ K * (C * 2 ^ ((t - 1) * j)) * ‖u‖ := by gcongr
    _ = C * 2 ^ ((t - 1) * j) * K * ‖u‖ := by ring

end TemperedDistribution
