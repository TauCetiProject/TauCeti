/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley
public import TauCeti.Analysis.PDE.Wave.Propagator
public import TauCeti.Analysis.PDE.Wave.Strichartz
import TauCeti.Analysis.Fourier.Bernstein
import TauCeti.Analysis.Fourier.LittlewoodPaley.Reconstruction
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.MixedNorm
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Bounded

/-!
# Mixed-norm Strichartz estimates for the frequency-localized wave equation

On a real inner product space `E` of dimension `n`, let `D = √(-Δ)` and let `Pⱼ`, `j ∈ ℤ`, be the
`L²` Fourier multiplier with the homogeneous Littlewood–Paley cutoff `ψⱼ`
(`ContDiffBump.littlewoodPaley`) as symbol. In the estimate for the half-wave propagator with
`q < ∞` the symbols `ψⱼ` may form any smooth homogeneous dyadic family
(`TauCeti.IsHomogeneousDyadicFamily`). The solution of the free wave equation `∂ₜ²u - Δu = 0`
with `u(0) = f` and `∂ₜu(0) = g` is

`u(t) = cos(tD) f + D⁻¹ sin(tD) g`

(`TauCeti.waveCosPropagator`, `TauCeti.waveSinPropagator`). The Strichartz estimates for the
frequency-localized half-wave propagators `W₊(t) Pⱼ`, `W₊(t) = exp(itD)`, are proved in weak form
in `TauCeti.Analysis.PDE.Wave.Strichartz`. This file turns them into mixed-norm estimates for the
free wave propagators, uniformly in the scale `j`. Let `(q, r)` be wave-admissible,
`2 / q + (n - 1) / r ≤ (n - 1) / 2`, with `2 < q < ∞`, and let `γ = n / 2 - n / r - 1 / q`. Then
there is `C` such that for every `j ∈ ℤ`,

* `‖W₊(t) Pⱼ f‖_{L^q_t L^r_x} ≤ C 2^{jγ} ‖f‖₂` and `‖cos(tD) Pⱼ f‖_{L^q_t L^r_x} ≤ C 2^{jγ} ‖f‖₂`;
* `‖D⁻¹ sin(tD) Pⱼ g‖_{L^q_t L^r_x} ≤ C 2^{j(γ - 1)} ‖g‖₂`.

At the pairs `(∞, r)`, `2 ≤ r ≤ ∞`, which are all wave-admissible, the estimates for `W₊(t) Pⱼ`,
`cos(tD) Pⱼ` and `D⁻¹ sin(tD) Pⱼ` hold in `L^∞_t L^r_x` with `γ = n / 2 - n / r`. These three
estimates hold in `L^r_x` at every time `t`, by Bernstein's inequality, since `W₊(t)` commutes with
`Pⱼ` and is unitary on `L²`.

The factor `2^{-j}` gained over the half-wave estimates is the size of `D⁻¹` at frequencies
`‖ξ‖ ≈ 2^j`. These are the frequency-localized estimates from which the homogeneous Strichartz
estimates for the wave equation, with data in homogeneous Besov and Sobolev classes, are assembled
by Littlewood–Paley summation. The bilinear and retarded estimates for the frequency-localized
Duhamel term `∫_{s < t} D⁻¹ sin((t - s)D) Pⱼ Pⱼ F(s) ds` are proved in
`TauCeti.Analysis.PDE.Wave.Retarded`.

## The argument

The symbol `1 / (2π ‖·‖)` is smooth away from the origin, so it agrees on the annulus
`φ.rIn / 2 ≤ ‖ξ‖ ≤ φ.rOut`, which contains the support of `ψ₀`, with a Schwartz function `θ`
(`ContDiffBump.exists_eqOn_inv_of_contDiffOn`). Let `Mⱼ` be the multiplier with symbol
`θ(2^{-j} ·)`. Its kernel is the `L¹`-normalised dilate of `𝓕⁻ θ`, so `Mⱼ` is bounded on every
`Lᵖ` uniformly in `j`, and `2^{-j} θ(2^{-j} ξ) · 2π ‖ξ‖ = 1` on the support of `ψⱼ`. Since
`sin x = (e^{ix} - e^{-ix}) / 2i`,

`D⁻¹ sin(τD) T_k = 2^{-j} (2i)⁻¹ (W₊(τ) - W₊(-τ)) T_k Mⱼ`

for every `L²` Fourier multiplier `T_k` whose symbol vanishes off the support of `ψⱼ`
(`ContDiffBump.exists_waveSinPropagator_fourierMultiplierCLM_eq`), in particular `Pⱼ` and
`Pⱼ Pⱼ`, while `cos(τD) = (W₊(τ) + W₊(-τ)) / 2`
(`TauCeti.waveCosPropagator_eq_halfWavePropagator`). The `W₊(τ)` halves are controlled by the
half-wave estimates, and the `W₊(-τ)` halves reduce to them by reflecting time, `t ↦ -t`, which
preserves the mixed norms along every time exponent, `q = ∞` included. The mixed-norm forms follow
from the weak forms by testing against `L²`-valued functions
(`MeasureTheory.AEStronglyMeasurable.eLpNorm_eLpNorm_le_of_forall_enorm_integral_inner_le`).

## Main declarations

* `exists_eLpNorm_eLpNorm_halfWavePropagator_fourierMultiplierCLM_le`, in the namespace
  `TauCeti.IsHomogeneousDyadicFamily`: the estimate for `W₊(t) Pⱼ`, for every smooth homogeneous
  dyadic family.

The others are in the `ContDiffBump` namespace, with `φ` the bump function defining the cutoffs.

* `exists_waveSinPropagator_fourierMultiplierCLM_eq`: frequency-localized decomposition of
  `D⁻¹ sin(τD)` into half-wave propagators.
* `exists_eLpNorm_eLpNorm_waveCosPropagator_littlewoodPaley_le`: the estimate for `cos(tD) Pⱼ`.
* `exists_eLpNorm_eLpNorm_waveSinPropagator_littlewoodPaley_le`: the estimate for
  `D⁻¹ sin(tD) Pⱼ`.
* `exists_eLpNorm_top_eLpNorm_halfWavePropagator_littlewoodPaley_le`,
  `exists_eLpNorm_top_eLpNorm_waveCosPropagator_littlewoodPaley_le` and
  `exists_eLpNorm_top_eLpNorm_waveSinPropagator_littlewoodPaley_le`: the estimates for `W₊(t) Pⱼ`,
  `cos(tD) Pⱼ` and `D⁻¹ sin(tD) Pⱼ` at the pairs `(∞, r)`.
* `exists_eLpNorm_eLpNorm_waveCosPropagator_littlewoodPaley_le_of_halfWavePropagator` and
  `exists_eLpNorm_eLpNorm_waveSinPropagator_littlewoodPaley_le_of_halfWavePropagator`: a
  mixed-norm estimate for `W₊(t) Pⱼ` along any time exponent `q ≥ 1` gives those for
  `cos(tD) Pⱼ` and `D⁻¹ sin(tD) Pⱼ`.
* `exists_eLpNorm_halfWavePropagator_littlewoodPaley_le`,
  `exists_eLpNorm_waveCosPropagator_littlewoodPaley_le` and
  `exists_eLpNorm_waveSinPropagator_littlewoodPaley_le`: the estimates for `W₊(t) Pⱼ`,
  `cos(tD) Pⱼ` and `D⁻¹ sin(tD) Pⱼ` in `L^r`, `2 ≤ r ≤ ∞`, at every time.

The file also proves `TauCeti.eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le` and
`TauCeti.eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_of_one_le`, which combine
mixed-norm bounds for `cos(tD) f` and `D⁻¹ sin(tD) g` into one for the free solution
`cos(tD) f + D⁻¹ sin(tD) g`, along a wave-admissible pair and along any exponents `q, r ≥ 1`.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3 (Theorem 2.6 and its proof).
-/

public section

noncomputable section

open scoped ENNReal NNReal FourierTransform InnerProductSpace InnerProduct SchwartzMap
open MeasureTheory TauCeti

namespace TauCeti

/-- The constant `2^{-j} (2i)⁻¹` of the decomposition of `D⁻¹ sin(τD)`, counted twice, is
`2^{-j}`. -/
private theorem enorm_two_zpow_inv_mul_two_mul_I_inv_mul_two (j : ℤ) :
    ‖(((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹ : ℂ)‖ₑ * 2 = ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹) := by
  have hnorm : ‖(((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹ : ℂ)‖ = ((2 : ℝ) ^ j)⁻¹ * 2⁻¹ := by
    simp
  rw [← ofReal_norm, hnorm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The constant `2^{-j} (2i)⁻¹` of the frequency-localized decomposition of `D⁻¹ sin(τD)`
(`ContDiffBump.exists_waveSinPropagator_fourierMultiplierCLM_eq`), counted twice, lowers the
exponent of a power of `2^j` by `1`. -/
theorem enorm_two_zpow_inv_mul_two_mul_I_inv_mul_two_mul_ofReal_rpow (j : ℤ) (a : ℝ) :
    ‖(((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹ : ℂ)‖ₑ * 2 * ENNReal.ofReal (((2 : ℝ) ^ j) ^ a) =
      ENNReal.ofReal (((2 : ℝ) ^ j) ^ (a - 1)) := by
  rw [enorm_two_zpow_inv_mul_two_mul_I_inv_mul_two, ← ENNReal.ofReal_mul (by positivity),
    Real.rpow_sub_one (zpow_pos two_pos j).ne', div_eq_inv_mul]

section DyadicFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Strichartz estimate for the frequency-localized half-wave propagator** in mixed norm.
Let `E` have dimension `n`, let `ψⱼ`, `j ∈ ℤ`, be a smooth homogeneous dyadic family, let `Pⱼ` be
the `L²` Fourier multiplier with symbol `ψⱼ`, and let `(q, r)` be wave-admissible,
`2 / q + (n - 1) / r ≤ (n - 1) / 2`, with `2 < q < ∞`, and `p` the Hölder conjugate
of `q`. With `γ = n / 2 - n / r - 1 / q` there is `C` such that for every `j ∈ ℤ` and every
`f ∈ L²(E)`,

`‖W₊(t) Pⱼ f‖_{L^q_t L^r_x} ≤ C 2^{jγ} ‖f‖₂`. -/
theorem IsHomogeneousDyadicFamily.exists_eLpNorm_eLpNorm_halfWavePropagator_fourierMultiplierCLM_le
    {ψ : ℤ → E → ℂ} (hψ : IsHomogeneousDyadicFamily ψ) {p q : ℝ≥0} {r : ℝ≥0∞} (hq : 2 < q)
    (hpq : p.HolderConjugate q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] ψ j → ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t (Lp.fourierMultiplierCLM ℂ m f)) r
            volume) q volume ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)) * ‖f‖ₑ := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, fun _ _ _ _ ↦ by simp [eLpNorm_exponent_zero, Lp.aestronglyMeasurable]⟩
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hE | hE
  · -- In dimension `0` the blocks vanish.
    have : Subsingleton E := Module.finrank_zero_iff.1 hE
    refine ⟨0, fun j m hm f ↦
      (eLpNorm_eLpNorm_eq_zero_of_ae_eq_zero (.of_forall fun t ↦ ?_)).trans_le zero_le⟩
    have h0 : Lp.fourierMultiplierCLM ℂ m f = 0 := by
      rw [Lp.fourierMultiplierCLM_of_ae_eq_const (F := ℂ) (c := 0)]
      · simp
      filter_upwards [hm] with ξ h
      rw [h, Subsingleton.elim ξ 0, hψ.apply_zero]
    rw [h0, map_zero]
  obtain ⟨-, -, hr2⟩ := two_le_finrank_of_waveAdmissible hq hr0 hqr hE
  -- Test against `L^{r'}` with `r'` the Hölder conjugate of `r`.
  have hrr := ENNReal.HolderConjugate.inv_one_sub_inv' (one_le_two.trans hr2)
  obtain ⟨C, hC⟩ := hψ.exists_enorm_integral_inner_halfWavePropagator_fourierMultiplierCLM_le
    (r' := (1 - r⁻¹)⁻¹) hq hpq hqr
  simp only [one_div] at hC
  have := hpq.symm.coe_ennreal
  exact ⟨C, fun j m hm f ↦ (continuous_phasePropagator_apply _ _).aestronglyMeasurable
    |>.eLpNorm_eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := ℂ) (p' := p)
      (q' := (1 - r⁻¹)⁻¹) fun G hG _ ↦
        hC j m hm f G hG.aestronglyMeasurable
          ((Lp.fourierMultiplierCLM ℂ (star m)).integrable_comp
            (integrable_phasePropagator_apply _ continuous_neg.aestronglyMeasurable hG))⟩

end DyadicFamily

end TauCeti

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (φ : ContDiffBump (0 : E))

/-! ### The frequency-localized inverse of `D` -/

/-- A Schwartz function `θ₀` equal to `1 / (2π ‖(φ.rIn / 2) • η‖)` on the annulus
`1 ≤ ‖η‖ ≤ 2 φ.rOut / φ.rIn`: the symbol is smooth away from the origin. -/
private theorem exists_invCutoff : ∃ σ : 𝓢(E, ℂ), Set.EqOn σ
    (fun η ↦ (((sqrtNegLaplacianSymbol ((φ.rIn / 2) • η))⁻¹ : ℝ) : ℂ))
    {η | 1 ≤ ‖η‖ ∧ ‖η‖ ≤ 2 * φ.rOut / φ.rIn} := by
  refine φ.exists_eqOn_inv_of_contDiffOn (fun η hη ↦ ?_) fun η hη ↦ ?_
  · rw [show ⇑(sqrtNegLaplacianSymbol (E := E)) = fun ξ ↦ 2 * Real.pi * ‖ξ‖ from
      funext sqrtNegLaplacianSymbol_apply]
    exact (contDiffAt_const.mul (contDiffAt_norm ℝ hη)).contDiffWithinAt
  · rw [sqrtNegLaplacianSymbol_apply]
    have := norm_pos_iff.2 hη
    positivity

/-- The Schwartz function `θ₀` of `exists_invCutoff`. Its dyadic dilates `θ(2^{-j} ·)`
(`ContDiffBump.dyadicDilate`) equal `2^j / (2π ‖·‖)` on the annulus
`2^{j-1} φ.rIn ≤ ‖ξ‖ ≤ 2^j φ.rOut` containing the support of `ψⱼ`, and the dyadic multiplier `Mⱼ`
with symbol `θ(2^{-j} ·)` is `2^j D⁻¹` at frequencies `‖ξ‖ ≈ 2^j`. -/
private def invCutoff : 𝓢(E, ℂ) :=
  φ.exists_invCutoff.choose

/-- `θ₀` equals `1 / (2π ‖(φ.rIn / 2) • η‖)` on the annulus `1 ≤ ‖η‖ ≤ 2 φ.rOut / φ.rIn`. -/
private theorem eqOn_invCutoff : Set.EqOn φ.invCutoff
    (fun η ↦ (((sqrtNegLaplacianSymbol ((φ.rIn / 2) • η))⁻¹ : ℝ) : ℂ))
    {η | 1 ≤ ‖η‖ ∧ ‖η‖ ≤ 2 * φ.rOut / φ.rIn} :=
  φ.exists_invCutoff.choose_spec

/-- On the support of `ψⱼ`, `2^{-j} θ(2^{-j} ξ)` inverts the symbol `2π ‖ξ‖` of `D`. -/
private theorem inv_mul_dyadicDilate_invCutoff_mul {j : ℤ} {ξ : E}
    (hξ : φ.littlewoodPaley j ξ ≠ 0) :
    (((2 : ℝ) ^ j)⁻¹ : ℂ) * φ.dyadicDilate φ.invCutoff j ξ * (sqrtNegLaplacianSymbol ξ : ℂ) =
      1 := by
  have h2j : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  have hξ0 : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h ↦
    hξ (h ▸ φ.littlewoodPaley_apply_zero j))
  rw [φ.dyadicDilate_apply_of_littlewoodPaley_ne_zero φ.eqOn_invCutoff hξ,
    sqrtNegLaplacianSymbol_apply,
    sqrtNegLaplacianSymbol_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h2j.le)]
  push_cast
  field_simp

variable [MeasurableSpace E] [BorelSpace E]

/-! ### The decomposition of `D⁻¹ sin(τD)` -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise form of `D⁻¹ sin(τD) = (2i)⁻¹ (W₊(τ) - W₊(-τ)) 2^{-j} Mⱼ` on the support of
`ψⱼ`. -/
private theorem waveSinSymbol_mul_eq {j : ℤ} (τ : ℝ) (ξ : E) {a : ℂ}
    (ha : φ.littlewoodPaley j ξ = 0 → a = 0) :
    waveSinSymbol τ ξ * a = (((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹ : ℂ) *
      (phaseSymbol sqrtNegLaplacianSymbol τ ξ * (a * φ.dyadicDilate φ.invCutoff j ξ) -
        phaseSymbol sqrtNegLaplacianSymbol (-τ) ξ * (a * φ.dyadicDilate φ.invCutoff j ξ)) := by
  by_cases h : φ.littlewoodPaley j ξ = 0
  · simp [ha h]
  have hkey := φ.inv_mul_dyadicDilate_invCutoff_mul h
  have hs := sqrtNegLaplacianSymbol_mul_waveSinSymbol τ ξ
  have hph : phaseSymbol sqrtNegLaplacianSymbol τ ξ - phaseSymbol sqrtNegLaplacianSymbol (-τ) ξ =
      2 * Complex.I * Real.sin (τ * sqrtNegLaplacianSymbol ξ) := by
    rw [ofReal_sin_mul_eq_phaseSymbol]
    linear_combination (phaseSymbol sqrtNegLaplacianSymbol τ ξ -
      phaseSymbol sqrtNegLaplacianSymbol (-τ) ξ) * Complex.I_sq
  have hc : (2 * Complex.I)⁻¹ * (2 * Complex.I) = 1 :=
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  push_cast at hkey ⊢
  linear_combination (-((2 : ℂ) ^ j)⁻¹ * (2 * Complex.I)⁻¹ * a *
      φ.dyadicDilate φ.invCutoff j ξ) * hph -
    (((2 : ℂ) ^ j)⁻¹ * (Real.sin (τ * sqrtNegLaplacianSymbol ξ) : ℂ) * a *
      φ.dyadicDilate φ.invCutoff j ξ) * hc +
    (((2 : ℂ) ^ j)⁻¹ * a * φ.dyadicDilate φ.invCutoff j ξ) * hs -
    waveSinSymbol τ ξ * a * hkey

/-- `D⁻¹ sin(τD) T_k = 2^{-j} (2i)⁻¹ (W₊(τ) - W₊(-τ)) T_k Mⱼ` for every multiplier `T_k` whose
symbol vanishes off the support of `ψⱼ`. -/
private theorem waveSinPropagator_fourierMultiplierCLM_eq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {j : ℤ} {k : Lp ℂ ∞ (volume : Measure E)}
    (hk : ∀ᵐ ξ ∂volume, φ.littlewoodPaley j ξ = 0 → k ξ = 0) (τ : ℝ)
    (f : Lp F 2 (volume : Measure E)) :
    waveSinPropagator F τ (Lp.fourierMultiplierCLM F k f) =
      (((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹ : ℂ) •
        (halfWavePropagator F τ
            (Lp.fourierMultiplierCLM F k (φ.dyadicMultiplier F φ.invCutoff j f)) -
          halfWavePropagator F (-τ)
            (Lp.fourierMultiplierCLM F k (φ.dyadicMultiplier F φ.invCutoff j f))) := by
  simp only [waveSinPropagator_def, phasePropagator_def, dyadicMultiplier_def,
    Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]
  rw [← sub_apply, ← Lp.fourierMultiplierCLM_sub,
    ← smul_apply, ← Lp.fourierMultiplierCLM_smul]
  congr 2
  set σ : Lp ℂ ∞ (volume : Measure E) := (φ.dyadicDilate φ.invCutoff j).toLp ∞ volume with hσ
  set w := (memLp_waveSinSymbol (E := E) τ).toLp _ with hw
  set ep := (memLp_phaseSymbol (E := E) sqrtNegLaplacianSymbol τ).toLp _ with hep
  set em := (memLp_phaseSymbol (E := E) sqrtNegLaplacianSymbol (-τ)).toLp _ with hem
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) w k,
    Lp.coeFn_smul (((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹ : ℂ) (ep • k • σ - em • k • σ),
    Lp.coeFn_sub (ep • k • σ) (em • k • σ), Lp.coeFn_lpSMul (r := ∞) ep (k • σ),
    Lp.coeFn_lpSMul (r := ∞) em (k • σ), Lp.coeFn_lpSMul (r := ∞) k σ,
    (memLp_waveSinSymbol (E := E) τ).coeFn_toLp,
    (memLp_phaseSymbol (E := E) sqrtNegLaplacianSymbol τ).coeFn_toLp,
    (memLp_phaseSymbol (E := E) sqrtNegLaplacianSymbol (-τ)).coeFn_toLp,
    (φ.dyadicDilate φ.invCutoff j).coeFn_toLp ENNReal.top_ne_zero volume, hk]
    with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  rw [← hw] at h₇
  rw [← hep] at h₈
  rw [← hem] at h₉
  rw [← hσ] at h₁₀
  simp only [Pi.smul_apply', Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀]
  exact φ.waveSinSymbol_mul_eq τ ξ h₁₁

/-- **Frequency-localized decomposition of `D⁻¹ sin(τD)` into half-wave propagators.** There is a
Schwartz function `σ` whose dyadic multipliers `Mⱼ` invert `2^{-j} D` on the support of `ψⱼ`, so
that `D⁻¹ sin(τD) T_k = 2^{-j} (2i)⁻¹ (W₊(τ) - W₊(-τ)) T_k Mⱼ` for every `j ∈ ℤ`, every `L²`
Fourier multiplier `T_k` whose symbol vanishes off the support of `ψⱼ` (in particular `Pⱼ` and
`Pⱼ Pⱼ`), every time `τ`, and every `f ∈ L²(E, F)`. -/
theorem exists_waveSinPropagator_fourierMultiplierCLM_eq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] :
    ∃ σ : 𝓢(E, ℂ), ∀ (j : ℤ) (k : Lp ℂ ∞ (volume : Measure E)),
      (∀ᵐ ξ ∂volume, φ.littlewoodPaley j ξ = 0 → k ξ = 0) →
        ∀ (τ : ℝ) (f : Lp F 2 (volume : Measure E)),
          waveSinPropagator F τ (Lp.fourierMultiplierCLM F k f) =
            (((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹ : ℂ) •
              (halfWavePropagator F τ
                  (Lp.fourierMultiplierCLM F k (φ.dyadicMultiplier F σ j f)) -
                halfWavePropagator F (-τ)
                  (Lp.fourierMultiplierCLM F k (φ.dyadicMultiplier F σ j f))) :=
  ⟨φ.invCutoff, fun _ _ hk τ f ↦ φ.waveSinPropagator_fourierMultiplierCLM_eq hk τ f⟩

/-- `D⁻¹ sin(τD) Pⱼ = 2^{-j} (2i)⁻¹ (W₊(τ) - W₊(-τ)) Pⱼ Mⱼ`. -/
private theorem waveSinPropagator_littlewoodPaley_eq {j : ℤ} {m : Lp ℂ ∞ (volume : Measure E)}
    (hm : m =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) (τ : ℝ)
    (g : Lp ℂ 2 (volume : Measure E)) :
    waveSinPropagator ℂ τ (Lp.fourierMultiplierCLM ℂ m g) =
      (((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹ : ℂ) •
        (halfWavePropagator ℂ τ
            (Lp.fourierMultiplierCLM ℂ m (φ.dyadicMultiplier ℂ φ.invCutoff j g)) -
          halfWavePropagator ℂ (-τ)
            (Lp.fourierMultiplierCLM ℂ m (φ.dyadicMultiplier ℂ φ.invCutoff j g))) :=
  φ.waveSinPropagator_fourierMultiplierCLM_eq
    (hm.mono fun ξ h h0 ↦ by simp only [h, h0, Complex.ofReal_zero]) τ g

/-! ### Reflection of time -/

/-- A mixed norm controlled pointwise by `a (‖u(t)‖_r + ‖u(-t)‖_r)` is at most `2 a` times the
mixed norm of `u`, since reflecting time preserves the latter. -/
private theorem eLpNorm_eLpNorm_le_mul_two_mul {w u : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hw : AEStronglyMeasurable w) (hu : AEStronglyMeasurable u) {q r a : ℝ≥0∞} (hq : 1 ≤ q)
    (h : ∀ t, eLpNorm (w t) r volume ≤
      a * (eLpNorm (u t) r volume + eLpNorm (u (-t)) r volume)) :
    eLpNorm (fun t ↦ eLpNorm (w t) r volume) q volume ≤
      a * 2 * eLpNorm (fun t ↦ eLpNorm (u t) r volume) q volume := by
  have hU := (hu.aemeasurable_eLpNorm_Lp .rfl r).aestronglyMeasurable
  have hUn : AEStronglyMeasurable (fun t ↦ eLpNorm (u (-t)) r volume) :=
    hU.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))
  calc _ ≤ eLpNorm (fun t ↦ a * (eLpNorm (u t) r volume + eLpNorm (u (-t)) r volume)) q volume :=
        eLpNorm_mono_eNorm (hw.aemeasurable_eLpNorm_Lp .rfl r).aestronglyMeasurable fun t ↦ by
          simpa only [eNorm_eq_self] using h t
    _ = a * eLpNorm (fun t ↦ eLpNorm (u t) r volume + eLpNorm (u (-t)) r volume) q volume :=
        eLpNorm_const_mul_ennreal (hU.add hUn)
    _ ≤ a * (eLpNorm (fun t ↦ eLpNorm (u t) r volume) q volume +
          eLpNorm (fun t ↦ eLpNorm (u (-t)) r volume) q volume) := by
        gcongr
        exact eLpNorm_add_le hq
    _ = _ := by
        rw [hu.eLpNorm_eLpNorm_comp_neg]
        ring

/-! ### From the half-wave propagator to `cos(tD)` and `D⁻¹ sin(tD)`

Since `cos(τD) = (W₊(τ) + W₊(-τ)) / 2` and `D⁻¹ sin(τD) Pⱼ = 2^{-j} (2i)⁻¹ (W₊(τ) - W₊(-τ)) Pⱼ Mⱼ`,
a mixed-norm estimate for the frequency-localized half-wave propagator along any time exponent
`q ≥ 1` gives the corresponding estimates for `cos(tD) Pⱼ` and `D⁻¹ sin(tD) Pⱼ`. -/

section HalfWave

variable {q r : ℝ≥0∞}

/-- Pointwise in time, `cos(τD) = (W₊(τ) + W₊(-τ)) / 2` bounds `‖cos(τD) f‖_r` by the half-wave
norms at `±τ`. -/
private theorem eLpNorm_waveCosPropagator_le_halfWavePropagator (r : ℝ≥0∞) (τ : ℝ)
    (f : Lp ℂ 2 (volume : Measure E)) :
    eLpNorm (waveCosPropagator ℂ τ f) r volume ≤ 2⁻¹ * ENNReal.LpAddConst r *
      (eLpNorm (halfWavePropagator ℂ τ f) r volume +
        eLpNorm (halfWavePropagator ℂ (-τ) f) r volume) := by
  rw [waveCosPropagator_eq_halfWavePropagator, smul_apply,
    eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul, add_apply,
    eLpNorm_congr_ae (Lp.coeFn_add _ _), mul_assoc]
  gcongr
  · simp [← ofReal_norm]
  · exact eLpNorm_add_le' r

/-- Pointwise in time, `D⁻¹ sin(τD) Pⱼ = 2^{-j} (2i)⁻¹ (W₊(τ) - W₊(-τ)) Pⱼ Mⱼ` bounds
`‖D⁻¹ sin(τD) Pⱼ g‖_r` by the half-wave norms of `Pⱼ Mⱼ g` at `±τ`. -/
private theorem eLpNorm_waveSinPropagator_littlewoodPaley_le_halfWavePropagator {j : ℤ}
    {m : Lp ℂ ∞ (volume : Measure E)} (hm : m =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    (r : ℝ≥0∞) (τ : ℝ) (g : Lp ℂ 2 (volume : Measure E)) :
    eLpNorm (waveSinPropagator ℂ τ (Lp.fourierMultiplierCLM ℂ m g)) r volume ≤
      ‖(((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹ : ℂ)‖ₑ * ENNReal.LpAddConst r *
        (eLpNorm (halfWavePropagator ℂ τ
            (Lp.fourierMultiplierCLM ℂ m (φ.dyadicMultiplier ℂ φ.invCutoff j g))) r volume +
          eLpNorm (halfWavePropagator ℂ (-τ)
            (Lp.fourierMultiplierCLM ℂ m (φ.dyadicMultiplier ℂ φ.invCutoff j g))) r volume) := by
  rw [φ.waveSinPropagator_littlewoodPaley_eq hm, eLpNorm_congr_ae (Lp.coeFn_smul _ _),
    eLpNorm_const_smul, eLpNorm_congr_ae (Lp.coeFn_sub _ _), mul_assoc]
  gcongr
  exact eLpNorm_sub_le' r

/-- A mixed-norm estimate `‖W₊(t) Pⱼ f‖_{L^q_t L^r_x} ≤ C 2^{jγ} ‖f‖₂` with `1 ≤ q` gives the same
estimate for `cos(tD) Pⱼ`, with another constant. -/
theorem exists_eLpNorm_eLpNorm_waveCosPropagator_littlewoodPaley_le_of_halfWavePropagator
    (hq : 1 ≤ q) {γ : ℝ}
    (hW : ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) → ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t (Lp.fourierMultiplierCLM ℂ m f)) r
            volume) q volume ≤ C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ γ) * ‖f‖ₑ) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) → ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (waveCosPropagator ℂ t (Lp.fourierMultiplierCLM ℂ m f)) r
            volume) q volume ≤ C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ γ) * ‖f‖ₑ := by
  obtain ⟨C, hC⟩ := hW
  refine ⟨C * (ENNReal.LpAddConst r).toNNReal, fun j m hm f ↦ ?_⟩
  set u := fun t ↦ halfWavePropagator ℂ t (Lp.fourierMultiplierCLM ℂ m f)
  have hu : Continuous u := continuous_phasePropagator_apply _ _
  calc _ ≤ 2⁻¹ * ENNReal.LpAddConst r * 2 * eLpNorm (fun t ↦ eLpNorm (u t) r volume) q volume :=
        eLpNorm_eLpNorm_le_mul_two_mul (continuous_waveCosPropagator_apply _).aestronglyMeasurable
          hu.aestronglyMeasurable hq fun t ↦ eLpNorm_waveCosPropagator_le_halfWavePropagator r t _
    _ = ENNReal.LpAddConst r * eLpNorm (fun t ↦ eLpNorm (u t) r volume) q volume := by
        rw [mul_right_comm _ (ENNReal.LpAddConst r), ENNReal.inv_mul_cancel two_ne_zero
          ENNReal.ofNat_ne_top, one_mul]
    _ ≤ _ := by
        grw [hC j m hm f, ENNReal.coe_mul, ENNReal.coe_toNNReal (ENNReal.LpAddConst_lt_top r).ne]
        exact le_of_eq (by ring)

/-- A mixed-norm estimate `‖W₊(t) Pⱼ f‖_{L^q_t L^r_x} ≤ C 2^{jγ} ‖f‖₂` with `1 ≤ q` gives the
estimate `‖D⁻¹ sin(tD) Pⱼ g‖_{L^q_t L^r_x} ≤ C' 2^{j(γ - 1)} ‖g‖₂`; the extra factor `2^{-j}` is the
size of `D⁻¹` at frequencies `‖ξ‖ ≈ 2^j`. -/
theorem exists_eLpNorm_eLpNorm_waveSinPropagator_littlewoodPaley_le_of_halfWavePropagator
    (hq : 1 ≤ q) {γ : ℝ}
    (hW : ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) → ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t (Lp.fourierMultiplierCLM ℂ m f)) r
            volume) q volume ≤ C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ γ) * ‖f‖ₑ) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) → ∀ g : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (waveSinPropagator ℂ t (Lp.fourierMultiplierCLM ℂ m g)) r
            volume) q volume ≤ C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (γ - 1)) * ‖g‖ₑ := by
  obtain ⟨C, hC⟩ := hW
  set K := eLpNorm (𝓕⁻ ⇑(φ.dyadicDilate φ.invCutoff 0)) 1 volume
  refine ⟨C * K.toNNReal * (ENNReal.LpAddConst r).toNNReal, fun j m hm g ↦ ?_⟩
  set c : ℂ := ((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹
  set u := fun t ↦
    halfWavePropagator ℂ t (Lp.fourierMultiplierCLM ℂ m (φ.dyadicMultiplier ℂ φ.invCutoff j g))
  have hu : Continuous u := continuous_phasePropagator_apply _ _
  have hMg : ‖φ.dyadicMultiplier ℂ φ.invCutoff j g‖ₑ ≤ K * ‖g‖ₑ := by
    simpa only [Lp.eNorm_def] using φ.eLpNorm_dyadicMultiplier_le φ.invCutoff j g one_le_two
  have hK : (K.toNNReal : ℝ≥0∞) = K := ENNReal.coe_toNNReal
    (φ.eLpNorm_fourierInv_dyadicDilate_ne_top φ.invCutoff 0 1)
  calc _ ≤ ‖c‖ₑ * ENNReal.LpAddConst r * 2 * eLpNorm (fun t ↦ eLpNorm (u t) r volume) q volume :=
        eLpNorm_eLpNorm_le_mul_two_mul (continuous_waveSinPropagator_apply _).aestronglyMeasurable
          hu.aestronglyMeasurable hq
          fun t ↦ φ.eLpNorm_waveSinPropagator_littlewoodPaley_le_halfWavePropagator hm r t g
    _ ≤ ‖c‖ₑ * 2 * ENNReal.LpAddConst r *
          (C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ γ) * (K * ‖g‖ₑ)) := by
        rw [mul_right_comm _ (ENNReal.LpAddConst r)]
        gcongr
        exact (hC j m hm _).trans (by gcongr)
    _ = _ := by
        rw [← enorm_two_zpow_inv_mul_two_mul_I_inv_mul_two_mul_ofReal_rpow j γ, ENNReal.coe_mul,
          ENNReal.coe_mul, hK, ENNReal.coe_toNNReal (ENNReal.LpAddConst_lt_top r).ne]
        ring

end HalfWave

/-! ### Mixed-norm estimates -/

section Admissible

variable {p q : ℝ≥0} {r : ℝ≥0∞}

/-- **The Strichartz estimate for the frequency-localized `cos(tD)`** in mixed norm. Under the
hypotheses on `p`, `q` and `r` of the estimate
`exists_eLpNorm_eLpNorm_halfWavePropagator_fourierMultiplierCLM_le` for `W₊(t) Pⱼ`, there is `C`
such that for every `j ∈ ℤ` and every `f ∈ L²(E)`,

`‖cos(tD) Pⱼ f‖_{L^q_t L^r_x} ≤ C 2^{jγ} ‖f‖₂`. -/
theorem exists_eLpNorm_eLpNorm_waveCosPropagator_littlewoodPaley_le (hq : 2 < q)
    (hpq : p.HolderConjugate q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) → ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (waveCosPropagator ℂ t (Lp.fourierMultiplierCLM ℂ m f)) r
            volume) q volume ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)) * ‖f‖ₑ :=
  φ.exists_eLpNorm_eLpNorm_waveCosPropagator_littlewoodPaley_le_of_halfWavePropagator
    (by exact_mod_cast one_le_two.trans hq.le)
    (φ.isHomogeneousDyadicFamily_ofReal_littlewoodPaley
      |>.exists_eLpNorm_eLpNorm_halfWavePropagator_fourierMultiplierCLM_le hq hpq hqr)

/-- **The Strichartz estimate for the frequency-localized `D⁻¹ sin(tD)`** in mixed norm. Under the
hypotheses on `p`, `q` and `r` of the estimate
`exists_eLpNorm_eLpNorm_halfWavePropagator_fourierMultiplierCLM_le` for `W₊(t) Pⱼ`, there is `C`
such that for every `j ∈ ℤ` and every `g ∈ L²(E)`,

`‖D⁻¹ sin(tD) Pⱼ g‖_{L^q_t L^r_x} ≤ C 2^{j(γ - 1)} ‖g‖₂`.

The extra factor `2^{-j}` is the size of `D⁻¹` at frequencies `‖ξ‖ ≈ 2^j`. -/
theorem exists_eLpNorm_eLpNorm_waveSinPropagator_littlewoodPaley_le (hq : 2 < q)
    (hpq : p.HolderConjugate q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) → ∀ g : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (waveSinPropagator ℂ t (Lp.fourierMultiplierCLM ℂ m g)) r
            volume) q volume ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹ - 1)) * ‖g‖ₑ :=
  φ.exists_eLpNorm_eLpNorm_waveSinPropagator_littlewoodPaley_le_of_halfWavePropagator
    (by exact_mod_cast one_le_two.trans hq.le)
    (φ.isHomogeneousDyadicFamily_ofReal_littlewoodPaley
      |>.exists_eLpNorm_eLpNorm_halfWavePropagator_fourierMultiplierCLM_le hq hpq hqr)

end Admissible

/-! ### Mixed-norm estimates at the pairs `(∞, r)`

At `q = ∞` every `r ≥ 2` is wave-admissible, and the scaling-critical regularity is
`γ = n / 2 - n / r`. The estimates hold in `L^r_x` at every time, by Bernstein's inequality, and
the mixed-norm estimates follow by taking the essential supremum in time. -/

section TimeExponentTop

variable {r : ℝ≥0∞}

/-- **The frequency-localized half-wave propagator at every time.** Let `E` have dimension `n`, let
`Pⱼ` be the `L²` Fourier multiplier with the Littlewood–Paley cutoff `ψⱼ` built from `φ` as symbol,
let `2 ≤ r ≤ ∞` and let `γ = n / 2 - n / r`. There is `C` such that for every `j ∈ ℤ`, every time
`t` and every `f ∈ L²(E)`,

`‖W₊(t) Pⱼ f‖_r ≤ C 2^{jγ} ‖f‖₂`. -/
theorem exists_eLpNorm_halfWavePropagator_littlewoodPaley_le (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
        ∀ (t : ℝ) (f : Lp ℂ 2 (volume : Measure E)),
          eLpNorm (halfWavePropagator ℂ t (Lp.fourierMultiplierCLM ℂ m f)) r volume ≤
            C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal)) * ‖f‖ₑ := by
  obtain ⟨C, hC⟩ := φ.exists_eLpNorm_fourierMultiplierCLM_littlewoodPaley_le_of_two_le (F := ℂ) hr
  refine ⟨C, fun j m hm t f ↦ ?_⟩
  -- `W₊(t) Pⱼ f = Pⱼ W₊(t) f`, and `W₊(t)` is unitary on `L²`.
  have hW : ‖halfWavePropagator ℂ t f‖ₑ = ‖f‖ₑ := enorm_phasePropagator_apply _ t f
  rw [← fourierMultiplierCLM_halfWavePropagator_apply, ← hW]
  exact hC j m hm _

/-- **The frequency-localized `cos(tD)` at every time.** Under the hypotheses of
`ContDiffBump.exists_eLpNorm_halfWavePropagator_littlewoodPaley_le`, there is `C` such that for
every `j ∈ ℤ`, every time `t` and every `f ∈ L²(E)`,

`‖cos(tD) Pⱼ f‖_r ≤ C 2^{jγ} ‖f‖₂`. -/
theorem exists_eLpNorm_waveCosPropagator_littlewoodPaley_le (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
        ∀ (t : ℝ) (f : Lp ℂ 2 (volume : Measure E)),
          eLpNorm (waveCosPropagator ℂ t (Lp.fourierMultiplierCLM ℂ m f)) r volume ≤
            C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal)) * ‖f‖ₑ := by
  obtain ⟨C, hC⟩ := φ.exists_eLpNorm_halfWavePropagator_littlewoodPaley_le hr
  refine ⟨C * (ENNReal.LpAddConst r).toNNReal, fun j m hm t f ↦ ?_⟩
  set B := C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
    Module.finrank ℝ E * (r⁻¹).toReal)) * ‖f‖ₑ
  calc _ ≤ 2⁻¹ * ENNReal.LpAddConst r * (B + B) :=
        (eLpNorm_waveCosPropagator_le_halfWavePropagator r t _).trans
          (by gcongr <;> exact hC j m hm _ f)
    _ = 2⁻¹ * 2 * (ENNReal.LpAddConst r * B) := by ring
    _ = _ := by
        rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, ENNReal.coe_mul,
          ENNReal.coe_toNNReal (ENNReal.LpAddConst_lt_top r).ne]
        ring

/-- **The frequency-localized `D⁻¹ sin(tD)` at every time.** Under the hypotheses of
`ContDiffBump.exists_eLpNorm_halfWavePropagator_littlewoodPaley_le`, there is `C` such that for
every `j ∈ ℤ`, every time `t` and every `g ∈ L²(E)`,

`‖D⁻¹ sin(tD) Pⱼ g‖_r ≤ C 2^{j(γ - 1)} ‖g‖₂`. -/
theorem exists_eLpNorm_waveSinPropagator_littlewoodPaley_le (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
        ∀ (t : ℝ) (g : Lp ℂ 2 (volume : Measure E)),
          eLpNorm (waveSinPropagator ℂ t (Lp.fourierMultiplierCLM ℂ m g)) r volume ≤
            C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - 1)) * ‖g‖ₑ := by
  obtain ⟨C, hC⟩ := φ.exists_eLpNorm_halfWavePropagator_littlewoodPaley_le hr
  set K := eLpNorm (𝓕⁻ ⇑(φ.dyadicDilate φ.invCutoff 0)) 1 volume
  refine ⟨C * K.toNNReal * (ENNReal.LpAddConst r).toNNReal, fun j m hm t g ↦ ?_⟩
  set γ := (Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * (r⁻¹).toReal
  have hK : (K.toNNReal : ℝ≥0∞) = K := ENNReal.coe_toNNReal
    (φ.eLpNorm_fourierInv_dyadicDilate_ne_top φ.invCutoff 0 1)
  have hMg : ‖φ.dyadicMultiplier ℂ φ.invCutoff j g‖ₑ ≤ K * ‖g‖ₑ := by
    simpa only [Lp.eNorm_def] using φ.eLpNorm_dyadicMultiplier_le φ.invCutoff j g one_le_two
  set B := C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ γ) * (K * ‖g‖ₑ)
  have hW (τ : ℝ) : eLpNorm (halfWavePropagator ℂ τ
      (Lp.fourierMultiplierCLM ℂ m (φ.dyadicMultiplier ℂ φ.invCutoff j g))) r volume ≤ B :=
    (hC j m hm τ _).trans (mul_le_mul_right hMg _)
  calc _ ≤ ‖(((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹ : ℂ)‖ₑ * ENNReal.LpAddConst r * (B + B) :=
        (φ.eLpNorm_waveSinPropagator_littlewoodPaley_le_halfWavePropagator hm r t g).trans
          (by gcongr <;> exact hW _)
    _ = ‖(((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹ : ℂ)‖ₑ * 2 * ENNReal.ofReal (((2 : ℝ) ^ j) ^ γ) *
          (C * K * ENNReal.LpAddConst r) * ‖g‖ₑ := by ring
    _ = _ := by
        rw [enorm_two_zpow_inv_mul_two_mul_I_inv_mul_two_mul_ofReal_rpow, ENNReal.coe_mul,
          ENNReal.coe_mul, hK, ENNReal.coe_toNNReal (ENNReal.LpAddConst_lt_top r).ne]
        ring

/-- A bound on `‖w(t)‖_r` at every time `t` bounds the mixed norm `‖w‖_{L^∞_t L^r_x}`. -/
private theorem eLpNorm_top_eLpNorm_le {w : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hw : AEStronglyMeasurable w) {B : ℝ≥0∞} (h : ∀ t, eLpNorm (w t) r volume ≤ B) :
    eLpNorm (fun t ↦ eLpNorm (w t) r volume) ∞ volume ≤ B := by
  rw [eLpNorm_exponent_top (hw.aemeasurable_eLpNorm_Lp .rfl r).aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_eNorm_bound
    (.of_forall fun t ↦ by simpa only [eNorm_eq_self] using h t)

/-- **The Strichartz estimate for the frequency-localized half-wave propagator at the pairs
`(∞, r)`** in mixed norm. Under the hypotheses of
`ContDiffBump.exists_eLpNorm_halfWavePropagator_littlewoodPaley_le`, there is `C` such that for
every `j ∈ ℤ` and every `f ∈ L²(E)`,

`‖W₊(t) Pⱼ f‖_{L^∞_t L^r_x} ≤ C 2^{jγ} ‖f‖₂`. -/
theorem exists_eLpNorm_top_eLpNorm_halfWavePropagator_littlewoodPaley_le (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) → ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t (Lp.fourierMultiplierCLM ℂ m f)) r
            volume) ∞ volume ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal)) * ‖f‖ₑ := by
  obtain ⟨C, hC⟩ := φ.exists_eLpNorm_halfWavePropagator_littlewoodPaley_le hr
  exact ⟨C, fun j m hm f ↦ eLpNorm_top_eLpNorm_le
    (continuous_phasePropagator_apply _ _).aestronglyMeasurable fun t ↦ hC j m hm t f⟩

/-- **The Strichartz estimate for the frequency-localized `cos(tD)` at the pairs `(∞, r)`** in
mixed norm. Under the hypotheses of
`ContDiffBump.exists_eLpNorm_halfWavePropagator_littlewoodPaley_le`, there is `C` such that for
every `j ∈ ℤ` and every `f ∈ L²(E)`,

`‖cos(tD) Pⱼ f‖_{L^∞_t L^r_x} ≤ C 2^{jγ} ‖f‖₂`. -/
theorem exists_eLpNorm_top_eLpNorm_waveCosPropagator_littlewoodPaley_le (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) → ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (waveCosPropagator ℂ t (Lp.fourierMultiplierCLM ℂ m f)) r
            volume) ∞ volume ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal)) * ‖f‖ₑ := by
  obtain ⟨C, hC⟩ := φ.exists_eLpNorm_waveCosPropagator_littlewoodPaley_le hr
  exact ⟨C, fun j m hm f ↦ eLpNorm_top_eLpNorm_le
    (continuous_waveCosPropagator_apply _).aestronglyMeasurable fun t ↦ hC j m hm t f⟩

/-- **The Strichartz estimate for the frequency-localized `D⁻¹ sin(tD)` at the pairs `(∞, r)`** in
mixed norm. Under the hypotheses of
`ContDiffBump.exists_eLpNorm_halfWavePropagator_littlewoodPaley_le`, there is `C` such that for
every `j ∈ ℤ` and every `g ∈ L²(E)`,

`‖D⁻¹ sin(tD) Pⱼ g‖_{L^∞_t L^r_x} ≤ C 2^{j(γ - 1)} ‖g‖₂`. -/
theorem exists_eLpNorm_top_eLpNorm_waveSinPropagator_littlewoodPaley_le (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) → ∀ g : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (waveSinPropagator ℂ t (Lp.fourierMultiplierCLM ℂ m g)) r
            volume) ∞ volume ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - 1)) * ‖g‖ₑ := by
  obtain ⟨C, hC⟩ := φ.exists_eLpNorm_waveSinPropagator_littlewoodPaley_le hr
  exact ⟨C, fun j m hm g ↦ eLpNorm_top_eLpNorm_le
    (continuous_waveSinPropagator_apply _).aestronglyMeasurable fun t ↦ hC j m hm t g⟩

end TimeExponentTop

end ContDiffBump

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Let `1 ≤ q` and `1 ≤ r`. If `‖cos(tD) f‖_{L^q_t L^r_x} ≤ C₁ A` and
`‖D⁻¹ sin(tD) g‖_{L^q_t L^r_x} ≤ C₂ B`, then the free solution satisfies
`‖cos(tD) f + D⁻¹ sin(tD) g‖_{L^q_t L^r_x} ≤ (C₁ + C₂) (A + B)`, by Minkowski's inequality
`MeasureTheory.eLpNorm_eLpNorm_add_le`. -/
theorem eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_of_one_le {q r : ℝ≥0∞}
    (hq : 1 ≤ q) (hr : 1 ≤ r) {f g : Lp F 2 (volume : Measure E)} {C₁ C₂ : ℝ≥0} {A B : ℝ≥0∞}
    (hf : eLpNorm (fun t ↦ eLpNorm (waveCosPropagator F t f) r volume) q volume ≤ C₁ * A)
    (hg : eLpNorm (fun t ↦ eLpNorm (waveSinPropagator F t g) r volume) q volume ≤ C₂ * B) :
    eLpNorm (fun t ↦ eLpNorm (waveCosPropagator F t f + waveSinPropagator F t g) r volume) q
      volume ≤ ((C₁ + C₂ : ℝ≥0) : ℝ≥0∞) * (A + B) := by
  grw [eLpNorm_eLpNorm_add_le (continuous_waveCosPropagator_apply f).aestronglyMeasurable
    (continuous_waveSinPropagator_apply g).aestronglyMeasurable hq hr, hf, hg, ENNReal.coe_add,
    add_mul, mul_add, mul_add]
  gcongr
  · exact le_self_add
  · exact le_add_self

/-- Let `(q, r)` be wave-admissible, `2 / q + (n - 1) / r ≤ (n - 1) / 2`, with `2 < q`. If
`‖cos(tD) f‖_{L^q_t L^r_x} ≤ C₁ A` and `‖D⁻¹ sin(tD) g‖_{L^q_t L^r_x} ≤ C₂ B`, then the free
solution satisfies `‖cos(tD) f + D⁻¹ sin(tD) g‖_{L^q_t L^r_x} ≤ (C₁ + C₂) (A + B)`. At `r = 0`
every mixed norm vanishes; otherwise wave-admissibility gives `2 ≤ r`, and
`TauCeti.eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_of_one_le` applies. -/
theorem eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le [Nontrivial E] {q : ℝ≥0}
    {r : ℝ≥0∞} (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    {f g : Lp F 2 (volume : Measure E)} {C₁ C₂ : ℝ≥0} {A B : ℝ≥0∞}
    (hf : eLpNorm (fun t ↦ eLpNorm (waveCosPropagator F t f) r volume) q volume ≤ C₁ * A)
    (hg : eLpNorm (fun t ↦ eLpNorm (waveSinPropagator F t g) r volume) q volume ≤ C₂ * B) :
    eLpNorm (fun t ↦ eLpNorm (waveCosPropagator F t f + waveSinPropagator F t g) r volume) q
      volume ≤ ((C₁ + C₂ : ℝ≥0) : ℝ≥0∞) * (A + B) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp_rw [eLpNorm_exponent_zero (Lp.aestronglyMeasurable _)]
    simp
  obtain ⟨-, -, hr2⟩ := two_le_finrank_of_waveAdmissible hq hr0 hqr Module.finrank_pos
  exact eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_of_one_le
    (by exact_mod_cast one_le_two.trans hq.le) (one_le_two.trans hr2) hf hg

end TauCeti
