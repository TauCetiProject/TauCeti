/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import Mathlib.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Fourier.Laplacian.Symbol
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.RieszDerivative.L2
import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Basic

/-!
# Four descriptions of the Sobolev space `H²`

Let `E` be a finite-dimensional real inner product space and `u` a square-integrable function on
`E`. This file proves that the following are equivalent for complex-valued `u`:

1. `u` lies in the Bessel-potential space `H²`, `TemperedDistribution.MemSobolev 2 2`;
2. the real and imaginary parts of `u` have weak derivatives through order two in `L²`, that is,
   they are values of elements of `TauCeti.Wkp` with `k = 2` and `p = 2`;
3. `(1 + ‖ξ‖²) 𝓕 u` is square integrable;
4. the Laplacian of `u` in the sense of distributions is square integrable.

The equivalence of 1, 3 and 4 holds for functions with values in any complex Hilbert space. The
norms attached to 3 and 4 are comparable with explicit constants: with
`N(u) = ‖(1 + ‖ξ‖²) 𝓕 u‖₂`,

`N(u) ≤ ‖u‖₂ + (4π²)⁻¹ ‖Δu‖₂` and `‖u‖₂ + ‖Δu‖₂ ≤ (1 + 4π²) N(u)`.

The constant `4π²` comes from the normalisation of the Fourier transform, for which `Δ` is
multiplication by `-4π² ‖ξ‖²`.

## Main results

* `MeasureTheory.Lp.memSobolev_two_tfae`: the four descriptions, for complex-valued functions.
* `MeasureTheory.Lp.memSobolev_two_iff_exists_laplacian_eq` and
  `MeasureTheory.Lp.memSobolev_two_iff_memLp_one_add_norm_sq_smul_fourier`: the descriptions 4
  and 3, for functions with values in a complex Hilbert space.
* `MeasureTheory.Lp.norm_laplacian_eq`: `‖Δu‖₂ = 4π² ‖ ‖ξ‖² 𝓕 u ‖₂`.
* `MeasureTheory.Lp.eLpNorm_one_add_norm_sq_smul_fourier_le` and
  `MeasureTheory.Lp.norm_add_norm_laplacian_le`: the comparison of the norms.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Section 7.2.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis,
  Self-Adjointness*, Chapter IX.
-/

public section

noncomputable section

namespace MeasureTheory.Lp

open Filter Laplacian TauCeti TemperedDistribution TopologicalSpace
open scoped ENNReal FourierTransform SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-! ### The Laplacian and the Fourier transform -/

/-- **`H²` is the space of `L²` functions with distributional Laplacian in `L²`.** -/
theorem memSobolev_two_iff_exists_laplacian_eq {u : Lp F 2 (volume : Measure E)} :
    MemSobolev 2 2 (u : 𝓢'(E, F)) ↔
      ∃ h : Lp F 2 (volume : Measure E), Δ (u : 𝓢'(E, F)) = (h : 𝓢'(E, F)) := by
  simp only [← exists_isRieszDerivOf_iff_memSobolev u zero_le_two,
    laplacian_toTemperedDistribution_eq_iff_isRieszDerivOf_neg]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨-g, by rwa [_root_.neg_neg]⟩, fun ⟨h, hh⟩ ↦ ⟨-h, hh⟩⟩

/-- If `h` is the distributional Laplacian of `u`, then `(1 + ‖ξ‖²) 𝓕 u = 𝓕 u - (4π²)⁻¹ 𝓕 h`. -/
private theorem coeFn_fourier_sub_ae_eq {u h : Lp F 2 (volume : Measure E)}
    (huh : Δ (u : 𝓢'(E, F)) = (h : 𝓢'(E, F))) :
    (𝓕 u - ((4 * Real.pi ^ 2)⁻¹ : ℂ) • 𝓕 h : Lp F 2 (volume : Measure E)) =ᵐ[volume] fun ξ ↦
      ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) • (𝓕 u : Lp F 2 (volume : Measure E)) ξ := by
  filter_upwards [(laplacian_toTemperedDistribution_eq_iff u h).1 huh,
    coeFn_sub (𝓕 u : Lp F 2 (volume : Measure E)) (((4 * Real.pi ^ 2)⁻¹ : ℂ) • 𝓕 h),
    coeFn_smul ((4 * Real.pi ^ 2)⁻¹ : ℂ) (𝓕 h : Lp F 2 (volume : Measure E))] with ξ h₁ h₂ h₃
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [h₂, Pi.sub_apply, h₃, Pi.smul_apply, h₁, smul_smul, laplacianSymbol_apply]
  nth_rw 1 [← one_smul ℂ ((𝓕 u : Lp F 2 (volume : Measure E)) ξ)]
  rw [← sub_smul]
  congr 1
  push_cast
  field_simp
  ring

/-- **`H²` on the Fourier side**: `u ∈ L²` lies in `H²` exactly when `(1 + ‖ξ‖²) 𝓕 u` is square
integrable. -/
theorem memSobolev_two_iff_memLp_one_add_norm_sq_smul_fourier {u : Lp F 2 (volume : Measure E)} :
    MemSobolev 2 2 (u : 𝓢'(E, F)) ↔
      MemLp (fun ξ ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) • (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 volume := by
  rw [memSobolev_two_iff_exists_laplacian_eq]
  refine ⟨fun ⟨h, hh⟩ ↦ (Lp.memLp _).ae_eq (coeFn_fourier_sub_ae_eq hh), fun hw ↦ ?_⟩
  refine ⟨𝓕⁻ ((4 * Real.pi ^ 2 : ℂ) • (𝓕 u - hw.toLp _) : Lp F 2 (volume : Measure E)),
    (laplacian_toTemperedDistribution_eq_iff _ _).2 ?_⟩
  rw [FourierTransform.fourier_fourierInv_eq]
  filter_upwards [hw.coeFn_toLp, coeFn_sub (𝓕 u : Lp F 2 (volume : Measure E)) (hw.toLp _),
    coeFn_smul (4 * Real.pi ^ 2 : ℂ) (𝓕 u - hw.toLp _ : Lp F 2 (volume : Measure E))]
    with ξ h₁ h₂ h₃
  rw [h₃, Pi.smul_apply, h₂, Pi.sub_apply, h₁, laplacianSymbol_apply]
  nth_rw 1 [← one_smul ℂ ((𝓕 u : Lp F 2 (volume : Measure E)) ξ)]
  rw [← sub_smul, smul_smul]
  congr 1
  push_cast
  ring

/-! ### Comparison of the norms -/

/-- **The `L²` norm of the Laplacian on the Fourier side**: `‖Δu‖₂ = 4π² ‖ ‖ξ‖² 𝓕 u ‖₂`. -/
theorem norm_laplacian_eq {u h : Lp F 2 (volume : Measure E)}
    (huh : Δ (u : 𝓢'(E, F)) = (h : 𝓢'(E, F))) :
    ‖h‖ = 4 * Real.pi ^ 2 * (eLpNorm (fun ξ ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) •
      (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 volume).toReal := by
  have hw : (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ (2 : ℝ) • (𝓕 u : Lp F 2 (volume : Measure E)) ξ) =
      (4 * Real.pi ^ 2) • fun ξ ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) • (𝓕 u : Lp F 2 (volume : Measure E)) ξ := by
    ext ξ
    rw [Pi.smul_apply, Complex.coe_smul, smul_smul, Real.rpow_two]
    congr 1
    ring
  rw [← _root_.norm_neg h, ← toReal_eNorm,
    ((laplacian_toTemperedDistribution_eq_iff_isRieszDerivOf_neg u h).1 huh).eNorm_eq,
    eHomogeneousSobolevNorm_def, hw, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
    Real.norm_of_nonneg (by positivity)]

/-- **The first norm comparison**: `‖(1 + ‖ξ‖²) 𝓕 u‖₂ ≤ ‖u‖₂ + (4π²)⁻¹ ‖Δu‖₂`. -/
theorem eLpNorm_one_add_norm_sq_smul_fourier_le {u h : Lp F 2 (volume : Measure E)}
    (huh : Δ (u : 𝓢'(E, F)) = (h : 𝓢'(E, F))) :
    (eLpNorm (fun ξ ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) • (𝓕 u : Lp F 2 (volume : Measure E)) ξ)
      2 volume).toReal ≤ ‖u‖ + (4 * Real.pi ^ 2)⁻¹ * ‖h‖ := by
  rw [← eLpNorm_congr_ae (coeFn_fourier_sub_ae_eq huh), ← Lp.norm_def]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_smul, norm_fourier_eq, norm_fourier_eq]
  congr 2
  rw [norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.norm_of_nonneg (by positivity)]

/-- **The second norm comparison**: `‖u‖₂ + ‖Δu‖₂ ≤ (1 + 4π²) ‖(1 + ‖ξ‖²) 𝓕 u‖₂`. -/
theorem norm_add_norm_laplacian_le {u h : Lp F 2 (volume : Measure E)}
    (huh : Δ (u : 𝓢'(E, F)) = (h : 𝓢'(E, F))) :
    ‖u‖ + ‖h‖ ≤ (1 + 4 * Real.pi ^ 2) *
      (eLpNorm (fun ξ ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) • (𝓕 u : Lp F 2 (volume : Measure E)) ξ)
        2 volume).toReal := by
  have hae := coeFn_fourier_sub_ae_eq huh
  rw [← eLpNorm_congr_ae hae, ← Lp.norm_def, add_mul, one_mul, ← norm_fourier_eq u,
    ← norm_fourier_eq h]
  refine add_le_add (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_mul_norm_of_ae_le_mul ?_)
  · filter_upwards [hae] with ξ hξ
    rw [hξ, norm_smul, Complex.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by simp)
  · filter_upwards [hae, (laplacian_toTemperedDistribution_eq_iff u h).1 huh] with ξ hξ hh
    rw [hξ, hh, norm_smul, norm_smul, Complex.norm_real, laplacianSymbol_apply, _root_.norm_neg,
      Real.norm_of_nonneg (by positivity), Complex.norm_of_nonneg (by positivity), ← mul_assoc]
    gcongr
    simp

/-! ### The four descriptions -/

/-- **Four descriptions of `H²`.** For a complex-valued `u ∈ L²(E)` the following are equivalent:
`u` lies in the Bessel-potential space `H²`; the real and imaginary parts of `u` have weak
derivatives through order two in `L²`; `(1 + ‖ξ‖²) 𝓕 u` is square integrable; the distributional
Laplacian of `u` is square integrable. -/
theorem memSobolev_two_tfae (u : Lp ℂ 2 (volume : Measure E)) :
    List.TFAE [
      MemSobolev 2 2 (u : 𝓢'(E, ℂ)),
      (∃ v : Wkp (volume : Measure E) ⊤ 2 2,
        (Wkp.value 2 v : E → ℝ) =ᵐ[volume] fun x ↦ (u x).re) ∧
      ∃ w : Wkp (volume : Measure E) ⊤ 2 2,
        (Wkp.value 2 w : E → ℝ) =ᵐ[volume] fun x ↦ (u x).im,
      MemLp (fun ξ ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) • (𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume,
      ∃ h : Lp ℂ 2 (volume : Measure E), Δ (u : 𝓢'(E, ℂ)) = (h : 𝓢'(E, ℂ))] := by
  tfae_have 1 ↔ 2 := by
    simpa only [Nat.cast_ofNat] using
      memSobolev_natCast_iff_exists_wkp_re_im (by norm_num) ENNReal.ofNat_ne_top 2 (u := u)
  tfae_have 1 ↔ 3 := memSobolev_two_iff_memLp_one_add_norm_sq_smul_fourier
  tfae_have 1 ↔ 4 := memSobolev_two_iff_exists_laplacian_eq
  tfae_finish

end MeasureTheory.Lp
