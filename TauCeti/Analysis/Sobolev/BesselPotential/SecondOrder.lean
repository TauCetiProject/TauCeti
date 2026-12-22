/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import Mathlib.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Fourier.Laplacian.Symbol
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Conjugation
import TauCeti.Analysis.Sobolev.BesselPotential.Laplacian.Power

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
  `MeasureTheory.Lp.memSobolev_two_iff_memLp_fourier`: the descriptions 4 and 3, for functions with
  values in a complex Hilbert space.
* `MeasureTheory.Lp.memSobolev_iff_ofReal_re_im`: a complex `Lᵖ` function lies in `H^{s,p}` exactly
  when its real and imaginary parts do.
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
  rw [← zero_add (2 : ℝ), memSobolev_add_two_iff_neg_laplacian_add_smul one_pos, one_smul,
    memSobolev_zero_iff]
  simp only [← toTemperedDistributionCLM_apply]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨u - g, ?_⟩, fun ⟨h, hh⟩ ↦ ⟨u - h, ?_⟩⟩
  · rw [map_sub, ← hg]
    abel
  · rw [map_sub, hh]
    abel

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
theorem memSobolev_two_iff_memLp_fourier {u : Lp F 2 (volume : Measure E)} :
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
  have hae := (laplacian_toTemperedDistribution_eq_iff u h).1 huh
  have hc : eLpNorm (𝓕 h : Lp F 2 (volume : Measure E)) 2 volume =
      eLpNorm ((-(4 * Real.pi ^ 2) : ℝ) • fun ξ ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) •
        (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 volume := by
    refine eLpNorm_congr_ae (hae.mono fun ξ hξ ↦ ?_)
    rw [hξ, Pi.smul_apply, ← Complex.coe_smul, smul_smul]
    dsimp only
    rw [laplacianSymbol_apply]
    congr 1
    push_cast
    ring
  rw [← norm_fourier_eq h, Lp.norm_def, hc, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
    _root_.norm_neg, Real.norm_of_nonneg (by positivity)]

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

/-! ### Real and imaginary parts -/

/-- A complex `Lᵖ` function lies in the Bessel-potential space `H^{s,p}` exactly when its real and
imaginary parts, read as complex functions, do. -/
theorem memSobolev_iff_ofReal_re_im {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Lp ℂ p (volume : Measure E)} :
    MemSobolev s p (u : 𝓢'(E, ℂ)) ↔
      MemSobolev s p ((Complex.ofRealCLM.compLp (Complex.reCLM.compLp u) :
        Lp ℂ p (volume : Measure E)) : 𝓢'(E, ℂ)) ∧
      MemSobolev s p ((Complex.ofRealCLM.compLp (Complex.imCLM.compLp u) :
        Lp ℂ p (volume : Measure E)) : 𝓢'(E, ℂ)) := by
  refine ⟨fun hu ↦ ⟨hu.ofReal_compLp _, hu.ofReal_compLp _⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have hu : u = Complex.ofRealCLM.compLp (Complex.reCLM.compLp u) +
      Complex.I • Complex.ofRealCLM.compLp (Complex.imCLM.compLp u) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_add (Complex.ofRealCLM.compLp (Complex.reCLM.compLp u))
        (Complex.I • Complex.ofRealCLM.compLp (Complex.imCLM.compLp u)),
      coeFn_smul Complex.I (Complex.ofRealCLM.compLp (Complex.imCLM.compLp u)),
      Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp u),
      Complex.ofRealCLM.coeFn_compLp (Complex.imCLM.compLp u),
      Complex.reCLM.coeFn_compLp u, Complex.imCLM.coeFn_compLp u] with x e₁ e₂ e₃ e₄ e₅ e₆
    rw [e₁, Pi.add_apply, e₂, Pi.smul_apply, e₃, e₄, e₅, e₆, smul_eq_mul, mul_comm]
    exact (Complex.re_add_im _).symm
  rw [hu, ← toTemperedDistributionCLM_apply, map_add, map_smul, toTemperedDistributionCLM_apply,
    toTemperedDistributionCLM_apply]
  exact h₁.add (h₂.smul Complex.I)

/-- **Weak derivatives of the real and imaginary parts.** For `1 < p < ∞`, a complex `Lᵖ` function
lies in `H^{k,p}` exactly when its real and imaginary parts lie in the weak-derivative Sobolev space
`W^{k,p}`. -/
theorem memSobolev_natCast_iff_exists_wkp_re_im {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (k : ℕ) {u : Lp ℂ p (volume : Measure E)} :
    MemSobolev k p (u : 𝓢'(E, ℂ)) ↔
      (∃ v : Wkp (volume : Measure E) ⊤ p k,
        (Wkp.value k v : E → ℝ) =ᵐ[volume] fun x ↦ (u x).re) ∧
      ∃ w : Wkp (volume : Measure E) ⊤ p k,
        (Wkp.value k w : E → ℝ) =ᵐ[volume] fun x ↦ (u x).im := by
  rw [memSobolev_iff_ofReal_re_im, memSobolev_natCast_iff_exists_wkp_value_eq hp hp_top,
    memSobolev_natCast_iff_exists_wkp_value_eq hp hp_top]
  have hre : (Complex.reCLM.compLp u : Lp ℝ p (volume : Measure E)) =ᵐ[volume]
      fun x ↦ (u x).re := Complex.reCLM.coeFn_compLp u
  have him : (Complex.imCLM.compLp u : Lp ℝ p (volume : Measure E)) =ᵐ[volume]
      fun x ↦ (u x).im := Complex.imCLM.coeFn_compLp u
  exact and_congr
    (exists_congr fun v ↦ ⟨fun h ↦ h.trans hre, fun h ↦ h.trans hre.symm⟩)
    (exists_congr fun v ↦ ⟨fun h ↦ h.trans him, fun h ↦ h.trans him.symm⟩)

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
  tfae_have 1 ↔ 3 := memSobolev_two_iff_memLp_fourier
  tfae_have 1 ↔ 4 := memSobolev_two_iff_exists_laplacian_eq
  tfae_finish

end MeasureTheory.Lp
