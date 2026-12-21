/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Integral.MaximalFunction.Nontangential
-- Proof-only: `integrable_one_add_norm` and `integrable_rpow_neg_one_add_norm_sq`.
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
-- Proof-only: `Measure.lintegral_comp_inv_smul`.
import TauCeti.MeasureTheory.Integral.Dilation
-- Proof-only: `Measure.integral_comp_smul`.
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
-- Proof-only: Haar measures on finite-dimensional spaces are invariant under negation.
import Mathlib.MeasureTheory.Measure.Haar.Unique
-- Proof-only: 1D Lebesgue integral of `x⁻¹` on `[1, ∞)`.
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Real Hardy space maximal functions

On a finite-dimensional real normed space `E` of dimension `n` with an additive Haar measure `μ`,
this file defines the maximal functions characterizing the real Hardy space `H¹(ℝⁿ)`:

* the **smooth maximal function**
  `M_φ f x = ⨆ t > 0, ‖(φ_t ⋆ f) x‖ₑ` (`TauCeti.smoothMaximalFunction`),
* the **nontangential smooth maximal function** of aperture `α`
  `M^*_{α, φ} f x = ⨆ t > 0, ⨆ dist y x < α * t, ‖(φ_t ⋆ f) y‖ₑ`
  (`TauCeti.nontangentialSmoothMaximalFunction`),
* the **grand maximal function** of order `N`
  `𝓜_N f x = ⨆ φ ∈ 𝔉_N, M^*_{1, φ} f x` (`TauCeti.grandMaximalFunction`), where
  `𝔉_N = TauCeti.schwartzUnitBall E N` is the unit ball of Schwartz seminorms of order `≤ N`,
* on `EuclideanSpace ℝ (Fin n)`, the **Poisson maximal function** `P^* f`
  (`TauCeti.poissonMaximalFunction`) and its nontangential version
  (`TauCeti.nontangentialPoissonMaximalFunction`).

We establish their basic algebraic API (zero, scalar multiplication, monotonicity), the pointwise
domination `M_φ f ≤ C(φ, N) 𝓜_N f` (`TauCeti.smoothMaximalFunction_le_mul_grandMaximalFunction`),
domination by the Hardy–Littlewood maximal function
(`TauCeti.exists_nontangentialSmoothMaximalFunction_le_mul_maximalFunction`,
`TauCeti.exists_nontangentialPoissonMaximalFunction_le_mul_maximalFunction`), invariance of the
`L¹` norm under `L¹`-normalized dilations `f_s x = s⁻ⁿ f (s⁻¹ • x)`
(`TauCeti.lintegral_smoothMaximalFunction_dilationKernel`,
`TauCeti.lintegral_grandMaximalFunction_dilationKernel`,
`TauCeti.lintegral_poissonMaximalFunction_dilationKernel`), lower semicontinuity under `L¹`
convergence via Fatou's lemma (`TauCeti.lintegral_smoothMaximalFunction_le_liminf`,
`TauCeti.lintegral_grandMaximalFunction_le_liminf`,
`TauCeti.lintegral_poissonMaximalFunction_le_liminf`), and the non-integrability check
`∫⁻ P^*(1_{[0, 1]}) = ∞` on `ℝ` (`TauCeti.lintegral_poissonMaximalFunction_indicator_Icc_eq_top`).

## References

* C. Fefferman and E. M. Stein, *`Hᵖ` spaces of several variables*, Acta Math. 129 (1972),
  137–193.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter III.
-/

public noncomputable section

open MeasureTheory Metric Set Filter Topology Module ContinuousLinearMap
open scoped ENNReal Convolution SchwartzMap

namespace TauCeti

section Dilation

variable {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]

/-- The `L¹`-normalized dilation `φ_t x = t⁻ⁿ φ (t⁻¹ • x)` on a finite-dimensional real normed
space `E` of dimension `n = finrank ℝ E`. -/
def dilationKernel (t : ℝ) (φ : E → 𝕜) (x : E) : 𝕜 :=
  (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • x)

/-- Definition of `dilationKernel`. -/
theorem dilationKernel_def (t : ℝ) (φ : E → 𝕜) (x : E) :
    dilationKernel t φ x = (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • x) := (rfl)

/-- Dilation by `1` leaves a function unchanged. -/
@[simp]
theorem dilationKernel_one (φ : E → 𝕜) : dilationKernel 1 φ = φ := by
  ext x; simp [dilationKernel]

/-- Dilation of the zero function is zero. -/
@[simp]
theorem dilationKernel_zero (t : ℝ) : dilationKernel t (0 : E → 𝕜) = 0 := by
  ext x; simp [dilationKernel]

/-- Dilation commutes with scalar multiplication. -/
theorem dilationKernel_smul {R : Type*} [SMul R 𝕜] [SMulCommClass ℝ R 𝕜]
    (t : ℝ) (c : R) (φ : E → 𝕜) :
    dilationKernel t (c • φ) = c • dilationKernel t φ := by
  ext x; simp [dilationKernel, smul_comm]

/-- Dilation is multiplicative in the scale parameter. -/
theorem dilationKernel_mul (s t : ℝ) (φ : E → 𝕜) :
    dilationKernel s (dilationKernel t φ) = dilationKernel (s * t) φ := by
  ext x
  simp only [dilationKernel, smul_smul, mul_pow, mul_inv, mul_comm t⁻¹]

end Dilation

section ConvolutionDilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Dilation covariance of convolution.** For positive scale `s > 0`,
`(φ_t ⋆ f_s) y = s⁻ⁿ (φ_{t / s} ⋆ f) (s⁻¹ • y)`. -/
theorem convolution_dilationKernel_dilationKernel (φ f : E → ℂ) {t s : ℝ} (hs : 0 < s) (y : E) :
    (dilationKernel t φ ⋆[lsmul ℂ ℂ, μ] dilationKernel s f) y =
      ((s ^ finrank ℝ E)⁻¹ : ℝ) •
        (dilationKernel (t / s) φ ⋆[lsmul ℂ ℂ, μ] f) (s⁻¹ • y) := by
  simp only [convolution_def, lsmul_apply, dilationKernel]
  have h1 : ∀ z : E,
      ((t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) • ((s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • (y - z))) =
      ((s ^ finrank ℝ E)⁻¹ : ℝ) •
        (((t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) • f (s⁻¹ • (y - z))) := fun z => by
    rw [smul_comm]
  simp_rw [h1, integral_smul]
  congr 1
  -- Change variable `z = s • w`, so `dz = sⁿ dw`.
  have hcomp := Measure.integral_comp_smul (μ := μ)
    (fun z : E => ((t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) • f (s⁻¹ • (y - z))) s
  rw [abs_of_pos (by positivity : (0 : ℝ) < (s ^ finrank ℝ E)⁻¹)] at hcomp
  have hmul : ∫ z, ((t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) • f (s⁻¹ • (y - z)) ∂μ =
      (s ^ finrank ℝ E) • ∫ w,
        ((t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • (s • w))) • f (s⁻¹ • (y - s • w)) ∂μ := by
    rw [hcomp, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rw [hmul, ← integral_smul]
  congr 1; ext w
  have hsub : s⁻¹ • (y - s • w) = s⁻¹ • y - w := by
    rw [smul_sub, inv_smul_smul₀ hs.ne']
  have hts : t⁻¹ • (s • w) = (t / s)⁻¹ • w := by
    rw [smul_smul, div_eq_mul_inv, mul_inv, inv_inv, mul_comm]
  have hpow : (s ^ finrank ℝ E : ℝ) * (t ^ finrank ℝ E)⁻¹ = ((t / s) ^ finrank ℝ E)⁻¹ := by
    rw [div_pow, inv_div, div_eq_mul_inv, mul_comm]
  rw [hsub, hts, smul_assoc, smul_smul, hpow, smul_assoc]

end ConvolutionDilation

section SmoothAndGrandDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {μ : Measure E}

/-- The **smooth maximal function** `M_φ f x = ⨆ t > 0, ‖(φ_t ⋆ f) x‖ₑ`. -/
def smoothMaximalFunction (μ : Measure E) (φ : 𝓢(E, ℂ)) (f : E → ℂ) (x : E) : ℝ≥0∞ :=
  ⨆ t : {t : ℝ // 0 < t}, ‖(dilationKernel t.val φ ⋆[lsmul ℂ ℂ, μ] f) x‖ₑ

/-- Definition of `smoothMaximalFunction`. -/
theorem smoothMaximalFunction_def (μ : Measure E) (φ : 𝓢(E, ℂ)) (f : E → ℂ) (x : E) :
    smoothMaximalFunction μ φ f x =
      ⨆ t : {t : ℝ // 0 < t}, ‖(dilationKernel t.val φ ⋆[lsmul ℂ ℂ, μ] f) x‖ₑ := (rfl)

/-- The **nontangential smooth maximal function** of aperture `α`:
`M^*_{α, φ} f x = ⨆ t > 0, ⨆ dist y x < α * t, ‖(φ_t ⋆ f) y‖ₑ`. -/
def nontangentialSmoothMaximalFunction (μ : Measure E) (α : ℝ) (φ : 𝓢(E, ℂ))
    (f : E → ℂ) (x : E) : ℝ≥0∞ :=
  ⨆ (t : {t : ℝ // 0 < t}) (y : {y : E // dist y x < α * t.val}),
    ‖(dilationKernel t.val φ ⋆[lsmul ℂ ℂ, μ] f) y.val‖ₑ

/-- Definition of `nontangentialSmoothMaximalFunction`. -/
theorem nontangentialSmoothMaximalFunction_def (μ : Measure E) (α : ℝ) (φ : 𝓢(E, ℂ))
    (f : E → ℂ) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ f x =
      ⨆ (t : {t : ℝ // 0 < t}) (y : {y : E // dist y x < α * t.val}),
        ‖(dilationKernel t.val φ ⋆[lsmul ℂ ℂ, μ] f) y.val‖ₑ := (rfl)

/-- The unit ball `𝔉_N` of Schwartz functions whose seminorms `SchwartzMap.seminorm ℝ k m` for
`k ≤ N` and `m ≤ N` are all at most `1`. -/
def schwartzUnitBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) :
    Set 𝓢(E, ℂ) :=
  {φ | ∀ k ≤ N, ∀ m ≤ N, SchwartzMap.seminorm ℝ k m φ ≤ 1}

omit [MeasurableSpace E] in
/-- Membership in `schwartzUnitBall`. -/
@[simp]
theorem mem_schwartzUnitBall {N : ℕ} {φ : 𝓢(E, ℂ)} :
    φ ∈ schwartzUnitBall E N ↔ ∀ k ≤ N, ∀ m ≤ N, SchwartzMap.seminorm ℝ k m φ ≤ 1 := Iff.rfl

/-- The **grand maximal function** of order `N`:
`𝓜_N f x = ⨆ φ ∈ 𝔉_N, M^*_{1, φ} f x`. -/
def grandMaximalFunction (μ : Measure E) (N : ℕ) (f : E → ℂ) (x : E) : ℝ≥0∞ :=
  ⨆ φ ∈ schwartzUnitBall E N, nontangentialSmoothMaximalFunction μ 1 φ f x

/-- Definition of `grandMaximalFunction`. -/
theorem grandMaximalFunction_def (μ : Measure E) (N : ℕ) (f : E → ℂ) (x : E) :
    grandMaximalFunction μ N f x =
      ⨆ φ ∈ schwartzUnitBall E N, nontangentialSmoothMaximalFunction μ 1 φ f x := (rfl)

/-- The smooth maximal function of `0` is `0`. -/
@[simp]
theorem smoothMaximalFunction_zero (φ : 𝓢(E, ℂ)) (x : E) :
    smoothMaximalFunction μ φ 0 x = 0 := by
  simp [smoothMaximalFunction]

/-- The nontangential smooth maximal function of `0` is `0`. -/
@[simp]
theorem nontangentialSmoothMaximalFunction_zero (α : ℝ) (φ : 𝓢(E, ℂ)) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ 0 x = 0 := by
  simp [nontangentialSmoothMaximalFunction]

/-- The grand maximal function of `0` is `0`. -/
@[simp]
theorem grandMaximalFunction_zero (N : ℕ) (x : E) :
    grandMaximalFunction μ N 0 x = 0 := by
  simp [grandMaximalFunction]

/-- Positive homogeneity of `smoothMaximalFunction`. -/
@[simp]
theorem smoothMaximalFunction_smul (φ : 𝓢(E, ℂ)) (c : ℂ) (f : E → ℂ) (x : E) :
    smoothMaximalFunction μ φ (c • f) x = ‖c‖ₑ * smoothMaximalFunction μ φ f x := by
  simp only [smoothMaximalFunction, convolution_smul, Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]

/-- Positive homogeneity of `nontangentialSmoothMaximalFunction`. -/
theorem nontangentialSmoothMaximalFunction_smul (α : ℝ) (φ : 𝓢(E, ℂ)) (c : ℂ) (f : E → ℂ)
    (x : E) :
    nontangentialSmoothMaximalFunction μ α φ (c • f) x =
      ‖c‖ₑ * nontangentialSmoothMaximalFunction μ α φ f x := by
  simp only [nontangentialSmoothMaximalFunction, convolution_smul, Pi.smul_apply, eNorm_smul,
    ENNReal.mul_iSup]

/-- Positive homogeneity of `grandMaximalFunction`. -/
@[simp]
theorem grandMaximalFunction_smul (N : ℕ) (c : ℂ) (f : E → ℂ) (x : E) :
    grandMaximalFunction μ N (c • f) x = ‖c‖ₑ * grandMaximalFunction μ N f x := by
  simp only [grandMaximalFunction, nontangentialSmoothMaximalFunction_smul, ENNReal.mul_iSup]

/-- The radial smooth maximal function is bounded by the nontangential smooth maximal function
for every positive aperture `α > 0`. -/
theorem smoothMaximalFunction_le_nontangential {α : ℝ} (hα : 0 < α) (φ : 𝓢(E, ℂ))
    (f : E → ℂ) (x : E) :
    smoothMaximalFunction μ φ f x ≤ nontangentialSmoothMaximalFunction μ α φ f x :=
  iSup_mono fun t => le_iSup_of_le ⟨x, by rw [dist_self]; exact mul_pos hα t.property⟩ le_rfl

/-- Monotonicity of `nontangentialSmoothMaximalFunction` in the aperture `α`. -/
theorem nontangentialSmoothMaximalFunction_mono {α β : ℝ} (hαβ : α ≤ β) (φ : 𝓢(E, ℂ))
    (f : E → ℂ) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ f x ≤ nontangentialSmoothMaximalFunction μ β φ f x :=
  iSup_mono fun t => iSup_le fun y =>
    le_iSup_of_le ⟨y.val, y.property.trans_le (mul_le_mul_of_nonneg_right hαβ t.property.le)⟩ le_rfl

/-- The grand maximal function is antitone in the Schwartz order `N`. -/
theorem grandMaximalFunction_antitone {M N : ℕ} (hMN : M ≤ N) (f : E → ℂ) (x : E) :
    grandMaximalFunction μ N f x ≤ grandMaximalFunction μ M f x :=
  biSup_mono fun _ hφ k hk m hm => hφ k (hk.trans hMN) m (hm.trans hMN)

/-- **Pointwise comparison (2 ⇒ 3) for nontangential maximal functions.** For any Schwartz function
`φ` and order `N`, `M^*_{1, φ} f ≤ C(φ, N) * 𝓜_N f` where `C(φ, N)` is the maximum of
`SchwartzMap.seminorm ℝ k m φ` over `k, m ≤ N`. -/
theorem nontangentialSmoothMaximalFunction_le_mul_grandMaximalFunction (N : ℕ) (φ : 𝓢(E, ℂ))
    (f : E → ℂ) (x : E) :
    nontangentialSmoothMaximalFunction μ 1 φ f x ≤
      ENNReal.ofReal ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).sup'
        (Finset.Nonempty.product ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
          ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩)
        (fun p => SchwartzMap.seminorm ℝ p.1 p.2 φ)) *
        grandMaximalFunction μ N f x := by
  set S : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hSne : S.Nonempty := Finset.Nonempty.product
    ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
  set C : ℝ := S.sup' hSne (fun p => SchwartzMap.seminorm ℝ p.1 p.2 φ)
  have h00_mem : (0, 0) ∈ S := Finset.mem_product.2
    ⟨Finset.mem_range.2 (Nat.succ_pos N), Finset.mem_range.2 (Nat.succ_pos N)⟩
  have hC0 : 0 ≤ C :=
    (apply_nonneg (SchwartzMap.seminorm ℝ 0 0) φ).trans
      (Finset.le_sup' (f := fun p : ℕ × ℕ => SchwartzMap.seminorm ℝ p.1 p.2 φ) h00_mem)
  rcases eq_or_lt_of_le hC0 with hCzero | hCpos
  · -- When `C = 0`, `seminorm 0 0 φ = 0`, so `φ = 0`.
    have hφ0 : (φ : E → ℂ) = 0 := by
      ext z
      have h00 : SchwartzMap.seminorm ℝ 0 0 φ ≤ C :=
        Finset.le_sup' (f := fun p : ℕ × ℕ => SchwartzMap.seminorm ℝ p.1 p.2 φ) h00_mem
      have hle := SchwartzMap.norm_pow_mul_le_seminorm ℝ φ 0 z
      simp only [pow_zero, one_mul] at hle
      exact norm_le_zero_iff.1 (hle.trans (h00.trans_eq hCzero.symm))
    simp [nontangentialSmoothMaximalFunction, hφ0]
  · -- Normalize `ψ = C⁻¹ • φ ∈ schwartzUnitBall E N`.
    set ψ : 𝓢(E, ℂ) := C⁻¹ • φ
    have hψ : ψ ∈ schwartzUnitBall E N := by
      intro k hk m hm
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hCpos.le)]
      have hkm_mem : (k, m) ∈ S := Finset.mem_product.2
        ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hk), Finset.mem_range.2 (Nat.lt_succ_of_le hm)⟩
      have hkm : SchwartzMap.seminorm ℝ k m φ ≤ C :=
        Finset.le_sup' (f := fun p : ℕ × ℕ => SchwartzMap.seminorm ℝ p.1 p.2 φ) hkm_mem
      exact (mul_le_mul_of_nonneg_left hkm (inv_nonneg.2 hCpos.le)).trans_eq
        (inv_mul_cancel₀ hCpos.ne')
    have hφ_eq : (φ : E → ℂ) = (C : ℂ) • (ψ : E → ℂ) := by
      ext z
      simp only [ψ, Pi.smul_apply, smul_eq_mul, smul_apply, Complex.real_smul,
        ← mul_assoc]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hCpos.ne', Complex.ofReal_one, one_mul]
    have hC_eNorm : ‖(C : ℂ)‖ₑ = ENNReal.ofReal C := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hCpos.le]
    have hnt : nontangentialSmoothMaximalFunction μ 1 φ f x =
        ENNReal.ofReal C * nontangentialSmoothMaximalFunction μ 1 ψ f x := by
      simp only [nontangentialSmoothMaximalFunction, hφ_eq, dilationKernel_smul, smul_convolution,
        Pi.smul_apply, eNorm_smul, hC_eNorm, ENNReal.mul_iSup]
    rw [hnt]
    exact mul_le_mul_right (le_biSup (fun χ => nontangentialSmoothMaximalFunction μ 1 χ f x) hψ) _

/-- **Pointwise comparison (2 ⇒ 3) for the radial smooth maximal function.** -/
theorem smoothMaximalFunction_le_mul_grandMaximalFunction (N : ℕ) (φ : 𝓢(E, ℂ))
    (f : E → ℂ) (x : E) :
    smoothMaximalFunction μ φ f x ≤
      ENNReal.ofReal ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).sup'
        (Finset.Nonempty.product ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
          ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩)
        (fun p => SchwartzMap.seminorm ℝ p.1 p.2 φ)) *
        grandMaximalFunction μ N f x :=
  (smoothMaximalFunction_le_nontangential zero_lt_one φ f x).trans
    (nontangentialSmoothMaximalFunction_le_mul_grandMaximalFunction N φ f x)

end SmoothAndGrandDefs

section SmoothAndGrandHaar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Hardy–Littlewood majorization for Schwartz kernels.** Every Schwartz function `φ` has a
finite constant `C` such that `M^*_{α, φ} f ≤ C * M f` for all a.e. strongly measurable `f`. -/
theorem exists_nontangentialSmoothMaximalFunction_le_mul_maximalFunction (α : ℝ) (φ : 𝓢(E, ℂ)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {f : E → ℂ}, AEStronglyMeasurable f μ → ∀ x : E,
      nontangentialSmoothMaximalFunction μ α φ f x ≤ C * maximalFunction μ f x := by
  set n : ℕ := finrank ℝ E
  set A : ℝ := 2 ^ (n + 1) *
    (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ (n + 1) 0 φ)
  have hA0 : 0 ≤ A := by
    have _ := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) φ
    have _ := apply_nonneg (SchwartzMap.seminorm ℝ (n + 1) 0) φ
    positivity
  let ρ : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (A * (1 + r) ^ (-(n + 1 : ℝ)))
  have hρ_anti : AntitoneOn ρ (Ici 0) := by
    intro a ha b _ hab
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hA0)
    exact Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.1 ha]) (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  -- Pointwise majorization `‖φ z‖ₑ ≤ ρ ‖z‖` via the `(0, 0)` and `(n+1, 0)` Schwartz seminorms.
  have hρ_bound : ∀ z : E, ‖φ z‖ₑ ≤ ρ ‖z‖ := fun z => by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1pos : (0 : ℝ) < 1 + ‖z‖ := by positivity
    have hcast : (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [Real.rpow_neg h1pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h1pos _),
      hcast, Real.rpow_natCast]
    have h2 : (1 + ‖z‖) ^ (n + 1) ≤ 2 ^ (n + 1) * (1 + ‖z‖ ^ (n + 1)) := by
      rcases le_total ‖z‖ 1 with hle | hle
      · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖z‖ ≤ 2) _).trans (by
          nlinarith [pow_nonneg (norm_nonneg z) (n + 1), pow_pos (two_pos : (0 : ℝ) < 2) (n + 1)])
      · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖z‖ ≤ 2 * ‖z‖) _).trans (by
          rw [mul_pow]; nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (n + 1)])
    have hs0 : ‖φ z‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
      simpa only [pow_zero, one_mul] using SchwartzMap.norm_pow_mul_le_seminorm ℝ φ 0 z
    have hsn := SchwartzMap.norm_pow_mul_le_seminorm ℝ φ (n + 1) z
    calc ‖φ z‖ * (1 + ‖z‖) ^ (n + 1)
        ≤ ‖φ z‖ * (2 ^ (n + 1) * (1 + ‖z‖ ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = 2 ^ (n + 1) * (‖φ z‖ + ‖z‖ ^ (n + 1) * ‖φ z‖) := by ring
      _ ≤ A := by dsimp only [A]; gcongr
  have hmass : ∫⁻ z, ρ ‖z‖ ∂μ ≠ ∞ := by
    have hint : Integrable (fun z : E => A * (1 + ‖z‖) ^ (-(n + 1 : ℝ))) μ :=
      (integrable_one_add_norm (μ := μ) (r := (n + 1 : ℝ)) (by simp [n])).const_mul A
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z =>
      mul_nonneg hA0 (Real.rpow_nonneg (by positivity) _))).1 hint.hasFiniteIntegral |>.ne
  refine ⟨∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ,
    lintegral_comp_max_sub_zero_ne_top hρ_anti ENNReal.ofReal_ne_top hmass α,
    fun hf x => iSup_eNorm_convolution_dilation_le_of_dist_lt hρ_anti
      (Eventually.of_forall hρ_bound) hf x α⟩

/-- **Dilation covariance of `smoothMaximalFunction`.** -/
theorem smoothMaximalFunction_dilationKernel (φ : 𝓢(E, ℂ)) (f : E → ℂ) {s : ℝ} (hs : 0 < s)
    (x : E) :
    smoothMaximalFunction μ φ (dilationKernel s f) x =
      ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ * smoothMaximalFunction μ φ f (s⁻¹ • x) := by
  simp only [smoothMaximalFunction, ENNReal.mul_iSup]
  refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun u => ?_)
  · rw [convolution_dilationKernel_dilationKernel φ f hs x, eNorm_smul,
      Real.eNorm_of_nonneg (by positivity)]
    exact le_iSup_of_le ⟨t.val / s, div_pos t.property hs⟩ le_rfl
  · refine le_iSup_of_le ⟨u.val * s, mul_pos u.property hs⟩ ?_
    rw [convolution_dilationKernel_dilationKernel φ f hs x, eNorm_smul,
      Real.eNorm_of_nonneg (by positivity), mul_div_cancel_right₀ _ hs.ne']

/-- **Dilation covariance of `nontangentialSmoothMaximalFunction`.** -/
theorem nontangentialSmoothMaximalFunction_dilationKernel (α : ℝ) (φ : 𝓢(E, ℂ)) (f : E → ℂ)
    {s : ℝ} (hs : 0 < s) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ (dilationKernel s f) x =
      ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ *
        nontangentialSmoothMaximalFunction μ α φ f (s⁻¹ • x) := by
  simp only [nontangentialSmoothMaximalFunction, ENNReal.mul_iSup]
  have hdist : ∀ y : E, dist (s⁻¹ • y) (s⁻¹ • x) = s⁻¹ * dist y x := fun y => by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
  refine le_antisymm (iSup₂_le fun t y => ?_) (iSup₂_le fun u z => ?_)
  · rw [convolution_dilationKernel_dilationKernel φ f hs y.val, eNorm_smul,
      Real.eNorm_of_nonneg (by positivity)]
    have hy' : dist (s⁻¹ • y.val) (s⁻¹ • x) < α * (t.val / s) := by
      rw [hdist, ← mul_div_assoc, div_eq_mul_inv, mul_comm (α * t.val)]
      exact mul_lt_mul_of_pos_left y.property (inv_pos.2 hs)
    exact le_iSup₂_of_le ⟨t.val / s, div_pos t.property hs⟩ ⟨s⁻¹ • y.val, hy'⟩ le_rfl
  · have hz' : dist (s • z.val) x < α * (u.val * s) := by
      have h1 : dist z.val (s⁻¹ • x) = s⁻¹ * dist (s • z.val) x := by
        rw [← hdist, inv_smul_smul₀ hs.ne']
      have h2 := mul_lt_mul_of_pos_left (h1 ▸ z.property) hs
      rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at h2
      linarith
    refine le_iSup₂_of_le ⟨u.val * s, mul_pos u.property hs⟩ ⟨s • z.val, hz'⟩ ?_
    rw [convolution_dilationKernel_dilationKernel φ f hs (s • z.val), eNorm_smul,
      Real.eNorm_of_nonneg (by positivity), mul_div_cancel_right₀ _ hs.ne',
      inv_smul_smul₀ hs.ne']

/-- **Dilation covariance of `grandMaximalFunction`.** -/
theorem grandMaximalFunction_dilationKernel (N : ℕ) (f : E → ℂ) {s : ℝ} (hs : 0 < s) (x : E) :
    grandMaximalFunction μ N (dilationKernel s f) x =
      ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ * grandMaximalFunction μ N f (s⁻¹ • x) := by
  simp only [grandMaximalFunction, ENNReal.mul_iSup]
  congr 1; ext φ; congr 1; ext _
  exact nontangentialSmoothMaximalFunction_dilationKernel 1 φ f hs x

/-- **`L¹`-dilation invariance of `smoothMaximalFunction`.** -/
theorem lintegral_smoothMaximalFunction_dilationKernel (φ : 𝓢(E, ℂ)) (f : E → ℂ) {s : ℝ}
    (hs : 0 < s) :
    ∫⁻ x, smoothMaximalFunction μ φ (dilationKernel s f) x ∂μ =
      ∫⁻ x, smoothMaximalFunction μ φ f x ∂μ := by
  simp_rw [smoothMaximalFunction_dilationKernel φ f hs]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.lintegral_comp_inv_smul μ (smoothMaximalFunction μ φ f) hs.ne', ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- **`L¹`-dilation invariance of `grandMaximalFunction`.** -/
theorem lintegral_grandMaximalFunction_dilationKernel (N : ℕ) (f : E → ℂ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, grandMaximalFunction μ N (dilationKernel s f) x ∂μ =
      ∫⁻ x, grandMaximalFunction μ N f x ∂μ := by
  simp_rw [grandMaximalFunction_dilationKernel N f hs]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.lintegral_comp_inv_smul μ (grandMaximalFunction μ N f) hs.ne', ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- Pointwise convergence of convolutions `(k ⋆ f_j) y → (k ⋆ f) y` when `k` is bounded and
`f_j → f` in `L¹(μ)`. -/
private theorem tendsto_eNorm_convolution_of_tendsto_lintegral {k : E → ℂ} {M : ℝ}
    (hk_meas : AEStronglyMeasurable k μ) (hk : ∀ z, ‖k z‖ ≤ M)
    {f : ℕ → E → ℂ} {g : E → ℂ} (hf : ∀ j, Integrable (f j) μ) (hg : Integrable g μ)
    (htend : Tendsto (fun j => ∫⁻ z, ‖f j z - g z‖ₑ ∂μ) atTop (nhds 0)) (y : E) :
    Tendsto (fun j => ‖(k ⋆[lsmul ℂ ℂ, μ] f j) y‖ₑ) atTop (nhds ‖(k ⋆[lsmul ℂ ℂ, μ] g) y‖ₑ) := by
  have hk_enorm : ∀ z, ‖k z‖ₑ ≤ ENNReal.ofReal M := fun z => by
    rw [← eNorm_norm, Real.eNorm_of_nonneg (norm_nonneg _)]; exact ENNReal.ofReal_le_ofReal (hk z)
  have hconv_ex : ∀ h : E → ℂ, Integrable h μ → ConvolutionExistsAt k h y (lsmul ℂ ℂ) μ := by
    intro h hh
    refine ⟨hk_meas.convolution_integrand_snd _ hh.aestronglyMeasurable y, ?_⟩
    have hbound : ∫⁻ z, ‖(lsmul ℂ ℂ (k z)) (h (y - z))‖ₑ ∂μ ≤
        ENNReal.ofReal M * ∫⁻ z, ‖h z‖ₑ ∂μ := by
      calc ∫⁻ z, ‖(lsmul ℂ ℂ (k z)) (h (y - z))‖ₑ ∂μ
          = ∫⁻ z, ‖k z‖ₑ * ‖h (y - z)‖ₑ ∂μ := by simp
        _ ≤ ∫⁻ z, ENNReal.ofReal M * ‖h (y - z)‖ₑ ∂μ :=
            lintegral_mono fun z => mul_le_mul_left (hk_enorm z) _
        _ = ENNReal.ofReal M * ∫⁻ z, ‖h (y - z)‖ₑ ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal M * ∫⁻ z, ‖h z‖ₑ ∂μ := by
            rw [lintegral_sub_left_eq_self (fun z => ‖h z‖ₑ) y]
    exact lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh.2)
  -- Bound `‖(k ⋆ f j) y - (k ⋆ g) y‖ₑ ≤ M * ∫⁻ ‖f j - g‖ₑ → 0`.
  have hdiff : Tendsto (fun j => ‖(k ⋆[lsmul ℂ ℂ, μ] f j) y - (k ⋆[lsmul ℂ ℂ, μ] g) y‖ₑ)
      atTop (nhds 0) := by
    have hmul : Tendsto (fun j => ENNReal.ofReal M * ∫⁻ z, ‖f j z - g z‖ₑ ∂μ) atTop (nhds 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) htend
        (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun _ => zero_le) fun j => ?_
    rw [convolution_def, convolution_def, ← integral_sub (hconv_ex (f j) (hf j)) (hconv_ex g hg)]
    calc ‖∫ z, ((lsmul ℂ ℂ (k z)) (f j (y - z)) - (lsmul ℂ ℂ (k z)) (g (y - z))) ∂μ‖ₑ
        ≤ ∫⁻ z, ‖(lsmul ℂ ℂ (k z)) (f j (y - z)) - (lsmul ℂ ℂ (k z)) (g (y - z))‖ₑ ∂μ :=
          eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ z, ‖k z‖ₑ * ‖f j (y - z) - g (y - z)‖ₑ ∂μ := by simp [← mul_sub]
      _ ≤ ∫⁻ z, ENNReal.ofReal M * ‖f j (y - z) - g (y - z)‖ₑ ∂μ :=
          lintegral_mono fun z => mul_le_mul_left (hk_enorm z) _
      _ = ENNReal.ofReal M * ∫⁻ z, ‖f j (y - z) - g (y - z)‖ₑ ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal M * ∫⁻ z, ‖f j z - g z‖ₑ ∂μ := by
          rw [lintegral_sub_left_eq_self (fun z => ‖f j z - g z‖ₑ) y]
  have hnorm_tend : Tendsto (fun j => (k ⋆[lsmul ℂ ℂ, μ] f j) y) atTop
      (nhds ((k ⋆[lsmul ℂ ℂ, μ] g) y)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev := (ENNReal.tendsto_nhds_zero.1 hdiff) (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.2 (half_pos hε))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨J, hJ⟩ := hev
    refine ⟨J, fun j hj => ?_⟩
    rw [dist_eq_norm]
    have hle := hJ j hj
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (half_pos hε).le] at hle
    linarith
  exact (continuous_eNorm.tendsto _).comp hnorm_tend

/-- **Pointwise lower semicontinuity of `smoothMaximalFunction`** under `L¹` convergence. -/
theorem smoothMaximalFunction_le_liminf (φ : 𝓢(E, ℂ)) {f : ℕ → E → ℂ} {g : E → ℂ}
    (hf : ∀ j, Integrable (f j) μ) (hg : Integrable g μ)
    (htend : Tendsto (fun j => ∫⁻ z, ‖f j z - g z‖ₑ ∂μ) atTop (nhds 0)) (x : E) :
    smoothMaximalFunction μ φ g x ≤ liminf (fun j => smoothMaximalFunction μ φ (f j) x) atTop := by
  refine iSup_le fun t => ?_
  have htpos := t.property
  have hk_meas : AEStronglyMeasurable (dilationKernel t.val (φ : E → ℂ)) μ :=
    ((φ.continuous.comp (continuous_const_smul t.val⁻¹)).const_smul _).aestronglyMeasurable
  have hk_bd : ∀ z, ‖dilationKernel t.val (φ : E → ℂ) z‖ ≤
      (t.val ^ finrank ℝ E)⁻¹ * SchwartzMap.seminorm ℝ 0 0 φ := fun z => by
    simp only [dilationKernel, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg htpos.le _))]
    have h0 := SchwartzMap.norm_pow_mul_le_seminorm ℝ φ 0 (t.val⁻¹ • z)
    simp only [pow_zero, one_mul] at h0
    exact mul_le_mul_of_nonneg_left h0 (by positivity)
  have ht := tendsto_eNorm_convolution_of_tendsto_lintegral hk_meas hk_bd hf hg htend x
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun j => le_iSup_of_le t le_rfl)

/-- **Pointwise lower semicontinuity of `nontangentialSmoothMaximalFunction`** under `L¹`
convergence. -/
theorem nontangentialSmoothMaximalFunction_le_liminf (α : ℝ) (φ : 𝓢(E, ℂ)) {f : ℕ → E → ℂ}
    {g : E → ℂ} (hf : ∀ j, Integrable (f j) μ) (hg : Integrable g μ)
    (htend : Tendsto (fun j => ∫⁻ z, ‖f j z - g z‖ₑ ∂μ) atTop (nhds 0)) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ g x ≤
      liminf (fun j => nontangentialSmoothMaximalFunction μ α φ (f j) x) atTop := by
  refine iSup₂_le fun t y => ?_
  have htpos := t.property
  have hk_meas : AEStronglyMeasurable (dilationKernel t.val (φ : E → ℂ)) μ :=
    ((φ.continuous.comp (continuous_const_smul t.val⁻¹)).const_smul _).aestronglyMeasurable
  have hk_bd : ∀ z, ‖dilationKernel t.val (φ : E → ℂ) z‖ ≤
      (t.val ^ finrank ℝ E)⁻¹ * SchwartzMap.seminorm ℝ 0 0 φ := fun z => by
    simp only [dilationKernel, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg htpos.le _))]
    have h0 := SchwartzMap.norm_pow_mul_le_seminorm ℝ φ 0 (t.val⁻¹ • z)
    simp only [pow_zero, one_mul] at h0
    exact mul_le_mul_of_nonneg_left h0 (by positivity)
  have ht := tendsto_eNorm_convolution_of_tendsto_lintegral hk_meas hk_bd hf hg htend y.val
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun j => le_iSup₂_of_le t y le_rfl)

/-- **Pointwise lower semicontinuity of `grandMaximalFunction`** under `L¹` convergence. -/
theorem grandMaximalFunction_le_liminf (N : ℕ) {f : ℕ → E → ℂ} {g : E → ℂ}
    (hf : ∀ j, Integrable (f j) μ) (hg : Integrable g μ)
    (htend : Tendsto (fun j => ∫⁻ z, ‖f j z - g z‖ₑ ∂μ) atTop (nhds 0)) (x : E) :
    grandMaximalFunction μ N g x ≤ liminf (fun j => grandMaximalFunction μ N (f j) x) atTop :=
  iSup₂_le fun φ hφ =>
    (nontangentialSmoothMaximalFunction_le_liminf 1 φ hf hg htend x).trans
      (liminf_le_liminf (Eventually.of_forall fun j =>
        le_biSup (fun ψ => nontangentialSmoothMaximalFunction μ 1 ψ (f j) x) hφ))

/-- **`L¹` lower semicontinuity of `smoothMaximalFunction`** via Fatou's lemma (§3.3). -/
theorem lintegral_smoothMaximalFunction_le_liminf (φ : 𝓢(E, ℂ)) {f : ℕ → E → ℂ} {g : E → ℂ}
    (hf : ∀ j, Integrable (f j) μ) (hg : Integrable g μ)
    (hmeas : ∀ j, AEMeasurable (smoothMaximalFunction μ φ (f j)) μ)
    (htend : Tendsto (fun j => ∫⁻ z, ‖f j z - g z‖ₑ ∂μ) atTop (nhds 0)) :
    ∫⁻ x, smoothMaximalFunction μ φ g x ∂μ ≤
      liminf (fun j => ∫⁻ x, smoothMaximalFunction μ φ (f j) x ∂μ) atTop :=
  (lintegral_mono fun x => smoothMaximalFunction_le_liminf φ hf hg htend x).trans
    (lintegral_liminf_le' hmeas)

/-- **`L¹` lower semicontinuity of `grandMaximalFunction`** via Fatou's lemma (§3.3). -/
theorem lintegral_grandMaximalFunction_le_liminf (N : ℕ) {f : ℕ → E → ℂ} {g : E → ℂ}
    (hf : ∀ j, Integrable (f j) μ) (hg : Integrable g μ)
    (hmeas : ∀ j, AEMeasurable (grandMaximalFunction μ N (f j)) μ)
    (htend : Tendsto (fun j => ∫⁻ z, ‖f j z - g z‖ₑ ∂μ) atTop (nhds 0)) :
    ∫⁻ x, grandMaximalFunction μ N g x ∂μ ≤
      liminf (fun j => ∫⁻ x, grandMaximalFunction μ N (f j) x ∂μ) atTop :=
  (lintegral_mono fun x => grandMaximalFunction_le_liminf N hf hg htend x).trans
    (lintegral_liminf_le' hmeas)

end SmoothAndGrandHaar

section Poisson

variable {n : ℕ}

/-- The Euclidean Poisson kernel `P(x) = c_n (1 + ‖x‖²)^{-(n+1)/2}` on `EuclideanSpace ℝ (Fin n)`,
where `c_n = 2 / ((n + 1) ω_{n+1})`. -/
def euclideanPoissonKernel (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((2 * ((n + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))⁻¹ *
    (1 + ‖x‖ ^ 2) ^ (-((n + 1 : ℝ) / 2)) : ℝ) : ℂ)

/-- Definition of `euclideanPoissonKernel`. -/
theorem euclideanPoissonKernel_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanPoissonKernel n x =
      ((2 * ((n + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))⁻¹ *
        (1 + ‖x‖ ^ 2) ^ (-((n + 1 : ℝ) / 2)) : ℝ) : ℂ) := (rfl)

/-- The **Poisson maximal function** `P^* f x = ⨆ t > 0, ‖(P_t ⋆ f) x‖ₑ` on
`EuclideanSpace ℝ (Fin n)`. -/
def poissonMaximalFunction (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ⨆ t : {t : ℝ // 0 < t},
    ‖(dilationKernel t.val (euclideanPoissonKernel n) ⋆[lsmul ℂ ℂ, volume] f) x‖ₑ

/-- Definition of `poissonMaximalFunction`. -/
theorem poissonMaximalFunction_def (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    poissonMaximalFunction f x =
      ⨆ t : {t : ℝ // 0 < t},
        ‖(dilationKernel t.val (euclideanPoissonKernel n) ⋆[lsmul ℂ ℂ, volume] f) x‖ₑ := (rfl)

/-- The **nontangential Poisson maximal function** of aperture `α` on
`EuclideanSpace ℝ (Fin n)`. -/
def nontangentialPoissonMaximalFunction (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ⨆ (t : {t : ℝ // 0 < t}) (y : {y : EuclideanSpace ℝ (Fin n) // dist y x < α * t.val}),
    ‖(dilationKernel t.val (euclideanPoissonKernel n) ⋆[lsmul ℂ ℂ, volume] f) y.val‖ₑ

/-- Definition of `nontangentialPoissonMaximalFunction`. -/
theorem nontangentialPoissonMaximalFunction_def (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    nontangentialPoissonMaximalFunction α f x =
      ⨆ (t : {t : ℝ // 0 < t}) (y : {y : EuclideanSpace ℝ (Fin n) // dist y x < α * t.val}),
        ‖(dilationKernel t.val (euclideanPoissonKernel n) ⋆[lsmul ℂ ℂ, volume] f) y.val‖ₑ := (rfl)

/-- The Poisson maximal function of `0` is `0`. -/
@[simp]
theorem poissonMaximalFunction_zero (x : EuclideanSpace ℝ (Fin n)) :
    poissonMaximalFunction (0 : EuclideanSpace ℝ (Fin n) → ℂ) x = 0 := by
  simp [poissonMaximalFunction]

/-- The nontangential Poisson maximal function of `0` is `0`. -/
@[simp]
theorem nontangentialPoissonMaximalFunction_zero (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nontangentialPoissonMaximalFunction α (0 : EuclideanSpace ℝ (Fin n) → ℂ) x = 0 := by
  simp [nontangentialPoissonMaximalFunction]

/-- Positive homogeneity of `poissonMaximalFunction`. -/
@[simp]
theorem poissonMaximalFunction_smul (c : ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    poissonMaximalFunction (c • f) x = ‖c‖ₑ * poissonMaximalFunction f x := by
  simp only [poissonMaximalFunction, convolution_smul, Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]

/-- Positive homogeneity of `nontangentialPoissonMaximalFunction`. -/
theorem nontangentialPoissonMaximalFunction_smul (α : ℝ) (c : ℂ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    nontangentialPoissonMaximalFunction α (c • f) x =
      ‖c‖ₑ * nontangentialPoissonMaximalFunction α f x := by
  simp only [nontangentialPoissonMaximalFunction, convolution_smul, Pi.smul_apply, eNorm_smul,
    ENNReal.mul_iSup]

/-- The radial Poisson maximal function is bounded by the nontangential Poisson maximal function
for every positive aperture `α > 0`. -/
theorem poissonMaximalFunction_le_nontangential {α : ℝ} (hα : 0 < α)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    poissonMaximalFunction f x ≤ nontangentialPoissonMaximalFunction α f x :=
  iSup_mono fun t => le_iSup_of_le ⟨x, by rw [dist_self]; exact mul_pos hα t.property⟩ le_rfl

/-- **Hardy–Littlewood majorization for the nontangential Poisson maximal function.** -/
theorem exists_nontangentialPoissonMaximalFunction_le_mul_maximalFunction (n : ℕ) (α : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {f : EuclideanSpace ℝ (Fin n) → ℂ},
      AEStronglyMeasurable f volume → ∀ x : EuclideanSpace ℝ (Fin n),
        nontangentialPoissonMaximalFunction α f x ≤ C * maximalFunction volume f x := by
  set c : ℝ := 2 * ((n + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))⁻¹
  have hc0 : 0 ≤ c := by positivity
  let ρ : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (c * (1 + r ^ 2) ^ (-((n + 1 : ℝ) / 2)))
  have hρ_anti : AntitoneOn ρ (Ici 0) := by
    intro a ha b _ hab
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc0)
    have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (Set.mem_Ici.1 ha) hab 2
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hρ_bound : ∀ z : EuclideanSpace ℝ (Fin n), ‖euclideanPoissonKernel n z‖ₑ ≤ ρ ‖z‖ := by
    intro z
    rw [euclideanPoissonKernel_def, ← eNorm_norm, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hc0 (Real.rpow_nonneg (by positivity) _)),
      Real.eNorm_of_nonneg (mul_nonneg hc0 (Real.rpow_nonneg (by positivity) _))]
  have hmass : ∫⁻ z : EuclideanSpace ℝ (Fin n), ρ ‖z‖ ∂volume ≠ ∞ := by
    have hfin : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < (n + 1 : ℝ) := by
      rw [finrank_euclideanSpace_fin]; linarith
    have hint : Integrable
        (fun z : EuclideanSpace ℝ (Fin n) => c * (1 + ‖z‖ ^ 2) ^ (-((n + 1 : ℝ) / 2))) volume := by
      have hraw := (integrable_rpow_neg_one_add_norm_sq (μ := volume)
        (r := (n + 1 : ℝ)) hfin).const_mul c
      simpa only [neg_div] using hraw
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z =>
      mul_nonneg hc0 (Real.rpow_nonneg (by positivity) _))).1 hint.hasFiniteIntegral |>.ne
  refine ⟨∫⁻ z : EuclideanSpace ℝ (Fin n), ρ (max (‖z‖ - α) 0) ∂volume,
    lintegral_comp_max_sub_zero_ne_top hρ_anti ENNReal.ofReal_ne_top hmass α,
    fun hf x => iSup_eNorm_convolution_dilation_le_of_dist_lt hρ_anti
      (Eventually.of_forall hρ_bound) hf x α⟩

/-- **Dilation covariance of `poissonMaximalFunction`.** -/
theorem poissonMaximalFunction_dilationKernel (f : EuclideanSpace ℝ (Fin n) → ℂ) {s : ℝ}
    (hs : 0 < s) (x : EuclideanSpace ℝ (Fin n)) :
    poissonMaximalFunction (dilationKernel s f) x =
      ENNReal.ofReal (s ^ n)⁻¹ * poissonMaximalFunction f (s⁻¹ • x) := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  simp only [poissonMaximalFunction, ENNReal.mul_iSup]
  refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun u => ?_)
  · rw [convolution_dilationKernel_dilationKernel (euclideanPoissonKernel n) f hs x, hfin,
      eNorm_smul, Real.eNorm_of_nonneg (by positivity)]
    exact le_iSup_of_le ⟨t.val / s, div_pos t.property hs⟩ le_rfl
  · refine le_iSup_of_le ⟨u.val * s, mul_pos u.property hs⟩ ?_
    rw [convolution_dilationKernel_dilationKernel (euclideanPoissonKernel n) f hs x, hfin,
      eNorm_smul, Real.eNorm_of_nonneg (by positivity), mul_div_cancel_right₀ _ hs.ne']

/-- **`L¹`-dilation invariance of `poissonMaximalFunction`.** -/
theorem lintegral_poissonMaximalFunction_dilationKernel (f : EuclideanSpace ℝ (Fin n) → ℂ)
    {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, poissonMaximalFunction (dilationKernel s f) x ∂volume =
      ∫⁻ x, poissonMaximalFunction f x ∂volume := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  simp_rw [poissonMaximalFunction_dilationKernel f hs]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.lintegral_comp_inv_smul volume (poissonMaximalFunction f) hs.ne', hfin, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- **Pointwise lower semicontinuity of `poissonMaximalFunction`** under `L¹` convergence. -/
theorem poissonMaximalFunction_le_liminf {f : ℕ → EuclideanSpace ℝ (Fin n) → ℂ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ∀ j, Integrable (f j) volume)
    (hg : Integrable g volume)
    (htend : Tendsto (fun j => ∫⁻ z, ‖f j z - g z‖ₑ ∂volume) atTop (nhds 0))
    (x : EuclideanSpace ℝ (Fin n)) :
    poissonMaximalFunction g x ≤ liminf (fun j => poissonMaximalFunction (f j) x) atTop := by
  set c : ℝ := 2 * ((n + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))⁻¹
  have hc0 : 0 ≤ c := by positivity
  refine iSup_le fun t => ?_
  have htpos := t.property
  have hPcont : Continuous (euclideanPoissonKernel n) :=
    Complex.continuous_ofReal.comp <| continuous_const.mul <|
      (continuous_const.add (continuous_norm.pow 2)).rpow_const fun z =>
        Or.inl (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'
  have hk_meas : AEStronglyMeasurable (dilationKernel t.val (euclideanPoissonKernel n)) volume :=
    ((hPcont.comp (continuous_const_smul t.val⁻¹)).const_smul _).aestronglyMeasurable
  have hk_bd : ∀ z, ‖dilationKernel t.val (euclideanPoissonKernel n) z‖ ≤
      (t.val ^ finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹ * c := fun z => by
    rw [dilationKernel, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg htpos.le _)),
      euclideanPoissonKernel_def, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hc0 (Real.rpow_nonneg (by positivity) _))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (pow_nonneg htpos.le _))
    have hle1 : (1 + ‖t.val⁻¹ • z‖ ^ 2) ^ (-((n + 1 : ℝ) / 2)) ≤ 1 := by
      calc (1 + ‖t.val⁻¹ • z‖ ^ 2) ^ (-((n + 1 : ℝ) / 2))
          ≤ (1 : ℝ) ^ (-((n + 1 : ℝ) / 2)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg ‖t.val⁻¹ • z‖])
              (by linarith [Nat.cast_nonneg (α := ℝ) n])
        _ = 1 := Real.one_rpow _
    exact mul_le_of_le_one_right hc0 hle1
  have ht := tendsto_eNorm_convolution_of_tendsto_lintegral hk_meas hk_bd hf hg htend x
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun j => le_iSup_of_le t le_rfl)

/-- **`L¹` lower semicontinuity of `poissonMaximalFunction`** via Fatou's lemma (§3.3). -/
theorem lintegral_poissonMaximalFunction_le_liminf {f : ℕ → EuclideanSpace ℝ (Fin n) → ℂ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ∀ j, Integrable (f j) volume)
    (hg : Integrable g volume)
    (hmeas : ∀ j, AEMeasurable (poissonMaximalFunction (f j)) volume)
    (htend : Tendsto (fun j => ∫⁻ z, ‖f j z - g z‖ₑ ∂volume) atTop (nhds 0)) :
    ∫⁻ x, poissonMaximalFunction g x ∂volume ≤
      liminf (fun j => ∫⁻ x, poissonMaximalFunction (f j) x ∂volume) atTop :=
  (lintegral_mono fun x => poissonMaximalFunction_le_liminf hf hg htend x).trans
    (lintegral_liminf_le' hmeas)

/-- Divergence of `∫⁻_{t ≥ 1} (a * t⁻¹) dt` for `a > 0`. -/
private theorem lintegral_Ici_one_mul_inv_eq_top {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Ici (1 : ℝ), ENNReal.ofReal (a * t⁻¹) ∂volume = ∞ := by
  by_contra hne
  have hfin : ∀ N : ℕ, 1 ≤ N → ENNReal.ofReal (a * Real.log N) ≤
      ∫⁻ t in Ici (1 : ℝ), ENNReal.ofReal (a * t⁻¹) ∂volume := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hint : IntervalIntegrable (fun t : ℝ => a * t⁻¹) volume 1 N :=
      (continuousOn_const.mul (continuousOn_id.inv₀ fun t ht => by
        rw [uIcc_of_le hN1] at ht; simp only [id_eq]; linarith [ht.1])).intervalIntegrable
    have hval : ∫ t in (1 : ℝ)..N, a * t⁻¹ = a * Real.log N := by
      rw [intervalIntegral.integral_const_mul,
        integral_inv_of_pos zero_lt_one (lt_of_lt_of_le zero_lt_one hN1), div_one]
    rw [← hval, intervalIntegral.integral_of_le hN1,
      ofReal_integral_eq_lintegral_ofReal hint.1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
          mul_nonneg ha.le (inv_nonneg.2 (by linarith [ht.1])))]
    exact lintegral_mono_set fun _ ht => ht.1.le
  set M : ℝ := (∫⁻ t in Ici (1 : ℝ), ENNReal.ofReal (a * t⁻¹) ∂volume).toReal
  have hM : ∫⁻ t in Ici (1 : ℝ), ENNReal.ofReal (a * t⁻¹) ∂volume = ENNReal.ofReal M :=
    (ENNReal.ofReal_toReal hne).symm
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (M / a) + 1)
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < N := lt_trans (by linarith [Real.exp_pos (M / a)]) hN
    exact_mod_cast this.le
  have hle := hfin N hN1
  rw [hM, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle
  have hlog : M / a < Real.log N := by
    rw [Real.lt_log_iff_exp_lt (by exact_mod_cast Nat.pos_of_ne_zero (by omega))]
    linarith
  have : M < a * Real.log N := by
    have h1 := mul_lt_mul_of_pos_left hlog ha
    rwa [mul_div_cancel₀ _ ha.ne'] at h1
  linarith

/-- Volume and compactness of the shifted unit interval `{z | (x - z) 0 ∈ [0, 1]}` in `ℝ¹`. -/
private theorem volume_and_isCompact_shifted_Icc (x : EuclideanSpace ℝ (Fin 1)) :
    volume.real {z : EuclideanSpace ℝ (Fin 1) | (x - z) 0 ∈ Icc (0 : ℝ) 1} = 1 ∧
      IsCompact {z : EuclideanSpace ℝ (Fin 1) | (x - z) 0 ∈ Icc (0 : ℝ) 1} := by
  set S : Set (EuclideanSpace ℝ (Fin 1)) := {z | (x - z) 0 ∈ Icc (0 : ℝ) 1}
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have hmp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
  refine ⟨?_, ?_⟩
  · have heq : S = e.symm ⁻¹' Icc (x 0 - 1) (x 0) := by
      ext z
      simp only [S, mem_preimage, mem_ofPred_eq, mem_Icc, e, MeasurableEquiv.trans_symm,
        MeasurableEquiv.trans_apply, MeasurableEquiv.symm_symm, MeasurableEquiv.funUnique_apply,
        MeasurableEquiv.toLp_symm_apply, PiLp.sub_apply, Fin.default_eq_zero]
      exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩
    rw [Measure.real, heq, hmp.symm.measure_preimage_emb e.symm.measurableEmbedding,
      Real.volume_Icc]
    simp
  · have heq : S = (fun t : ℝ => WithLp.toLp 2 (fun _ : Fin 1 => t)) '' Icc (x 0 - 1) (x 0) := by
      ext z
      simp only [S, mem_image, mem_ofPred_eq, mem_Icc, PiLp.sub_apply]
      constructor
      · intro hz
        refine ⟨z 0, ⟨by linarith, by linarith⟩, ?_⟩
        ext i; fin_cases i; rfl
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        exact ⟨by linarith, by linarith⟩
    rw [heq]
    exact isCompact_Icc.image
      ((PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp (continuous_pi fun _ => continuous_id))

/-- Pointwise `1 / x` lower bound for `P^*(1_{[0, 1]})` on `x ≥ 1`. -/
private theorem poissonMaximalFunction_indicator_Icc_ge {x : EuclideanSpace ℝ (Fin 1)}
    (hx : 1 ≤ x 0) :
    ENNReal.ofReal ((2 * ((1 + 1 : ℝ) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹) / 2 * (x 0)⁻¹) ≤
      poissonMaximalFunction
        (Set.indicator {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc (0 : ℝ) 1}
          (fun _ => (1 : ℂ))) x := by
  set f : EuclideanSpace ℝ (Fin 1) → ℂ :=
    Set.indicator {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc (0 : ℝ) 1} (fun _ => (1 : ℂ))
  set c : ℝ := 2 * ((1 + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹
  have hc0 : 0 ≤ c := by positivity
  have hxpos : 0 < x 0 := lt_of_lt_of_le zero_lt_one hx
  refine le_trans ?_ (le_iSup_of_le ⟨x 0, hxpos⟩ le_rfl)
  rw [convolution_def]
  -- Evaluate the convolution at scale `t = x 0` on `S = {z | (x - z) 0 ∈ [0, 1]}`.
  set S : Set (EuclideanSpace ℝ (Fin 1)) := {z | (x - z) 0 ∈ Icc (0 : ℝ) 1}
  obtain ⟨hvolS, hScomp⟩ := volume_and_isCompact_shifted_Icc x
  have hre : c / 2 * (x 0)⁻¹ ≤
      (∫ z : EuclideanSpace ℝ (Fin 1),
        (lsmul ℂ ℂ (dilationKernel (x 0) (euclideanPoissonKernel 1) z))
          (f (x - z)) ∂volume).re := by
    have hint_eq : ∀ z : EuclideanSpace ℝ (Fin 1),
        (lsmul ℂ ℂ (dilationKernel (x 0) (euclideanPoissonKernel 1) z)) (f (x - z)) =
          ((S.indicator (fun z => (x 0)⁻¹ *
            (c * (1 + ‖(x 0)⁻¹ • z‖ ^ 2) ^ (-((1 + 1 : ℝ) / 2)))) z : ℝ) : ℂ) := fun z => by
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz]; dsimp only [f]; rw [Set.indicator_of_mem (hz : x - z ∈ _)]
        simp [dilationKernel, euclideanPoissonKernel_def, c, Complex.real_smul, Real.rpow_neg_one]
      · rw [Set.indicator_of_notMem hz]; dsimp only [f]
        rw [Set.indicator_of_notMem (hz : x - z ∉ _), map_zero, Complex.ofReal_zero]
    simp_rw [hint_eq]
    rw [integral_complex_ofReal, Complex.ofReal_re, integral_indicator hScomp.measurableSet]
    have hpt : ∀ z ∈ S, c / 2 * (x 0)⁻¹ ≤
        (x 0)⁻¹ * (c * (1 + ‖(x 0)⁻¹ • z‖ ^ 2) ^ (-((1 + 1 : ℝ) / 2))) := fun z hz => by
      have hxz : 0 ≤ x 0 - z 0 ∧ x 0 - z 0 ≤ 1 := hz
      have hnorm : ‖(x 0)⁻¹ • z‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxpos.le), EuclideanSpace.norm_eq,
          Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs, inv_mul_le_iff₀ hxpos,
          mul_one, abs_le]
        exact ⟨by linarith, by linarith⟩
      have hpow : (2 : ℝ)⁻¹ ≤ (1 + ‖(x 0)⁻¹ • z‖ ^ 2) ^ (-((1 + 1 : ℝ) / 2)) := by
        rw [(by norm_num : -((1 + 1 : ℝ) / 2) = -1), Real.rpow_neg_one]
        exact inv_anti₀ (by positivity) (by nlinarith [norm_nonneg ((x 0)⁻¹ • z)])
      nlinarith [inv_pos.2 hxpos, mul_le_mul_of_nonneg_left hpow hc0]
    have hint_S : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 1) =>
          (x 0)⁻¹ * (c * (1 + ‖(x 0)⁻¹ • z‖ ^ 2) ^ (-((1 + 1 : ℝ) / 2)))) S volume :=
      (continuous_const.mul <| continuous_const.mul <|
        (continuous_const.add ((continuous_const_smul (x 0)⁻¹).norm.pow 2)).rpow_const
          fun z => Or.inl (by positivity : (0 : ℝ) < 1 + ‖(x 0)⁻¹ • z‖ ^ 2).ne').continuousOn
        |>.integrableOn_compact hScomp
    calc c / 2 * (x 0)⁻¹ = volume.real S * (c / 2 * (x 0)⁻¹) := by rw [hvolS, one_mul]
      _ = ∫ _ in S, (c / 2 * (x 0)⁻¹) ∂volume := (setIntegral_const _).symm
      _ ≤ ∫ z in S, (x 0)⁻¹ * (c * (1 + ‖(x 0)⁻¹ • z‖ ^ 2) ^ (-((1 + 1 : ℝ) / 2))) ∂volume :=
          setIntegral_mono_on (integrableOn_const (hs := hScomp.measure_lt_top.ne)) hint_S
            hScomp.measurableSet hpt
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hre.trans (Complex.re_le_norm _))

/-- **Non-integrability check (§3.1):** On `ℝ = EuclideanSpace ℝ (Fin 1)`, the indicator
`f = 1_{[0, 1]}` has `P^* f ∉ L¹`, because for `x 0 ≥ 1` we have
`P_{x 0} ⋆ f (x) ≥ c / (2 * x 0)`, whose integral over `[1, ∞)` diverges. -/
theorem lintegral_poissonMaximalFunction_indicator_Icc_eq_top :
    ∫⁻ x : EuclideanSpace ℝ (Fin 1),
      poissonMaximalFunction (Set.indicator {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc (0 : ℝ) 1}
        (fun _ => (1 : ℂ))) x ∂volume = ∞ := by
  set c : ℝ := 2 * ((1 + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹
  have hc_pos : 0 < c := by
    have hvol : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne'
        isBounded_ball.measure_lt_top.ne
    positivity
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have hmp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hge : ∫⁻ t in Ici (1 : ℝ), ENNReal.ofReal (c / 2 * t⁻¹) ∂volume ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin 1),
        poissonMaximalFunction (Set.indicator {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc (0 : ℝ) 1}
          (fun _ => (1 : ℂ))) x ∂volume := by
    calc ∫⁻ t in Ici (1 : ℝ), ENNReal.ofReal (c / 2 * t⁻¹) ∂volume
        ≤ ∫⁻ t in Ici (1 : ℝ), poissonMaximalFunction
            (Set.indicator {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc (0 : ℝ) 1}
              (fun _ => (1 : ℂ))) (e t) ∂volume :=
          setLIntegral_mono' measurableSet_Ici fun t ht =>
            poissonMaximalFunction_indicator_Icc_ge (x := e t) ht
      _ ≤ ∫⁻ t : ℝ, poissonMaximalFunction
            (Set.indicator {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc (0 : ℝ) 1}
              (fun _ => (1 : ℂ))) (e t) ∂volume := setLIntegral_le_lintegral _ _
      _ = _ := hmp.lintegral_comp_emb e.measurableEmbedding _
  exact top_unique ((lintegral_Ici_one_mul_inv_eq_top (half_pos hc_pos)) ▸ hge)

end Poisson

end TauCeti
