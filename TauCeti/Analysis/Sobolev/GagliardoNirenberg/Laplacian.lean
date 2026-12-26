/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Fourier.Laplacian.Resolvent
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# The Gagliardo–Nirenberg inequality for the Laplacian in dimension less than four

Let `E` be a real inner product space of dimension `d < 4` and `F` a complex Hilbert space. A
function `u ∈ L²(E; F)` whose distributional Laplacian is in `L²` is essentially bounded, and this
file bounds its supremum norm by `‖u‖₂` and `‖Δu‖₂`.

For `c = 4π²R²` the function `u` is `(c - Δ)⁻¹ (c u - Δu)`, and `(c - Δ)⁻¹` is the Fourier
multiplier with symbol `c⁻¹ (1 + ‖ξ‖² / R²)⁻¹`. For `d < 4` this symbol is square integrable with
`L²` norm `K R^(d/2) / c`, so the multiplier maps `L²` to `L^∞` with that norm, which gives
`‖u‖∞ ≤ K R^(d/2) (‖u‖₂ + ‖Δu‖₂ / (4π²R²))` for every `R > 0`. For large `R` the coefficient of
`‖Δu‖₂` is as small as one likes. The choice `R² = ‖Δu‖₂ / ‖u‖₂` gives the
Gagliardo–Nirenberg inequality `‖u‖∞ ≤ C ‖u‖₂^(1 - d/4) ‖Δu‖₂^(d/4)`.

## Main results

* `TauCeti.exists_eLpNorm_top_le_of_laplacian_eq`: the bound of `‖u‖∞` with a free parameter `R`.
* `TauCeti.exists_eLpNorm_top_le_rpow_mul_rpow_laplacian`: the Gagliardo–Nirenberg inequality.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Lemma 10.1.
-/

public section

noncomputable section

namespace TauCeti

open Laplacian MeasureTheory Module TemperedDistribution
open scoped ENNReal FourierTransform SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- In dimension less than four `(1 + ‖ξ‖²)⁻¹` is square integrable. -/
private theorem memLp_inv_one_add_norm_sq (hd : finrank ℝ E < 4) :
    MemLp (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2)⁻¹) 2 volume := by
  have hd' : (finrank ℝ E : ℝ) < 2 * 2 := by
    norm_num
    exact_mod_cast hd
  simpa only [neg_div, div_self (two_ne_zero' ℝ), Real.rpow_neg_one] using
    memLp_rpow_neg_one_add_norm_sq (V := E) volume hd'

variable (E) in
/-- The `L²` norm of `(1 + ‖ξ‖²)⁻¹`. -/
private def weightNorm : ℝ := (eLpNorm (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2)⁻¹) 2 volume).toReal

private theorem weightNorm_nonneg : 0 ≤ weightNorm E := ENNReal.toReal_nonneg

/-- For `c = 4π²R²` the symbol of `(c - Δ)⁻¹` has `L²` norm `K R^(d/2) / c`, where `K` is the `L²`
norm of `(1 + ‖ξ‖²)⁻¹`. -/
private theorem eLpNorm_laplacianResolventSymbol (hd : finrank ℝ E < 4) {R : ℝ} (hR : 0 < R) :
    eLpNorm (fun ξ : E ↦ (laplacianResolventSymbol (4 * Real.pi ^ 2 * R ^ 2) ξ : ℂ)) 2 volume =
      ENNReal.ofReal ((4 * Real.pi ^ 2 * R ^ 2)⁻¹ *
        (weightNorm E * R ^ ((finrank ℝ E : ℝ) / 2))) := by
  -- The symbol is `c⁻¹ (1 + ‖ξ / R‖²)⁻¹`.
  have hsymb : (fun ξ : E ↦ (laplacianResolventSymbol (4 * Real.pi ^ 2 * R ^ 2) ξ : ℂ)) =
      ((4 * Real.pi ^ 2 * R ^ 2 : ℝ) : ℂ)⁻¹ •
        fun ξ : E ↦ (((1 + ‖R⁻¹ • ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    ext ξ
    rw [Pi.smul_apply, smul_eq_mul, laplacianResolventSymbol_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hR.le), ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      ← mul_inv]
    congr 2
    field_simp
  have hcont : Continuous fun ξ : E ↦ (1 + ‖R⁻¹ • ξ‖ ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun ξ ↦ by positivity
  rw [hsymb, eLpNorm_const_smul, ← ofReal_norm, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ENNReal.ofReal_mul (p := (4 * Real.pi ^ 2 * R ^ 2)⁻¹) (by positivity)]
  congr 1
  rw [eLpNorm_congr_norm_ae (f := fun ξ : E ↦ (((1 + ‖R⁻¹ • ξ‖ ^ 2)⁻¹ : ℝ) : ℂ))
      (g := fun ξ : E ↦ (1 + ‖R⁻¹ • ξ‖ ^ 2)⁻¹)
      (Complex.continuous_ofReal.comp hcont).aestronglyMeasurable hcont.aestronglyMeasurable
      (.of_forall fun ξ ↦ Complex.norm_real _),
    Measure.eLpNorm_comp_inv_smul volume (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2)⁻¹) hR.ne' 2, abs_of_pos hR,
    ENNReal.toReal_ofNat, mul_comm, ENNReal.ofReal_mul weightNorm_nonneg, weightNorm,
    ENNReal.ofReal_toReal (memLp_inv_one_add_norm_sq hd).eLpNorm_ne_top]

/-- **The supremum norm of a function with Laplacian in `L²`, with a parameter.** In dimension
`d < 4` there is a constant `K` with `‖u‖∞ ≤ K R^(d/2) (‖u‖₂ + ‖Δu‖₂ / (4π²R²))` for every `R > 0`
and every `u ∈ L²` whose distributional Laplacian is in `L²`. -/
theorem exists_eLpNorm_top_le_of_laplacian_eq (hd : finrank ℝ E < 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 0 < R → ∀ u h : Lp F 2 (volume : Measure E),
      Δ (u : 𝓢'(E, F)) = (h : 𝓢'(E, F)) →
        eLpNorm u ∞ volume ≤ ENNReal.ofReal (K * R ^ ((finrank ℝ E : ℝ) / 2) *
          (‖u‖ + ‖h‖ / (4 * Real.pi ^ 2 * R ^ 2))) := by
  refine ⟨weightNorm E, weightNorm_nonneg, fun R hR u h hu ↦ ?_⟩
  have hc : 0 < 4 * Real.pi ^ 2 * R ^ 2 := by positivity
  have hS := eLpNorm_laplacianResolventSymbol hd hR
  have hψ : MemLp (fun ξ : E ↦ (laplacianResolventSymbol (4 * Real.pi ^ 2 * R ^ 2) ξ : ℂ)) 2
      volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hS.trans_lt ENNReal.ofReal_lt_top)
  have hle := Lp.eLpNorm_fourierMultiplierCLM_top_le_of_memLp_two
    (memLp_laplacianResolventSymbol hc).coeFn_toLp hψ
    (((4 * Real.pi ^ 2 * R ^ 2 : ℝ) : ℂ) • u - h)
  have hK : 0 ≤ (4 * Real.pi ^ 2 * R ^ 2)⁻¹ * (weightNorm E * R ^ ((finrank ℝ E : ℝ) / 2)) :=
    mul_nonneg (inv_nonneg.2 hc.le) (mul_nonneg weightNorm_nonneg (Real.rpow_nonneg hR.le _))
  rw [← Lp.laplacianResolventCLM_eq_fourierMultiplierCLM hc,
    Lp.laplacianResolventCLM_smul_sub hc hu, hS, ← Lp.eNorm_def, ← ofReal_norm,
    ← ENNReal.ofReal_mul hK] at hle
  refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
  have hn : ‖((4 * Real.pi ^ 2 * R ^ 2 : ℝ) : ℂ) • u - h‖ ≤
      4 * Real.pi ^ 2 * R ^ 2 * ‖u‖ + ‖h‖ := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  calc _ ≤ (4 * Real.pi ^ 2 * R ^ 2)⁻¹ * (weightNorm E * R ^ ((finrank ℝ E : ℝ) / 2)) *
        (4 * Real.pi ^ 2 * R ^ 2 * ‖u‖ + ‖h‖) :=
        mul_le_mul_of_nonneg_left hn hK
    _ = _ := by field_simp

/-- A quantity bounded by `K R^s a` for every `R > 0`, with `s > 0`, is zero. -/
private theorem eq_zero_of_forall_le_ofReal_mul_rpow {x : ℝ≥0∞} {K a s : ℝ} (hs : 0 < s)
    (h : ∀ R : ℝ, 0 < R → x ≤ ENNReal.ofReal (K * R ^ s * a)) : x = 0 := by
  by_contra hx
  have hx' : x ≠ ∞ := ((h 1 one_pos).trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨R, hR, hlt⟩ := Real.exists_pos_mul_rpow_lt (K * a) (ENNReal.toReal_pos hx hx') hs.ne'
  rw [mul_right_comm, ← ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hx hx'),
    ENNReal.ofReal_toReal hx'] at hlt
  exact hlt.not_ge (h R hR)

/-- **The Gagliardo–Nirenberg inequality for the distributional Laplacian.** In dimension `d < 4`
there is a constant `C` with `‖u‖∞ ≤ C ‖u‖₂^(1 - d/4) ‖Δu‖₂^(d/4)` for every `u ∈ L²` whose
distributional Laplacian is in `L²`. In dimension three the exponents are `1/4` and `3/4`. -/
theorem exists_eLpNorm_top_le_rpow_mul_rpow_laplacian (hd : finrank ℝ E < 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u h : Lp F 2 (volume : Measure E), Δ (u : 𝓢'(E, F)) = (h : 𝓢'(E, F)) →
      eLpNorm u ∞ volume ≤
        ENNReal.ofReal (C * ‖u‖ ^ (1 - (finrank ℝ E : ℝ) / 4) *
          ‖h‖ ^ ((finrank ℝ E : ℝ) / 4)) := by
  obtain ⟨K, hK₀, hK⟩ := exists_eLpNorm_top_le_of_laplacian_eq (E := E) (F := F) hd
  set d : ℝ := (finrank ℝ E : ℝ)
  have hd₀ : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨K * (1 + (4 * Real.pi ^ 2)⁻¹), by positivity, fun u h hu ↦ ?_⟩
  set a := ‖u‖
  set b := ‖h‖
  have ha₀ : 0 ≤ a := norm_nonneg _
  have hb₀ : 0 ≤ b := norm_nonneg _
  have hKu (R : ℝ) (hR : 0 < R) : eLpNorm u ∞ volume ≤
      ENNReal.ofReal (K * R ^ (d / 2) * (a + b / (4 * Real.pi ^ 2 * R ^ 2))) := hK R hR u h hu
  -- For `u = 0` the left-hand side is zero.
  rcases ha₀.eq_or_lt with ha | ha
  · have hu : eLpNorm u ∞ volume = 0 := by
      rw [eLpNorm_eq_zero_iff ENNReal.top_ne_zero, ← Lp.eq_zero_iff_ae_eq_zero]
      exact norm_eq_zero.1 ha.symm
    rw [hu]
    exact zero_le
  rcases hb₀.eq_or_lt with hb | hb
  · rcases hd₀.eq_or_lt with h₀ | h₀
    · -- In dimension zero the choice `R = 1` suffices.
      refine (hKu 1 one_pos).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← hb, ← h₀]
      simp only [zero_div, Real.rpow_zero, sub_zero, Real.rpow_one, add_zero, mul_one]
      have : 0 ≤ K * (4 * Real.pi ^ 2)⁻¹ * a := by positivity
      linarith
    · -- If `Δu = 0`, let `R` tend to zero.
      refine (eq_zero_of_forall_le_ofReal_mul_rpow (half_pos h₀) (K := K) (a := a)
        fun R hR ↦ ?_).trans_le zero_le
      have := hKu R hR
      rwa [← hb, zero_div, add_zero] at this
  -- Otherwise take `R² = ‖Δu‖₂ / ‖u‖₂`.
  have hq : 0 < b / a := div_pos hb ha
  refine (hKu √(b / a) (Real.sqrt_pos.2 hq)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have h₁ : √(b / a) ^ (d / 2) = a ^ (-(d / 4)) * b ^ (d / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le, show 1 / 2 * (d / 2) = d / 4 by ring,
      Real.div_rpow hb.le ha.le, Real.rpow_neg ha.le, div_eq_inv_mul]
  have h₂ : a ^ (1 - d / 4) = a * a ^ (-(d / 4)) := by
    rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_one]
  have h₃ : b / (4 * Real.pi ^ 2 * (b / a)) = (4 * Real.pi ^ 2)⁻¹ * a := by
    field_simp
  rw [h₁, h₂, Real.sq_sqrt hq.le, h₃]
  ring

end TauCeti
