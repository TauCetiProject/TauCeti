/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic

/-!
# Orthogonality of Hilbert-valued martingale differences

A square-integrable function whose conditional expectation given `m` vanishes is orthogonal in
`L²(μ; H)` to every square-integrable `m`-measurable function. This is the self-adjointness of
Mathlib's `MeasureTheory.condExpL2` projection, transported to `MeasureTheory.condExp` by
`MeasureTheory.MemLp.condExpL2_ae_eq_condExp`.

For a square-integrable martingale with values in a real Hilbert space each difference
`f (j + 1) - f j` is orthogonal to the level `f j`. Summing the resulting Pythagorean identities
gives the Hilbert-valued form of the orthogonality of martingale differences: the second moment
of the terminal value is the second moment of the initial value plus the second moments of the
differences. The real-valued finite-sum identity is
`TauCeti.integral_sq_sum_range_of_condExp_eq_zero`.

## Main results

* `MeasureTheory.integral_inner_eq_zero_of_condExp_eq_zero`: orthogonality of a function with
  vanishing conditional expectation to the conditioning-measurable functions.
* `MeasureTheory.eLpNorm_add_sq_eq_of_condExp_eq_zero`: the corresponding Pythagorean identity in
  `L²`.
* `MeasureTheory.Martingale.eLpNorm_sq_eq_add_sum`: orthogonality of the differences of a
  square-integrable Hilbert-valued martingale indexed by `ℕ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.5.
-/

public section

open Finset
open scoped ENNReal InnerProductSpace

namespace MeasureTheory

variable {Ω H : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H]
  [CompleteSpace H]

/-- An integrable and square-integrable function `g` with `μ[g | m] = 0` is orthogonal in
`L²(μ; H)` to every square-integrable a.e. `m`-measurable function `f`. -/
theorem integral_inner_eq_zero_of_condExp_eq_zero (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {f g : Ω → H} (hf : AEStronglyMeasurable[m] f μ) (hf₂ : MemLp f 2 μ) (hg₁ : Integrable g μ)
    (hg₂ : MemLp g 2 μ) (hg : μ[g | m] =ᵐ[μ] 0) : ∫ ω, ⟪g ω, f ω⟫_𝕜 ∂μ = 0 := by
  have h := inner_condExpL2_eq_inner_fun (𝕜 := 𝕜) hm (hg₂.toLp g) (hf₂.toLp f)
    (hf.congr hf₂.coeFn_toLp.symm)
  rw [L2.inner_def, L2.inner_def] at h
  have hzero : ∫ ω, ⟪(condExpL2 H 𝕜 hm (hg₂.toLp g) : Ω →₂[μ] H) ω, hf₂.toLp f ω⟫_𝕜 ∂μ = 0 :=
    integral_eq_zero_of_ae <| by
      filter_upwards [hg₂.condExpL2_ae_eq_condExp' (𝕜 := 𝕜) hm hg₁, hg] with ω h₁ h₂
      simp [h₁, h₂]
  rw [hzero] at h
  refine (integral_congr_ae ?_).trans h.symm
  filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with ω h₁ h₂
  rw [h₁, h₂]

end RCLike

section Real

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Pythagoras for conditionally centred functions.** If `f` is square-integrable and
a.e. `m`-measurable and `g` is integrable and square-integrable with `μ[g | m] = 0`, then
`‖f + g‖₂² = ‖f‖₂² + ‖g‖₂²`. -/
theorem eLpNorm_add_sq_eq_of_condExp_eq_zero (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {f g : Ω → H} (hf : AEStronglyMeasurable[m] f μ) (hf₂ : MemLp f 2 μ) (hg₁ : Integrable g μ)
    (hg₂ : MemLp g 2 μ) (hg : μ[g | m] =ᵐ[μ] 0) :
    eLpNorm (f + g) 2 μ ^ 2 = eLpNorm f 2 μ ^ 2 + eLpNorm g 2 μ ^ 2 := by
  have hinner : ⟪hf₂.toLp f, hg₂.toLp g⟫_ℝ = 0 := by
    rw [L2.inner_def, ← integral_inner_eq_zero_of_condExp_eq_zero (𝕜 := ℝ) hm hf hf₂ hg₁ hg₂ hg]
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with ω h₁ h₂
    rw [h₁, h₂, real_inner_comm]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real hinner
  rw [← MemLp.toLp_add, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp] at h
  have hfg := (hf₂.add hg₂).eLpNorm_ne_top
  rw [← ENNReal.ofReal_toReal hfg, ← ENNReal.ofReal_toReal hf₂.eLpNorm_ne_top,
    ← ENNReal.ofReal_toReal hg₂.eLpNorm_ne_top, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (by positivity) (by positivity), sq, sq, sq, h]

/-- **Orthogonality of martingale differences.** For a square-integrable martingale with values
in a real Hilbert space on a σ-finite filtration, the second moment of `f n` is the second moment
of `f 0` plus the second moments of the differences `f (j + 1) - f j`, `j < n`. -/
theorem Martingale.eLpNorm_sq_eq_add_sum {ℱ : Filtration ℕ m₀} [SigmaFiniteFiltration μ ℱ]
    {f : ℕ → Ω → H} (hf : Martingale f ℱ μ) (hf₂ : ∀ n, MemLp (f n) 2 μ) (n : ℕ) :
    eLpNorm (f n) 2 μ ^ 2 =
      eLpNorm (f 0) 2 μ ^ 2 + ∑ j ∈ range n, eLpNorm (f (j + 1) - f j) 2 μ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcond : μ[f (n + 1) - f n | ℱ n] =ᵐ[μ] 0 := by
      filter_upwards [condExp_sub (hf.integrable (n + 1)) (hf.integrable n) (ℱ n),
        hf.condExp_ae_eq n.le_succ, hf.condExp_ae_eq (le_refl n)] with ω h₁ h₂ h₃
      simp [h₁, h₂, h₃]
    have h := eLpNorm_add_sq_eq_of_condExp_eq_zero (ℱ.le n)
      (hf.stronglyMeasurable n).aestronglyMeasurable (hf₂ n)
      ((hf.integrable (n + 1)).sub (hf.integrable n)) ((hf₂ (n + 1)).sub (hf₂ n)) hcond
    rw [add_sub_cancel] at h
    rw [h, ih, sum_range_succ, add_assoc]

end Real

end MeasureTheory
