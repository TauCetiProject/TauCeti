/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.DyadicLayer

/-!
# `Lᵠ` bounds of Fourier multipliers pass to limits and dilation limits of their symbols

Let `T_m` be the Fourier multiplier on `L²(E, F)` with symbol `m ∈ L^∞(E)`
(`MeasureTheory.Lp.fourierMultiplierCLM`). Conjugating `T_m` by the normalized dilation of `L²`
dilates its symbol (`MeasureTheory.Lp.fourierMultiplierCLM_dilateLp`), and a normalized dilation
multiplies every `Lᵠ` seminorm by the same factor. So a bound `‖T_m f‖_q ≤ C ‖f‖_q` for all
`f ∈ L²` holds with the same constant for every dilated symbol `m (c • ·)`, `c > 0`
(`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_dilateLp_le`).

If uniformly bounded symbols converge almost everywhere, the multipliers converge strongly on `L²`
(`MeasureTheory.Lp.tendsto_fourierMultiplierCLM_apply`), and Fatou's lemma along an almost
everywhere convergent subsequence passes a common `Lᵠ` bound to the limit
(`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_le_of_tendsto`). A common bound on the superlevel
sets, such as a weak type `(1, 1)` bound, also passes to the limit
(`MeasureTheory.Lp.mul_volume_lt_enorm_fourierMultiplierCLM_le_of_tendsto`). If the dilated
symbols `m (c n • ·)` converge almost everywhere to a symbol `m₀`, the bound for `m` holds for `m₀`
(`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_le_of_tendsto_comp_smul`). As `c → ∞` the limit
symbol records the behaviour of `m` at high frequencies, and as `c → 0` at low frequencies. So an
`Lᵠ`-bounded multiplier has `Lᵠ`-bounded multipliers as its symbol's limits at high and at low
frequencies; conversely, a multiplier whose symbol is asymptotic at infinity to that of an
unbounded operator is unbounded itself, whatever its symbol does on bounded sets.

## Main declarations

* `MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_dilateLp_le`: `Lᵠ` bounds are invariant under
  dilating the symbol.
* `MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_le_of_tendsto`: `Lᵠ` bounds pass to almost
  everywhere limits of uniformly bounded symbols.
* `MeasureTheory.Lp.mul_volume_lt_enorm_fourierMultiplierCLM_le_of_tendsto`: weak type bounds pass
  to almost everywhere limits of uniformly bounded symbols.
* `MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_le_of_tendsto_comp_smul`: `Lᵠ` bounds pass to
  almost everywhere limits of dilated symbols.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 2.5 (dilations of multipliers).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory.Lp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **Dilating the symbol preserves `Lᵠ` bounds.** If the multiplier with symbol `m` satisfies
`‖T_m f‖_q ≤ C ‖f‖_q` for every `f ∈ L²`, then so does the multiplier with the dilated symbol
`m (r⁻¹ • ·)` (the dilation by `r` on `L^∞`), for every `r > 0`, with the same constant. -/
theorem eLpNorm_fourierMultiplierCLM_dilateLp_le {m : Lp ℂ ∞ (volume : Measure E)}
    {q : ℝ≥0∞} {C : ℝ≥0∞}
    (hC : ∀ f : Lp F 2 (volume : Measure E),
      eLpNorm (fourierMultiplierCLM F m f) q volume ≤ C * eLpNorm f q volume)
    {r : ℝ} (hr : 0 < r) (f : Lp F 2 (volume : Measure E)) :
    eLpNorm (fourierMultiplierCLM F (Measure.dilateLp volume ℝ ∞ r hr m) f) q volume ≤
      C * eLpNorm f q volume := by
  -- Both sides of the bound for `D_r f` carry the same factor `r ^ (n / q - n / 2)`.
  have h := hC (Measure.dilateLp volume ℝ 2 r hr f)
  rw [fourierMultiplierCLM_dilateLp, Measure.eLpNorm_dilateLp, Measure.eLpNorm_dilateLp,
    mul_left_comm] at h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr _)).ne'
    ENNReal.ofReal_ne_top).1 h

/-- **`Lᵠ` bounds pass to almost everywhere limits of symbols.** Let the symbols `M n` be
eventually bounded in `L^∞` and converge almost everywhere to `m₀`. If the multipliers with
symbols `M n` satisfy `‖T_{M n} f‖_q ≤ C ‖f‖_q`, then so does the multiplier with symbol `m₀`, with
the same constant: the multipliers converge strongly on `L²`, and Fatou's lemma applies along an
almost everywhere convergent subsequence. -/
theorem eLpNorm_fourierMultiplierCLM_le_of_tendsto {M : ℕ → Lp ℂ ∞ (volume : Measure E)}
    {m₀ : Lp ℂ ∞ (volume : Measure E)} {B : ℝ} (hB : ∀ᶠ n in atTop, ‖M n‖ ≤ B)
    (hlim : ∀ᵐ ξ ∂volume, Tendsto (fun n ↦ M n ξ) atTop (𝓝 (m₀ ξ)))
    (f : Lp F 2 (volume : Measure E)) {q : ℝ≥0∞} {C : ℝ≥0∞}
    (hC : ∀ n, eLpNorm (fourierMultiplierCLM F (M n) f) q volume ≤ C * eLpNorm f q volume) :
    eLpNorm (fourierMultiplierCLM F m₀ f) q volume ≤ C * eLpNorm f q volume := by
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_fourierMultiplierCLM_apply hB hlim f)).exists_seq_tendsto_ae
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun _ ↦ Lp.aestronglyMeasurable _) _
    (Lp.aestronglyMeasurable _) hae).trans ?_
  exact liminf_le_of_frequently_le' (.of_forall fun n ↦ hC (ns n))

/-- **Weak type bounds pass to almost everywhere limits of symbols.** Let the symbols `M i` be
eventually bounded in `L^∞` and converge almost everywhere to `m₀` along a countably generated
filter. If the superlevel sets of the multipliers with symbols `M i` eventually satisfy
`s * |{s < ‖T_{M i} f‖}| ≤ C`, then so do those of the multiplier with symbol `m₀`, with the same
constant. -/
theorem mul_volume_lt_enorm_fourierMultiplierCLM_le_of_tendsto {ι : Type*} {l : Filter ι}
    [l.NeBot] [l.IsCountablyGenerated] {M : ι → Lp ℂ ∞ (volume : Measure E)}
    {m₀ : Lp ℂ ∞ (volume : Measure E)} {B : ℝ} (hB : ∀ᶠ i in l, ‖M i‖ ≤ B)
    (hlim : ∀ᵐ ξ ∂volume, Tendsto (fun i ↦ M i ξ) l (𝓝 (m₀ ξ)))
    (f : Lp F 2 (volume : Measure E)) {s C : ℝ≥0∞}
    (hC : ∀ᶠ i in l, s * volume {x | s < ‖fourierMultiplierCLM F (M i) f x‖ₑ} ≤ C) :
    s * volume {x | s < ‖fourierMultiplierCLM F m₀ f x‖ₑ} ≤ C := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  rcases eq_or_ne s ∞ with rfl | hs
  · simp
  -- The multipliers converge strongly on `L²`, and the measure of a superlevel set is lower
  -- semicontinuous on `L²`.
  simp only [mul_comm s, ← ENNReal.le_div_iff_mul_le (.inl hs0) (.inl hs)] at hC ⊢
  exact ((lowerSemicontinuous_measure_setOf_lt_enorm s).isClosed_preimage (C / s)).mem_of_tendsto
    (tendsto_fourierMultiplierCLM_apply hB hlim f) hC

/-- **`Lᵠ` bounds pass to dilation limits of the symbol.** Let `m = ψ` almost everywhere, and let
the dilated symbols `ψ (c n • ·)`, `c n > 0`, converge almost everywhere to `m₀`. If the
multiplier with symbol `m` satisfies `‖T_m f‖_q ≤ C ‖f‖_q` for every `f ∈ L²`, then so does the
multiplier with symbol `m₀`, with the same constant. -/
theorem eLpNorm_fourierMultiplierCLM_le_of_tendsto_comp_smul
    {m m₀ : Lp ℂ ∞ (volume : Measure E)} {ψ : E → ℂ} (hψ : m =ᵐ[volume] ψ) {c : ℕ → ℝ}
    (hc : ∀ n, 0 < c n) (hlim : ∀ᵐ ξ ∂volume, Tendsto (fun n ↦ ψ (c n • ξ)) atTop (𝓝 (m₀ ξ)))
    {q : ℝ≥0∞} {C : ℝ≥0∞}
    (hC : ∀ f : Lp F 2 (volume : Measure E),
      eLpNorm (fourierMultiplierCLM F m f) q volume ≤ C * eLpNorm f q volume)
    (f : Lp F 2 (volume : Measure E)) :
    eLpNorm (fourierMultiplierCLM F m₀ f) q volume ≤ C * eLpNorm f q volume := by
  set M : ℕ → Lp ℂ ∞ (volume : Measure E) :=
    fun n ↦ Measure.dilateLp volume ℝ ∞ (c n)⁻¹ (inv_pos.2 (hc n)) m
  -- The dilation by `(c n)⁻¹` on `L^∞` is precomposition with `ξ ↦ c n • ξ`.
  have hM : ∀ᵐ ξ ∂volume, ∀ n, M n ξ = ψ (c n • ξ) := ae_all_iff.2 fun n ↦ by
    filter_upwards [Measure.coeFn_dilateLp_top (μ := volume) (𝕜 := ℝ) (inv_pos.2 (hc n)) m,
      (Measure.quasiMeasurePreserving_smul (volume : Measure E) (hc n).ne').ae_eq_comp hψ]
      with ξ h₁ h₂
    rw [h₁, inv_inv]
    exact h₂
  exact eLpNorm_fourierMultiplierCLM_le_of_tendsto (B := ‖m‖)
    (.of_forall fun n ↦ (LinearIsometryEquiv.norm_map _ m).le)
    (by filter_upwards [hM, hlim] with ξ h₁ h₂; exact (tendsto_congr h₁).2 h₂) f fun n ↦
    eLpNorm_fourierMultiplierCLM_dilateLp_le hC _ f

end MeasureTheory.Lp
