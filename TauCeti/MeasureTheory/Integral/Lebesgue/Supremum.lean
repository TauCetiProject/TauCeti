/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Order.Filter.AtTopBot.MonotoneSeq

/-!
# Lebesgue integrals of suprema

For real families `X i` and `Y i` with `X i ≤ C Y i` pointwise on the indices satisfying `p`, with
`C ≥ 0`, a finite Lebesgue integral of `sup_{p i} (Y i)⁺` gives a finite Lebesgue integral of
`sup_{p i} (X i)⁺`. With `p i = (i ≤ T)` this transfers integrability of a running maximum along a
pointwise domination, as for a process dominated by a constant multiple of a martingale.

For finitely many `ℝ≥0`-valued functions, the `p`-th power of the maximum is at most the sum of the
`p`-th powers, which bounds its integral.

For a family of almost everywhere measurable `ℝ≥0∞`-valued functions which is almost everywhere
nondecreasing in its index, the integrals of the `p`-th powers, for `p ≥ 0`, converge to that of the
`p`-th power of the supremum, if the filter `atTop` on the index set is countably generated.

## Main declarations

* `MeasureTheory.lintegral_iSup_ofReal_lt_top_of_le_mul`: domination of finite Lebesgue integrals
  of suprema.
* `MeasureTheory.lintegral_finsetSup_pow_le`: the integral of a power of a finite maximum is at most
  the sum of the integrals of the powers.
* `MeasureTheory.tendsto_lintegral_rpow_iSup`: monotone convergence of the integrals of the `p`-th
  powers, for real `p ≥ 0`.
-/

public section

open Filter
open scoped ENNReal NNReal
open scoped Topology

namespace MeasureTheory

variable {α ι : Type*} {m : MeasurableSpace α} {μ : Measure α}

/-- If `X i ≤ C Y i` for all indices `i` with `p i`, and `C ≥ 0`, then the Lebesgue integral of
`sup_{p i} ENNReal.ofReal (X i)` is finite whenever that of `sup_{p i} ENNReal.ofReal (Y i)` is. -/
theorem lintegral_iSup_ofReal_lt_top_of_le_mul {p : ι → Prop} {X Y : ι → α → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hXY : ∀ x i, p i → X i x ≤ C * Y i x)
    (hY : ∫⁻ x, ⨆ (i) (_ : p i), ENNReal.ofReal (Y i x) ∂μ < ∞) :
    ∫⁻ x, ⨆ (i) (_ : p i), ENNReal.ofReal (X i x) ∂μ < ∞ := by
  calc ∫⁻ x, ⨆ (i) (_ : p i), ENNReal.ofReal (X i x) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal C * ⨆ (i) (_ : p i), ENNReal.ofReal (Y i x) ∂μ := by
        refine lintegral_mono fun x ↦ iSup₂_le fun i hi ↦ ?_
        refine (ENNReal.ofReal_le_ofReal (hXY x i hi)).trans ?_
        rw [ENNReal.ofReal_mul hC]
        exact mul_le_mul_right (le_iSup₂ (f := fun i _ ↦ ENNReal.ofReal (Y i x)) i hi) _
    _ = ENNReal.ofReal C * ∫⁻ x, ⨆ (i) (_ : p i), ENNReal.ofReal (Y i x) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hY

/-- **Monotone convergence for moments.** Let the functions `f i` be almost everywhere measurable
and almost everywhere nondecreasing in `i`, where the filter `atTop` on the index set is countably
generated. Then `∫ (f i) ^ p` tends to `∫ (⨆ i, f i) ^ p` for every real `p ≥ 0`. -/
theorem tendsto_lintegral_rpow_iSup [Preorder ι] [IsCountablyGenerated (atTop : Filter ι)]
    {f : ι → α → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ)
    (hmono : ∀ᵐ x ∂μ, Monotone (f · x)) {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun i ↦ ∫⁻ x, f i x ^ p ∂μ) atTop (𝓝 (∫⁻ x, (⨆ i, f i x) ^ p ∂μ)) := by
  -- along a monotone sequence tending to infinity this is the monotone convergence theorem
  refine TauCeti.tendsto_of_forall_monotone_seq fun u hu hut ↦ ?_
  exact lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ (hf (u n)).pow_const p)
    (hmono.mono fun x hx m n hmn ↦ ENNReal.rpow_le_rpow (hx (hu hmn)) hp)
    (hmono.mono fun x hx ↦ (ENNReal.continuous_rpow_const.tendsto _).comp
      ((tendsto_atTop_iSup hx).comp hut))

/-- The integral of the `p`-th power of the maximum of finitely many `ℝ≥0`-valued functions is at
most the sum of the integrals of their `p`-th powers, for `p ≠ 0`. -/
theorem lintegral_finsetSup_pow_le (s : Finset ι) {f : ι → α → ℝ≥0}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) {p : ℕ} (hp : p ≠ 0) :
    ∫⁻ x, ((s.sup fun i ↦ f i x : ℝ≥0) : ℝ≥0∞) ^ p ∂μ ≤
      ∑ i ∈ s, ∫⁻ x, (f i x : ℝ≥0∞) ^ p ∂μ := by
  calc ∫⁻ x, ((s.sup fun i ↦ f i x : ℝ≥0) : ℝ≥0∞) ^ p ∂μ
      ≤ ∫⁻ x, ∑ i ∈ s, (f i x : ℝ≥0∞) ^ p ∂μ := lintegral_mono fun x ↦
        Finset.apply_sup_le_sum (f := fun a : ℝ≥0 ↦ (a : ℝ≥0∞) ^ p) (by simp [hp])
          (fun {a b} ↦ by rcases le_total a b with h | h <;> simp [h]) s
    _ = ∑ i ∈ s, ∫⁻ x, (f i x : ℝ≥0∞) ^ p ∂μ :=
        lintegral_finsetSum' _ fun i hi ↦ (hf i hi).coe_nnreal_ennreal.pow_const p

end MeasureTheory
