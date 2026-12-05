/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Convergence in `Lᵖ` gives the `Lᵖ` Cauchy property

If `f j → g` in `Lᵖ(μ)` along a filter `l`, then `‖f i - f j‖_{Lᵖ(μ)} → 0` as `(i, j)` tends to
`l ×ˢ l` (`MeasureTheory.tendsto_eLpNorm_sub_prod_of_tendsto_eLpNorm_sub`). This holds for every
exponent `p` and without measurability assumptions, through the quasi-triangle inequality
`MeasureTheory.eLpNorm_sub_le'`. Hence a sequence whose terms stay a definite `Lᵖ` distance apart
has no subsequence converging in `Lᵖ`
(`TauCeti.not_tendsto_eLpNorm_sub_of_separated`).
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : Type*} [NormedAddCommGroup F]
  {p : ℝ≥0∞}

/-- **Convergence in `Lᵖ` gives the `Lᵖ` Cauchy property.** If `f j → g` in `Lᵖ(μ)` along `l`,
then `‖f i - f j‖_{Lᵖ(μ)} → 0` as `(i, j)` tends to `l ×ˢ l`. -/
theorem tendsto_eLpNorm_sub_prod_of_tendsto_eLpNorm_sub {ι : Type*} {l : Filter ι}
    {f : ι → X → F} {g : X → F} (h : Tendsto (fun j => eLpNorm (f j - g) p μ) l (𝓝 0)) :
    Tendsto (fun ij : ι × ι => eLpNorm (f ij.1 - f ij.2) p μ) (l ×ˢ l) (𝓝 0) := by
  have hlim := ENNReal.Tendsto.const_mul ((h.comp tendsto_fst).add (h.comp tendsto_snd))
    (.inr (ENNReal.LpAddConst_lt_top p).ne)
  rw [add_zero, mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun ij => ?_
  rw [← sub_sub_sub_cancel_right (f ij.1) (f ij.2) g]
  exact eLpNorm_sub_le' p

end MeasureTheory

namespace TauCeti

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : Type*} [NormedAddCommGroup F]
  {p : ℝ≥0∞}

/-- If, for all large `m`, the terms `f n` with `n` large stay at `Lᵖ` distance at least `ε` from
`f m`, then no subsequence of `f` converges in `Lᵖ`. This holds for every exponent `p` and every
measure `μ`. -/
theorem not_tendsto_eLpNorm_sub_of_separated {f : ℕ → X → F} {ε : ℝ≥0∞} (hε : 0 < ε)
    (hsep : ∀ᶠ m in atTop, ∀ᶠ n in atTop, ε ≤ eLpNorm (f m - f n) p μ) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {g : X → F} :
    ¬ Tendsto (fun k => eLpNorm (f (φ k) - g) p μ) atTop (𝓝 0) := by
  intro h
  have hsep' : ∀ᶠ k in atTop, ∀ᶠ k' in atTop, ε ≤ eLpNorm (f (φ k) - f (φ k')) p μ :=
    (hφ.tendsto_atTop.eventually hsep).mono fun _ hk => hφ.tendsto_atTop.eventually hk
  have hC := ((tendsto_eLpNorm_sub_prod_of_tendsto_eLpNorm_sub h).eventually
    (gt_mem_nhds hε)).curry
  obtain ⟨k, hk, hkC⟩ := (hsep'.and hC).exists
  obtain ⟨k', hk', hk'C⟩ := (hk.and hkC).exists
  exact (hk'.trans_lt hk'C).false

end TauCeti
