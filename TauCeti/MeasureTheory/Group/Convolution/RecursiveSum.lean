/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Ordered
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Telescoping integrals of recursive sums along descending convolutions

This file proves two identities and bounds for sequences of functions `B : ℕ → G → ℝ≥0∞` that
satisfy the one-step convolution recursion
`B l g = ∫⁻ σ, (W l (σ * g) + B (l + 1) (σ * g)) ∂μ l`:

* `TauCeti.lintegral_descConv_eq_add_succ`: integrating `B l` against `descConv μ a l` splits into
  the `descConv μ a (l + 1)`-integral of `W l` plus the `descConv μ a (l + 1)`-integral of
  `B (l + 1)`.
* `TauCeti.lintegral_descConv_le_zero`: by induction, the `descConv μ a l`-integral of `B l` is at
  most the `descConv μ a 0`-integral of `B 0` (i.e., `B 0 1`).

## Provenance

Adapted from `New.Floors.PlaceData.IsPairingKernel.weightedSquareIntegral_eq_add_succ` and
`New.Floors.PlaceData.IsPairingKernel.weightedSquareIntegral_le_weightedSquareIntegral_zero` in
`grh/src/New/Spanning/Frames/OneFrame.lean` of [grh-lean](https://github.com/lsernau/grh-lean) at
revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC), abstracted from `PlaceData`,
`weightedSquare`, and `weightedSquareSum` to arbitrary measurable monoids and `TauCeti.descConv`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

section RecursiveSum

variable {G : Type*} [Monoid G] [MeasurableSpace G] [MeasurableMul₂ G]
  {μ : ℕ → Measure G} [∀ l, SFinite (μ l)]

/-- One-step telescoping along `TauCeti.descConv`: if
`B l g = ∫⁻ σ, (W l (σ * g) + B (l + 1) (σ * g)) ∂μ (a + l)` for every `g : G`, then
`∫⁻ g, B l g ∂descConv μ a l` equals the sum of the `descConv μ a (l + 1)`-integrals of `W l` and
`B (l + 1)`. -/
theorem lintegral_descConv_eq_add_succ {W B : ℕ → G → ℝ≥0∞} {a l : ℕ}
    (hW : Measurable (W l)) (hB : Measurable (B (l + 1)))
    (hrec : ∀ g : G, B l g = ∫⁻ σ : G, (W l (σ * g) + B (l + 1) (σ * g)) ∂μ (a + l)) :
    ∫⁻ g : G, B l g ∂descConv μ a l =
      (∫⁻ g : G, W l g ∂descConv μ a (l + 1)) +
        ∫⁻ g : G, B (l + 1) g ∂descConv μ a (l + 1) := by
  have hm : Measurable fun p : G × G ↦ W l (p.fst * p.snd) + B (l + 1) (p.fst * p.snd) :=
    (hW.comp measurable_mul).add (hB.comp measurable_mul)
  calc ∫⁻ g : G, B l g ∂descConv μ a l
    _ = ∫⁻ g : G, ∫⁻ σ : G, (W l (σ * g) + B (l + 1) (σ * g)) ∂μ (a + l) ∂descConv μ a l :=
      lintegral_congr hrec
    _ = ∫⁻ σ : G, ∫⁻ g : G, (W l (σ * g) + B (l + 1) (σ * g)) ∂descConv μ a l ∂μ (a + l) :=
      (lintegral_lintegral_swap hm.aemeasurable).symm
    _ = ∫⁻ g : G, (W l g + B (l + 1) g) ∂descConv μ a (l + 1) := by
      have hadd : Measurable fun g : G ↦ W l g + B (l + 1) g := hW.add hB
      rw [descConv_succ', Measure.lintegral_mconv hadd]
    _ = (∫⁻ g : G, W l g ∂descConv μ a (l + 1)) +
          ∫⁻ g : G, B (l + 1) g ∂descConv μ a (l + 1) :=
      lintegral_add_left hW (B (l + 1))

/-- Iterated monotonicity along `TauCeti.descConv`: if `B k` satisfies the one-step recursion
`B k g = ∫⁻ σ, (W k (σ * g) + B (k + 1) (σ * g)) ∂μ (a + k)` for all `k < l`, then
`∫⁻ g, B l g ∂descConv μ a l ≤ ∫⁻ g, B 0 g ∂descConv μ a 0`. -/
theorem lintegral_descConv_le_zero {W B : ℕ → G → ℝ≥0∞} {a l : ℕ}
    (hW : ∀ k < l, Measurable (W k)) (hB : ∀ k < l, Measurable (B (k + 1)))
    (hrec : ∀ k < l, ∀ g : G, B k g = ∫⁻ σ : G, (W k (σ * g) + B (k + 1) (σ * g)) ∂μ (a + k)) :
    ∫⁻ g : G, B l g ∂descConv μ a l ≤ ∫⁻ g : G, B 0 g ∂descConv μ a 0 := by
  induction l with
  | zero => exact le_rfl
  | succ k ih =>
    have hstep := lintegral_descConv_eq_add_succ (a := a) (l := k)
      (hW k (Nat.lt_succ_self k)) (hB k (Nat.lt_succ_self k)) (hrec k (Nat.lt_succ_self k))
    have hle : ∫⁻ g : G, B (k + 1) g ∂descConv μ a (k + 1) ≤ ∫⁻ g : G, B k g ∂descConv μ a k := by
      rw [hstep]
      exact le_add_self
    exact hle.trans (ih (fun j hj ↦ hW j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hB j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hrec j (Nat.lt_succ_of_lt hj)))

end RecursiveSum

end TauCeti
