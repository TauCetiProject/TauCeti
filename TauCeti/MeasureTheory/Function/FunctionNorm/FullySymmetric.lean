/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.DecreasingRearrangement
public import TauCeti.MeasureTheory.Function.FunctionNorm

/-!
# Fully symmetric function norms

A function norm `ρ` on `(α, μ)` is *fully symmetric* if `ρ g ≤ ρ f` whenever the integrated
decreasing rearrangements satisfy `∫₀ᵗ g* ≤ ∫₀ᵗ f*` for every `t > 0`, that is, whenever `g` is
submajorized by `f` in the sense of Hardy, Littlewood and Pólya. A fully symmetric norm is in
particular rearrangement invariant: `ρ f = ρ g` as soon as `f*` and `g*` agree on `(0, ∞)`.

Full symmetry is the property that lets a function norm be compared through rearrangements: it
is what transports a norm from Lebesgue measure on an interval to other measure spaces, and the
Marcinkiewicz norms are the basic examples. The integral is fully symmetric, since
`∫ f dμ = ∫_{(0, ∞)} f*` is the increasing limit of `∫₀ᵗ f*`.

## Main declarations

* `TauCeti.FunctionNorm.IsFullySymmetric`: fully symmetric function norms.
* `TauCeti.FunctionNorm.IsFullySymmetric.map_eq_of_eqOn`: rearrangement invariance.
* `TauCeti.FunctionNorm.isFullySymmetric_lintegral`: the integral is fully symmetric.

## References

* C. Bennett and R. Sharpley, *Interpolation of Operators*, Academic Press, 1988, Chapter 2,
  Definition 4.1 and Theorem 4.6.
* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  master's thesis, TU Delft, 2019, Definition 3.21.
-/

public noncomputable section

open Set
open scoped ENNReal

namespace TauCeti

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

namespace FunctionNorm

variable {ρ : FunctionNorm μ} {f g : α →ₘ[μ] ℝ≥0∞}

/-- A function norm is **fully symmetric** if `ρ g ≤ ρ f` whenever `∫₀ᵗ g* ≤ ∫₀ᵗ f*` for every
`t > 0`. -/
def IsFullySymmetric (ρ : FunctionNorm μ) : Prop :=
  ∀ ⦃f g : α →ₘ[μ] ℝ≥0∞⦄, (∀ t : ℝ, 0 < t →
    μ.integratedDecreasingRearrangement g t ≤
      μ.integratedDecreasingRearrangement f t) → ρ g ≤ ρ f

theorem isFullySymmetric_iff : ρ.IsFullySymmetric ↔
    ∀ ⦃f g : α →ₘ[μ] ℝ≥0∞⦄, (∀ t : ℝ, 0 < t →
      μ.integratedDecreasingRearrangement g t ≤
        μ.integratedDecreasingRearrangement f t) → ρ g ≤ ρ f :=
  Iff.rfl

theorem IsFullySymmetric.map_le (hρ : ρ.IsFullySymmetric)
    (h : ∀ t : ℝ, 0 < t → μ.integratedDecreasingRearrangement g t ≤
      μ.integratedDecreasingRearrangement f t) : ρ g ≤ ρ f :=
  hρ h

/-- A fully symmetric function norm is **rearrangement invariant**: it takes the same value on
two classes whose decreasing rearrangements agree on `(0, ∞)`. -/
theorem IsFullySymmetric.map_eq_of_eqOn (hρ : ρ.IsFullySymmetric)
    (h : EqOn (μ.decreasingRearrangement f) (μ.decreasingRearrangement g) (Ioi 0)) :
    ρ f = ρ g := by
  have hint (t : ℝ) : μ.integratedDecreasingRearrangement f t =
      μ.integratedDecreasingRearrangement g t := by
    simp only [Measure.integratedDecreasingRearrangement_apply]
    exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ h hs.1
  exact le_antisymm (hρ.map_le fun t _ ↦ (hint t).le) (hρ.map_le fun t _ ↦ (hint t).ge)

/-- The integral is a fully symmetric function norm. -/
theorem isFullySymmetric_lintegral : (lintegral μ).IsFullySymmetric := fun f g h ↦ by
  rw [lintegral_apply, lintegral_apply,
    ← μ.iSup_setLIntegral_Ioc_decreasingRearrangement g.aemeasurable,
    ← μ.iSup_setLIntegral_Ioc_decreasingRearrangement f.aemeasurable]
  refine iSup_mono fun n ↦ ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simpa only [Measure.integratedDecreasingRearrangement_apply] using h _ (Nat.cast_pos.2 hn)

end FunctionNorm

end TauCeti
