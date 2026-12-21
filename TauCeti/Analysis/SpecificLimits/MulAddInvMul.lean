/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Reweighting two nonnegative terms by `r` and `r⁻¹`

If the weights `rᵢ` tend to `1` and the sums `aᵢ + bᵢ` of nonnegative terms tend to `L`, then the
reweighted sums `rᵢ aᵢ + rᵢ⁻¹ bᵢ` tend to `L` as well, since they are asymptotically equivalent
to `aᵢ + bᵢ` (`Asymptotics.IsEquivalent.add_add_of_nonneg`). This is the form in which an
expression such as `s ψ² + ψ'² / s` is compared at two asymptotically equivalent scales `s`.

## Main results

* `TauCeti.tendsto_mul_add_inv_mul`: if `rᵢ → 1` and `aᵢ + bᵢ → L` with `aᵢ, bᵢ ≥ 0`, then
  `rᵢ aᵢ + rᵢ⁻¹ bᵢ → L`.
-/

public section

open Asymptotics Filter Topology

namespace TauCeti

/-- If `rᵢ → 1` and `aᵢ + bᵢ → L` with `aᵢ, bᵢ` eventually nonnegative, then
`rᵢ aᵢ + rᵢ⁻¹ bᵢ → L`. -/
theorem tendsto_mul_add_inv_mul {α : Type*} {l : Filter α} {r a b : α → ℝ} {L : ℝ}
    (hr : Tendsto r l (𝓝 1)) (ha : ∀ᶠ i in l, 0 ≤ a i) (hb : ∀ᶠ i in l, 0 ≤ b i)
    (hab : Tendsto (fun i ↦ a i + b i) l (𝓝 L)) :
    Tendsto (fun i ↦ r i * a i + (r i)⁻¹ * b i) l (𝓝 L) := by
  -- `rᵢ aᵢ ~ |aᵢ|` and `rᵢ⁻¹ bᵢ ~ |bᵢ|`, so the reweighted sum is equivalent to `|aᵢ| + |bᵢ|`
  have hr' : Tendsto (fun i ↦ (r i)⁻¹) l (𝓝 1) := by
    simpa using hr.inv₀ one_ne_zero
  have ha' : (fun i ↦ r i * a i) ~[l] fun i ↦ |a i| :=
    isEquivalent_iff_exists_eq_mul.2 ⟨r, hr, by
      filter_upwards [ha] with i hi
      rw [Pi.mul_apply, abs_of_nonneg hi]⟩
  have hb' : (fun i ↦ (r i)⁻¹ * b i) ~[l] fun i ↦ |b i| :=
    isEquivalent_iff_exists_eq_mul.2 ⟨fun i ↦ (r i)⁻¹, hr', by
      filter_upwards [hb] with i hi
      rw [Pi.mul_apply, abs_of_nonneg hi]⟩
  have h := (ha'.add_add_of_nonneg (fun i ↦ abs_nonneg (a i)) (fun i ↦ abs_nonneg (b i)) hb').symm
  refine h.tendsto_nhds (hab.congr' ?_)
  filter_upwards [ha, hb] with i hai hbi
  rw [Pi.add_apply, abs_of_nonneg hai, abs_of_nonneg hbi]

end TauCeti
