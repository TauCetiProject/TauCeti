/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Bornology.Real
public import Mathlib.Topology.Order.Cadlag

/-!
# Càdlàg paths on the half-line

We bundle paths on `ℝ≥0` satisfying `IsCadlag` as `TauCeti.Cadlag` and define their
jump size using `Function.leftLim`. The rules `TauCeti.Cadlag.const_apply` and
`TauCeti.Cadlag.jumpSize_const` compute the values and jump sizes of constant paths.
-/

public section

open Filter
open scoped NNReal Topology

namespace TauCeti

/-- A path on `ℝ≥0` with values in `E` that is right-continuous and has left limits. -/
structure Cadlag (E : Type*) [TopologicalSpace E] where
  /-- The underlying function on the half-line. -/
  toFun : ℝ≥0 → E
  /-- The underlying function is right-continuous and has left limits. -/
  isCadlag : IsCadlag toFun

namespace Cadlag

variable {E : Type*}

/-- View a càdlàg path as a function on `ℝ≥0`. -/
instance [TopologicalSpace E] : CoeFun (Cadlag E) (fun _ ↦ ℝ≥0 → E) :=
  ⟨Cadlag.toFun⟩

/-- Two càdlàg paths are equal when they agree at every time. -/
@[ext] theorem ext [TopologicalSpace E] {x y : Cadlag E} (h : ∀ t, x t = y t) : x = y := by
  cases x with
  | mk x hx =>
    cases y with
    | mk y hy =>
      congr
      funext t
      exact h t

/-- The constant càdlàg path with value `e`. -/
def const [TopologicalSpace E] (e : E) : Cadlag E :=
  ⟨fun _ ↦ e, IsCadlag.const⟩

/-- The constant path at `e` takes the value `e` at each time. -/
@[simp] theorem const_apply [TopologicalSpace E] (e : E) (t : ℝ≥0) : const e t = e := by
  rfl

/-- The jump size at `t` is the distance from the left limit to the path's value at `t`. -/
noncomputable def jumpSize [PseudoMetricSpace E] (x : Cadlag E) (t : ℝ≥0) : ℝ :=
  dist (Function.leftLim x t) (x t)

/-- Evaluate the jump size using `Function.leftLim` and the value of the path. -/
@[simp low] theorem jumpSize_apply [PseudoMetricSpace E] (x : Cadlag E) (t : ℝ≥0) :
    x.jumpSize t = dist (Function.leftLim x t) (x t) := by
  rfl

/-- The `jumpSize` of a constant càdlàg path is zero at every time. -/
@[simp] theorem jumpSize_const [PseudoMetricSpace E] (e : E) (t : ℝ≥0) :
    (const e).jumpSize t = 0 := by
  rw [jumpSize_apply, const_apply]
  rcases eq_or_neBot (𝓝[<] t) with ht | ht
  · rw [leftLim_eq_of_eq_bot _ ht, const_apply, dist_self]
  · have he : Tendsto (const e : ℝ≥0 → E) (𝓝[<] t) (𝓝 e) := by
      exact tendsto_const_nhds.congr (fun s ↦ (const_apply e s).symm)
    have hlim : Tendsto (const e : ℝ≥0 → E) (𝓝[<] t)
        (𝓝 (Function.leftLim (const e) t)) := tendsto_leftLim_of_tendsto ⟨e, he⟩
    exact Metric.inseparable_iff.mp (tendsto_nhds_unique_inseparable hlim he)

end Cadlag
end TauCeti
