/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Analysis.ODE.LyapunovStability.Basic

/-!
# Complete orbits of autonomous ODEs

`TauCeti.completeOrbitSet` uses `IsIntegralCurve` to select the points of a set that lie
on a complete trajectory contained in that set. `TauCeti.mem_completeOrbitSet_iff`
characterizes membership; `TauCeti.completeOrbitSet_subset` and `TauCeti.completeOrbitSet_monotone`
give containment and monotonicity. Since a complete integral curve is a forward solution,
`TauCeti.completeOrbitSet_subset_singleton` shows `completeOrbitSet f S ⊆ {x₀}` when every forward
solution that stays in `S` starts at `x₀`.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `completeOrbitSet f S` consists of the points reached at time zero by integral curves
of the autonomous field `f` defined for all real times and staying in `S` at every time. -/
def completeOrbitSet (f : E → E) (S : Set E) : Set E :=
  {x | ∃ γ : ℝ → E, γ 0 = x ∧ IsIntegralCurve γ (fun _ ↦ f) ∧ ∀ t, γ t ∈ S}

/-- Membership in `completeOrbitSet f S` is witnessed by a complete integral curve
through `x` at time zero with all values in `S`. -/
@[simp]
theorem mem_completeOrbitSet_iff {f : E → E} {S : Set E} {x : E} :
    x ∈ completeOrbitSet f S ↔
      ∃ γ : ℝ → E, γ 0 = x ∧ IsIntegralCurve γ (fun _ ↦ f) ∧ ∀ t, γ t ∈ S :=
  Iff.rfl

/-- Every point of `completeOrbitSet f S` belongs to `S`. -/
theorem completeOrbitSet_subset (f : E → E) (S : Set E) : completeOrbitSet f S ⊆ S := by
  intro x hx
  obtain ⟨γ, rfl, _, hS⟩ := mem_completeOrbitSet_iff.mp hx
  exact hS 0

/-- Enlarging `S` preserves membership in `completeOrbitSet f S`. -/
theorem completeOrbitSet_monotone (f : E → E) : Monotone (completeOrbitSet f) := by
  intro S T hST x hx
  obtain ⟨γ, h₀, hγ, hS⟩ := mem_completeOrbitSet_iff.mp hx
  have hT : ∀ t, γ t ∈ T := fun t ↦ hST (hS t)
  exact mem_completeOrbitSet_iff.mpr ⟨γ, h₀, hγ, hT⟩

/-- If no forward solution of `x′ = f x` that stays in `S` starts at a point other than `x₀`, then
no point other than `x₀` lies on a solution defined for all real times that stays in `S`. -/
theorem completeOrbitSet_subset_singleton {f : E → E} {S : Set E} {x₀ : E}
    (h : ∀ x, ∀ γ ∈ forwardSolutions f x, (∀ t ≥ 0, γ t ∈ S) → x = x₀) :
    completeOrbitSet f S ⊆ {x₀} := by
  intro y hy
  obtain ⟨η, rfl, hη, hS⟩ := mem_completeOrbitSet_iff.mp hy
  exact h _ η (mem_forwardSolutions_of_isIntegralCurve hη rfl) fun t _ ↦ hS t

end TauCeti
