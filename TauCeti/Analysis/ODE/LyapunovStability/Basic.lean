/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.ODE.Transform

/-!
# Forward solutions of autonomous differential equations

`TauCeti.forwardSolutions` is the set of trajectories from a prescribed initial point on
nonnegative time. Stability of an equilibrium of `x′ = f x` is quantified over these
trajectories. Restarting a forward solution at a nonnegative time gives a forward solution
from the point reached at that time. Every complete integral curve with the prescribed initial
value belongs to the forward-solution set.
-/

public section

open scoped Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curves `γ` starting at `x` that solve `γ' = f ∘ γ` on `Set.Ici 0`.
No equation is imposed at negative times. -/
def forwardSolutions (f : E → E) (x : E) : Set (ℝ → E) :=
  {γ | γ 0 = x ∧ IsIntegralCurveOn γ (fun _ ↦ f) (Set.Ici 0)}

variable {f : E → E} {x : E} {γ : ℝ → E}

/-- Membership in `forwardSolutions f x` means having initial value `x` and being an
integral curve of `f` on `Set.Ici 0`. -/
@[simp]
theorem mem_forwardSolutions_iff :
    γ ∈ forwardSolutions f x ↔ γ 0 = x ∧ IsIntegralCurveOn γ (fun _ ↦ f) (Set.Ici 0) :=
  Iff.rfl

/-- Restarting a forward solution at a nonnegative time `s` gives a forward solution
starting at `γ s`. -/
theorem comp_add_mem_forwardSolutions (hγ : γ ∈ forwardSolutions f x) {s : ℝ} (hs : 0 ≤ s) :
    (fun t ↦ γ (t + s)) ∈ forwardSolutions f (γ s) := by
  have hcurve : IsIntegralCurveOn γ (fun _ ↦ f) (Set.Ici 0) :=
    (mem_forwardSolutions_iff.mp hγ).2
  have hsubset : Set.Ici (0 : ℝ) ⊆ -s +ᵥ Set.Ici (0 : ℝ) := by
    intro t ht
    simpa only [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, Set.mem_Ici]
      using add_nonneg hs (Set.mem_Ici.mp ht)
  exact mem_forwardSolutions_iff.mpr ⟨by simp only [zero_add], (hcurve.comp_add s).mono hsubset⟩

/-- A complete integral curve of the autonomous field `f` with initial value `x` is a
forward solution from `x`. -/
theorem mem_forwardSolutions_of_isIntegralCurve (hγ : IsIntegralCurve γ (fun _ ↦ f))
    (h₀ : γ 0 = x) : γ ∈ forwardSolutions f x :=
  mem_forwardSolutions_iff.mpr ⟨h₀, hγ.isIntegralCurveOn _⟩

end TauCeti
