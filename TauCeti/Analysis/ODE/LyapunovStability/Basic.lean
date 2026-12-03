/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.ODE.Transform

/-!
# Forward solutions and Lyapunov stability

`TauCeti.forwardSolutions` uses `IsIntegralCurveOn` to describe trajectories of
`x′ = f x` from a prescribed initial point on nonnegative time.
Restarting a forward solution at a nonnegative time gives a forward solution
from the point reached at that time. Every complete integral curve with the prescribed initial
value belongs to the forward-solution set. `TauCeti.IsLyapunovStable` requires existence
and uniform closeness of forward solutions from sufficiently close initial points.
`TauCeti.IsLyapunovStable.eq_zero` shows that a stable point is an equilibrium.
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

/-- A point `x₀` is Lyapunov stable for `f` if, for every `ε > 0`, all sufficiently close
initial points admit forward solutions and every such solution stays within distance
`ε` of `x₀` at all nonnegative times. See Teschl, *Ordinary Differential Equations and
Dynamical Systems*, §6.5. -/
def IsLyapunovStable (f : E → E) (x₀ : E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, dist x x₀ < δ →
    (forwardSolutions f x).Nonempty ∧
      ∀ γ ∈ forwardSolutions f x, ∀ t ≥ 0, dist (γ t) x₀ < ε

/-- A Lyapunov stable point `x` of `f` is an equilibrium: its forward solutions
stay at `x`, so their derivative at time zero vanishes. -/
theorem IsLyapunovStable.eq_zero (h : IsLyapunovStable f x) : f x = 0 := by
  obtain ⟨δ, hδ, hnear⟩ := h 1 zero_lt_one
  have hex : (forwardSolutions f x).Nonempty := (hnear x (by simpa only [dist_self])).1
  obtain ⟨γ, hγ⟩ := hex
  have hconst : ∀ t ∈ Set.Ici (0 : ℝ), γ t = x := by
    intro t ht
    by_contra hne
    obtain ⟨η, hη, hclose⟩ := h (dist (γ t) x) (dist_pos.mpr hne)
    have hxx : dist x x < η := by simpa only [dist_self]
    exact (lt_irrefl _) ((hclose x hxx).2 γ hγ t (Set.mem_Ici.mp ht))
  have hzero : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hderiv : HasDerivWithinAt γ (f x) (Set.Ici 0) 0 := by
    obtain ⟨hinit, hcurve⟩ := mem_forwardSolutions_iff.mp hγ
    simpa only [hinit] using hcurve 0 hzero
  have hderiv_zero : HasDerivWithinAt γ 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Set.Ici 0) x).congr_of_mem hconst hzero
  have hdiff : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici 0
  exact (hderiv.derivWithin hdiff).symm.trans (hderiv_zero.derivWithin hdiff)

end TauCeti
