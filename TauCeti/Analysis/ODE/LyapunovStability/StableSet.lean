/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LyapunovStability.Basic
public import TauCeti.Dynamics.LyapunovStableSet

/-!
# Lyapunov stability of an equilibrium as stability of a set

`TauCeti.IsLyapunovStable f x₀` is the case of one point of the stability of sets
`TauCeti.IsLyapunovStableSet`: take the whole space as admissible data, `edist` as both distances,
`Set.Ici 0` as the time range, and as the solutions the forward solutions of `x′ = f x`, all of
them on `Set.Ici 0`. This is `TauCeti.isLyapunovStableSet_singleton_iff_isLyapunovStable`.
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {x₀ : E}

/-- A point `x₀` is Lyapunov stable for `f` exactly when `{x₀}` is a stable set for the forward
solutions of `x′ = f x`, taken as solutions on `Set.Ici 0` only, with every initial point
admissible and `edist` as both distances. -/
theorem isLyapunovStableSet_singleton_iff_isLyapunovStable :
    IsLyapunovStableSet (fun I γ ↦ I = Ici 0 ∧ IsIntegralCurveOn γ (fun _ ↦ f) (Ici 0))
      (Ici 0) univ edist edist {x₀} ↔ IsLyapunovStable f x₀ := by
  rw [isLyapunovStableSet_edist_iff (singleton_nonempty x₀), isLyapunovStable_iff]
  simp only [Metric.infDist_singleton, mem_univ, true_imp_iff, true_and]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall_congr' fun x ↦ imp_congr_right fun _ ↦ and_congr ?_ ?_
  · exact ⟨fun ⟨γ, hγ, hγ0⟩ ↦ ⟨γ, mem_forwardSolutions_iff.mpr ⟨hγ0, hγ⟩⟩,
      fun ⟨γ, hγ⟩ ↦ ⟨γ, (mem_forwardSolutions_iff.mp hγ).2, (mem_forwardSolutions_iff.mp hγ).1⟩⟩
  · refine ⟨fun H γ hγ t ht ↦ ?_, fun H I _ γ ⟨hI, hγ⟩ hγ0 t ht ↦ ?_⟩
    · obtain ⟨hγ0, hγc⟩ := mem_forwardSolutions_iff.mp hγ
      exact H (Ici 0) subset_rfl γ ⟨rfl, hγc⟩ hγ0 t ht
    · subst hI
      exact H γ (mem_forwardSolutions_iff.mpr ⟨hγ0, hγ⟩) t ht

end TauCeti
