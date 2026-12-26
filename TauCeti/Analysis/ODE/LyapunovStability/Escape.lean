/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LyapunovStability.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.ODE.APrioriBound
import TauCeti.Analysis.ODE.ExistUnique

/-!
# Instability of a `C¹` field through escaping solutions

`TauCeti.not_isLyapunovStable_iff` describes the failure of Lyapunov stability for an arbitrary
field: arbitrarily close to the point there are initial points with no forward solution at all, or
with a forward solution that reaches a fixed distance `ε` at a positive time. For a continuously
differentiable field on a proper space the first alternative is a case of the second, once
solutions on bounded time intervals are allowed. A point with no forward solution has solutions on
bounded intervals `[0, T)` that leave every compact set, by the a priori bound
`ContDiff.exists_isIntegralCurveOn_Ici_of_isCompact`, so in particular they leave the closed ball of
radius `ε`. Conversely, by uniqueness of solutions of a `C¹` field, a solution on `[0, T)` from a
point that has a forward solution is the restriction of that forward solution.

`TauCeti.not_isLyapunovStable_iff_of_contDiff` therefore characterizes instability of a `C¹`
field by a single condition: for some `ε > 0`, arbitrarily close to the point there are initial
points whose solution on some interval `[0, T)` reaches distance at least `ε` at a positive time.
This is the definition of instability in Sontag's book, and it is the form in which a proof of
instability exhibits escaping solutions without having to construct forward solutions first.

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, second
  edition, Texts in Applied Mathematics 6, Springer, 1998, Definition 5.8.6.
-/

public section

open Metric Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {f : E → E} {x : E}

-- Keep this out of the simp set so simplification does not expand instability into quantifiers.
/-- **Instability through escaping solutions.** Let `f` be a continuously differentiable vector
field on a proper real normed space, for instance a finite-dimensional one. A point `x` fails to
be Lyapunov stable exactly when there is `ε > 0` such that arbitrarily close to `x` there are
initial points `y` with a solution of `x′ = f x` on some interval `[0, T)`, starting at `y`, that
reaches distance at least `ε` from `x` at a positive time. Initial points without any forward
solution are covered, since their solutions on bounded intervals leave every compact set. See
Sontag, *Mathematical Control Theory*, Definition 5.8.6. -/
theorem not_isLyapunovStable_iff_of_contDiff (hf : ContDiff ℝ 1 f) :
    ¬ IsLyapunovStable f x ↔ ∃ ε > 0, ∀ δ > 0, ∃ y, dist y x < δ ∧
      ∃ T > 0, ∃ γ : ℝ → E, γ 0 = y ∧ IsIntegralCurveOn γ (fun _ ↦ f) (Ico 0 T) ∧
        ∃ t ∈ Ioo 0 T, ε ≤ dist (γ t) x := by
  constructor
  · intro h
    obtain ⟨ε, hε, hesc⟩ := not_isLyapunovStable_iff.mp h
    refine ⟨ε, hε, fun δ hδ ↦ ?_⟩
    -- Start inside the ball of radius `ε`, so that leaving the closed ball takes positive time.
    obtain ⟨y, hy, hnone | ⟨γ, hγ, t, ht, hfar⟩⟩ := hesc (min δ ε) (lt_min hδ hε)
    · refine ⟨y, hy.trans_le (min_le_left _ _), ?_⟩
      -- Without a forward solution, some solution on a bounded interval leaves `closedBall x ε`.
      by_contra hcon
      have hbound : ∀ T, 0 < T → ∀ γ : ℝ → E, IsIntegralCurveOn γ (fun _ ↦ f) (Ico 0 T) →
          γ 0 = y → MapsTo γ (Ico 0 T) (closedBall x ε) := by
        intro T hT γ hγ hγ₀ s hs
        rw [mem_closedBall]
        rcases hs.1.eq_or_lt with rfl | hs₀
        · exact hγ₀ ▸ (hy.trans_le (min_le_right _ _)).le
        · exact (not_le.mp fun hle ↦ hcon ⟨T, hT, γ, hγ₀, hγ, s, ⟨hs₀, hs.2⟩, hle⟩).le
      obtain ⟨γ, hγ₀, hγ⟩ :=
        hf.exists_isIntegralCurveOn_Ici_of_isCompact (isCompact_closedBall x ε) hbound
      exact (eq_empty_iff_forall_notMem.mp hnone) γ (mem_forwardSolutions_iff.mpr ⟨hγ₀, hγ⟩)
    · obtain ⟨hγ₀, hγ⟩ := mem_forwardSolutions_iff.mp hγ
      exact ⟨y, hy.trans_le (min_le_left _ _), t + 1, by linarith, γ, hγ₀,
        hγ.mono Ico_subset_Ici_self, t, ⟨ht, lt_add_one t⟩, hfar⟩
  · rintro ⟨ε, hε, hesc⟩ hstable
    obtain ⟨δ, hδ, hclose⟩ := isLyapunovStable_iff.mp hstable ε hε
    obtain ⟨y, hy, T, hT, γ, hγ₀, hγ, t, ht, hfar⟩ := hesc δ hδ
    obtain ⟨η, hη⟩ := (hclose y hy).1
    obtain ⟨hη₀, hηc⟩ := mem_forwardSolutions_iff.mp hη
    -- On `[0, T)` the escaping solution is the restriction of the forward solution `η`.
    have heq : EqOn γ η (Ico 0 T) := hγ.eqOn_of_contDiffAt (hηc.mono Ico_subset_Ici_self)
      isPreconnected_Ico (fun _ _ ↦ hf.contDiffAt) (left_mem_Ico.mpr hT) (hγ₀.trans hη₀.symm)
    rw [heq ⟨ht.1.le, ht.2⟩] at hfar
    exact not_lt_of_ge hfar ((hclose y hy).2 η hη t ht.1.le)

end TauCeti
