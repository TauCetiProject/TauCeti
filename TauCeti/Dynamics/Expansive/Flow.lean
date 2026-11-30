/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Bowen–Walters expansiveness for real flows

Two orbits that stay uniformly close under a continuous reparametrization fixing time zero
must differ by a small time shift. This condition is invariant under topological conjugacy
on compact metric spaces.

## References

* R. Bowen and P. Walters, *Expansive one-parameter flows*, J. Differential Equations 12
  (1972), 180–193.
-/

public section

namespace TauCeti

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {f : Flow ℝ X} {g : Flow ℝ Y}

/-- Bowen–Walters expansiveness of a real flow. Closeness after a continuous change of time
fixing zero forces the initial points to be a small time shift apart on one orbit. -/
def IsExpansiveFlow (f : Flow ℝ X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (x y : X) (s : ℝ → ℝ), Continuous s → s 0 = 0 →
    (∀ t, dist (f t x) (f (s t) y) < δ) → ∃ u : ℝ, |u| < ε ∧ y = f u x

theorem isExpansiveFlow_iff :
    IsExpansiveFlow f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ (x y : X) (s : ℝ → ℝ), Continuous s → s 0 = 0 →
        (∀ t, dist (f t x) (f (s t) y) < δ) → ∃ u : ℝ, |u| < ε ∧ y = f u x :=
  Iff.rfl

/-- A conjugacy with a uniformly continuous inverse preserves flow expansiveness. -/
theorem IsExpansiveFlow.of_conjugacy (hf : IsExpansiveFlow f) (e : X ≃ₜ Y)
    (he : ∀ t : ℝ, Function.Semiconj e (f t) (g t)) (huc : UniformContinuous e.symm) :
    IsExpansiveFlow g := by
  apply isExpansiveFlow_iff.2
  intro ε hε
  obtain ⟨δ, hδ, hsep⟩ := isExpansiveFlow_iff.1 hf ε hε
  obtain ⟨η, hη, hdist⟩ := Metric.uniformContinuous_iff.1 huc δ hδ
  refine ⟨η, hη, fun x y s hs hs₀ hxy ↦ ?_⟩
  have hconj (t : ℝ) (z : Y) : e.symm (g t z) = f t (e.symm z) :=
    e.injective (by simpa using (he t (e.symm z)).symm)
  obtain ⟨u, hu, hshift⟩ := hsep (e.symm x) (e.symm y) s hs hs₀ (fun t ↦ by
    rw [← hconj, ← hconj]
    exact hdist (hxy t))
  exact ⟨u, hu, e.symm.injective (by rwa [hconj])⟩

/-- Conjugate real flows on compact spaces are simultaneously Bowen–Walters expansive. -/
theorem isExpansiveFlow_iff_of_conjugacy [CompactSpace X] [CompactSpace Y] (e : X ≃ₜ Y)
    (he : ∀ t : ℝ, Function.Semiconj e (f t) (g t)) :
    IsExpansiveFlow f ↔ IsExpansiveFlow g := by
  refine ⟨fun hf ↦ hf.of_conjugacy e he
    (CompactSpace.uniformContinuous_of_continuous e.symm.continuous),
    fun hg ↦ hg.of_conjugacy e.symm (fun t z ↦ ?_)
      (CompactSpace.uniformContinuous_of_continuous e.continuous)⟩
  exact e.injective (by simpa using (he t (e.symm z)).symm)

end TauCeti
