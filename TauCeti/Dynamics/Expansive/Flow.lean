/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Algebra.AddCircle

/-!
# Bowen–Walters expansiveness for real flows

Two orbits that stay uniformly close under a continuous reparametrization fixing time zero
must differ by a small time shift. This condition is invariant under topological conjugacy
on compact metric spaces.

Translation at unit speed on a circle is expansive (`AddCircle.isExpansiveFlow`), while the
identity flow is not expansive on any space with a non-isolated point
(`TauCeti.not_isExpansiveFlow_id`), in particular not on a circle
(`AddCircle.not_isExpansiveFlow_id`).

## References

* R. Bowen and P. Walters, *Expansive one-parameter flows*, J. Differential Equations 12
  (1972), 180–193.
-/

public section

open Filter Topology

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

/-- The identity flow is not expansive on a space with a non-isolated point: points arbitrarily
close to it stay close forever without lying on its orbit. -/
theorem not_isExpansiveFlow_id (x : X) [(𝓝[≠] x).NeBot] :
    ¬ IsExpansiveFlow (Flow.id ℝ X) := by
  intro h
  obtain ⟨δ, hδ, hsep⟩ := h 1 one_pos
  obtain ⟨y, hyx, hy⟩ :=
    Filter.nonempty_of_mem (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hδ) : _ ∈ 𝓝[≠] x)
  obtain ⟨u, -, rfl⟩ := hsep x y id continuous_id rfl fun t ↦ by
    simpa [dist_comm] using Metric.mem_ball.1 hy
  exact hyx rfl

end TauCeti

namespace AddCircle

open TauCeti

/-- A flow on the circle `AddCircle p` translating at unit speed is expansive: two points closer
than `ε` already differ by a time shift shorter than `ε`. -/
theorem isExpansiveFlow {p : ℝ} {f : Flow ℝ (AddCircle p)} (hf : ∀ t x, f t x = x + t) :
    IsExpansiveFlow f := by
  intro ε hε
  refine ⟨ε, hε, fun x y s _ hs₀ h ↦ ?_⟩
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (y - x)
  refine ⟨z - round (p⁻¹ * z) * p, ?_, ?_⟩
  · have := h 0
    rwa [hs₀, f.map_zero_apply, f.map_zero_apply, dist_comm, dist_eq_norm, ← hz, norm_eq] at this
  · rw [hf, coe_sub, ← zsmul_eq_mul, coe_zsmul, coe_period, zsmul_zero, sub_zero, hz,
      add_sub_cancel]

/-- The identity flow on the circle `AddCircle p` is not expansive. -/
theorem not_isExpansiveFlow_id (p : ℝ) : ¬ IsExpansiveFlow (Flow.id ℝ (AddCircle p)) :=
  TauCeti.not_isExpansiveFlow_id (0 : AddCircle p)

end AddCircle
