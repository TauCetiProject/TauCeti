/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Dynamics.Flow.Basic
public import TauCeti.Dynamics.Flow.Conjugacy
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Algebra.AddCircle

/-!
# Bowen–Walters expansiveness for real flows

Two orbits that stay uniformly close under a continuous reparametrization fixing time zero
must differ by a small time shift. This condition is invariant under topological conjugacy
on compact metric spaces, and under time reversal and constant nonzero time changes
(`TauCeti.isExpansiveFlow_reverse_iff`, `TauCeti.isExpansiveFlow_timeChange_iff`). A fixed point of
an expansive flow is an isolated point of the space
(`TauCeti.IsExpansiveFlow.isOpen_singleton_of_forall_apply_eq`).

Translation at unit speed on a circle is expansive (`AddCircle.isExpansiveFlow`), while the
identity flow is not expansive on any space with a non-isolated point
(`TauCeti.not_isExpansiveFlow_id`), in particular not on a circle
(`AddCircle.not_isExpansiveFlow_id`).

## References

* R. Bowen and P. Walters, *Expansive one-parameter flows*, J. Differential Equations 12
  (1972), 180–193.
-/

public section

open Filter Set Topology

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

/-- An injective uniformly continuous map intertwining two flows pulls flow expansiveness back
from its target. It need not be surjective, so this also covers restriction to an invariant
subset. -/
theorem IsExpansiveFlow.of_semiconj (hf : IsExpansiveFlow f) {φ : Y → X}
    (hφ : Function.Injective φ) (huc : UniformContinuous φ)
    (h : ∀ t : ℝ, Function.Semiconj φ (g t) (f t)) : IsExpansiveFlow g := by
  apply isExpansiveFlow_iff.2
  intro ε hε
  obtain ⟨δ, hδ, hsep⟩ := isExpansiveFlow_iff.1 hf ε hε
  obtain ⟨η, hη, hdist⟩ := Metric.uniformContinuous_iff.1 huc δ hδ
  refine ⟨η, hη, fun x y s hs hs₀ hxy ↦ ?_⟩
  obtain ⟨u, hu, hshift⟩ := hsep (φ x) (φ y) s hs hs₀ (fun t ↦ by
    rw [← h, ← h]
    exact hdist (hxy t))
  exact ⟨u, hu, hφ (by rwa [h])⟩

/-- A conjugacy with a uniformly continuous inverse preserves flow expansiveness. -/
theorem IsExpansiveFlow.of_conjugacy (hf : IsExpansiveFlow f) (e : X ≃ₜ Y)
    (he : Flow.IsSemiconjugacy e f g) (huc : UniformContinuous e.symm) :
    IsExpansiveFlow g :=
  hf.of_semiconj e.symm.injective huc (e.map_flow_symm he)

/-- Conjugate real flows on compact spaces are simultaneously Bowen–Walters expansive. -/
theorem isExpansiveFlow_iff_of_conjugacy [CompactSpace X] (e : X ≃ₜ Y)
    (he : Flow.IsSemiconjugacy e f g) :
    IsExpansiveFlow f ↔ IsExpansiveFlow g :=
  have := e.compactSpace
  ⟨fun hf ↦ hf.of_conjugacy e he (CompactSpace.uniformContinuous_of_continuous e.symm.continuous),
    fun hg ↦ hg.of_semiconj e.injective
      (CompactSpace.uniformContinuous_of_continuous e.continuous) he.semiconj⟩

/-- Expansiveness passes to a constant nonzero time change. -/
theorem IsExpansiveFlow.timeChange (h : IsExpansiveFlow f) {a : ℝ} (ha : a ≠ 0) :
    IsExpansiveFlow (f.timeChange a) := by
  refine isExpansiveFlow_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hsep⟩ := isExpansiveFlow_iff.1 h (|a| * ε) (mul_pos (abs_pos.2 ha) hε)
  refine ⟨δ, hδ, fun x y s hs hs₀ hxy ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := hsep x y (fun t ↦ a * s (t / a))
    (continuous_const.mul (hs.comp (continuous_id.div_const a))) (by simp [hs₀]) fun t ↦ by
      simpa [mul_div_cancel₀ _ ha] using hxy (t / a)
  refine ⟨u / a, ?_, by simp [mul_div_cancel₀ _ ha]⟩
  rwa [abs_div, div_lt_iff₀' (abs_pos.2 ha)]

/-- A flow is expansive iff its time change by a nonzero constant is. -/
@[simp]
theorem isExpansiveFlow_timeChange_iff {a : ℝ} (ha : a ≠ 0) :
    IsExpansiveFlow (f.timeChange a) ↔ IsExpansiveFlow f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.timeChange ha⟩
  have h' := h.timeChange (inv_ne_zero ha)
  have : (f.timeChange a).timeChange a⁻¹ = f := by
    ext t x
    simp [mul_inv_cancel_left₀ ha]
  rwa [this] at h'

/-- A flow is expansive iff its time reversal is. -/
@[simp]
theorem isExpansiveFlow_reverse_iff : IsExpansiveFlow f.reverse ↔ IsExpansiveFlow f := by
  rw [f.reverse_eq_timeChange_neg_one, isExpansiveFlow_timeChange_iff (by simp)]

/-- **Fixed points of an expansive flow are isolated** in the ambient space (Bowen–Walters). -/
theorem IsExpansiveFlow.isOpen_singleton_of_forall_apply_eq (h : IsExpansiveFlow f) {x : X}
    (hx : ∀ t, f t x = x) : IsOpen {x} := by
  obtain ⟨δ, hδ, hsep⟩ := isExpansiveFlow_iff.1 h 1 one_pos
  refine Metric.isOpen_iff.2 fun z hz ↦ ⟨δ, hδ, fun y hy ↦ ?_⟩
  obtain rfl := mem_singleton_iff.1 hz
  -- Compare the orbit of `y`, stopped at time zero, with the constant orbit of the fixed point.
  obtain ⟨u, -, rfl⟩ := hsep z y (fun _ ↦ 0) continuous_const rfl fun t ↦ by
    simpa [hx, dist_comm] using hy
  exact hx u

/-- The identity flow is not expansive on a space with a non-isolated point, since all its points
are fixed. -/
theorem not_isExpansiveFlow_id (x : X) [hx : (𝓝[≠] x).NeBot] :
    ¬ IsExpansiveFlow (Flow.id ℝ X) := fun h ↦
  hx.ne <| (isOpen_singleton_iff_punctured_nhds x).1 <|
    h.isOpen_singleton_of_forall_apply_eq fun _ ↦ rfl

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
  · rw [← norm_eq, hz, ← dist_eq_norm, dist_comm]
    simpa [hs₀] using h 0
  · simp [hf, hz, coe_period]

/-- The identity flow on the circle `AddCircle p` is not expansive. -/
theorem not_isExpansiveFlow_id (p : ℝ) : ¬ IsExpansiveFlow (Flow.id ℝ (AddCircle p)) :=
  TauCeti.not_isExpansiveFlow_id (0 : AddCircle p)

end AddCircle
