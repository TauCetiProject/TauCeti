/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Inertia.Index
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Inertia index of lines in a symplectic plane

With vertical vector `v` and horizontal vector `w` satisfying `σ v w = 1`, the graph of
the differential of `t x² / 2` has direction `t • v + w`. The triple consisting of the
vertical and the graphs of slopes `s, t` has index `+1` for decreasing slopes and `-1`
for increasing slopes. The formulas also cover a degenerate plane and reversed orientation.
-/

public section

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (σ : SymplecticForm V)

/-- The index for the two axes and their diagonal is minus the sign of the pairing.
If the axes are symplectically orthogonal, the entire inertia form vanishes. -/
theorem inertiaIndex_span_add (v w : V) :
    σ.inertiaIndex (ℝ ∙ v) (ℝ ∙ w) (ℝ ∙ (v + w)) =
      if σ v w < 0 then 1 else if 0 < σ v w then -1 else 0 := by
  have normalize (h : σ v w ≠ 0) :=
    inertiaIndex_span_singleton_add_eq_neg_one
      (σ := σ.rescale (σ v w)⁻¹ (inv_ne_zero h)) (e₀ := v) (e₁ := w)
      (by rw [rescale_apply, inv_mul_cancel₀ h])
  rcases lt_trichotomy (σ v w) 0 with h | h | h
  · have hn := normalize h.ne
    rw [inertiaIndex_rescale_of_neg σ _ _ _ (inv_lt_zero.mpr h)] at hn
    rw [ite_eq_left h]
    omega
  · have hz : σ.inertiaForm (ℝ ∙ v) (ℝ ∙ w) (ℝ ∙ (v + w)) = 0 := by
      ext ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hw : σ w v = 0 := by rw [← σ.neg_eq, h, neg_zero]
      simp [inertiaForm_apply, h, hw, self_eq_zero]
    simp [inertiaIndex_def, hz, h]
  · rw [ite_eq_right h.not_gt, ite_eq_left h, ← inertiaIndex_rescale_of_pos σ _ _ _ (inv_pos.mpr h)]
    exact normalize h.ne'

/-- For a vertical line and two graphs, the signed slope difference determines the
index. Taking `s = 0` and `t = ±1` gives the two quadratic test functions on the line. -/
theorem inertiaIndex_vertical_graphs (v w : V) (s t : ℝ) :
    σ.inertiaIndex (ℝ ∙ v) (ℝ ∙ (s • v + w)) (ℝ ∙ (t • v + w)) =
      if (t - s) * σ v w < 0 then 1 else if 0 < (t - s) * σ v w then -1 else 0 := by
  by_cases h : t = s
  · simp [h]
  have he := σ.inertiaIndex_span_add ((t - s) • v) (s • v + w)
  rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)),
    ← add_assoc, ← add_smul, sub_add_cancel] at he
  simpa [self_eq_zero] using he

end TauCeti.SymplecticForm
