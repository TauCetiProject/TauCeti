/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Inertia.Index
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Why cyclic order matters for the inertia index

Reversing the last pairing in the inertia form reverses its signature. For the vertical,
horizontal and slope minus one lines this gives signature `-1` in place of `1`.
-/

public section

open QuadraticMap

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (σ : SymplecticForm V)
  (L₁ L₂ L₃ : Submodule ℝ V)

/-- The form obtained by pairing the three components in increasing index order.
Negating the middle component reverses the first two terms, so an overall minus sign
reverses only the last pairing. -/
noncomputable def noncyclicForm : QuadraticForm ℝ (L₁ × L₂ × L₃) :=
  -(σ.inertiaForm L₁ L₂ L₃).comp
    ((LinearEquiv.refl ℝ L₁).prodCongr
      ((LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ L₃))).toLinearMap

/-- The final term pairs the first component with the third. -/
theorem noncyclicForm_apply (x : L₁ × L₂ × L₃) :
    σ.noncyclicForm L₁ L₂ L₃ x = σ x.1 x.2.1 + σ x.2.1 x.2.2 + σ x.1 x.2.2 := by
  change -σ.inertiaForm L₁ L₂ L₃ (x.1, -x.2.1, x.2.2) = _
  simp only [inertiaForm_apply, Submodule.coe_neg, map_neg, LinearMap.neg_apply]
  linear_combination σ.neg_eq x.2.2 x.1

/-- Reversing one pairing negates the inertia index, even for arbitrary subspaces. -/
theorem signature_noncyclicForm :
    (sigPos (σ.noncyclicForm L₁ L₂ L₃) : ℤ) - sigNeg (σ.noncyclicForm L₁ L₂ L₃) =
      -σ.inertiaIndex L₁ L₂ L₃ := by
  have h : (σ.noncyclicForm L₁ L₂ L₃).Equivalent (-σ.inertiaForm L₁ L₂ L₃) :=
    ⟨⟨(LinearEquiv.refl ℝ L₁).prodCongr
      ((LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ L₃)), fun _ ↦ rfl⟩⟩
  rw [h.sigPos_eq, h.sigNeg_eq, sigPos_neg, sigNeg_neg, inertiaIndex_def]
  ring

variable {σ}

/-- For the graph of the differential of `-x²/2`, the noncyclic convention gives
`σ(v,w) (ab + bc + ca)` on the indicated generators, of signature `-1` for positive pairing. -/
theorem signature_noncyclicForm_sub {v w : V} (h : 0 < σ v w) :
    let Q := σ.noncyclicForm (ℝ ∙ v) (ℝ ∙ w) (ℝ ∙ (w - v))
    (sigPos Q : ℤ) - sigNeg Q = -1 := by
  have hp : (σ.rescale (σ v w)⁻¹ (inv_pos.mpr h).ne') v (w - v) = 1 := by
    simp [self_eq_zero, h.ne']
  have hi := inertiaIndex_span_singleton_add_eq_neg_one hp
  rw [inertiaIndex_rescale_of_pos σ _ _ _ (inv_pos.mpr h), add_sub_cancel] at hi
  dsimp only
  rw [signature_noncyclicForm, inertiaIndex_swap_right, neg_neg, hi]

end TauCeti.SymplecticForm
