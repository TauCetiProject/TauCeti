/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Trace.Basic

/-!
# The trace of pullback by negation

On functions on a finite additive group without elements of order two, such as a finite vector
space of characteristic different from two, pullback by negation has trace one: among the delta
functions only the delta function at zero is fixed.
This nonzero trace fixes the scalar ambiguity of parity in the finite Weil representation.
-/

public section

namespace LinearMap

/-- Pullback by negation on functions on a finite additive group has trace one if the group has no
nonzero element of order two, that is, if multiplication by two is injective. In particular this
applies to finite vector spaces in characteristic not two. -/
theorem trace_funLeft_neg (K : Type*) {X : Type*} [CommSemiring K] [AddCommGroup X] [Finite X]
    (h2 : ∀ x : X, x + x = 0 → x = 0) :
    trace K (X → K) (funLeft K K (fun x : X ↦ -x)) = 1 := by
  classical
  let := Fintype.ofFinite X
  have hneg (x : X) : -x = x ↔ x = 0 := by
    refine ⟨fun hx ↦ h2 x ?_, by rintro rfl; simp⟩
    simpa only [hx] using neg_add_cancel x
  rw [trace_eq_natCard_of_apply_basis_eq (Pi.basisFun K X) (π := fun x ↦ -x) ?_]
  · simp [hneg]
  · intro x
    ext y
    simp [Pi.basisFun_apply, Pi.single_apply, neg_eq_iff_eq_neg]

end LinearMap
