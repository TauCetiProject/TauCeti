/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Unitization.NonAssoc
public import Mathlib.LinearAlgebra.Trace
import TauCeti.Algebra.Algebra.Unitization
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# Trace of left multiplication in a unitization

For an element of the original algebra, left multiplication on the unitization
factors through the original algebra. Cyclicity of trace therefore identifies the
two multiplication traces when the algebra is free over its scalars.
-/

public section

namespace Unitization

/-- Adjoining a unit preserves the trace of left multiplication by an element of a
nonassociative algebra that is free over its commutative base ring. -/
@[simp]
theorem trace_mulLeft_inr (R : Type*) {A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [Module.Free R A] (x : A) :
    LinearMap.trace R (Unitization R A) (LinearMap.mulLeft R (x : Unitization R A)) =
      LinearMap.trace R A (LinearMap.mulLeft R x) := by
  by_cases h : Module.Finite R A
  · let f := sndHom R R A ∘ₗ LinearMap.mulLeft R (x : Unitization R A)
    have h₁ : inrHom R R A ∘ₗ f = LinearMap.mulLeft R (x : Unitization R A) := by
      apply LinearMap.ext
      intro y
      simp only [f, LinearMap.comp_apply, inrHom_apply, sndHom_apply, LinearMap.mulLeft_apply]
      exact inr_snd_of_fst_eq_zero (by simp)
    have h₂ : f ∘ₗ inrHom R R A = LinearMap.mulLeft R x := by
      apply LinearMap.ext
      intro y
      simp only [f, LinearMap.comp_apply, inrHom_apply, sndHom_apply, LinearMap.mulLeft_apply,
        ← inr_mul, snd_inr]
    rw [← h₁, ← h₂, LinearMap.trace_comp_comm']
  · have hu : ¬Module.Finite R (Unitization R A) := fun hfin ↦
      h (Module.Finite.of_surjective (sndHom R R A) fun a ↦ ⟨a, by simp⟩)
    simp only [TauCeti.LinearMap.trace_eq_zero_of_not_finite hu,
      TauCeti.LinearMap.trace_eq_zero_of_not_finite h, LinearMap.zero_apply]

end Unitization
