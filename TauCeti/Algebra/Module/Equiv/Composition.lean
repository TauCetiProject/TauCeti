/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Conjugation of linear maps

Conjugating linear maps by linear equivalences preserves composition and identities.
In particular, composition is equivariant for the induced action on linear maps.

## Main results

* `LinearEquiv.conjugate_comp`: conjugation preserves composition.
* `LinearEquiv.conjugate_id`: conjugation preserves identity maps.

## References

* K. S. Brown, *Cohomology of Groups* (1982), Chapter V.
-/

public section

namespace LinearEquiv

variable {R U V W : Type*} [Semiring R]
  [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]

/-- Conjugation by linear automorphisms of three modules preserves composition of linear maps. -/
theorem conjugate_comp (eU : U ≃ₗ[R] U) (eV : V ≃ₗ[R] V) (eW : W ≃ₗ[R] W)
    (f : V →ₗ[R] W) (h : U →ₗ[R] V) :
    eW.toLinearMap ∘ₗ (f ∘ₗ h) ∘ₗ eU.symm.toLinearMap =
      (eW.toLinearMap ∘ₗ f ∘ₗ eV.symm.toLinearMap) ∘ₗ
        (eV.toLinearMap ∘ₗ h ∘ₗ eU.symm.toLinearMap) := by
  ext x
  simp

/-- Conjugation by a linear automorphism of a module preserves its identity map. -/
theorem conjugate_id (e : U ≃ₗ[R] U) :
    e.toLinearMap ∘ₗ LinearMap.id ∘ₗ e.symm.toLinearMap = LinearMap.id := by
  ext x
  simp

end LinearEquiv
