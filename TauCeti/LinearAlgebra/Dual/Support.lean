/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Support
public import TauCeti.LinearAlgebra.Dual.Annihilator
public import TauCeti.LinearAlgebra.Dual.RightAction

/-!
# Support under transpose duality

Transpose-dual modules have the same annihilator, and hence the same support when both are
finitely generated over the acting commutative ring. `TauCeti.support_dual_eq` equips the actual
scalar dual with the precomposition action locally, so callers need not supply that action.

In particular, dualizing a finite Hecke module preserves its support, without a semisimple
action. The dual action transposes each operator without inverting the algebra element.

## References

* B. Edixhoven, *The weight in Serre's conjectures on modular forms*, Invent. Math. 109
  (1992), §7.5, for extraction of Hecke eigensystems in the weight-reduction argument.
-/

public section

namespace LinearEquiv

variable {k A M N : Type*} [CommSemiring k] [CommRing A]
  [AddCommGroup M] [Module k M] [Module A M]
  [AddCommGroup N] [Module k N] [Module A N]

/-- Finitely generated transpose-dual modules have the same support over the acting
commutative ring when the scalar dual separates points of the original module. -/
theorem support_eq_of_dual [Module.Projective k M] [Module.Finite A M] [Module.Finite A N]
    (e : N ≃ₗ[k] Module.Dual k M)
    (he : ∀ (a : A) (n : N) (m : M), e (a • n) m = e n (a • m)) :
    Module.support A N = Module.support A M := by
  rw [Module.support_eq_zeroLocus, Module.support_eq_zeroLocus, e.annihilator_eq_of_dual he]

end LinearEquiv

namespace TauCeti

/-- A finite-dimensional vector space and its scalar dual have the same support for the
transpose action of a commutative algebra. The action on the dual is installed only in this
statement; no global module instance is introduced. -/
theorem support_dual_eq (k A M : Type*) [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [Module.Finite k M] :
    let : Module A (Module.Dual k M) := Module.compHom _
      ((linearMapOpAction k M k).comp (RingEquiv.toOpposite A).toRingHom)
    Module.support A (Module.Dual k M) = Module.support A M := by
  let : Module A (Module.Dual k M) := Module.compHom _
    ((linearMapOpAction k M k).comp (RingEquiv.toOpposite A).toRingHom)
  have he (a : A) (φ : Module.Dual k M) (m : M) : (a • φ) m = φ (a • m) := by
    rw [MulAction.compHom_smul_def
      ((linearMapOpAction k M k).comp (RingEquiv.toOpposite A).toRingHom).toMonoidHom,
      Module.End.smul_def]
    simp [linearMapOpAction_apply_apply]
  let : IsScalarTower k A (Module.Dual k M) :=
    IsScalarTower.of_algebraMap_smul fun c φ ↦ by
      ext m
      simp [he, algebraMap_smul]
  have : Module.Finite A M := Module.Finite.of_restrictScalars_finite k A M
  have : Module.Finite A (Module.Dual k M) :=
    Module.Finite.of_restrictScalars_finite k A (Module.Dual k M)
  exact (LinearEquiv.refl k (Module.Dual k M)).support_eq_of_dual he

end TauCeti
