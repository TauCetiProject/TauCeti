/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.Annihilator
public import TauCeti.LinearAlgebra.Dual.RightAction
public import TauCeti.RingTheory.Artinian.Socle
import TauCeti.Algebra.Algebra.Tower

/-!
# Joint eigencharacters under transpose duality

A commutative algebra action and its transpose dual have the same occurring scalar-valued
characters when the operator image is Artinian. This transfers characters extracted from a
dual Hecke module back to the original module without a semisimple action.

The final theorem uses the actual scalar dual and `LinearMap.dualMap`, so no choice of a dual
module action is required of its callers. Precomposition transposes each operator without
inverting the algebra element.

## References

* B. Edixhoven, *The weight in Serre's conjectures on modular forms*, Invent. Math. 109
  (1992), §7.5, for extraction of Hecke eigensystems in the weight-reduction argument.
-/

public section

namespace LinearEquiv

variable {k A M N : Type*} [Field k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module A N]

/-- A character occurs on a module if and only if it occurs on its transpose dual, provided
the acting commutative algebra modulo the annihilator is Artinian. Neither semisimplicity nor
finite-dimensionality is needed. -/
theorem exists_ne_zero_forall_smul_eq_smul_iff_of_dual
    [IsArtinianRing (A ⧸ Module.annihilator A M)]
    (e : N ≃ₗ[k] Module.Dual k M)
    (he : ∀ (a : A) (n : N) (m : M), e (a • n) m = e n (a • m)) (χ : A →ₐ[k] k) :
    (∃ n : N, n ≠ 0 ∧ ∀ a : A, a • n = χ a • n) ↔
      ∃ m : M, m ≠ 0 ∧ ∀ a : A, a • m = χ a • m := by
  let : IsScalarTower k A N := IsScalarTower.of_algebraMap_smul fun c n ↦ by
    apply e.injective
    ext m
    simp [he, algebraMap_smul]
  have : IsArtinianRing (A ⧸ Module.annihilator A N) := by
    rw [e.annihilator_eq_of_dual he]
    infer_instance
  rw [χ.exists_ne_zero_forall_smul_eq_smul_iff_annihilator_le,
    χ.exists_ne_zero_forall_smul_eq_smul_iff_annihilator_le, e.annihilator_eq_of_dual he]

end LinearEquiv

namespace AlgHom

variable {k A M : Type*} [Field k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module k M]

/-- A character occurs in a representation exactly when it occurs for the transposed
operators on the scalar dual, provided the operator image is Artinian. The presenting algebra
and the representation space need not be finite-dimensional, and the action need not be
semisimple. -/
theorem exists_ne_zero_forall_dualMap_eq_smul_iff
    (ρ : A →ₐ[k] Module.End k M) [IsArtinianRing (A ⧸ RingHom.ker ρ)] (χ : A →ₐ[k] k) :
    (∃ φ : Module.Dual k M, φ ≠ 0 ∧ ∀ a : A, (ρ a).dualMap φ = χ a • φ) ↔
      ∃ m : M, m ≠ 0 ∧ ∀ a : A, ρ a m = χ a • m := by
  -- Use the existing precomposition action, installed only for this representation.
  let : Module A M := Module.compHom M ρ.toRingHom
  have hM (a : A) (m : M) : a • m = ρ a m := by
    simp [MulAction.compHom_smul_def, Module.End.smul_def]
  let : IsScalarTower k A M := ρ.isScalarTower_compHom
  let ρd : A →+* Module.End k (Module.Dual k M) :=
    (TauCeti.linearMapOpAction k M k).comp (RingEquiv.toOpposite A).toRingHom
  let : Module A (Module.Dual k M) := Module.compHom _ ρd
  have hD (a : A) (φ : Module.Dual k M) : a • φ = (ρ a).dualMap φ := by
    rw [MulAction.compHom_smul_def ρd.toMonoidHom, Module.End.smul_def]
    ext m
    simp [ρd, TauCeti.linearMapOpAction_apply_apply, hM]
  have hann : Module.annihilator A M = RingHom.ker ρ := by
    ext a
    simp only [Module.mem_annihilator, RingHom.mem_ker, hM]
    exact ⟨fun h ↦ LinearMap.ext h, fun h m ↦ by simp [h]⟩
  have : IsArtinianRing (A ⧸ Module.annihilator A M) := by
    rw [hann]
    infer_instance
  simpa only [hM, hD] using
    (LinearEquiv.refl k (Module.Dual k M)).exists_ne_zero_forall_smul_eq_smul_iff_of_dual
      (fun _ _ _ ↦ by simp only [LinearEquiv.refl_apply, hD, hM, LinearMap.dualMap_apply]) χ

end AlgHom
