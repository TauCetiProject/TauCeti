/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Support
public import TauCeti.LinearAlgebra.Dual.RightAction
public import TauCeti.RingTheory.Artinian.Socle
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Support and eigencharacters under transpose duality

Let a commutative algebra act on a vector space and on its scalar dual by transposing each
operator. The two modules have the same annihilator. In finite dimension they therefore have
the same support. For an Artinian algebra, exactly the same scalar-valued characters occur
on nonzero joint eigenvectors of the two modules.

These results apply without a semisimple action. In particular, dualizing a finite Hecke
module preserves the characters that can be extracted from it. The action on the dual is
precomposition with each operator, without inversion of the algebra element.

The comparison is first stated for a linear identification with a dual carrying a specified
transpose action. The final theorem uses the actual scalar dual and the operators
`LinearMap.dualMap`, so no choice of a dual module action is required of its callers.

## References

* B. Edixhoven, *The weight in Serre's conjectures on modular forms*, Invent. Math. 109
  (1992), §7.5, for extraction of Hecke eigensystems in the weight-reduction argument.
-/

public section

namespace LinearEquiv

variable {k A M N : Type*} [Field k] [CommRing A]
  [AddCommGroup M] [Module k M] [Module A M]
  [AddCommGroup N] [Module k N] [Module A N]

/-- A vector space and its scalar dual have the same module annihilator when the algebra
acts on the dual by transposing its action on the original space. No finiteness is needed. -/
theorem annihilator_eq_of_dual (e : N ≃ₗ[k] Module.Dual k M)
    (he : ∀ (a : A) (n : N) (m : M), e (a • n) m = e n (a • m)) :
    Module.annihilator A N = Module.annihilator A M := by
  ext a
  simp only [Module.mem_annihilator]
  constructor
  · intro ha m
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro φ
    obtain ⟨n, rfl⟩ := e.surjective φ
    rw [← he, ha, map_zero, LinearMap.zero_apply]
  · intro ha n
    apply e.injective
    ext m
    simp [he, ha]

variable [Algebra k A] [IsScalarTower k A M] [IsScalarTower k A N]

/-- Finite-dimensional transpose-dual modules have the same support over the acting
commutative algebra. The algebra itself need not be finite-dimensional. -/
theorem support_eq_of_dual [Module.Finite k M] (e : N ≃ₗ[k] Module.Dual k M)
    (he : ∀ (a : A) (n : N) (m : M), e (a • n) m = e n (a • m)) :
    Module.support A N = Module.support A M := by
  have : Module.Finite k N := Module.Finite.equiv e.symm
  have : Module.Finite A M := Module.Finite.of_restrictScalars_finite k A M
  have : Module.Finite A N := Module.Finite.of_restrictScalars_finite k A N
  rw [Module.support_eq_zeroLocus, Module.support_eq_zeroLocus, e.annihilator_eq_of_dual he]

/-- A character of a commutative Artinian algebra occurs on a module if and only if it
occurs on its transpose dual. Neither semisimplicity nor finite-dimensionality is needed. -/
theorem exists_ne_zero_forall_smul_eq_smul_iff_of_dual [IsArtinianRing A]
    (e : N ≃ₗ[k] Module.Dual k M)
    (he : ∀ (a : A) (n : N) (m : M), e (a • n) m = e n (a • m)) (χ : A →ₐ[k] k) :
    (∃ n : N, n ≠ 0 ∧ ∀ a : A, a • n = χ a • n) ↔
      ∃ m : M, m ≠ 0 ∧ ∀ a : A, a • m = χ a • m := by
  constructor
  · rintro ⟨n, hn, hχ⟩
    apply χ.exists_ne_zero_forall_smul_eq_smul_of_annihilator_le
    rw [← e.annihilator_eq_of_dual he]
    intro a ha
    exact (smul_eq_zero.mp ((hχ a).symm.trans ((Module.mem_annihilator.mp ha) n))).resolve_right hn
  · rintro ⟨m, hm, hχ⟩
    apply χ.exists_ne_zero_forall_smul_eq_smul_of_annihilator_le
    rw [e.annihilator_eq_of_dual he]
    intro a ha
    exact (smul_eq_zero.mp ((hχ a).symm.trans ((Module.mem_annihilator.mp ha) m))).resolve_right hm

end LinearEquiv

namespace AlgHom

variable {k A M : Type*} [Field k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module k M]

/-- A character of a commutative Artinian algebra occurs in a representation exactly when it
occurs for the transposed operators on the scalar dual. In particular this applies to every
finite-dimensional commutative algebra, even when its action is not semisimple. The
representation space need not be finite-dimensional. -/
theorem exists_ne_zero_forall_dualMap_eq_smul_iff [IsArtinianRing A]
    (ρ : A →ₐ[k] Module.End k M) (χ : A →ₐ[k] k) :
    (∃ φ : Module.Dual k M, φ ≠ 0 ∧ ∀ a : A, (ρ a).dualMap φ = χ a • φ) ↔
      ∃ m : M, m ≠ 0 ∧ ∀ a : A, ρ a m = χ a • m := by
  -- Use the existing precomposition action, installed only for this representation.
  let : Module A M := Module.compHom M ρ.toRingHom
  have hM (a : A) (m : M) : a • m = ρ a m := (rfl)
  let : IsScalarTower k A M := ⟨fun c a m ↦ by simp [hM]⟩
  let ρd : A →+* Module.End k (Module.Dual k M) :=
    (TauCeti.linearMapOpAction k M k).comp (RingEquiv.toOpposite A).toRingHom
  let : Module A (Module.Dual k M) := Module.compHom _ ρd
  have hD (a : A) (φ : Module.Dual k M) : a • φ = (ρ a).dualMap φ := by
    ext m
    exact TauCeti.linearMapOpAction_apply_apply k M k _ φ m
  let : IsScalarTower k A (Module.Dual k M) := ⟨fun c a φ ↦ by
    ext m
    simp [hD]⟩
  simpa only [hM, hD] using
    (LinearEquiv.refl k (Module.Dual k M)).exists_ne_zero_forall_smul_eq_smul_iff_of_dual
      (fun _ _ _ ↦ by simp only [LinearEquiv.refl_apply, hD, hM, LinearMap.dualMap_apply]) χ

end AlgHom
