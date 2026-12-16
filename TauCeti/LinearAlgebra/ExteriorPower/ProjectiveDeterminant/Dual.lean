/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant
public import TauCeti.LinearAlgebra.ExteriorPower.PairingDual

/-!
# Duality of determinant lines

The line of the dual is canonically dual to the original determinant line. The pairing
is the sum over the rank loci of the exterior pairings. On the locus of rank `n` it pairs
a wedge of `n` functionals with a wedge of `n` vectors by the determinant of evaluations.

This extends `exteriorPower.pairingDualEquiv` to varying rank and gives the underlying
isomorphism for the determinant representation of a contragredient.
-/

public section

open Module

namespace TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

private noncomputable def detPairing :
    projectiveDeterminant R (Dual R M) →ₗ[R] Dual R (projectiveDeterminant R M) :=
  ∑ n ∈ (finite_range_rankAtStalk (R := R) (P := M)).toFinset,
    (projectiveDeterminantComponent n).dualMap ∘ₗ
      _root_.exteriorPower.pairingDual R M n ∘ₗ projectiveDeterminantComponent n

private theorem detPairing_ofExteriorPower (n : ℕ) (φ : ⋀[R]^n (Dual R M))
    (x : projectiveDeterminant R M) :
    detPairing (projectiveDeterminantOfExteriorPower n φ) x =
      rankIdempotent R M n • _root_.exteriorPower.pairingDual R M n φ
        (projectiveDeterminantComponent n x) := by
  simp only [detPairing, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.dualMap_apply]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m _ h
    simp [projectiveDeterminantComponent_ofExteriorPower_of_ne h]
  · intro h
    rw [Set.Finite.mem_toFinset] at h
    simp [rankIdempotent_eq_zero_iff.mpr h]

private theorem surjective_detPairing :
    Function.Surjective (detPairing (R := R) (M := M)) := by
  intro f
  -- Lift the restriction of the functional separately on each rank locus.
  suffices f ∈ LinearMap.range detPairing from this
  have hs : Set.range (rankAtStalk (R := R) M) ⊆
      (finite_range_rankAtStalk (R := R) (P := M)).toFinset := by simp
  rw [← sum_rankIdempotent_smul hs f]
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  obtain ⟨φ, hφ⟩ := (_root_.exteriorPower.bijective_pairingDual_of_projective
    (R := R) (M := M) n).surjective (f.comp (projectiveDeterminantOfExteriorPower n))
  refine ⟨projectiveDeterminantOfExteriorPower n φ, LinearMap.ext fun x ↦ ?_⟩
  rw [detPairing_ofExteriorPower, hφ, LinearMap.comp_apply,
    projectiveDeterminantOfExteriorPower_component, map_smul, smul_smul,
    (isIdempotentElem_rankIdempotent n).eq, LinearMap.smul_apply]

variable (R M) in
/-- **The determinant line of the dual is the dual of the determinant line**, via the
determinant of the evaluation pairing on each rank locus. -/
noncomputable def projectiveDeterminantDualEquiv :
    projectiveDeterminant R (Dual R M) ≃ₗ[R] Dual R (projectiveDeterminant R M) :=
  .ofBijective detPairing (Module.Invertible.bijective_of_surjective surjective_detPairing)

/-- Evaluate by pairing the components of equal degree. -/
theorem projectiveDeterminantDualEquiv_apply (φ : projectiveDeterminant R (Dual R M))
    (x : projectiveDeterminant R M) :
    projectiveDeterminantDualEquiv R M φ x =
      ∑ n ∈ (finite_range_rankAtStalk (R := R) (P := M)).toFinset,
        _root_.exteriorPower.pairingDual R M n (projectiveDeterminantComponent n φ)
          (projectiveDeterminantComponent n x) := by
  simp [projectiveDeterminantDualEquiv, detPairing, LinearMap.sum_apply]

/-- On the rank-`n` pieces the pairing is the exterior pairing multiplied by the
rank idempotent. In particular it vanishes if the rank is nowhere `n`. -/
@[simp]
theorem projectiveDeterminantDualEquiv_apply_ofExteriorPower (n : ℕ)
    (φ : ⋀[R]^n (Dual R M)) (x : ⋀[R]^n M) :
    projectiveDeterminantDualEquiv R M (projectiveDeterminantOfExteriorPower n φ)
      (projectiveDeterminantOfExteriorPower n x) =
      rankIdempotent R M n • _root_.exteriorPower.pairingDual R M n φ x := by
  simp [projectiveDeterminantDualEquiv, detPairing_ofExteriorPower, ← mul_assoc,
    (isIdempotentElem_rankIdempotent n).eq]

end TauCeti
