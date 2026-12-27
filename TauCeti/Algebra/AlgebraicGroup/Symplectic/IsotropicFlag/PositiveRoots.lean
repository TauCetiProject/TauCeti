/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.IsotropicFlag.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Adjoint.Root

/-!
# Positive adjoint weights of the symplectic flag subgroup

A root of the diagonal type-C datum is a nontrivial adjoint weight whose whole weight space
lies in the standard isotropic flag Lie algebra exactly when it is positive in the standard
base. This is the intrinsic positivity condition used to select simple roots for a pinning.
The result holds over every nontrivial commutative ring, including characteristic two.

These characterizations connect the diagonal type-C root datum with the adjoint weight spaces
of the flag subgroup. They require neither a Borel maximality assertion nor a choice of split
maximal torus.

## References

* `TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Pinning.Basic`, the special-linear precedent.
* J. S. Milne, *Algebraic Groups* (2017), §§21.1 and 24.6.
* B. Conrad, *Reductive Group Schemes* (2014), §5.1.
-/

public section

namespace TauCeti.Symplectic.IsotropicFlag

universe u

variable {R : Type u} [CommRing R] [Nontrivial R] {m : ℕ}

/-- A type-C root is a nontrivial adjoint weight with its entire root space in the flag
Lie algebra exactly when it is positive for the standard symplectic root base. -/
@[simp↓]
theorem nontrivialAdjointWeight_and_forall_mem_lieSubalgebra_iff
    (root : GLSymplecticFin.RootSubgroupIndex m) :
    (Multiplicative.ofAdd ((diagonalRootDatum.{u} m).root root) ∈
        Derivation.nontrivialAdjointWeights
          (Symplectic.diagonalTorusCoordinateMap (R := R) (m := m)).hom ∧
      ∀ x ∈ Derivation.adjointWeightSpace
          (Symplectic.diagonalTorusCoordinateMap (R := R) (m := m)).hom
          (Multiplicative.ofAdd ((diagonalRootDatum.{u} m).root root)),
        Derivation.cotangentLinearEquiv (B := R) x ∈ (definingHopfIdeal R m).lieSubalgebra) ↔
      (diagonalRootBase.{u} m).IsPos root := by
  -- The normalized root vector witnesses a nonzero weight space in every characteristic.
  let v := (Derivation.cotangentLinearEquiv (B := R)).symm
    (rootVector (R := R) (B := R) root)
  have hv : v ∈ Derivation.adjointWeightSpace
      (Symplectic.diagonalTorusCoordinateMap (R := R) (m := m)).hom
      (Multiplicative.ofAdd ((diagonalRootDatum.{u} m).root root)) :=
    cotangentLinearEquiv_symm_rootVector_mem_adjointWeightSpace root
  refine ⟨fun h ↦ ?_, fun hpos ↦ ⟨ofAdd_root_mem_nontrivialAdjointWeights root, ?_⟩⟩
  · have h := h.2 v hv
    rw [LinearEquiv.apply_symm_apply] at h
    exact (rootVector_mem_lieSubalgebra_iff root).mp h
  -- Every vector of this weight is in the represented root-subgroup tangent image.
  · intro x hx
    have hentries := (mem_adjointWeightSpace_iff _ x).mp hx
    have hrange : Derivation.cotangentLinearEquiv (B := R) x ∈
        (derivationCompLieHom (B := R)
          (Symplectic.rootSubgroupCoordinateMap (R := R) root).hom).range := by
      rw [mem_range_derivationCompLieHom_rootSubgroup_iff]
      intro i j hij
      apply hentries i j
      rw [pairedCoordinateWeight_eq_diagonalTorusWeight i,
        pairedCoordinateWeight_eq_diagonalTorusWeight j] at hij
      exact fun h ↦ hij (Multiplicative.ofAdd.injective h.symm)
    rw [← LieSubalgebra.mem_toSubmodule,
      range_derivationCompLieHom_rootSubgroup_eq_span, Submodule.mem_span_singleton] at hrange
    obtain ⟨c, hc⟩ := hrange
    rw [← hc]
    exact (definingHopfIdeal R m).lieSubalgebra.smul_mem c
      (rootVector_mem_lieSubalgebra_of_isPos root hpos)

/-- The nontrivial adjoint characters whose whole weight space lies in the flag Lie algebra
are exactly the positive roots of the standard type-C datum. This also excludes characters
outside that root datum, over any nontrivial commutative base ring. -/
theorem mem_nontrivialAdjointWeights_and_forall_mem_lieSubalgebra_iff_exists_root_isPos
    (α : Multiplicative (ULift.{u} (Fin m) →₀ ℤ)) :
    (α ∈ Derivation.nontrivialAdjointWeights
        (Symplectic.diagonalTorusCoordinateMap (R := R) (m := m)).hom ∧
      ∀ x ∈ Derivation.adjointWeightSpace
          (Symplectic.diagonalTorusCoordinateMap (R := R) (m := m)).hom α,
        Derivation.cotangentLinearEquiv (B := R) x ∈ (definingHopfIdeal R m).lieSubalgebra) ↔
      ∃ root : GLSymplecticFin.RootSubgroupIndex m,
        α = Multiplicative.ofAdd ((diagonalRootDatum.{u} m).root root) ∧
          (diagonalRootBase.{u} m).IsPos root := by
  constructor
  · intro h
    obtain ⟨root, heq⟩ := (mem_nontrivialAdjointWeights_iff_exists_root α).mp h.1
    exact ⟨root, heq, (nontrivialAdjointWeight_and_forall_mem_lieSubalgebra_iff root).mp (heq ▸ h)⟩
  · rintro ⟨root, rfl, hroot⟩
    exact (nontrivialAdjointWeight_and_forall_mem_lieSubalgebra_iff root).mpr hroot

end TauCeti.Symplectic.IsotropicFlag
