/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.MappingCylinder.Basic
public import TauCeti.Analysis.CStarAlgebra.Homotopy.KTheory
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Exact
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Exact

/-!
# Exactness of the mapping-cone sequences in `K`-theory

For a `⋆`-homomorphism `φ : A →⋆ₙₐ[ℂ] B` of C⋆-algebras with mapping cone
`C_φ = TauCeti.CStarMappingCone φ`, this file proves that the sequences

`K_i(SB) → K_i(C_φ) → K_i(A) → K_i(B)`, for `i = 0, 1`,

are exact at `K_i(C_φ)` and at `K_i(A)`. Exactness at `K_i(C_φ)` is half-exactness of `K_i` for
the extension `0 → SB → C_φ → A → 0`. Exactness at `K_i(A)` is half-exactness for the mapping
cylinder extension `0 → C_φ → Z_φ → B → 0`, transported along the homotopy equivalence `Z_φ ≃ A`
under which evaluation at `0` becomes `φ` (`TauCeti.CStarMappingCylinder.fstHomotopyEquiv`,
`TauCeti.CStarMappingCylinder.evalHomotopy`).

## Main statements

* `TauCeti.CStarMappingCone.range_unitizationKZero_map_inr_eq_ker`,
  `range_unitizationKOne_map_inr_eq_ker`: exactness at `K_i(C_φ)`.
* `TauCeti.CStarMappingCone.range_unitizationKZero_map_fstHom_eq_ker`,
  `range_unitizationKOne_map_fstHom_eq_ker`: exactness at `K_i(A)`.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Theorem 8.2.2 and Corollary 8.2.3.
-/

public section

namespace TauCeti

namespace CStarMappingCone

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B)

/-- The extension `0 → SB → C_φ → A → 0` is exact in the middle. -/
theorem exact_inr_fstHom :
    Function.Exact (inr φ) (CStarPullback.fstHom φ CStarCone.evalOne) :=
  fun x => by rw [mem_range_inr_iff]; simp

/-- **Exactness at `K₀(C_φ)`.** `K₀(SB) → K₀(C_φ) → K₀(A)` is exact. -/
theorem range_unitizationKZero_map_inr_eq_ker :
    (UnitizationKZero.map (inr φ)).range =
      (UnitizationKZero.map (CStarPullback.fstHom φ CStarCone.evalOne)).ker :=
  UnitizationKZero.range_map_eq_ker_map (inr_injective φ)
    (CStarPullback.fstHom_surjective φ CStarCone.evalOne_surjective) (exact_inr_fstHom φ)

/-- **Exactness at `K₁(C_φ)`.** `K₁(SB) → K₁(C_φ) → K₁(A)` is exact. -/
theorem range_unitizationKOne_map_inr_eq_ker :
    (UnitizationKOne.map (inr φ)).range =
      (UnitizationKOne.map (CStarPullback.fstHom φ CStarCone.evalOne)).ker :=
  UnitizationKOne.range_map_eq_ker_map (inr_injective φ)
    (CStarPullback.fstHom_surjective φ CStarCone.evalOne_surjective) (exact_inr_fstHom φ)

/-- **Exactness at `K₀(A)`.** `K₀(C_φ) → K₀(A) → K₀(B)` is exact: a class of `K₀(A)` killed by
`φ` comes from the mapping cone. -/
theorem range_unitizationKZero_map_fstHom_eq_ker :
    (UnitizationKZero.map (CStarPullback.fstHom φ CStarCone.evalOne)).range =
      (UnitizationKZero.map φ).ker := by
  set F := CStarPullback.fstHom φ (ContinuousMap.evalNonUnitalStarAlgHom ℂ B (1 : unitInterval))
  have hF : Function.Surjective (UnitizationKZero.map F) :=
    fun y => ⟨(CStarMappingCylinder.fstHomotopyEquiv φ).unitizationKZeroEquiv.symm y, by
      simpa [F] using
        (CStarMappingCylinder.fstHomotopyEquiv φ).unitizationKZeroEquiv.apply_symm_apply y⟩
  have hcomp : UnitizationKZero.map (CStarPullback.fstHom φ CStarCone.evalOne) =
      (UnitizationKZero.map F).comp (UnitizationKZero.map (CStarMappingCylinder.ofCone φ)) := by
    rw [← UnitizationKZero.map_comp, CStarMappingCylinder.fstHom_comp_ofCone]
  have heval : UnitizationKZero.map (CStarMappingCylinder.evalZero φ) =
      (UnitizationKZero.map φ).comp (UnitizationKZero.map F) := by
    rw [← UnitizationKZero.map_comp]
    exact (CStarMappingCylinder.evalHomotopy φ).homotopic.unitizationKZero_map_eq
  rw [hcomp, AddMonoidHom.range_comp, UnitizationKZero.range_map_eq_ker_map
    (CStarMappingCylinder.ofCone_injective φ) (CStarMappingCylinder.evalZero_surjective φ)
    (CStarMappingCylinder.exact_ofCone_evalZero φ), heval, ← AddMonoidHom.comap_ker,
    AddSubgroup.map_comap_eq_self_of_surjective hF]

/-- **Exactness at `K₁(A)`.** `K₁(C_φ) → K₁(A) → K₁(B)` is exact: a class of `K₁(A)` killed by
`φ` comes from the mapping cone. -/
theorem range_unitizationKOne_map_fstHom_eq_ker :
    (UnitizationKOne.map (CStarPullback.fstHom φ CStarCone.evalOne)).range =
      (UnitizationKOne.map φ).ker := by
  set F := CStarPullback.fstHom φ (ContinuousMap.evalNonUnitalStarAlgHom ℂ B (1 : unitInterval))
  have hF : Function.Surjective (UnitizationKOne.map F) :=
    fun y => ⟨(CStarMappingCylinder.fstHomotopyEquiv φ).unitizationKOneEquiv.symm y, by
      simpa [F] using
        (CStarMappingCylinder.fstHomotopyEquiv φ).unitizationKOneEquiv.apply_symm_apply y⟩
  have hcomp : UnitizationKOne.map (CStarPullback.fstHom φ CStarCone.evalOne) =
      (UnitizationKOne.map F).comp (UnitizationKOne.map (CStarMappingCylinder.ofCone φ)) := by
    rw [← UnitizationKOne.map_comp, CStarMappingCylinder.fstHom_comp_ofCone]
  have heval : UnitizationKOne.map (CStarMappingCylinder.evalZero φ) =
      (UnitizationKOne.map φ).comp (UnitizationKOne.map F) := by
    rw [← UnitizationKOne.map_comp]
    exact (CStarMappingCylinder.evalHomotopy φ).homotopic.unitizationKOne_map_eq
  rw [hcomp, MonoidHom.range_comp, UnitizationKOne.range_map_eq_ker_map
    (CStarMappingCylinder.ofCone_injective φ) (CStarMappingCylinder.evalZero_surjective φ)
    (CStarMappingCylinder.exact_ofCone_evalZero φ), heval, ← MonoidHom.comap_ker,
    Subgroup.map_comap_eq_self_of_surjective hF]

end CStarMappingCone

end TauCeti
