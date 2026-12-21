/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Lie.Graded.PositiveDegreeHom
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Ray

/-!
# Finite-order directed wall spaces

The images of directed wall spaces in a degree quotient satisfy the same normal
and bracket laws. Lowering the cutoff sends each wall space onto its lower-order
image. Thus the finite-order spaces are compatible with the Lie truncation tower,
without a freeness or flatness assumption. The quotient maps preserve the original wall spaces.

Degree quotients and cutoff transitions also commute with forming `raySubmodule` and
`wallRayLieSubalgebra`. The construction uses `DirectedWallSpaces.map` on the canonical
quotient maps.

Adapted from `Mei/Geometry/ScatteringDiagram/WallSpace/Truncation.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`a79c57178cc83666fc244ca6e6eeaa722e9b8bc7` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved.
Authors: Codex.
-/

public section

namespace TauCeti.DirectedWallSpaces

variable {Γ Λ R L : Type*} [AddCommMonoid Γ] [AddCommMonoid Λ]
  [CommRing R] [LieRing L] [LieAlgebra R L]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} (H : DirectedWallSpaces ρ ℒ)
  [DecidableEq Γ] [GradedLieAlgebra ℒ]
  (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ]

/-- Wall spaces at order `k` are the actual quotient images of the original spaces. -/
def truncated (k : ℕ) : DirectedWallSpaces ρ (d.truncatedGrading ℒ k) :=
  H.map (d.degreeIdeal ℒ k).mkQ (d.truncatedGrading ℒ k)
    (by intro n; rw [LieIdeal.coe_mkQ, PositiveDegrees.truncatedGrading_eq])

/-- Truncation takes each wall space to its image in the Lie quotient. -/
@[simp]
theorem truncated_wall (k : ℕ) (n : Γ) (m : Λ →+ ℤ) :
    (H.truncated d k).wall n m =
      (H.wall n m).map (d.degreeIdeal ℒ k).mkQ.toLinearMap := by
  rw [truncated, map_wall]

/-- Finite-order truncation commutes with spatial projection of directed wall spaces. -/
@[simp]
theorem mapTangent_truncated {Λ' : Type*} [AddCommMonoid Λ'] (π : Λ →+ Λ') (k : ℕ) :
    (H.mapTangent π).truncated d k = (H.truncated d k).mapTangent π := by
  ext n m
  simp only [truncated_wall, mapTangent_wall]

/-- The canonical graded quotient homomorphism preserves directed wall spaces. -/
theorem mkQ_mem_truncated_wall (k : ℕ) {n : Γ} {m : Λ →+ ℤ} {x : L}
    (hx : x ∈ H.wall n m) :
    (d.degreeIdeal ℒ k).mkQ x ∈ (H.truncated d k).wall n m := by
  rw [truncated_wall]
  exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩

/-- Every finite-order wall space maps onto its image at a lower cutoff. -/
theorem map_truncationMap_wall {k l : ℕ} (h : k ≤ l) (n : Γ) (m : Λ →+ ℤ) :
    ((H.truncated d l).wall n m).map (d.truncationMap ℒ h).toLinearMap =
      (H.truncated d k).wall n m := by
  have square : (d.truncationMap ℒ h).toLinearMap.comp
      (d.degreeIdeal ℒ l).mkQ.toLinearMap = (d.degreeIdeal ℒ k).mkQ.toLinearMap := by
    ext x
    simp
  rw [truncated_wall, ← Submodule.map_comp, square, truncated_wall]

/-- Lowering the cutoff preserves membership in a homogeneous wall space. -/
theorem truncationMap_mem_wall {k l : ℕ} (h : k ≤ l) {n : Γ} {m : Λ →+ ℤ}
    {x : d.truncatedLie ℒ l} (hx : x ∈ (H.truncated d l).wall n m) :
    d.truncationMap ℒ h x ∈ (H.truncated d k).wall n m := by
  rw [← H.map_truncationMap_wall d h n m]
  exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩

end TauCeti.DirectedWallSpaces

namespace TauCeti.DirectedWallSpaces

variable {Γ Λ R L : Type*} [AddCommGroup Γ] [AddCommMonoid Λ]
  [CommRing R] [LieRing L] [LieAlgebra R L]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} (H : DirectedWallSpaces ρ ℒ)
  [DecidableEq Γ] [GradedLieAlgebra ℒ]
  (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ]

/-- A finite-order supported-ray wall sum is the quotient image of the original sum. -/
@[simp]
theorem truncated_raySubmodule (k : ℕ) (w : SupportedRay d) (m : Λ →+ ℤ) :
    (H.truncated d k).raySubmodule w m =
      (H.raySubmodule w m).map (d.degreeIdeal ℒ k).mkQ.toLinearMap := by
  simp only [truncated, map_raySubmodule]

/-- The degree quotient preserves membership in a supported-ray wall sum. -/
theorem mkQ_mem_truncated_raySubmodule (k : ℕ) {w : SupportedRay d} {m : Λ →+ ℤ}
    {x : L} (hx : x ∈ H.raySubmodule w m) :
    (d.degreeIdeal ℒ k).mkQ x ∈ (H.truncated d k).raySubmodule w m := by
  rw [truncated_raySubmodule]
  exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩

/-- Lowering the cutoff maps a supported-ray wall sum onto its lower-order counterpart. -/
theorem map_truncationMap_raySubmodule {k l : ℕ} (h : k ≤ l)
    (w : SupportedRay d) (m : Λ →+ ℤ) :
    ((H.truncated d l).raySubmodule w m).map (d.truncationMap ℒ h).toLinearMap =
      (H.truncated d k).raySubmodule w m := by
  simp only [raySubmodule_def, Submodule.map_iSup, map_truncationMap_wall]

/-- Lowering the cutoff preserves membership in a supported-ray wall sum. -/
theorem truncationMap_mem_raySubmodule {k l : ℕ} (h : k ≤ l)
    {w : SupportedRay d} {m : Λ →+ ℤ} {x : d.truncatedLie ℒ l}
    (hx : x ∈ (H.truncated d l).raySubmodule w m) :
    d.truncationMap ℒ h x ∈ (H.truncated d k).raySubmodule w m := by
  rw [← H.map_truncationMap_raySubmodule d h w m]
  exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩

/-- Finite-order wall ray Lie subalgebras are quotient images of the original ones. -/
@[simp]
theorem truncated_wallRayLieSubalgebra (k : ℕ) (w : SupportedRay d) (m : Λ →+ ℤ) :
    (H.truncated d k).wallRayLieSubalgebra w m =
      (H.wallRayLieSubalgebra w m).map (d.degreeIdeal ℒ k).mkQ := by
  simp only [truncated, map_wallRayLieSubalgebra]

/-- Lowering the cutoff maps a wall ray Lie subalgebra onto its lower-order counterpart. -/
theorem map_truncationMap_wallRayLieSubalgebra {k l : ℕ} (h : k ≤ l)
    (w : SupportedRay d) (m : Λ →+ ℤ) :
    ((H.truncated d l).wallRayLieSubalgebra w m).map (d.truncationMap ℒ h) =
      (H.truncated d k).wallRayLieSubalgebra w m := by
  apply LieSubalgebra.toSubmodule_injective
  rw [LieSubalgebra.map_toSubmodule, wallRayLieSubalgebra_toSubmodule,
    wallRayLieSubalgebra_toSubmodule, map_truncationMap_raySubmodule]

variable {Γ' Λ' L' : Type*} [AddCommGroup Γ'] [AddCommMonoid Λ']
  [LieRing L'] [LieAlgebra R L'] {ρ' : Γ' →+ Λ'} {ℳ : Γ' → Submodule R L'}
  {e : PositiveDegrees Γ'} {H' : DirectedWallSpaces ρ' ℳ} [DecidableEq Γ']
  [GradedLieAlgebra ℳ] [IsPositiveGrading e ℳ] {H d}

/-- A graded homomorphism preserving a ray sum also preserves its image at any
target cutoff covered by the source cutoff. -/
theorem truncatedMap_mem_raySubmodule {T : PositiveDegreeMap d e} (f : GradedLieHom T ℒ ℳ)
    {w : SupportedRay d} {v : SupportedRay e} {m : Λ →+ ℤ} {m' : Λ' →+ ℤ}
    (hf : ∀ x ∈ H.raySubmodule w m, f x ∈ H'.raySubmodule v m')
    {a k : ℕ} (ha : T.modulus k ≤ a)
    {x : d.truncatedLie ℒ a} (hx : x ∈ (H.truncated d a).raySubmodule w m) :
    f.truncatedMap k ha x ∈ (H'.truncated e k).raySubmodule v m' := by
  rw [H.truncated_raySubmodule] at hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  rw [LieHom.coe_toLinearMap, LieIdeal.mkQ_apply, GradedLieHom.truncatedMap_mk,
    ← LieIdeal.mkQ_apply]
  exact H'.mkQ_mem_truncated_raySubmodule e k (hf y hy)

end TauCeti.DirectedWallSpaces
