/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Ray

/-!
# Restriction of scalars for directed wall spaces

Directed wall spaces over a ring `S` remain directed wall spaces over any ring `R` acting
compatibly on the Lie algebra, with the homogeneous pieces and wall submodules viewed as
`R`-submodules (`TauCeti.DirectedWallSpaces.restrictScalars`). The normal and bracket laws only
concern the underlying sets, so they are unchanged.

The main use is `R = ℚ`: a Lie algebra over a commutative `ℚ`-algebra is a rational Lie algebra,
and the Baker–Campbell–Hausdorff groups, their completions and the wall groups of
`TauCeti.DirectedWallSpaces.wallGroup` are formed from the rational structure.
-/

public section

namespace TauCeti.DirectedWallSpaces

variable {Γ Λ R S L : Type*} [AddCommMonoid Γ] [AddCommMonoid Λ] [CommRing R] [CommRing S]
  [LieRing L] [LieAlgebra S L] [LieAlgebra R L] [SMul R S] [IsScalarTower R S L]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule S L} (H : DirectedWallSpaces ρ ℒ)

variable (R) in
/-- Directed wall spaces over `S`, viewed over a ring `R` acting compatibly: every homogeneous
piece and every wall submodule is restricted to an `R`-submodule. -/
def restrictScalars : DirectedWallSpaces ρ (fun n => (ℒ n).restrictScalars R) where
  wall n m := (H.wall n m).restrictScalars R
  wall_le_piece n m := Submodule.restrictScalars_mono R (H.wall_le_piece n m)
  zero_normal n := by rw [H.zero_normal, Submodule.restrictScalars_bot]
  nontangent n m hm := by rw [H.nontangent n m hm, Submodule.restrictScalars_bot]
  rescale n m c hc := by rw [H.rescale n m c hc]
  bracket_mem hx hy := H.bracket_mem hx hy

/-- A wall submodule of the restricted wall spaces is the restriction of the original one. -/
@[simp]
theorem restrictScalars_wall (n : Γ) (m : Λ →+ ℤ) :
    (H.restrictScalars R).wall n m = (H.wall n m).restrictScalars R := (rfl)

/-- Restricting scalars commutes with forming supported-ray wall sums. -/
@[simp]
theorem restrictScalars_raySubmodule {Γ : Type*} [AddCommGroup Γ] {ρ : Γ →+ Λ}
    {ℒ : Γ → Submodule S L} (H : DirectedWallSpaces ρ ℒ) {d : PositiveDegrees Γ}
    (w : SupportedRay d) (m : Λ →+ ℤ) :
    (H.restrictScalars R).raySubmodule w m = (H.raySubmodule w m).restrictScalars R := by
  simp only [raySubmodule_def, restrictScalars_wall, Submodule.restrictScalars_iSup]

section Projection

variable {Γ Λ Λ' Λ'' R L : Type*} [AddCommMonoid Γ]
  [AddCommMonoid Λ] [AddCommMonoid Λ'] [AddCommMonoid Λ'']
  [CommRing R] [LieRing L] [LieAlgebra R L]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L}
  (H : DirectedWallSpaces ρ ℒ)

/-- Restricting scalars commutes with spatial projection of directed wall spaces. -/
@[simp]
theorem restrictScalars_mapTangent (R₀ : Type*) [CommRing R₀] [LieAlgebra R₀ L] [SMul R₀ R]
    [IsScalarTower R₀ R L] (π : Λ →+ Λ') :
    (H.mapTangent π).restrictScalars R₀ = (H.restrictScalars R₀).mapTangent π := by
  ext n m
  simp

end Projection

end TauCeti.DirectedWallSpaces
