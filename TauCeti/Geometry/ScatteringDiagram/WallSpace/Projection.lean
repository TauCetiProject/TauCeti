/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Group
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.RestrictScalars

/-!
# Projection of geometric directions

A map of tangent monoids projects directed wall spaces by pulling back integral normals
(`TauCeti.DirectedWallSpaces.mapTangent`). The degree monoid, Lie algebra and homogeneous pieces
stay fixed. Pulling back along the identity fixes the wall spaces, successive projections compose,
and projection commutes with scalar restriction and finite-order degree truncation. Consequently,
spatial projection preserves the completed wall groups as actual subgroups of the same completed
BCH group, with the pulled-back integral normal (`TauCeti.DirectedWallSpaces.mapTangent_wallGroup`).

This algebraic comparison underlies the geometric cylinder lift of directed walls in the principal
realization of M. Gross, P. Hacking, S. Keel and M. Kontsevich, *Canonical bases for cluster
algebras*, [arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2), §1 and Appendix B, with the
directed wall conventions of T. Mandel, *Scattering diagrams, theta functions, and refined tropical
curve counts*, [arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), §2.2.

Adapted from `Mei/Geometry/ScatteringDiagram/WallSpace/Projection.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0, original copyright 2026 Mei contributors,
original author Codex).
-/

public section

namespace TauCeti.DirectedWallSpaces

section Monoid

variable {Γ Λ Λ' Λ'' R L : Type*} [AddCommMonoid Γ]
  [AddCommMonoid Λ] [AddCommMonoid Λ'] [AddCommMonoid Λ'']
  [CommRing R] [LieRing L] [LieAlgebra R L]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L}
  (H : DirectedWallSpaces ρ ℒ)

/-- Projection by the identity preserves the directed wall spaces. -/
@[simp]
theorem mapTangent_id : H.mapTangent (AddMonoidHom.id Λ) = H := by
  ext n m
  simp

/-- Successive spatial projections compose. -/
@[simp]
theorem mapTangent_mapTangent (π : Λ →+ Λ') (π' : Λ' →+ Λ'') :
    (H.mapTangent π).mapTangent π' = H.mapTangent (π'.comp π) := by
  ext n m
  simp only [mapTangent_wall, AddMonoidHom.comp_assoc]

/-- Restricting scalars commutes with spatial projection of directed wall spaces. -/
@[simp]
theorem restrictScalars_mapTangent (R₀ : Type*) [CommRing R₀] [LieAlgebra R₀ L] [SMul R₀ R]
    [IsScalarTower R₀ R L] (π : Λ →+ Λ') :
    (H.mapTangent π).restrictScalars R₀ = (H.restrictScalars R₀).mapTangent π := by
  ext n m
  simp

/-- Finite-order truncation commutes with spatial projection of directed wall spaces. -/
@[simp]
theorem mapTangent_truncated [DecidableEq Γ] [GradedLieAlgebra ℒ]
    (π : Λ →+ Λ') (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ] (k : ℕ) :
    (H.mapTangent π).truncated d k = (H.truncated d k).mapTangent π := by
  ext n m
  simp

end Monoid

section WallGroup

variable {Γ Λ Λ' L : Type*} [AddCommGroup Γ] [DecidableEq Γ]
  [AddCommMonoid Λ] [AddCommMonoid Λ']
  [LieRing L] [LieAlgebra ℚ L]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule ℚ L} [GradedLieAlgebra ℒ]
  (H : DirectedWallSpaces ρ ℒ) (π : Λ →+ Λ')
  (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ]

/-- Spatial projection preserves the completed wall group as an actual subgroup of the same
completed BCH group, pulling back the integral normal. -/
@[simp]
theorem mapTangent_wallGroup (w : SupportedRay d) (m : Λ' →+ ℤ) :
    (H.mapTangent π).wallGroup d w m = H.wallGroup d w (m.comp π) := by
  ext θ
  simp only [mem_wallGroup_iff, mapTangent_truncated, mapTangent_raySubmodule]

end WallGroup

end TauCeti.DirectedWallSpaces
