/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.Basic
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Projection
import TauCeti.LinearAlgebra.AffineSpace.Span

/-!
# Cylinder lifts of directed walls

A wall for projected geometric directions lifts to a wall on the product space: its support
acquires an unrestricted second factor and its normal pulls back along the first projection
(`TauCeti.DirectedWall.cylinder`). The degree ray, completed label and cutoff orders are retained.
Incomingness and outgoingness are equivalent before and after lifting, even when the projected
degree direction vanishes (`TauCeti.DirectedWall.cylinder_incoming_iff`,
`TauCeti.DirectedWall.cylinder_outgoing_iff`).

This is the geometric cylinder construction used in the principal realization of M. Gross,
P. Hacking, S. Keel and M. Kontsevich, *Canonical bases for cluster algebras*,
[arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2), §1 and Appendix B, with the directed wall
conventions of T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve
counts*, [arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), §2.2. We use
`TauCeti.DirectedWallSpaces.mapTangent` for labels, `TauCeti.RationalAffinePolyhedron.preimage`
for supports, `LinearMap.direction_affineSpan_preimage` for affine directions and
`TauCeti.Toric.IsIntegralLattice.realCharacter_comp` for normals.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedWall/Cylinder.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0, original copyright 2026 Mei contributors,
original author Codex).
-/

public section

noncomputable section

open Set

namespace TauCeti.DirectedWall

variable {Γ Λ K R V E L : Type*} [AddCommGroup Γ] [DecidableEq Γ]
  [AddCommGroup Λ] [AddCommGroup K]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ρ : Γ →+ Λ × K} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {j : K →+ E} {h : Toric.IsIntegralLattice i}
  {H : DirectedWallSpaces ρ ℒ}
  (W : DirectedWall (d := d) h (H.mapTangent (AddMonoidHom.fst Λ K)))
  (h' : Toric.IsIntegralLattice j)

/-- Lift a projected wall to the cylinder over its support, using the original wall spaces on the
product tangent lattice. -/
def cylinder : DirectedWall (d := d) (h.prod h') H where
  normal := W.normal.comp (AddMonoidHom.fst Λ K)
  normal_ne_zero := by
    intro hz
    apply W.normal_ne_zero
    ext a
    exact DFunLike.congr_fun hz (a, 0)
  ray := W.ray
  normal_direction := W.normal_direction
  support := W.support ×ˢ (univ : Set E)
  support_nonempty := W.support_nonempty.prod univ_nonempty
  rational_support := by
    obtain ⟨P, hP⟩ := isRationalNormalPolyhedron_iff.mp W.rational_support
    let f := (ContinuousLinearMap.fst ℝ V E).toContinuousAffineMap
    have hf : Toric.IsRationalLinearMap (h.prod h') h f.toAffineMap.linear :=
      Toric.IsRationalLinearMap.fst h h'
    apply isRationalNormalPolyhedron_iff.mpr
    refine ⟨P.preimage f hf, (P.carrier_preimage f hf).trans ?_⟩
    rw [hP]
    ext x
    simp [f]
  direction_support := by
    have hpre : W.support ×ˢ (univ : Set E) = (LinearMap.fst ℝ V E) ⁻¹' W.support := by
      ext x
      simp
    rw [hpre, (LinearMap.fst ℝ V E).direction_affineSpan_preimage
      (fun v => ⟨(v, 0), rfl⟩) W.support_nonempty, W.direction_support,
      (h.prod h').realCharacter_comp h (AddMonoidHom.fst Λ K)
        (LinearMap.fst ℝ V E) (fun _ => rfl)]
    ext x
    simp
  label := W.label
  label_mem := by
    simpa only [DirectedWallSpaces.restrictScalars_mapTangent,
      DirectedWallSpaces.mapTangent_wallGroup] using W.label_mem

/-- The cylinder normal pulls back the projected normal along the first projection. -/
@[simp]
theorem cylinder_normal : (W.cylinder h').normal = W.normal.comp (AddMonoidHom.fst Λ K) := (rfl)

/-- Cylinder lifting preserves the supported degree ray. -/
@[simp]
theorem cylinder_ray : (W.cylinder h').ray = W.ray := (rfl)

/-- The cylinder support is the product of the projected support with the full second factor. -/
@[simp]
theorem cylinder_support : (W.cylinder h').support = W.support ×ˢ (univ : Set E) := (rfl)

/-- Cylinder lifting preserves the completed wall label. -/
@[simp]
theorem cylinder_label : (W.cylinder h').label = W.label := (rfl)

/-- The real cylinder normal is the original real normal composed with projection. -/
theorem realCharacter_cylinder_normal :
    (h.prod h').realCharacter (W.cylinder h').normal =
      (h.realCharacter W.normal).comp (LinearMap.fst ℝ V E) := by
  rw [cylinder_normal]
  exact (h.prod h').realCharacter_comp h (AddMonoidHom.fst Λ K)
    (LinearMap.fst ℝ V E) (fun _ => rfl) W.normal

/-- Projection of the lifted spatial velocity is the original velocity. -/
@[simp]
theorem fst_cylinder_direction : (W.cylinder h').direction.1 = W.direction := by
  simp [direction_def]

/-- Cylinder lifting preserves and reflects incomingness, including zero projected directions. The
unrestricted coordinate creates no recession condition. -/
@[simp]
theorem cylinder_incoming_iff : (W.cylinder h').Incoming ↔ W.Incoming := by
  rw [incoming_iff, incoming_iff]
  constructor
  · intro hw x hx t ht
    exact (hw (x, 0) ⟨hx, mem_univ _⟩ t ht).1
  · intro hw x hx t ht
    exact ⟨hw x.1 hx.1 t ht, mem_univ _⟩

/-- Cylinder lifting also preserves and reflects outgoingness. -/
@[simp]
theorem cylinder_outgoing_iff : (W.cylinder h').Outgoing ↔ W.Outgoing := by
  have h1 : (W.cylinder h').Outgoing ↔ ¬(W.cylinder h').Incoming := by
    simp only [outgoing_iff, incoming_iff, not_forall, exists_prop]
  have h2 : W.Outgoing ↔ ¬W.Incoming := by
    simp only [outgoing_iff, incoming_iff, not_forall, exists_prop]
  rw [h1, h2, cylinder_incoming_iff]

end TauCeti.DirectedWall
