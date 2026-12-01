/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Invariance

/-!
# Invariance of boundary under homeomorphisms

By topological invariance of interior and boundary points under partial homeomorphisms
(`OpenPartialHomeomorph.isInteriorPoint_iff` and `OpenPartialHomeomorph.isBoundaryPoint_iff`)
together with invariance of dimension (`Homeomorph.finrank_eq_of_chartedSpace`), any global
homeomorphism `e : M ≃ₜ N` between charted spaces modelled with corners on finite-dimensional
normed spaces preserves the manifold interior and boundary, and restricts to a homeomorphism
between their boundaries (complementing `Homeomorph.isInteriorPoint_iff` and
`Homeomorph.restrictInterior` in `TauCeti.Geometry.Manifold.Boundary.Invariance`).

## Main declarations

* `Homeomorph.isBoundaryPoint_iff`: pointwise preservation of boundary points across potentially
  distinct models `I` and `I'`.
* `Homeomorph.preimage_manifoldInterior`, `Homeomorph.image_manifoldInterior`,
  `Homeomorph.preimage_boundary`, and `Homeomorph.image_boundary`: set-level invariance of the
  interior and boundary.
* `Homeomorph.boundarylessManifold` and `Homeomorph.boundarylessManifold_iff`: being a
  boundaryless manifold is invariant under homeomorphism.
* `Homeomorph.boundaryHomeomorph`: the restricted homeomorphism between the boundaries.
-/

public section

open Module Set Topology

open scoped Manifold

namespace Homeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H E' H' : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H') {M N : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E']

/-- **Topological invariance of boundary points under homeomorphisms.** A homeomorphism between
charted spaces modelled with corners on finite-dimensional normed spaces preserves boundary
points. -/
theorem isBoundaryPoint_iff (e : M ≃ₜ N) (x : M) :
    I'.IsBoundaryPoint (e x) ↔ I.IsBoundaryPoint x := by
  rw [I'.isBoundaryPoint_iff_not_isInteriorPoint, I.isBoundaryPoint_iff_not_isInteriorPoint]
  exact not_congr (e.isInteriorPoint_iff I I' x)

/-- The preimage of the manifold interior under a homeomorphism is the manifold interior of the
domain. -/
theorem preimage_manifoldInterior (e : M ≃ₜ N) :
    e ⁻¹' I'.interior N = I.interior M := by
  ext x
  exact e.isInteriorPoint_iff I I' x

/-- The image of the manifold interior under a homeomorphism is the manifold interior of the
codomain. -/
theorem image_manifoldInterior (e : M ≃ₜ N) :
    e '' I.interior M = I'.interior N :=
  (e.eq_preimage_iff_image_eq _ _).1 (e.preimage_manifoldInterior I I').symm

/-- The preimage of the manifold boundary under a homeomorphism is the manifold boundary of the
domain. -/
theorem preimage_boundary (e : M ≃ₜ N) :
    e ⁻¹' I'.boundary N = I.boundary M := by
  ext x
  exact e.isBoundaryPoint_iff I I' x

/-- The image of the manifold boundary under a homeomorphism is the manifold boundary of the
codomain. -/
theorem image_boundary (e : M ≃ₜ N) :
    e '' I.boundary M = I'.boundary N :=
  (e.eq_preimage_iff_image_eq _ _).1 (e.preimage_boundary I I').symm

/-- A homeomorphism maps the manifold boundary of its domain into the manifold boundary of its
codomain. -/
theorem mapsTo_boundary (e : M ≃ₜ N) :
    MapsTo e (I.boundary M) (I'.boundary N) := by
  rw [← e.image_boundary I I']
  exact mapsTo_image e (I.boundary M)

/-- A homeomorphism between charted spaces modelled on finite-dimensional normed spaces has
empty boundary in the domain if and only if it has empty boundary in the codomain. -/
theorem boundary_eq_empty_iff (e : M ≃ₜ N) :
    I.boundary M = ∅ ↔ I'.boundary N = ∅ := by
  rw [← e.image_boundary I I', image_eq_empty]

/-- If the domain of a homeomorphism is boundaryless, so is its codomain. -/
theorem boundarylessManifold (e : M ≃ₜ N)
    [BoundarylessManifold I M] : BoundarylessManifold I' N := by
  rw [← ModelWithCorners.Boundaryless.iff_boundary_eq_empty,
    ← e.boundary_eq_empty_iff I I', ModelWithCorners.Boundaryless.boundary_eq_empty]

/-- Being a boundaryless manifold is invariant under homeomorphism between finite-dimensional
models. -/
theorem boundarylessManifold_iff (e : M ≃ₜ N) :
    BoundarylessManifold I M ↔ BoundarylessManifold I' N :=
  ⟨fun _ => e.boundarylessManifold I I',
    fun _ => e.symm.boundarylessManifold I' I⟩

/-- The restriction of a homeomorphism to the manifold boundaries of its domain and codomain. -/
def boundaryHomeomorph (e : M ≃ₜ N) :
    I.boundary M ≃ₜ I'.boundary N :=
  e.subtype fun x => (e.isBoundaryPoint_iff I I' x).symm

/-- The underlying map of `Homeomorph.boundaryHomeomorph` agrees with `e`. -/
@[simp]
theorem coe_boundaryHomeomorph_apply (e : M ≃ₜ N)
    (x : I.boundary M) : (e.boundaryHomeomorph I I' x : N) = e x :=
  (rfl)

/-- The inverse of `Homeomorph.boundaryHomeomorph` agrees with `e.symm`. -/
@[simp]
theorem coe_boundaryHomeomorph_symm_apply (e : M ≃ₜ N)
    (y : I'.boundary N) : ((e.boundaryHomeomorph I I').symm y : M) = e.symm y :=
  (rfl)

end Homeomorph
