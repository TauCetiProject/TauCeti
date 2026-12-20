/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.KS.IndexedWall.Basic

/-!
# Full hyperplane indexed walls

The kernel `n⊥` of a degree normal is a rational polyhedron, even for the zero normal
(`TauCeti.KSSpace.isRationalNormalPolyhedron_ker_normal`). For a
supported ray `w` and a label in the completed ray subgroup of `w`, the whole hyperplane `w⊥` is
therefore an indexed wall (`TauCeti.IndexedWall.hyperplane`). Its support contains every point of
`w⊥`, in particular the origin; no cone structure beyond the hyperplane itself is chosen.

When two positive multiples of a common lattice vector `m` lie in supported rays `v` and `w` (for
instance `2 • m` and `3 • m` when `m` itself is outside the allowed monoid), the corresponding
hyperplane indexed walls share one hyperplane support and, under `TauCeti.IsAbelianRays`, their
labels commute by `TauCeti.IndexedWall.commute_label_of_nsmul_mem_rayDegrees`.

## References

* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*, §1.1,
  [arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2).
* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §§2–3,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/ScatteringDiagram/KS/IndexedWall/Hyperplane.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original author: Claude.
-/

public section

noncomputable section

namespace TauCeti

namespace KSSpace

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i} (s : KSSpace h)

section Rational

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

/-- The kernel of any degree normal is a rational polyhedron. -/
theorem isRationalNormalPolyhedron_ker_normal (n : N) :
    IsRationalNormalPolyhedron h (LinearMap.ker (s.normal n) : Set V) := by
  let := h.finiteDimensional
  let ℓ : V →L[ℝ] ℝ := ⟨s.normal n, (s.normal n).continuous_of_finiteDimensional⟩
  have hℓ : Toric.IsRationalFunctional h ℓ.toLinearMap := by
    have heq : ℓ.toLinearMap = h.realCharacter (AddMonoidHom.eval n) :=
      s.normal_eq_realCharacter n
    rw [heq]
    exact Toric.IsRationalFunctional.realCharacter h (AddMonoidHom.eval n).toIntLinearMap
  have he : (LinearMap.ker (s.normal n) : Set V) = {x | ℓ x = 0} := by ext; simp [ℓ]
  rw [he]
  exact isRationalNormalPolyhedron_setOf_eq_const ℓ hℓ 0

end Rational

end KSSpace

namespace IndexedWall

variable {N V L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [LieRing L] [LieAlgebra ℚ L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i} (s : KSSpace h)
  {d : PositiveDegrees N} {ℒ : N → Submodule ℚ L}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

/-- The full hyperplane `w⊥` of a supported ray `w`, labelled by an element of the completed
group of `w`. -/
def hyperplane (w : SupportedRay d) (g : d.completedBCHGroup ℒ)
    (hg : g ∈ d.completedRaySubgroup ℒ w) : IndexedWall s d ℒ where
  ray := w
  support := LinearMap.ker (s.normal w.generator)
  exists_pointedCone_coe_eq := ⟨PointedCone.ofSubmodule (LinearMap.ker (s.normal w.generator)),
    PointedCone.coe_ofSubmodule _⟩
  rational_support := s.isRationalNormalPolyhedron_ker_normal w.generator
  direction_support := by
    rw [← Submodule.coe_toAffineSubspace, AffineSubspace.affineSpan_coe,
      Submodule.toAffineSubspace_direction]
  label := g
  label_mem := hg

variable (w : SupportedRay d) (g : d.completedBCHGroup ℒ) (hg : g ∈ d.completedRaySubgroup ℒ w)

/-- The full hyperplane wall lies on the given supported ray. -/
@[simp]
theorem hyperplane_ray : (hyperplane s w g hg).ray = w := (rfl)

/-- The support of the full hyperplane wall is the hyperplane `w⊥`. -/
@[simp]
theorem hyperplane_support :
    (hyperplane s w g hg).support = LinearMap.ker (s.normal w.generator) := (rfl)

/-- The full hyperplane wall carries the given label. -/
@[simp]
theorem hyperplane_label : (hyperplane s w g hg).label = g := (rfl)

/-- A point lies on the full hyperplane wall exactly when it annihilates the ray generator. -/
theorem mem_hyperplane_support {θ : V} :
    θ ∈ (hyperplane s w g hg).support ↔ s.evaluation θ w.generator = 0 := by
  simp

/-- Two full hyperplane walls whose rays contain natural multiples of a common lattice vector
share one hyperplane support, even when that vector lies outside the allowed monoid. -/
theorem hyperplane_support_eq_of_nsmul_mem_rayDegrees
    {v w : SupportedRay d} {g : d.completedBCHGroup ℒ} (hg : g ∈ d.completedRaySubgroup ℒ v)
    {g' : d.completedBCHGroup ℒ} (hg' : g' ∈ d.completedRaySubgroup ℒ w)
    {m : N} {p q : ℕ} (hv : p • m ∈ v.rayDegrees) (hw : q • m ∈ w.rayDegrees) :
    (hyperplane s v g hg).support = (hyperplane s w g' hg').support := by
  have aux {r : SupportedRay d} {a : ℕ} (hr : a • m ∈ r.rayDegrees) (θ : V) :
      s.evaluation θ r.generator = 0 ↔ s.evaluation θ m = 0 := by
    have ha := (SupportedRay.pos_of_nsmul_mem_rayDegrees hr).ne'
    obtain ⟨-, b, hb, he⟩ := SupportedRay.mem_rayDegrees.mp hr
    simpa [zsmul_eq_mul, nsmul_eq_mul, ha, hb.ne'] using
      (show s.evaluation θ (b • r.generator) = 0 ↔ s.evaluation θ (a • m) = 0 by rw [he])
  ext θ
  rw [mem_hyperplane_support, mem_hyperplane_support, aux hv, aux hw]

end IndexedWall

end TauCeti
