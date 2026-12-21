/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.Ray.Completion
public import TauCeti.Analysis.Convex.Polyhedron.Rational.Cone
public import TauCeti.Geometry.ScatteringDiagram.KS.Ray
public import TauCeti.Geometry.ScatteringDiagram.Path.Completed

/-!
# Indexed walls and abelian-ray presentations of KS diagrams

An indexed wall of a Kontsevich–Soibelman space is a rational codimension-one cone in the
hyperplane `w⊥` of a supported ray `w`, labelled by an element of the completed ray subgroup of
`w`. An indexed wall presentation is a family of indexed walls only finitely many of whose labels
survive each degree cutoff. Repeated supports keep distinct indices, and supports need not form a
complex.

Two indexed walls with the same affine span lie on the same supported ray when the degree group
has unique division, and the same holds when their rays contain positive multiples of a common
lattice vector (even if that vector lies outside the allowed monoid). When rays are abelian
(`TauCeti.IsAbelianRays`), their labels commute. At each cutoff the active walls of a
presentation have a finite path product, multiplying simultaneous coplanar crossings without
choosing an order, and lowering the cutoff projects transport while forgetting walls whose labels
become trivial.

For a Lie algebra graded over a commutative `ℚ`-algebra `R`, one applies this construction to the
restricted `ℚ`-grading `fun n => (ℒ n).restrictScalars ℚ`, whose completed BCH group is
canonically identified with `d.completedBCHGroup ℒ` by
`TauCeti.PositiveDegrees.completedBCHRestrictScalarsEquiv`.

## References

* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*, §1.1,
  [arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2).
* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §§2–3,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/ScatteringDiagram/KS/IndexedWall.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original author: Claude Code.
-/

public section

noncomputable section

open CategoryTheory Opposite Set TauCeti.CompletedGroup

namespace TauCeti

variable {N V L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [LieRing L] [LieAlgebra ℚ L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  (s : KSSpace h) (d : PositiveDegrees N) (ℒ : N → Submodule ℚ L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

/-- A rational codimension-one cone in the hyperplane of a supported ray, labelled in the
completed group of that ray. Lineality is allowed. -/
@[ext]
structure IndexedWall where
  /-- The supported primitive ray indexing the wall. -/
  ray : SupportedRay d
  /-- The actual support, independent of an inequality presentation. -/
  support : Set V
  /-- The support is a cone with apex zero. -/
  exists_pointedCone_coe_eq : ∃ σ : PointedCone ℝ V, (σ : Set V) = support
  /-- The support has rational normals. -/
  rational_support : IsRationalNormalPolyhedron h support
  /-- The support spans the hyperplane of the ray. -/
  direction_support :
    (affineSpan ℝ support).direction = LinearMap.ker (s.normal ray.generator)
  /-- The completed wall label. -/
  label : d.completedBCHGroup ℒ
  /-- The label lies in the completed group of the ray. -/
  label_mem : label ∈ d.completedRaySubgroup ℒ ray

namespace IndexedWall

variable {s d ℒ} (W : IndexedWall s d ℒ)

/-- The apex of the cone lies in the support. -/
@[simp]
theorem zero_mem_support : (0 : V) ∈ W.support := by
  obtain ⟨σ, hσ⟩ := W.exists_pointedCone_coe_eq
  exact hσ ▸ σ.zero_mem

/-- The support is a closed convex polyhedron. -/
theorem isConvexPolyhedron : IsConvexPolyhedron W.support :=
  W.rational_support.isConvexPolyhedron

/-- The support has a presentation by linear inequalities with zero offsets. -/
theorem exists_rationalAffinePolyhedron_offset_zero :
    ∃ P : RationalAffinePolyhedron h, P.carrier = W.support ∧ ∀ j, P.inequality j 0 = 0 := by
  obtain ⟨σ, hσ⟩ := W.exists_pointedCone_coe_eq
  have hC : IsRationalNormalPolyhedron h (σ : Set V) := hσ ▸ W.rational_support
  obtain ⟨P, hP, h0⟩ := hC.isLatticeRational.exists_rationalAffinePolyhedron_offset_zero h
  exact ⟨P, hP.trans hσ, h0⟩

/-- The normal of every degree on the ray cuts out the direction of the support. -/
theorem ker_normal_of_mem_rayDegrees {n : N} (hn : n ∈ W.ray.rayDegrees) :
    LinearMap.ker (s.normal n) = (affineSpan ℝ W.support).direction := by
  obtain ⟨a, ha, he⟩ := s.exists_normal_eq_smul_of_mem_rayDegrees hn
  rw [he, LinearMap.ker_smul _ _ ha.ne', W.direction_support]

/-- Every degree on the ray vanishes on the support. -/
theorem evaluation_eq_zero_of_mem_rayDegrees {n : N} (hn : n ∈ W.ray.rayDegrees) {θ : V}
    (hθ : θ ∈ W.support) : s.evaluation θ n = 0 := by
  have hmem : θ ∈ LinearMap.ker (s.normal n) := by
    rw [W.ker_normal_of_mem_rayDegrees hn, direction_affineSpan]
    simpa using vsub_mem_vectorSpan ℝ hθ W.zero_mem_support
  simpa using hmem

/-- The support has codimension one. -/
theorem finrank_direction_add_one :
    Module.finrank ℝ (affineSpan ℝ W.support).direction + 1 = Module.finrank ℝ V := by
  let := h.finiteDimensional
  obtain ⟨n, hn⟩ := W.ray.rayDegrees_nonempty
  rw [← W.ker_normal_of_mem_rayDegrees hn]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero
    (s.normal_ne_zero d (SupportedRay.mem_rayDegrees.mp hn).1
      (SupportedRay.ne_zero_of_mem_rayDegrees hn))

/-- Indexed walls with the same affine span lie on the same supported ray. -/
theorem ray_eq_of_affineSpan_eq [HasUniqueDiv N] (W W' : IndexedWall s d ℒ)
    (hWW' : affineSpan ℝ W.support = affineSpan ℝ W'.support) : W.ray = W'.ray := by
  obtain ⟨n, hn⟩ := W.ray.rayDegrees_nonempty
  obtain ⟨m, hm⟩ := W'.ray.rayDegrees_nonempty
  refine s.eq_of_mem_rayDegrees_of_ker_normal_le hn hm ?_
  rw [W.ker_normal_of_mem_rayDegrees hn, W'.ker_normal_of_mem_rayDegrees hm, hWW']

/-- With abelian rays, the labels of indexed walls with the same affine span commute. -/
theorem commute_label_of_affineSpan_eq [HasUniqueDiv N] [IsAbelianRays d ℒ]
    (W W' : IndexedWall s d ℒ)
    (hWW' : affineSpan ℝ W.support = affineSpan ℝ W'.support) : Commute W.label W'.label :=
  d.commute_of_mem_completedRaySubgroup ℒ W.label_mem
    (W.ray_eq_of_affineSpan_eq W' hWW' ▸ W'.label_mem)


/-- With abelian rays, the labels of indexed walls whose rays contain natural multiples of a common
lattice vector commute, even when that vector lies outside the allowed monoid. -/
theorem commute_label_of_nsmul_mem_rayDegrees [HasUniqueDiv N] [IsAbelianRays d ℒ]
    (W W' : IndexedWall s d ℒ) {m : N} {p q : ℕ}
    (hW : p • m ∈ W.ray.rayDegrees) (hW' : q • m ∈ W'.ray.rayDegrees) :
    Commute W.label W'.label :=
  d.commute_of_mem_completedRaySubgroup ℒ W.label_mem
    (SupportedRay.eq_of_nsmul_mem_rayDegrees hW hW' ▸ W'.label_mem)

end IndexedWall

/-- A family of indexed walls with only finitely many labels surviving each degree cutoff.
Repeated walls retain distinct indices. -/
@[ext]
structure IndexedWallPresentation (ι : Type*) where
  /-- The indexed walls, with their supports and completed labels. -/
  wall : ι → IndexedWall s d ℒ
  /-- Only finitely many indexed labels are nonidentity at any fixed order. -/
  finite_active : HasFiniteSupport (fun j => (wall j).label)

namespace IndexedWallPresentation

variable {s d ℒ} {ι : Type*} (D : IndexedWallPresentation s d ℒ ι)

/-- The common wall data used for finite-order transport. -/
def toCompletedWallFamily : CompletedWallFamily (d.bchTower ℒ) ι V where
  support j := (D.wall j).support
  normal j := s.normal (D.wall j).ray.generator
  label j := (D.wall j).label
  finite_active := D.finite_active

/-- The family preserves the wall supports. -/
@[simp] theorem toCompletedWallFamily_support (j : ι) :
    D.toCompletedWallFamily.support j = (D.wall j).support := (rfl)

/-- The family uses the given coorienting normals. -/
@[simp] theorem toCompletedWallFamily_normal (j : ι) :
    D.toCompletedWallFamily.normal j = s.normal (D.wall j).ray.generator := (rfl)

/-- The family preserves the completed labels. -/
@[simp] theorem toCompletedWallFamily_label (j : ι) :
    D.toCompletedWallFamily.label j = (D.wall j).label := (rfl)

/-- The indices whose labels survive the order-`k` projection. -/
def active (k : ℕ) : Set ι :=
  D.toCompletedWallFamily.active k

/-- Activity is exactly nontriviality of the projected label. -/
@[simp]
theorem mem_active (k : ℕ) (j : ι) :
    j ∈ D.active k ↔ projection k (D.wall j).label ≠ 1 :=
  D.toCompletedWallFamily.mem_active k j

/-- The active wall index type is finite at every order. -/
instance finiteActive (k : ℕ) : Finite (D.active k) :=
  D.toCompletedWallFamily.finiteActive k

/-- A label active at a lower order is also active at every higher order. -/
theorem active_mono : Monotone D.active := D.toCompletedWallFamily.active_mono

variable [HasUniqueDiv N] [IsAbelianRays d ℒ]

/-- The projected labels of active walls with the same affine span commute. -/
theorem commute_projection_of_affineSpan_eq (k : ℕ) (a b : D.active k)
    (hab : affineSpan ℝ (D.wall a).support = affineSpan ℝ (D.wall b).support) :
    Commute (projection k (D.wall a).label) (projection k (D.wall b).label) :=
  ((D.wall a).commute_label_of_affineSpan_eq (D.wall b) hab).map (projection k)

/-- The order-`k` transport along a path admissible for the finite active wall family. Each
wall is cooriented by the normal of the generator of its ray. -/
def levelPathProduct (k : ℕ)
    {x y : WallComplement (fun j : D.active k => (D.wall j).support)}
    (p : AdmissiblePLPath x y) : BCHGroup (d.truncatedLie ℒ k) :=
  -- The tower object is the bundled BCH group (`PositiveDegrees.bchTower_obj`).
  D.toCompletedWallFamily.levelPathProduct D.commute_projection_of_affineSpan_eq k p

/-- The grouped wall-family product characterizes finite-order transport, independently of which
proof of coplanar commutation is used. -/
theorem levelPathProduct_eq_wallPathProduct (k : ℕ)
    {x y : WallComplement (fun j : D.active k => (D.wall j).support)} (p : AdmissiblePLPath x y)
    (comm : ∀ a b : D.active k,
      affineSpan ℝ (D.wall a).support = affineSpan ℝ (D.wall b).support →
        Commute (projection k (D.wall a).label) (projection k (D.wall b).label)) :
    D.levelPathProduct k p = p.wallPathProduct (fun j : D.active k =>
      s.normal (D.wall j).ray.generator) (fun j => projection k (D.wall j).label) comm :=
  D.toCompletedWallFamily.levelPathProduct_eq_wallPathProduct
    D.commute_projection_of_affineSpan_eq k p

/-- The constant path has identity transport. -/
@[simp]
theorem levelPathProduct_nil (k : ℕ)
    (x : WallComplement (fun j : D.active k => (D.wall j).support)) :
    D.levelPathProduct k (Quiver.Path.nil : AdmissiblePLPath x x) = 1 :=
  -- The tower identity is the BCH identity (`PositiveDegrees.bchTower_obj`).
  D.toCompletedWallFamily.levelPathProduct_nil D.commute_projection_of_affineSpan_eq k x

/-- Concatenated paths multiply with the second transport on the left. -/
@[simp]
theorem levelPathProduct_comp (k : ℕ)
    {x y z : WallComplement (fun j : D.active k => (D.wall j).support)}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath y z) :
    D.levelPathProduct k (p.comp q) = D.levelPathProduct k q * D.levelPathProduct k p :=
  -- Tower multiplication is BCH multiplication (`PositiveDegrees.bchTower_obj`).
  D.toCompletedWallFamily.levelPathProduct_comp D.commute_projection_of_affineSpan_eq k p q

/-- Reversing a path inverts its finite-order transport. -/
@[simp]
theorem levelPathProduct_reverse (k : ℕ)
    {x y : WallComplement (fun j : D.active k => (D.wall j).support)} (p : AdmissiblePLPath x y) :
    D.levelPathProduct k p.reverse = (D.levelPathProduct k p)⁻¹ :=
  -- Tower inversion is BCH inversion (`PositiveDegrees.bchTower_obj`).
  D.toCompletedWallFamily.levelPathProduct_reverse D.commute_projection_of_affineSpan_eq
    (fun j => (D.wall j).direction_support.symm.le) k p

/-- Lowering the cutoff projects transport and forgets exactly the walls that become inactive. -/
theorem truncationMap_levelPathProduct {k l : ℕ} (hkl : k ≤ l)
    {x y : WallComplement (fun j : D.active l => (D.wall j).support)} (p : AdmissiblePLPath x y) :
    BCHGroup.truncationMap d ℒ hkl (D.levelPathProduct l p) =
      D.levelPathProduct k
        ((WallComplement.restrictPrefunctor (fun j : D.active l => (D.wall j).support)
          (Set.inclusion (D.active_mono hkl))).mapPath p) := by
  have hproj := D.toCompletedWallFamily.map_levelPathProduct D.commute_projection_of_affineSpan_eq
    hkl p
  simp only [PositiveDegrees.bchTower_map] at hproj
  exact hproj

end IndexedWallPresentation

end TauCeti
