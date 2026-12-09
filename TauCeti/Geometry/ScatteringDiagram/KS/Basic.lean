/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BCHGroup
public import TauCeti.Algebra.Lie.Graded.Orthogonal
public import TauCeti.Algebra.Lie.Subalgebra.RestrictScalars
public import TauCeti.Geometry.ScatteringDiagram.KS.Space
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Word

/-!
# Finite Kontsevich–Soibelman complexes

A `KSComplex` decorates the walls of a finite conical polyhedral complex with positive
degree normals and labels in the corresponding finite-order orthogonal BCH subgroups.
The path product evaluates the signed crossing word on the wall labels. Lowering the
cutoff preserves the complex and its coorientations, and projects the path products to the
smaller BCH group. The positive and negative degree points give endpoints off all walls.

Adapted from `Mei/Geometry/ScatteringDiagram/KS/Basic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved.
Authors: Codex.

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*,
  [arXiv:1603.00416](https://arxiv.org/abs/1603.00416), Definition 2.1 and §§2.9–2.11.
-/

public section

namespace TauCeti

open Toric WallComplement

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [LieRing L] [LieAlgebra R L]
  {i : (N →+ ℤ) →+ V} {h : IsIntegralLattice i}
  (s : KSSpace h) (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

/-- A finite conical scattering diagram with positive-degree coorientations and
orthogonal BCH labels, retaining degrees of order at most `k`. -/
@[ext]
structure KSComplex (C : FinitePolyhedralComplex h) (k : ℕ) where
  /-- All cells are cones with apex zero. Lineality is allowed. -/
  isConical : C.IsConical
  /-- Each wall is cooriented by evaluation at this degree. -/
  degree : C.walls → N
  /-- The coorienting degrees belong to the positive monoid. -/
  degree_mem (P : C.walls) : degree P ∈ d.monoid
  /-- Every coorienting degree is nonzero. -/
  degree_ne_zero (P : C.walls) : degree P ≠ 0
  /-- The wall lies in the hyperplane of its coorienting degree. -/
  evaluation_eq_zero (P : C.walls) (θ : V) (hθ : θ ∈ (P : Set V)) : s.evaluation θ (degree P) = 0
  /-- The wall label at the retained cutoff. -/
  label : C.walls → BCHGroup (d.truncatedLie ℒ k)
  /-- The logarithm of the label is supported on degrees annihilating the wall. -/
  log_label_mem (P : C.walls) : BCHGroup.log (label P) ∈
    orthogonalLieSubalgebra (d.truncatedGrading ℒ k) (s.evaluation '' (P : Set V))

namespace KSComplex

variable {s d ℒ} {C : FinitePolyhedralComplex h} {k l m : ℕ}
  (D : KSComplex s d ℒ C k)

/-- The coorientation of a wall as a real linear functional. -/
def normal (P : C.walls) : V →ₗ[ℝ] ℝ := s.normal (D.degree P)

/-- The wall normal evaluates an ambient point at the coorienting degree. -/
@[simp]
theorem normal_apply (P : C.walls) (θ : V) :
    D.normal P θ = s.evaluation θ (D.degree P) :=
  s.normal_apply _ _

/-- The kernel of the coorientation is the direction of the wall's affine span. -/
theorem ker_normal (P : C.walls) :
    LinearMap.ker (D.normal P) = (affineSpan ℝ (P : Set V)).direction := by
  let := h.finiteDimensional
  have hn : D.normal P ≠ 0 := by
    exact s.normal_ne_zero d (D.degree_mem P) (D.degree_ne_zero P)
  have hspan : affineSpan ℝ (P : Set V) ≤ (LinearMap.ker (D.normal P)).toAffineSubspace :=
    affineSpan_le.mpr fun θ hθ => by simpa using D.evaluation_eq_zero P θ hθ
  have hdim := (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).2
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  apply (Submodule.eq_of_le_of_finrank_le _ (by omega : _)).symm
  simpa only [Submodule.toAffineSubspace_direction] using AffineSubspace.direction_le hspan

include D in
/-- The positive degree point lies on no wall. -/
theorem degreePoint_notMem (P : C.walls) : s.degreePoint d ∉ (P : Set V) :=
  fun hP => (s.evaluation_degreePoint_pos d (D.degree_mem P) (D.degree_ne_zero P)).ne'
    (D.evaluation_eq_zero P _ hP)

include D in
/-- The negative degree point lies on no wall. -/
theorem neg_degreePoint_notMem (P : C.walls) : -s.degreePoint d ∉ (P : Set V) := by
  intro hP
  have hz := D.evaluation_eq_zero P _ hP
  rw [map_neg, AddMonoidHom.neg_apply, neg_eq_zero] at hz
  exact (s.evaluation_degreePoint_pos d (D.degree_mem P) (D.degree_ne_zero P)).ne' hz

variable [Algebra ℚ R] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]

/-- Each label belongs to the subgroup of exponentials of the finite orthogonal Lie algebra. -/
theorem label_mem_bchSubgroup (P : C.walls) :
    D.label P ∈
      ((orthogonalLieSubalgebra (d.truncatedGrading ℒ k)
        (s.evaluation '' (P : Set V))).restrictScalarsIncl ℚ).range.bchSubgroup := by
  simpa only [LieSubalgebra.mem_bchSubgroup, LieSubalgebra.mem_range_restrictScalarsIncl]
    using D.log_label_mem P

variable {x y z : WallComplement (fun P : C.walls => (P : Set V))}

/-- Evaluate the signed crossing word on the labels, multiplying later crossings on
the left. -/
noncomputable def pathProduct (p : AdmissiblePLPath x y) : BCHGroup (d.truncatedLie ℒ k) :=
  FreeGroup.lift D.label (p.crossingWord D.normal)

/-- The finite path product is the homomorphic evaluation of the crossing word. -/
theorem pathProduct_def (p : AdmissiblePLPath x y) :
    D.pathProduct p = FreeGroup.lift D.label (p.crossingWord D.normal) := (rfl)

/-- A constant path has identity product. -/
@[simp]
theorem pathProduct_nil : D.pathProduct (Quiver.Path.nil : AdmissiblePLPath x x) = 1 := by
  simp [pathProduct_def]

/-- Concatenation multiplies path products with the later path on the left. -/
@[simp]
theorem pathProduct_comp (p : AdmissiblePLPath x y) (q : AdmissiblePLPath y z) :
    D.pathProduct (p.comp q) = D.pathProduct q * D.pathProduct p := by
  simp [pathProduct_def]

/-- Reversing a path inverts its product. -/
@[simp]
theorem pathProduct_reverse (p : AdmissiblePLPath x y) :
    D.pathProduct p.reverse = (D.pathProduct p)⁻¹ := by
  simp [pathProduct_def, D.ker_normal]

/-- Inserting allowed subdivision vertices preserves the path product. -/
theorem pathProduct_eq_of_isSubdivision {p q : AdmissiblePLPath x y} (hpq : p.IsSubdivision q) :
    D.pathProduct q = D.pathProduct p := by
  rw [pathProduct_def, pathProduct_def, hpq.crossingWord_eq]

/-- Lower the cutoff and project the labels, keeping the complex and coorientations. -/
noncomputable def truncate (D : KSComplex s d ℒ C l) (hkl : k ≤ l) : KSComplex s d ℒ C k where
  isConical := D.isConical
  degree := D.degree
  degree_mem := D.degree_mem
  degree_ne_zero := D.degree_ne_zero
  evaluation_eq_zero := D.evaluation_eq_zero
  label P := BCHGroup.map ((d.truncationMap ℒ hkl).restrictScalars ℚ) (D.label P)
  log_label_mem P := by
    rw [BCHGroup.log_map, LieHom.restrictScalars_apply, ←
      map_truncationMap_orthogonalLieSubalgebra ℒ d _ hkl]
    exact ⟨BCHGroup.log (D.label P), D.log_label_mem P, rfl⟩

/-- Truncation retains the coorienting degrees. -/
@[simp]
theorem truncate_degree (D : KSComplex s d ℒ C l) (hkl : k ≤ l) (P : C.walls) :
    (D.truncate hkl).degree P = D.degree P := (rfl)

/-- Truncation retains the wall normals. -/
@[simp]
theorem truncate_normal (D : KSComplex s d ℒ C l) (hkl : k ≤ l) :
    (D.truncate hkl).normal = D.normal := (rfl)

/-- Truncation sends each label through the BCH quotient homomorphism. -/
@[simp]
theorem truncate_label (D : KSComplex s d ℒ C l) (hkl : k ≤ l) (P : C.walls) :
    (D.truncate hkl).label P =
      BCHGroup.map ((d.truncationMap ℒ hkl).restrictScalars ℚ) (D.label P) := (rfl)

/-- Truncation to the same order retains the diagram. -/
@[simp]
theorem truncate_refl : D.truncate le_rfl = D := by
  ext P
  · simp
  · apply BCHGroup.log.injective
    simp

/-- Successive cutoff projections agree with the direct cutoff projection. -/
@[simp]
theorem truncate_truncate (D : KSComplex s d ℒ C m) (hkl : k ≤ l) (hlm : l ≤ m) :
    (D.truncate hlm).truncate hkl = D.truncate (hkl.trans hlm) := by
  ext P
  · simp
  · apply BCHGroup.log.injective
    simpa only [truncate_label, BCHGroup.log_map, LieHom.restrictScalars_apply,
      LieHom.comp_apply] using
      DFunLike.congr_fun (d.truncationMap_comp ℒ hkl hlm) (BCHGroup.log (D.label P))

/-- The product along a path at lower order is the image of the original path product. -/
@[simp]
theorem pathProduct_truncate (D : KSComplex s d ℒ C l) (hkl : k ≤ l) (p : AdmissiblePLPath x y) :
    (D.truncate hkl).pathProduct p =
      BCHGroup.map ((d.truncationMap ℒ hkl).restrictScalars ℚ) (D.pathProduct p) := by
  let f := BCHGroup.map ((d.truncationMap ℒ hkl).restrictScalars ℚ)
  have hlift : FreeGroup.lift (D.truncate hkl).label = f.comp (FreeGroup.lift D.label) := by
    ext P
    simp [f]
  rw [pathProduct_def, pathProduct_def, truncate_normal, hlift, MonoidHom.comp_apply]

/-- A finite KS complex is consistent if its path products depend only on the endpoints. -/
def IsConsistent : Prop :=
  ∀ ⦃x y : WallComplement (fun P : C.walls => (P : Set V))⦄ (p q : AdmissiblePLPath x y),
    D.pathProduct p = D.pathProduct q

/-- Consistency identifies the products of any two admissible paths with the same endpoints. -/
theorem IsConsistent.pathProduct_eq {D : KSComplex s d ℒ C k} (hD : D.IsConsistent)
    (p q : AdmissiblePLPath x y) : D.pathProduct p = D.pathProduct q :=
  hD p q

/-- A diagram is consistent exactly when every admissible loop has identity product. -/
theorem isConsistent_iff_pathProduct_eq_one :
    D.IsConsistent ↔ ∀ (x : WallComplement (fun P : C.walls => (P : Set V)))
      (p : AdmissiblePLPath x x), D.pathProduct p = 1 := by
  refine ⟨fun hD x p => (hD.pathProduct_eq p .nil).trans D.pathProduct_nil, ?_⟩
  intro hD x y p q
  exact mul_left_cancel <| by
    simpa only [pathProduct_comp] using (hD x (p.comp q.reverse)).trans
      (hD x (q.comp q.reverse)).symm

/-- Lowering the cutoff preserves consistency. -/
theorem IsConsistent.truncate {D : KSComplex s d ℒ C l} (hD : D.IsConsistent) (hkl : k ≤ l) :
    (D.truncate hkl).IsConsistent := by
  intro x y p q
  simp only [pathProduct_truncate, hD.pathProduct_eq p q]

variable {D} (hD : D.IsConsistent)

include hD in
/-- Between off-wall points of a consistent complex there is a unique common path product. -/
theorem IsConsistent.existsUnique_pathProduct
    (x y : WallComplement (fun P : C.walls => (P : Set V))) :
    ∃! a, ∀ p : AdmissiblePLPath x y, D.pathProduct p = a := by
  obtain ⟨p, -⟩ := AdmissiblePLPath.exists_length_eq_two
    (fun P : C.walls => C.isConvexPolyhedron (FinitePolyhedralComplex.mem_cellsOfCodimension.mp
      P.property).1)
    (fun P => (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).2) x y
  exact ⟨D.pathProduct p, fun q => hD.pathProduct_eq q p, fun _ ha => (ha p).symm⟩

/-- Transport between off-wall points of a consistent diagram is the common path product. -/
noncomputable def IsConsistent.transport
    (x y : WallComplement (fun P : C.walls => (P : Set V))) : BCHGroup (d.truncatedLie ℒ k) :=
  (hD.existsUnique_pathProduct x y).exists.choose

/-- Every admissible path computes the transport between its endpoints. -/
theorem IsConsistent.pathProduct_eq_transport (p : AdmissiblePLPath x y) :
    D.pathProduct p = hD.transport x y :=
  (hD.existsUnique_pathProduct x y).exists.choose_spec p

/-- Truncating a consistent complex projects its transport between off-wall points. -/
@[simp]
theorem IsConsistent.transport_truncate (hkl : l ≤ k)
    (x y : WallComplement (fun P : C.walls => (P : Set V))) :
    (hD.truncate hkl).transport x y =
      BCHGroup.map ((d.truncationMap ℒ hkl).restrictScalars ℚ) (hD.transport x y) := by
  refine ((hD.truncate hkl).existsUnique_pathProduct x y).unique
    ((hD.truncate hkl).pathProduct_eq_transport (x := x) (y := y)) ?_
  intro p
  rw [pathProduct_truncate, hD.pathProduct_eq_transport]

end KSComplex
end TauCeti
