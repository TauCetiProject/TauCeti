/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.KS.Basic
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Word
import TauCeti.Geometry.ScatteringDiagram.Path.PolyhedralComplex
public import TauCeti.Geometry.ScatteringDiagram.FiniteWallDiagram.Basic

/-!
# Path products of KS complexes

A path product evaluates the signed crossing word on a KS complex's wall labels, with the
first crossing contributing the rightmost factor. An admissible path visits at most one wall
at each crossing time. This permits arbitrary wall labels even on distinct coplanar cells.
The underlying `FiniteWallDiagram` defines path products, consistency and transport. This module
computes those products using grading normals and shows that path products and transport commute
with cutoff changes. The positive and negative degree points serve as base points of the two
chambers.

The transport is the group-valued path product in T. Bridgeland, *Scattering diagrams, Hall
algebras and stability conditions*, Definition 2.2,
[arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
Adapted from `Mei/Geometry/ScatteringDiagram/KS/Basic.lean` and
`Mei/Geometry/ScatteringDiagram/Finite.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

namespace TauCeti.KSComplex

open WallComplement

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [SMul ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  {s : KSSpace h} {d : PositiveDegrees N} {ℒ : N → Submodule R L}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {C : FinitePolyhedralComplex h} {k l : ℕ} (D : KSComplex s d ℒ C k)

variable {x y z : WallComplement (fun P : C.walls => (P : Set V))}

/-- The positive degree point, as a point off every wall of the complex. -/
def degreePoint : WallComplement (fun P : C.walls => (P : Set V)) :=
  ⟨s.degreePoint d, D.degreePoint_not_mem⟩

@[simp]
theorem degreePoint_val : D.degreePoint.val = s.degreePoint d := (rfl)

/-- The negative degree point, as a point off every wall of the complex. -/
def negDegreePoint : WallComplement (fun P : C.walls => (P : Set V)) :=
  ⟨-s.degreePoint d, D.neg_degreePoint_not_mem⟩

@[simp]
theorem negDegreePoint_val : D.negDegreePoint.val = -s.degreePoint d := (rfl)

/-- Forget the grading and retain the coorientations and group labels. -/
def toFiniteWallDiagram : FiniteWallDiagram C (BCHGroup (d.truncatedLie ℒ k)) :=
  FiniteWallDiagram.ofNormals (fun P => s.normal (D.degree P)) D.ker_normal D.label

@[simp] theorem toFiniteWallDiagram_coorientation (P : C.walls) :
    D.toFiniteWallDiagram.coorientation P = rayOfNeZero ℝ (s.normal (D.degree P))
      (FinitePolyhedralComplex.ne_zero_of_ker_eq_wall_direction (P := P) (D.ker_normal P)) := by
  rw [toFiniteWallDiagram, FiniteWallDiagram.ofNormals_coorientation]

@[simp] theorem toFiniteWallDiagram_label (P : C.walls) :
    D.toFiniteWallDiagram.label P = D.label P := by
  rw [toFiniteWallDiagram, FiniteWallDiagram.ofNormals_label]

/-- The path product is the free-group evaluation on the given labels and coorientations. -/
theorem pathProduct_toFiniteWallDiagram (p : AdmissiblePLPath x y) :
    D.toFiniteWallDiagram.pathProduct p =
      FreeGroup.lift D.label (p.crossingWord fun P => s.normal (D.degree P)) :=
  FiniteWallDiagram.pathProduct_ofNormals _ D.ker_normal D.label p

/-- The product along a single admissible segment evaluates its crossing letters in reverse
time order. -/
theorem pathProduct_toPath (e : x ⟶ y) :
    D.toFiniteWallDiagram.pathProduct e.toPath = ((C.orderedCrossings e).reverse.map fun a =>
      FreeGroup.lift D.label (C.crossingLetter (fun P => s.normal (D.degree P)) x y a.1)).prod := by
  choose r hr hn using fun P => D.toFiniteWallDiagram.exists_pos_normal_eq_smul P
    (FinitePolyhedralComplex.ne_zero_of_ker_eq_wall_direction (D.ker_normal P))
    (D.toFiniteWallDiagram_coorientation P)
  rw [FiniteWallDiagram.pathProduct_toPath,
    funext D.toFiniteWallDiagram_label, funext hn]
  simp only [C.crossingLetter_smul _ r hr]

variable {L' : Type*} [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  {ℳ : N → Submodule R L'} [GradedLieAlgebra ℳ] [IsPositiveGrading d ℳ]

/-- Forgetting degrees commutes with mapping labels. -/
@[simp] theorem toFiniteWallDiagram_mapLabels (D : KSComplex s d ℒ C l)
    (φ : BCHGroup (d.truncatedLie ℒ l) →* BCHGroup (d.truncatedLie ℳ k))
    (hφ : ∀ S, (s.labelSubgroup d ℒ S l).map φ ≤ s.labelSubgroup d ℳ S k) :
    (D.mapLabels φ hφ).toFiniteWallDiagram = D.toFiniteWallDiagram.mapLabels φ := by
  ext P <;> simp [toFiniteWallDiagram]

/-- Truncating a diagram projects its path products by the BCH transition homomorphism. -/
@[simp]
theorem pathProduct_truncate (D : KSComplex s d ℒ C l) (hkl : k ≤ l)
    (p : AdmissiblePLPath x y) :
    (D.truncate hkl).toFiniteWallDiagram.pathProduct p =
      BCHGroup.truncationMap d ℒ hkl (D.toFiniteWallDiagram.pathProduct p) := by
  rw [truncate_eq_mapLabels, toFiniteWallDiagram_mapLabels, FiniteWallDiagram.pathProduct_mapLabels]

/-- A consistent KS complex remains consistent after truncation. -/
theorem isConsistent_truncate {D : KSComplex s d ℒ C l}
    (hD : D.toFiniteWallDiagram.IsConsistent) (hkl : k ≤ l) :
    (D.truncate hkl).toFiniteWallDiagram.IsConsistent := by
  rw [truncate_eq_mapLabels, toFiniteWallDiagram_mapLabels]
  exact hD.mapLabels _

/-- Truncating a consistent complex projects transport by the BCH transition homomorphism. -/
@[simp]
theorem transport_truncate_of_isConsistent {D : KSComplex s d ℒ C k}
    (hD : D.toFiniteWallDiagram.IsConsistent) (hkl : l ≤ k)
    (x y : WallComplement (fun P : C.walls => (P : Set V))) :
    (isConsistent_truncate hD hkl).transport x y =
      BCHGroup.truncationMap d ℒ hkl (hD.transport x y) := by
  obtain ⟨p⟩ := C.nonempty_admissiblePLPath x y
  rw [← (isConsistent_truncate hD hkl).pathProduct_eq_transport p,
    ← hD.pathProduct_eq_transport p, pathProduct_truncate]

end TauCeti.KSComplex
