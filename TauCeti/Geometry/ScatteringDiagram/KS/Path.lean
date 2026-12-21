/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.KS.Basic
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Word
import TauCeti.Geometry.ScatteringDiagram.Path.PolyhedralComplex
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Perturbation

/-!
# Path products of KS complexes

A path product evaluates the signed crossing word on a KS complex's wall labels, with the
first crossing contributing the rightmost factor. An admissible path visits at most one wall
at each crossing time. This permits arbitrary wall labels even on distinct coplanar cells.
Consistency means that loop products are trivial. A consistent complex has well-defined
transport between off-wall points, with identity, composition, and reversal laws. The positive
and negative degree points lie off every wall and serve as base points of the two chambers.
Both path products and transport commute with cutoff changes.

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

/-- The product obtained by evaluating a path's signed crossing word in the order-`k`
BCH group. The first crossing contributes the rightmost factor. -/
def pathProduct (p : AdmissiblePLPath x y) : BCHGroup (d.truncatedLie ℒ k) :=
  FreeGroup.lift D.label (p.crossingWord fun P => s.normal (D.degree P))

/-- The path product is the free-group evaluation on the given labels and coorientations. -/
theorem pathProduct_def (p : AdmissiblePLPath x y) :
    D.pathProduct p = FreeGroup.lift D.label (p.crossingWord fun P => s.normal (D.degree P)) :=
  (rfl)

/-- The product along a single admissible segment evaluates its crossing letters in reverse
time order. -/
theorem pathProduct_toPath (e : x ⟶ y) :
    D.pathProduct e.toPath = ((C.orderedCrossings e).reverse.map fun a =>
      FreeGroup.lift D.label (C.crossingLetter (fun P => s.normal (D.degree P)) x y a.1)).prod := by
  simp only [pathProduct_def, Quiver.Path.crossingWord_toPath, C.segmentCrossingWord_def,
    map_list_prod, List.map_map, Function.comp_def]

/-- Constant paths have trivial product. -/
@[simp]
theorem pathProduct_nil : D.pathProduct (Quiver.Path.nil : AdmissiblePLPath x x) = 1 := by
  simp [pathProduct_def]

/-- Concatenation multiplies path products, with the later path on the left. -/
@[simp]
theorem pathProduct_comp (p : AdmissiblePLPath x y) (q : AdmissiblePLPath y z) :
    D.pathProduct (p.comp q) = D.pathProduct q * D.pathProduct p := by
  simp [pathProduct_def]

/-- Reversal inverts path products. -/
@[simp]
theorem pathProduct_reverse (p : AdmissiblePLPath x y) :
    D.pathProduct p.reverse = (D.pathProduct p)⁻¹ := by
  have hn (P : C.walls) := (D.ker_normal P).le
  simp [pathProduct_def, Quiver.Path.crossingWord_reverse _ _ hn]

/-- Subdividing an admissible path does not change its product. -/
theorem pathProduct_eq_of_isSubdivision {p q : AdmissiblePLPath x y} (hpq : p.IsSubdivision q) :
    D.pathProduct q = D.pathProduct p := by
  rw [pathProduct_def, pathProduct_def, hpq.crossingWord_eq]

/-- Sufficiently small changes to the vertices preserve the finite KS product if the new
vertex list is also admissible. -/
theorem exists_pos_pathProduct_eq_of_forall₂_dist_lt (p : AdmissiblePLPath x y) :
    ∃ ε > 0, ∀ {x' y' : WallComplement (fun P : C.walls => (P : Set V))}
      (q : AdmissiblePLPath x' y'),
      List.Forall₂ (fun a b => dist a b < ε) (p.vertices.map WallComplement.val)
        (q.vertices.map WallComplement.val) → D.pathProduct q = D.pathProduct p := by
  obtain ⟨ε, hε, hq⟩ := p.exists_pos_crossingWord_eq_of_forall₂_dist_lt
    (fun P => s.normal (D.degree P)) (fun P => (D.ker_normal P).le)
  refine ⟨ε, hε, fun q hdist => ?_⟩
  rw [pathProduct_def, pathProduct_def, hq q hdist]

variable {L' : Type*} [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  {ℳ : N → Submodule R L'} [GradedLieAlgebra ℳ] [IsPositiveGrading d ℳ]

/-- Applying a homomorphism to labels applies it to every path product. -/
@[simp] theorem pathProduct_mapLabels (D : KSComplex s d ℒ C l)
    (φ : BCHGroup (d.truncatedLie ℒ l) →* BCHGroup (d.truncatedLie ℳ k))
    (hφ : ∀ S, (s.labelSubgroup d ℒ S l).map φ ≤ s.labelSubgroup d ℳ S k)
    (p : AdmissiblePLPath x y) :
    (D.mapLabels φ hφ).pathProduct p = φ (D.pathProduct p) := by
  have he : FreeGroup.lift (D.mapLabels φ hφ).label = φ.comp (FreeGroup.lift D.label) := by
    ext P
    simp
  simp only [pathProduct_def, mapLabels_degree, he, MonoidHom.comp_apply]

/-- Truncating a diagram projects its path products by the BCH transition homomorphism. -/
@[simp]
theorem pathProduct_truncate (D : KSComplex s d ℒ C l) (hkl : k ≤ l)
    (p : AdmissiblePLPath x y) :
    (D.truncate hkl).pathProduct p =
      BCHGroup.truncationMap d ℒ hkl (D.pathProduct p) := by
  rw [truncate_eq_mapLabels, pathProduct_mapLabels]

/-- Consistency means that the path product depends only on the two off-wall endpoints. -/
def IsConsistent : Prop :=
  ∀ ⦃x y : WallComplement (fun P : C.walls => (P : Set V))⦄ (p q : AdmissiblePLPath x y),
    D.pathProduct p = D.pathProduct q

/-- In a consistent diagram, two admissible paths between the same endpoints have equal
path products. -/
theorem IsConsistent.pathProduct_eq {D : KSComplex s d ℒ C k}
    (hD : D.IsConsistent) (p q : AdmissiblePLPath x y) : D.pathProduct p = D.pathProduct q :=
  hD p q

/-- A KS complex is consistent exactly when every admissible loop has trivial path product. -/
theorem isConsistent_iff_pathProduct_eq_one :
    D.IsConsistent ↔ ∀ (x : WallComplement (fun P : C.walls => (P : Set V)))
      (p : AdmissiblePLPath x x), D.pathProduct p = 1 := by
  constructor
  · intro hD x p
    simpa using hD.pathProduct_eq p Quiver.Path.nil
  · intro hloops x y p q
    have he := hloops x (p.comp q.reverse)
    rw [pathProduct_comp, pathProduct_reverse] at he
    exact (eq_of_inv_mul_eq_one he).symm

/-- A homomorphism on labels preserves consistency. -/
theorem IsConsistent.mapLabels {D : KSComplex s d ℒ C l} (hD : D.IsConsistent)
    (φ : BCHGroup (d.truncatedLie ℒ l) →* BCHGroup (d.truncatedLie ℳ k))
    (hφ : ∀ S, (s.labelSubgroup d ℒ S l).map φ ≤ s.labelSubgroup d ℳ S k) :
    (D.mapLabels φ hφ).IsConsistent := by
  intro x y p q
  rw [pathProduct_mapLabels, pathProduct_mapLabels, hD.pathProduct_eq p q]

/-- A consistent KS complex remains consistent after truncation. -/
theorem IsConsistent.truncate {D : KSComplex s d ℒ C l}
    (hD : D.IsConsistent) (hkl : k ≤ l) : (D.truncate hkl).IsConsistent := by
  rw [truncate_eq_mapLabels]
  exact hD.mapLabels _ _

variable {D} (hD : D.IsConsistent)

include hD in
/-- Between off-wall points of a consistent complex there is a unique common path product. -/
theorem IsConsistent.existsUnique_pathProduct
    (x y : WallComplement (fun P : C.walls => (P : Set V))) :
    ∃! a, ∀ p : AdmissiblePLPath x y, D.pathProduct p = a := by
  obtain ⟨p⟩ := C.nonempty_admissiblePLPath x y
  exact ⟨D.pathProduct p, fun q => hD.pathProduct_eq q p, fun _ ha => (ha p).symm⟩

/-- Transport between off-wall points of a consistent complex is their common path product. -/
def IsConsistent.transport (x y : WallComplement (fun P : C.walls => (P : Set V))) :
    BCHGroup (d.truncatedLie ℒ k) :=
  (hD.existsUnique_pathProduct x y).exists.choose

/-- Every admissible path computes transport between its endpoints. -/
theorem IsConsistent.pathProduct_eq_transport (p : AdmissiblePLPath x y) :
    D.pathProduct p = hD.transport x y :=
  (hD.existsUnique_pathProduct x y).exists.choose_spec p

/-- Transport from a point to itself is the identity. -/
@[simp]
theorem IsConsistent.transport_self : hD.transport x x = 1 :=
  (hD.pathProduct_eq_transport Quiver.Path.nil).symm.trans D.pathProduct_nil

/-- Successive transports compose with the later transport on the left. -/
@[simp]
theorem IsConsistent.transport_mul_transport :
    hD.transport y z * hD.transport x y = hD.transport x z := by
  obtain ⟨p⟩ := C.nonempty_admissiblePLPath x y
  obtain ⟨q⟩ := C.nonempty_admissiblePLPath y z
  rw [← hD.pathProduct_eq_transport q, ← hD.pathProduct_eq_transport p,
    ← D.pathProduct_comp, hD.pathProduct_eq_transport]

/-- Reversing the endpoints inverts transport. -/
theorem IsConsistent.transport_symm : hD.transport y x = (hD.transport x y)⁻¹ := by
  obtain ⟨p⟩ := C.nonempty_admissiblePLPath x y
  rw [← hD.pathProduct_eq_transport p.reverse, D.pathProduct_reverse, hD.pathProduct_eq_transport]

/-- Transport commutes with homomorphisms on labels. -/
@[simp] theorem IsConsistent.transport_mapLabels
    (φ : BCHGroup (d.truncatedLie ℒ k) →* BCHGroup (d.truncatedLie ℳ l))
    (hφ : ∀ S, (s.labelSubgroup d ℒ S k).map φ ≤ s.labelSubgroup d ℳ S l)
    (x y : WallComplement (fun P : C.walls => (P : Set V))) :
    (hD.mapLabels φ hφ).transport x y = φ (hD.transport x y) := by
  obtain ⟨p⟩ := C.nonempty_admissiblePLPath x y
  rw [← (hD.mapLabels φ hφ).pathProduct_eq_transport p, ← hD.pathProduct_eq_transport p,
    pathProduct_mapLabels]

/-- Truncating a consistent complex projects transport by the BCH transition homomorphism. -/
@[simp]
theorem IsConsistent.transport_truncate (hkl : l ≤ k)
    (x y : WallComplement (fun P : C.walls => (P : Set V))) :
    (hD.truncate hkl).transport x y =
      BCHGroup.truncationMap d ℒ hkl (hD.transport x y) := by
  simpa only [truncate_eq_mapLabels] using hD.transport_mapLabels
    (BCHGroup.truncationMap d ℒ hkl) (fun S => (s.map_labelSubgroup d ℒ S hkl).le) x y

end TauCeti.KSComplex
