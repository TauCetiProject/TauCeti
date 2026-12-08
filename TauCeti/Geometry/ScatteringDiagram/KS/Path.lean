/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.KS.Basic
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Word
public import TauCeti.Geometry.ScatteringDiagram.Path.Consistency
import TauCeti.LinearAlgebra.AffineSpace.Span
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Path products of KS complexes

A path product evaluates the signed crossing word on a KS complex's wall labels, with the
first crossing contributing the rightmost factor. An admissible path visits at most one wall
at each crossing time. This permits arbitrary wall labels even on distinct coplanar cells.
Path products commute with cutoff changes, so consistency at one order implies consistency
at every lower order.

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
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  {s : KSSpace h} {d : PositiveDegrees N} {ℒ : N → Submodule R L}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {C : FinitePolyhedralComplex h} {k l : ℕ} (D : KSComplex s d ℒ C k)

variable {x y z : WallComplement (fun P : C.walls => (P : Set V))}

/-- The signed crossing word is independent of the choice of coorienting positive degrees. -/
theorem crossingWord_eq_of_degrees (p : AdmissiblePLPath x y)
    (n : C.walls → {a : N // a ∈ d.monoid ∧ a ≠ 0})
    (hn : ∀ (P : C.walls) x, x ∈ (P : Set V) → s.normal (n P) x = 0) :
    p.crossingWord (fun P => s.normal (n P)) = p.crossingWord (fun P => s.normal (D.degree P)) := by
  have hscale (P : C.walls) : ∃ r : ℝ, 0 < r ∧ r • s.normal (D.degree P) = s.normal (n P) := by
    have hle : LinearMap.ker (s.normal (D.degree P)) ≤ LinearMap.ker (s.normal (n P)) := by
      rw [D.ker_normal P]
      exact (s.normal (n P)).direction_affineSpan_le_ker (hn P)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      (Module.Dual.mem_span_singleton_of_ker_le_ker hle)
    refine ⟨r, ?_, hr⟩
    have hp := s.normal_degreePoint_pos d (n P).property.1 (n P).property.2
    rw [← hr, LinearMap.smul_apply, smul_eq_mul] at hp
    exact pos_of_mul_pos_left hp (D.normal_degreePoint_pos P).le
  choose r hr he using hscale
  simpa only [he] using p.crossingWord_smul (fun P => s.normal (D.degree P)) r hr

/-- The product obtained by evaluating a path's signed crossing word in the order-`k`
BCH group. The first crossing contributes the rightmost factor. -/
def pathProduct (p : AdmissiblePLPath x y) :
    BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k) :=
  FreeGroup.lift D.label (p.crossingWord fun P => s.normal (D.degree P))

/-- The path product is the free-group evaluation on the given labels and coorientations. -/
theorem pathProduct_def (p : AdmissiblePLPath x y) :
    D.pathProduct p = FreeGroup.lift D.label (p.crossingWord fun P => s.normal (D.degree P)) :=
  (rfl)

/-- Constant paths have trivial product. -/
@[simp]
theorem pathProduct_nil : D.pathProduct (Quiver.Path.nil : AdmissiblePLPath x x) = 1 := by
  simp [pathProduct_def]

/-- A segment without wall crossings has trivial path product. -/
theorem pathProduct_toPath_eq_one_of_crossings_eq_empty (e : x ⟶ y)
    (he : crossings x y = ∅) : D.pathProduct e.toPath = 1 := by
  rw [pathProduct_def, Quiver.Path.crossingWord_toPath,
    C.segmentCrossingWord_eq_one_of_crossings_eq_empty _ e he, map_one]

/-- A segment crossing just one wall has the label of that wall to the crossing sign. -/
theorem pathProduct_toPath_of_crossings_eq_singleton (e : x ⟶ y) {P : C.walls} {t : ℝ}
    (he : crossings x y = {(P, t)}) :
    D.pathProduct e.toPath =
      D.label P ^ (if 0 < s.normal (D.degree P) (y.val - x.val) then -1 else 1 : ℤ) := by
  have hlist : C.orderedCrossings e = [(P, t)] := by
    refine (C.orderedCrossings_eq_iff e _).mpr ⟨by simp, ?_⟩
    intro a
    simp [he]
  rw [pathProduct_def, Quiver.Path.crossingWord_toPath, C.segmentCrossingWord_def, hlist]
  simp only [List.reverse_singleton, List.map_singleton, List.prod_singleton,
    C.crossingLetter_eq_zpow, map_zpow, FreeGroup.lift_apply_of]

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

/-- Truncating a diagram projects its path products by the BCH transition homomorphism. -/
@[simp]
theorem pathProduct_truncate (D : KSComplex s d ℒ C l) (hkl : k ≤ l)
    (p : AdmissiblePLPath x y) :
    (D.truncate hkl).pathProduct p =
      BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) hkl (D.pathProduct p) := by
  let f := BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) hkl
  have he : FreeGroup.lift (D.truncate hkl).label = f.comp (FreeGroup.lift D.label) := by
    ext P
    simp [f]
  simp only [pathProduct_def, truncate_degree, he, MonoidHom.comp_apply, f]

/-- Consistency means that the path product depends only on the two off-wall endpoints. -/
def IsConsistent : Prop :=
  IsPathProductConsistent (fun {_ _} p => D.pathProduct p)

/-- A KS complex is consistent exactly when paths with the same endpoints have equal products. -/
theorem isConsistent_iff :
    D.IsConsistent ↔
      ∀ ⦃x y : WallComplement (fun P : C.walls => (P : Set V))⦄ (p q : AdmissiblePLPath x y),
        D.pathProduct p = D.pathProduct q :=
  isPathProductConsistent_iff _

/-- In a consistent diagram, two admissible paths between the same endpoints have equal
path products. -/
theorem IsConsistent.pathProduct_eq {D : KSComplex s d ℒ C k}
    (hD : D.IsConsistent) (p q : AdmissiblePLPath x y) : D.pathProduct p = D.pathProduct q :=
  D.isConsistent_iff.mp hD p q

/-- A KS complex is consistent exactly when every admissible loop has trivial path product. -/
theorem isConsistent_iff_loop_pathProduct_eq_one :
    D.IsConsistent ↔ ∀ (x : WallComplement (fun P : C.walls => (P : Set V)))
      (p : AdmissiblePLPath x x), D.pathProduct p = 1 :=
  isPathProductConsistent_iff_loop_eq_one _ (fun _ => D.pathProduct_nil)
    (fun {_ _ _} p q => D.pathProduct_comp p q)

/-- Loops at any off-wall basepoint detect consistency of a finite KS complex. -/
theorem isConsistent_iff_loop_pathProduct_eq_one_at
    (b : WallComplement (fun P : C.walls => (P : Set V))) :
    D.IsConsistent ↔ ∀ p : AdmissiblePLPath b b, D.pathProduct p = 1 :=
  isPathProductConsistent_iff_loop_eq_one_at_of_reachable _ (fun _ => D.pathProduct_nil)
    (fun {_ _ _} p q => D.pathProduct_comp p q) fun x => by
      have hwall (P : C.walls) := FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property
      obtain ⟨q, -⟩ := AdmissiblePLPath.exists_length_eq_two
        (fun P => C.isConvexPolyhedron (hwall P).1) (fun P => (hwall P).2) b x
      exact ⟨q⟩

/-- A consistent KS complex remains consistent after truncation. -/
theorem IsConsistent.truncate {D : KSComplex s d ℒ C l}
    (hD : D.IsConsistent) (hkl : k ≤ l) : (D.truncate hkl).IsConsistent := by
  rw [isConsistent_iff]
  intro x y p q
  rw [pathProduct_truncate, pathProduct_truncate, hD.pathProduct_eq p q]

end TauCeti.KSComplex
