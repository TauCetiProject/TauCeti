/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.BCHGroup
public import TauCeti.Algebra.Lie.Graded.Orthogonal
public import TauCeti.Geometry.ScatteringDiagram.KS.Space
public import TauCeti.Geometry.Convex.PolyhedralComplex.Basic

/-!
# Finite Kontsevich–Soibelman complexes

At order `k` a KS complex is a finite rational conical complex in the real dual of a degree
lattice. Each wall has a coorienting positive degree whose evaluation vanishes on the wall and a
BCH label. The logarithm of the label lies in the sum of the retained homogeneous pieces whose
degrees annihilate the entire wall.

Truncation preserves the cells and coorientations and applies the canonical BCH quotient to
the labels.

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §2,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/ScatteringDiagram/KS/{Basic,Orthogonal}.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

open Set

namespace TauCeti

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [SMul ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  (s : KSSpace h) (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

namespace KSSpace

/-- Labels supported on `S` at order `k` are exponentials of elements of the truncated Lie
algebra orthogonal to the characters in `S`. The BCH multiplication uses rational scalars, so
the orthogonal Lie subalgebra is viewed as a rational Lie subalgebra, the range of its inclusion
with restricted scalars. -/
def labelSubgroup (S : Set V) (k : ℕ) : Subgroup (BCHGroup (d.truncatedLie ℒ k)) :=
  ((orthogonalLieSubalgebra (d.truncatedGrading ℒ k) (s.evaluation '' S)).incl.restrictScalars
    ℚ).range.bchSubgroup

/-- A label on `S` is a group element whose logarithm is orthogonal to the characters in `S`. -/
theorem mem_labelSubgroup_iff_log_mem {S : Set V} {k : ℕ} {a : BCHGroup (d.truncatedLie ℒ k)} :
    a ∈ s.labelSubgroup d ℒ S k ↔
      BCHGroup.log a ∈ orthogonalLieSubalgebra (d.truncatedGrading ℒ k) (s.evaluation '' S) := by
  simp [labelSubgroup]

/-- The order-`k` logarithm of a label has zero component at every degree detected by
an evaluation on its support. -/
@[simp]
theorem mem_labelSubgroup_iff {S : Set V} {k : ℕ} {a : BCHGroup (d.truncatedLie ℒ k)} :
    a ∈ s.labelSubgroup d ℒ S k ↔
      ∀ x ∈ S, ∀ n, s.evaluation x n ≠ 0 →
        (DirectSum.decompose (d.truncatedGrading ℒ k) (BCHGroup.log a) n :
          d.truncatedLie ℒ k) = 0 := by
  simp [mem_labelSubgroup_iff_log_mem]

/-- At each cutoff, a label on a larger support is also a label on a smaller support. -/
theorem labelSubgroup_antitone (k : ℕ) : Antitone (fun S => s.labelSubgroup d ℒ S k) := by
  intro S T hST a ha
  exact (s.mem_labelSubgroup_iff d ℒ).mpr fun x hx =>
    (s.mem_labelSubgroup_iff d ℒ).mp ha x (hST hx)

/-- Every finite label has a logarithm represented by an element of the original
orthogonal Lie subalgebra over the coefficient ring. -/
theorem mem_labelSubgroup_iff_exists {S : Set V} {k : ℕ} {a : BCHGroup (d.truncatedLie ℒ k)} :
    a ∈ s.labelSubgroup d ℒ S k ↔
      ∃ x ∈ orthogonalLieSubalgebra ℒ (s.evaluation '' S),
        (d.degreeIdeal ℒ k).mkQ x = BCHGroup.log a := by
  rw [mem_labelSubgroup_iff_log_mem, ← d.map_mkQ_orthogonalLieSubalgebra ℒ (s.evaluation '' S) k,
    LieSubalgebra.mem_map]

/-- The BCH transition maps each order-`l` label subgroup onto its order-`k` counterpart. -/
@[simp]
theorem map_labelSubgroup (S : Set V) {k l : ℕ} (hkl : k ≤ l) :
    (s.labelSubgroup d ℒ S l).map (BCHGroup.truncationMap d ℒ hkl) =
      s.labelSubgroup d ℒ S k := by
  ext a
  rw [BCHGroup.truncationMap_eq_map,
    BCHGroup.mem_map_map_iff _ fun _ => s.mem_labelSubgroup_iff_log_mem d ℒ,
    d.map_truncationMap_orthogonalLieSubalgebra ℒ (s.evaluation '' S) hkl,
    mem_labelSubgroup_iff_log_mem]

end KSSpace

/-- The order-`k` KS labels and coorientations on a finite rational conical complex `C`. -/
@[ext]
structure KSComplex (C : FinitePolyhedralComplex h) (k : ℕ) where
  /-- All cells are cones with apex zero. -/
  isConical : C.IsConical
  /-- The coorienting degree of each wall belongs to the positive monoid and is nonzero. -/
  degree : C.walls → {n : N // n ∈ d.monoid ∧ n ≠ 0}
  /-- Each wall is contained in the hyperplane of its coorienting degree. -/
  normal_eq_zero (P : C.walls) (x : V) (hx : x ∈ (P : Set V)) : s.normal (degree P) x = 0
  /-- The order-`k` BCH label of each wall. -/
  label : C.walls → BCHGroup (d.truncatedLie ℒ k)
  /-- Each label is supported on homogeneous degrees annihilated by every point of the wall. -/
  label_mem (P : C.walls) : label P ∈ s.labelSubgroup d ℒ (P : Set V) k

namespace KSComplex

variable {s d ℒ} {C : FinitePolyhedralComplex h} {k l m : ℕ} (D : KSComplex s d ℒ C k)

/-- The coorienting degree defines a normal that evaluates positively at the degree point. -/
theorem normal_degreePoint_pos (P : C.walls) :
    0 < s.normal (D.degree P) (s.degreePoint d) :=
  s.normal_degreePoint_pos d (D.degree P).property.1 (D.degree P).property.2

/-- The normal of a wall is nonzero. -/
theorem normal_ne_zero (P : C.walls) : s.normal (D.degree P) ≠ 0 :=
  s.normal_ne_zero d (D.degree P).property.1 (D.degree P).property.2

/-- The affine direction of each wall is the kernel of its coorienting normal. -/
theorem ker_normal (P : C.walls) :
    LinearMap.ker (s.normal (D.degree P)) = (affineSpan ℝ (P : Set V)).direction := by
  let := h.finiteDimensional
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [← Submodule.toAffineSubspace_direction (LinearMap.ker _)]
    apply AffineSubspace.direction_le (affineSpan_le.mpr _)
    exact fun x hx => LinearMap.mem_ker.mpr (D.normal_eq_zero P x hx)
  · have hker := Module.Dual.finrank_ker_add_one_of_ne_zero (D.normal_ne_zero P)
    have hwall := (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).2
    omega

include D in
/-- The positive degree point avoids every wall. -/
theorem degreePoint_not_mem (P : C.walls) : s.degreePoint d ∉ (P : Set V) :=
  fun hx => (D.normal_degreePoint_pos P).ne' (D.normal_eq_zero P _ hx)

include D in
/-- The negative degree point avoids every wall. -/
theorem neg_degreePoint_not_mem (P : C.walls) : -s.degreePoint d ∉ (P : Set V) := by
  intro hx
  have hz := D.normal_eq_zero P _ hx
  rw [map_neg, neg_eq_zero] at hz
  exact (D.normal_degreePoint_pos P).ne' hz

variable {L' : Type*} [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  {ℳ : N → Submodule R L'} [GradedLieAlgebra ℳ] [IsPositiveGrading d ℳ]

/-- Change labels by a homomorphism preserving the allowed subgroup on every support. -/
def mapLabels (D : KSComplex s d ℒ C l)
    (φ : BCHGroup (d.truncatedLie ℒ l) →* BCHGroup (d.truncatedLie ℳ k))
    (hφ : ∀ S, (s.labelSubgroup d ℒ S l).map φ ≤ s.labelSubgroup d ℳ S k) :
    KSComplex s d ℳ C k where
  isConical := D.isConical
  degree := D.degree
  normal_eq_zero := D.normal_eq_zero
  label P := φ (D.label P)
  label_mem P := hφ _ (Subgroup.mem_map_of_mem _ (D.label_mem P))

/-- Changing labels preserves the coorienting degrees. -/
@[simp] theorem mapLabels_degree (D : KSComplex s d ℒ C l)
    (φ : BCHGroup (d.truncatedLie ℒ l) →* BCHGroup (d.truncatedLie ℳ k))
    (hφ : ∀ S, (s.labelSubgroup d ℒ S l).map φ ≤ s.labelSubgroup d ℳ S k) :
    (D.mapLabels φ hφ).degree = D.degree := (rfl)

/-- Each new label is the image of the original wall label. -/
@[simp] theorem mapLabels_label (D : KSComplex s d ℒ C l)
    (φ : BCHGroup (d.truncatedLie ℒ l) →* BCHGroup (d.truncatedLie ℳ k))
    (hφ : ∀ S, (s.labelSubgroup d ℒ S l).map φ ≤ s.labelSubgroup d ℳ S k) (P : C.walls) :
    (D.mapLabels φ hφ).label P = φ (D.label P) := (rfl)

/-- Lower the cutoff without changing the underlying complex or the coorientations. -/
def truncate (D : KSComplex s d ℒ C l) (hkl : k ≤ l) : KSComplex s d ℒ C k :=
  D.mapLabels (BCHGroup.truncationMap d ℒ hkl)
    (fun S => (s.map_labelSubgroup d ℒ S hkl).le)

/-- Truncation changes labels by the transition homomorphism. -/
theorem truncate_eq_mapLabels (D : KSComplex s d ℒ C l) (hkl : k ≤ l) :
    D.truncate hkl = D.mapLabels (BCHGroup.truncationMap d ℒ hkl)
    (fun S => (s.map_labelSubgroup d ℒ S hkl).le) := (rfl)

/-- Truncation keeps the coorienting degrees. -/
@[simp]
theorem truncate_degree (D : KSComplex s d ℒ C l) (hkl : k ≤ l) :
    (D.truncate hkl).degree = D.degree :=
  (rfl)

/-- Truncation applies the BCH transition to each label. -/
@[simp]
theorem truncate_label (D : KSComplex s d ℒ C l) (hkl : k ≤ l) (P : C.walls) :
    (D.truncate hkl).label P = BCHGroup.truncationMap d ℒ hkl (D.label P) :=
  (rfl)

/-- The transition at the same cutoff is the identity. -/
@[simp]
theorem truncate_refl : D.truncate le_rfl = D := by
  ext P
  · simp
  · simp

/-- Two successive truncations compose to the direct truncation. -/
@[simp]
theorem truncate_truncate (D : KSComplex s d ℒ C m) (hkl : k ≤ l) (hlm : l ≤ m) :
    (D.truncate hlm).truncate hkl = D.truncate (hkl.trans hlm) := by
  ext P
  · simp
  · simp only [truncate_label, ← MonoidHom.comp_apply, BCHGroup.truncationMap_comp]

end KSComplex

end TauCeti
