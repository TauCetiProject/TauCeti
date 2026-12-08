/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.BCHGroup
public import TauCeti.Algebra.Lie.Graded.Orthogonal
public import TauCeti.Algebra.Lie.Graded.RestrictScalars
public import TauCeti.Geometry.ScatteringDiagram.KS.Space
public import TauCeti.Geometry.Convex.PolyhedralComplex.Basic
import TauCeti.LinearAlgebra.AffineSpace.Span
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Finite Kontsevich–Soibelman complexes

At order `k` a KS complex is a finite rational conical complex in the real dual of a degree
lattice. Each wall admits a coorienting positive degree whose evaluation vanishes on the wall
and carries a BCH label. The logarithm of the label lies in the sum of the retained homogeneous
pieces whose degrees annihilate the entire wall.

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
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  (s : KSSpace h) (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

namespace KSSpace

/-- Labels supported on `S` at order `k` are exponentials of the truncated Lie subalgebra
orthogonal to the characters in `S`. The BCH multiplication uses rational scalars. -/
def labelSubgroup (S : Set V) (k : ℕ) :
    Subgroup (BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k)) :=
  (orthogonalLieSubalgebra (d.truncatedGrading (fun n => (ℒ n).restrictScalars ℚ) k)
    (s.evaluation '' S)).bchSubgroup

/-- The label subgroup is the BCH subgroup of the truncated orthogonal Lie subalgebra. -/
theorem labelSubgroup_def (S : Set V) (k : ℕ) :
    s.labelSubgroup d ℒ S k =
      (orthogonalLieSubalgebra (d.truncatedGrading (fun n => (ℒ n).restrictScalars ℚ) k)
        (s.evaluation '' S)).bchSubgroup :=
  (rfl)

/-- Labels supported at one point are precisely the exponentials of its zero-sign subalgebra. -/
theorem labelSubgroup_singleton (x : V) (k : ℕ) :
    s.labelSubgroup d ℒ {x} k =
      (signSubalgebra (d.truncatedGrading (fun n => (ℒ n).restrictScalars ℚ) k)
        (s.evaluation x) 0).bchSubgroup := by
  rw [labelSubgroup_def, image_singleton, orthogonalLieSubalgebra_singleton]

/-- The order-`k` logarithm of a label has zero component at every degree detected by
an evaluation on its support. -/
@[simp]
theorem mem_labelSubgroup_iff {S : Set V} {k : ℕ}
    {a : BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k)} :
    a ∈ s.labelSubgroup d ℒ S k ↔
      ∀ x ∈ S, ∀ n, s.evaluation x n ≠ 0 →
        (DirectSum.decompose (d.truncatedGrading (fun n => (ℒ n).restrictScalars ℚ) k)
          (BCHGroup.log a) n :
            d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k) = 0 := by
  simp [labelSubgroup_def, LieSubalgebra.mem_bchSubgroup]

/-- At each cutoff, a label on a larger support is also a label on a smaller support. -/
theorem labelSubgroup_antitone (k : ℕ) : Antitone (fun S => s.labelSubgroup d ℒ S k) := by
  intro S T hST a ha
  simp only [labelSubgroup_def, LieSubalgebra.mem_bchSubgroup] at ha ⊢
  exact orthogonalLieSubalgebra_antitone _ (Set.image_mono hST) ha

/-- At a point of the support, the zero-sign subgroup gives exactly the labels on the
support if each retained nonzero positive degree vanishing there vanishes throughout it.
In reconstruction this condition is imposed at the relative-interior point of a wall. -/
theorem labelSubgroup_eq_singleton_of_retained {S : Set V} {x : V} (hx : x ∈ S) (k : ℕ)
    (hret : ∀ n ∈ d.monoid, n ≠ 0 → d.degree n ≤ (k : ℤ) →
      s.evaluation x n = 0 → ∀ y ∈ S, s.evaluation y n = 0) :
    s.labelSubgroup d ℒ S k = s.labelSubgroup d ℒ {x} k := by
  refine le_antisymm (s.labelSubgroup_antitone d ℒ k (singleton_subset_iff.mpr hx)) ?_
  intro a ha
  rw [mem_labelSubgroup_iff] at ha ⊢
  intro y hy n hn
  let ℒk := d.truncatedGrading (fun n => (ℒ n).restrictScalars ℚ) k
  let v : d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k :=
    DirectSum.decompose ℒk (BCHGroup.log a) n
  have hv : v ∈ ℒk n := (DirectSum.decompose ℒk (BCHGroup.log a) n).property
  by_cases hpos : n ∉ d.monoid ∨ n = 0
  · exact (Submodule.mem_bot ℚ).mp (IsPositiveGrading.eq_bot (d := d) (ℒ := ℒk) n hpos ▸ hv)
  · push Not at hpos
    by_cases hk : d.degree n ≤ (k : ℤ)
    · exact ha x (mem_singleton x) n fun he => hn (hret n hpos.1 hpos.2 hk he y hy)
    · exact (Submodule.mem_bot ℚ).mp
        (d.truncatedGrading_eq_bot (fun n => (ℒ n).restrictScalars ℚ) (lt_of_not_ge hk) ▸ hv)

/-- Every finite label has a logarithm represented by an element of the original
orthogonal Lie subalgebra over the coefficient ring. -/
theorem mem_labelSubgroup_iff_exists {S : Set V} {k : ℕ}
    {a : BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k)} :
    a ∈ s.labelSubgroup d ℒ S k ↔
      ∃ x ∈ orthogonalLieSubalgebra ℒ (s.evaluation '' S),
        (d.degreeIdeal (fun n => (ℒ n).restrictScalars ℚ) k).mkQ x = BCHGroup.log a := by
  rw [labelSubgroup_def, LieSubalgebra.mem_bchSubgroup,
    ← d.map_mkQ_orthogonalLieSubalgebra (fun n => (ℒ n).restrictScalars ℚ) (s.evaluation '' S) k,
    LieSubalgebra.mem_map]
  simp only [mem_orthogonalLieSubalgebra_iff, DirectSum.coe_decompose_restrictScalars]

/-- The BCH transition maps each order-`l` label subgroup onto its order-`k` counterpart. -/
@[simp]
theorem map_labelSubgroup (S : Set V) {k l : ℕ} (hkl : k ≤ l) :
    (s.labelSubgroup d ℒ S l).map
      (BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) hkl) =
        s.labelSubgroup d ℒ S k := by
  rw [labelSubgroup_def, labelSubgroup_def, BCHGroup.truncationMap_def,
    LieSubalgebra.map_bchSubgroup,
    d.map_truncationMap_orthogonalLieSubalgebra (fun n => (ℒ n).restrictScalars ℚ)]

end KSSpace

/-- The order-`k` KS labels and coorientations on a finite rational conical complex `C`. -/
@[ext]
structure KSComplex (C : FinitePolyhedralComplex h) (k : ℕ) where
  /-- All cells are cones with apex zero. -/
  isConical : C.IsConical
  /-- Each wall admits a nonzero positive degree whose normal vanishes on the wall. -/
  exists_degree (P : C.walls) : ∃ n ∈ d.monoid, n ≠ 0 ∧ ∀ x ∈ (P : Set V), s.normal n x = 0
  /-- The order-`k` BCH label of each wall. -/
  label : C.walls → BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k)
  /-- Each label is supported on homogeneous degrees annihilated by every point of the wall. -/
  label_mem (P : C.walls) : label P ∈ s.labelSubgroup d ℒ (P : Set V) k

namespace KSComplex

variable {s d ℒ} {C : FinitePolyhedralComplex h} {k l m : ℕ} (D : KSComplex s d ℒ C k)

/-- A choice of nonzero positive degree coorienting the wall. -/
def degree (P : C.walls) : {n : N // n ∈ d.monoid ∧ n ≠ 0} :=
  ⟨(D.exists_degree P).choose, (D.exists_degree P).choose_spec.1,
    (D.exists_degree P).choose_spec.2.1⟩

/-- The chosen coorienting normal vanishes on the wall. -/
theorem normal_apply_eq_zero (P : C.walls) (x : V) (hx : x ∈ (P : Set V)) :
    s.normal (D.degree P) x = 0 :=
  (D.exists_degree P).choose_spec.2.2 x hx

/-- The coorienting degree defines a normal that evaluates positively at the degree point. -/
theorem normal_degreePoint_pos (P : C.walls) :
    0 < s.normal (D.degree P) (s.degreePoint d) :=
  s.normal_degreePoint_pos d (D.degree P).property.1 (D.degree P).property.2

/-- The normal of a wall is nonzero. -/
theorem normal_ne_zero (P : C.walls) : s.normal (D.degree P) ≠ 0 := by
  intro he
  simpa only [he, LinearMap.zero_apply, lt_self_iff_false] using D.normal_degreePoint_pos P

/-- The affine direction of each wall is the kernel of its coorienting normal. -/
theorem ker_normal (P : C.walls) :
    LinearMap.ker (s.normal (D.degree P)) = (affineSpan ℝ (P : Set V)).direction := by
  exact Module.Dual.ker_eq_of_le_of_finrank_add_one _ (D.normal_ne_zero P)
    ((s.normal (D.degree P)).direction_affineSpan_le_ker (D.normal_apply_eq_zero P))
    (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).2

include D in
/-- The positive degree point avoids every wall. -/
theorem degreePoint_notMem (P : C.walls) : s.degreePoint d ∉ (P : Set V) :=
  fun hx => (D.normal_degreePoint_pos P).ne' (D.normal_apply_eq_zero P _ hx)

include D in
/-- The negative degree point avoids every wall. -/
theorem neg_degreePoint_notMem (P : C.walls) : -s.degreePoint d ∉ (P : Set V) := by
  intro hx
  have hz := D.normal_apply_eq_zero P _ hx
  rw [map_neg, neg_eq_zero] at hz
  exact (D.normal_degreePoint_pos P).ne' hz

/-- Lower the cutoff without changing the underlying complex or the coorientations. -/
def truncate (D : KSComplex s d ℒ C l) (hkl : k ≤ l) : KSComplex s d ℒ C k where
  isConical := D.isConical
  exists_degree := D.exists_degree
  label P := BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) hkl (D.label P)
  label_mem P := by
    rw [← s.map_labelSubgroup d ℒ (P : Set V) hkl]
    exact Subgroup.mem_map_of_mem _ (D.label_mem P)

/-- Truncation keeps the coorienting degrees. -/
@[simp]
theorem truncate_degree (D : KSComplex s d ℒ C l) (hkl : k ≤ l) :
    (D.truncate hkl).degree = D.degree :=
  (rfl)

/-- Truncation applies the BCH transition to each label. -/
@[simp]
theorem truncate_label (D : KSComplex s d ℒ C l) (hkl : k ≤ l) (P : C.walls) :
    (D.truncate hkl).label P =
      BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) hkl (D.label P) :=
  (rfl)

/-- The transition at the same cutoff is the identity. -/
@[simp]
theorem truncate_refl : D.truncate le_rfl = D := by
  ext P
  simp

/-- Two successive truncations compose to the direct truncation. -/
@[simp]
theorem truncate_truncate (D : KSComplex s d ℒ C m) (hkl : k ≤ l) (hlm : l ≤ m) :
    (D.truncate hlm).truncate hkl = D.truncate (hkl.trans hlm) := by
  ext P
  simp only [truncate_label, ← MonoidHom.comp_apply, BCHGroup.truncationMap_comp]

end KSComplex

end TauCeti
