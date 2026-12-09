/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.KS.Arrangement
public import TauCeti.Geometry.ScatteringDiagram.KS.Basic
public import TauCeti.Algebra.Lie.Graded.Sign.Refinement

/-!
# Reconstructing a finite KS complex

At each degree cutoff, a BCH group element labels the hyperplane arrangement of the retained
degrees. The label of a wall is the middle sign factor at any relative interior point. Its
logarithm is supported on degrees orthogonal to the entire wall. This construction allows
nonsaturated positive degree monoids and walls with lineality.

This is the finite construction in T. Bridgeland, *Scattering diagrams, Hall algebras and
stability conditions*, [§3.4](https://arxiv.org/html/1603.00416v4#S3.SS4).
Adapted from `Mei/Geometry/ScatteringDiagram/KS/Reconstruction/Basic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

namespace TauCeti.KSSpace

open Set TauCeti.FinitePolyhedralComplex

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  (s : KSSpace h) (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] {k : ℕ}

local notation "ℒℚ" => (fun n => Submodule.restrictScalars ℚ (ℒ n))
local notation "G" => BCHGroup (d.truncatedLie ℒℚ k)

/-- On an arrangement cell, all relative interior points give the same sign factors. -/
theorem signFactor_eq_of_mem_intrinsicInterior_arrangementComplex
    {P : Set V} (hP : P ∈ (d.arrangementComplex h k).cells)
    {x y : V} (hx : x ∈ intrinsicInterior ℝ P) (hy : y ∈ intrinsicInterior ℝ P)
    (g : G) (ε : SignType) :
    ((d.signFactorizationEquiv ℒℚ (s.evaluation x) k).symm g ε : G) =
      ((d.signFactorizationEquiv ℒℚ (s.evaluation y) k).symm g ε : G) := by
  apply d.signFactorizationEquiv_symm_eq_of_sign_eq ℒℚ _ g ε
  intro n hn
  simpa only [← s.normal_eq_realCharacter, s.normal_apply] using
    d.sign_eq_of_mem_intrinsicInterior_arrangementComplex h hP hx hy hn

private def arrangementWallInterior (P : (d.arrangementComplex h k).walls) :
    intrinsicInterior ℝ (P : Set V) := by
  letI := h.finiteDimensional
  have hP := (mem_cellsOfCodimension.mp P.property).1
  have hc := ((d.arrangementComplex h k).isConvexPolyhedron hP).convex
  have hn := (intrinsicInterior_nonempty hc).mpr ((d.arrangementComplex h k).nonempty _ hP)
  exact ⟨hn.choose, hn.choose_spec⟩

private def arrangementWallDegree (P : (d.arrangementComplex h k).walls) :
    {n : N // n ∈ d.cutoff k \ {0} ∧ (P : Set V) ⊆ (s.normal n).ker} := by
  have hn := d.exists_subset_ker_of_mem_arrangementComplex_walls h P.property
  exact ⟨hn.choose, hn.choose_spec.1, by
    rw [s.normal_eq_realCharacter]
    exact hn.choose_spec.2⟩

private theorem middle_mem_labelSubgroup {P : Set V} (hP : P ∈ (d.arrangementComplex h k).cells)
    {x : V} (hx : x ∈ intrinsicInterior ℝ P) (g : G) :
    (↑((d.signFactorizationEquiv ℒℚ (s.evaluation x) k).symm g .zero) : G) ∈
      s.labelSubgroup d ℒ P k := by
  let a := (d.signFactorizationEquiv ℒℚ (s.evaluation x) k).symm g .zero
  have ha := (d.mem_truncatedSignSubgroup ℒℚ (s.evaluation x)).mp a.property
  rw [mem_signSubalgebra_iff] at ha
  rw [s.mem_labelSubgroup_iff]
  intro y hy n hn
  by_cases hbot : d.truncatedGrading ℒℚ k n = ⊥
  · have hm := (DirectSum.decompose (d.truncatedGrading ℒℚ k) (BCHGroup.log (a : G)) n).property
    exact (Submodule.mem_bot ℚ).mp (hbot ▸ hm)
  · have hcut := d.mem_cutoff_sdiff_zero_of_truncatedGrading_ne_bot ℒℚ hbot
    have hker := d.realCharacter_eq_zero_iff_subset_ker_of_mem_intrinsicInterior_arrangementComplex
      h hP hx hcut
    rw [← s.normal_eq_realCharacter, s.normal_apply] at hker
    apply ha n
    intro hz
    exact hn (by simpa only [s.normal_apply] using
      LinearMap.mem_ker.mp (hker.mp (sign_eq_zero_iff.mp hz) hy))

/-- The order-`k` KS complex obtained by labelling each wall of the bounded-degree arrangement
with the middle sign factor of `g` on that wall. -/
def reconstructFinite (g : G) : KSComplex s d ℒ (d.arrangementComplex h k) k where
  isConical := d.isConical_arrangementComplex h k
  degree P := ⟨s.arrangementWallDegree d P,
    (d.mem_cutoff.mp (s.arrangementWallDegree d P).property.1.1).1,
    (s.arrangementWallDegree d P).property.1.2⟩
  normal_eq_zero P _ hx := LinearMap.mem_ker.mp ((s.arrangementWallDegree d P).property.2 hx)
  label P :=
    (d.signFactorizationEquiv ℒℚ (s.evaluation (arrangementWallInterior d P)) k).symm g .zero
  label_mem P := s.middle_mem_labelSubgroup d ℒ (mem_cellsOfCodimension.mp P.property).1
    (arrangementWallInterior d P).property g

/-- Reconstruction chooses its coorienting degrees from the nonzero retained degrees. -/
theorem reconstructFinite_degree_mem_cutoff (g : G) (P : (d.arrangementComplex h k).walls) :
    ((s.reconstructFinite d ℒ g).degree P : N) ∈ d.cutoff k \ {0} :=
  (s.arrangementWallDegree d P).property.1

/-- The reconstructed label can be computed at any relative interior point of its wall. -/
theorem reconstructFinite_label (g : G) (P : (d.arrangementComplex h k).walls)
    {x : V} (hx : x ∈ intrinsicInterior ℝ (P : Set V)) :
    (s.reconstructFinite d ℒ g).label P =
      ((d.signFactorizationEquiv ℒℚ (s.evaluation x) k).symm g .zero : G) :=
  s.signFactor_eq_of_mem_intrinsicInterior_arrangementComplex d ℒ
    (mem_cellsOfCodimension.mp P.property).1 (arrangementWallInterior d P).property hx g .zero

/-- The identity element reconstructs with identity labels on every wall. -/
@[simp]
theorem reconstructFinite_one_label (P : (d.arrangementComplex h k).walls) :
    (s.reconstructFinite d ℒ (1 : G)).label P = 1 := by
  rw [s.reconstructFinite_label d ℒ 1 P (arrangementWallInterior d P).property,
    d.signFactorizationEquiv_symm_one]
  rfl

end TauCeti.KSSpace
