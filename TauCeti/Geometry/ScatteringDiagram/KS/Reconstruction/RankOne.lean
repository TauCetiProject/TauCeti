/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.Completion

/-!
# Rank-one reconstruction is a single labelled wall

At any cutoff, the bounded-degree arrangement of positive degree data has walls precisely when
some nonzero allowed degree survives the cutoff; in particular, order zero has no walls. When the
ambient real dual space is one-dimensional, every wall is the origin `{0}`, so the arrangement has
at most one wall.

At the origin every degree evaluates to zero, so the middle sign factor of any truncated BCH group
element is the entire element and the positive and negative factors are trivial. Consequently, in
dimension one, middle-factor reconstruction assigns the full truncated element to `{0}` at each
finite order, and the completed reconstruction assigns `CompletedGroup.projection k g` to `{0}` at
cutoff `k`. A cutoff therefore has a nontrivial wall if and only if the corresponding projection
of `g` is nontrivial.

Specializing to the rank-one lattice `N = ℤ`, the one-dimensional hypothesis follows automatically
from `Toric.IsIntegralLattice.finrank_eq`. For `PositiveDegrees.nonnegIntegers`, `{0}` is the
unique wall at every positive cutoff and there are no walls at order zero.

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §§3.2–3.4,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/ScatteringDiagram/KS/Reconstruction/RankOne.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

open Set SignType
open TauCeti.CompletedGroup (projection)

namespace TauCeti

/-! ### Sign factors at the origin and one-dimensional reconstruction -/

section Reconstruction

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [SMul ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  (s : KSSpace h) (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] {k : ℕ}

local notation "G" => BCHGroup (d.truncatedLie ℒ k)

namespace PositiveDegrees

/-- In a one-dimensional ambient space, every wall of a finite reconstruction carries the full
truncated group element. -/
theorem reconstructFinite_label_of_finrank_eq_one (hdim : Module.finrank ℝ V = 1)
    (a : G) (P : (d.arrangementComplex h k).walls) :
    (d.reconstructFinite s ℒ a).label P = a := by
  have hP := d.eq_singleton_zero_of_mem_arrangementComplex_walls_of_finrank_eq_one h hdim P.property
  have hzero : (0 : V) ∈ intrinsicInterior ℝ (P : Set V) := by simp [hP]
  rw [d.reconstructFinite_label s ℒ a P hzero, SignType.zero_eq_zero, s.signFactor_zero_zero]

/-- In a one-dimensional ambient space, every wall of the order-`k` level of `reconstruct g`
carries the order-`k` projection of `g`. -/
theorem reconstruct_label_of_finrank_eq_one (hdim : Module.finrank ℝ V = 1)
    (g : d.completedBCHGroup ℒ) (k : ℕ) (P : ((d.reconstruct s ℒ g).complex k).walls) :
    ((d.reconstruct s ℒ g).level k).label P = projection k g := by
  rw [d.reconstruct_level_label s ℒ g k P]
  exact d.reconstructFinite_label_of_finrank_eq_one s ℒ hdim (projection k g) _

/-- In a one-dimensional ambient space, a wall at cutoff `k` of `reconstruct g` carries a
nontrivial label if and only if the order-`k` projection of `g` is nontrivial. -/
theorem reconstruct_label_ne_one_iff_of_finrank_eq_one (hdim : Module.finrank ℝ V = 1)
    (g : d.completedBCHGroup ℒ) (k : ℕ) (P : ((d.reconstruct s ℒ g).complex k).walls) :
    ((d.reconstruct s ℒ g).level k).label P ≠ 1 ↔ projection k g ≠ 1 := by
  rw [d.reconstruct_label_of_finrank_eq_one s ℒ hdim g k P]
  exact Iff.rfl

/-- In a one-dimensional ambient space, cutoff `k` of `reconstruct g` has a nontrivial wall if
and only if `CompletedGroup.projection k g ≠ 1`. -/
theorem exists_reconstruct_label_ne_one_iff_of_finrank_eq_one (hdim : Module.finrank ℝ V = 1)
    (g : d.completedBCHGroup ℒ) (k : ℕ) :
    (∃ P : ((d.reconstruct s ℒ g).complex k).walls,
        ((d.reconstruct s ℒ g).level k).label P ≠ 1) ↔
      projection k g ≠ 1 := by
  constructor
  · rintro ⟨P, hP⟩
    exact (d.reconstruct_label_ne_one_iff_of_finrank_eq_one s ℒ hdim g k P).mp hP
  · intro hg
    have hmem : ({0} : Set V) ∈ ((d.reconstruct s ℒ g).complex k).walls := by
      rw [d.reconstruct_complex]
      exact (d.singleton_zero_mem_arrangementComplex_walls_iff_of_finrank_eq_one h hdim).mpr
        (d.nonempty_cutoff_sdiff_zero_of_ne_one ℒ hg)
    exact ⟨⟨{0}, hmem⟩, (d.reconstruct_label_ne_one_iff_of_finrank_eq_one s ℒ hdim g k _).mpr hg⟩

end PositiveDegrees

end Reconstruction

/-! ### Rank-one integer lattices and the standard nonnegative grading -/

namespace PositiveDegrees

section RankOneIntReconstruction

variable {V R L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [SMul ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (ℤ →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  (s : KSSpace h) (d : PositiveDegrees ℤ) (ℒ : ℤ → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

/-- In rank one, every wall of a finite reconstruction carries the full truncated element. -/
@[simp]
theorem reconstructFinite_label_int {k : ℕ} (a : BCHGroup (d.truncatedLie ℒ k))
    (P : (d.arrangementComplex h k).walls) : (d.reconstructFinite s ℒ a).label P = a :=
  d.reconstructFinite_label_of_finrank_eq_one s ℒ
    (h.finrank_eq_one_intDual) a P

/-- In rank one, every wall at cutoff `k` of `reconstruct g` carries `projection k g`. -/
@[simp↓]
theorem reconstruct_label_int (g : d.completedBCHGroup ℒ) (k : ℕ)
    (P : ((d.reconstruct s ℒ g).complex k).walls) :
    ((d.reconstruct s ℒ g).level k).label P = projection k g :=
  d.reconstruct_label_of_finrank_eq_one s ℒ
    (h.finrank_eq_one_intDual) g k P

/-- At every positive cutoff the standard integer grading produces a single wall labelled
by the full projection of the completed element. -/
theorem reconstruct_nonnegIntegers_walls_and_label [IsPositiveGrading nonnegIntegers ℒ]
    (g : nonnegIntegers.completedBCHGroup ℒ) {k : ℕ} (hk : 1 ≤ k) :
    ((nonnegIntegers.reconstruct s ℒ g).complex k).walls = {{0}} ∧
      ∀ P : ((nonnegIntegers.reconstruct s ℒ g).complex k).walls,
        ((nonnegIntegers.reconstruct s ℒ g).level k).label P = projection k g := by
  refine ⟨?_, fun P => nonnegIntegers.reconstruct_label_int s ℒ g k P⟩
  rw [nonnegIntegers.reconstruct_complex, arrangementComplex_walls_nonnegIntegers h k,
    ite_eq_right (by omega)]

end RankOneIntReconstruction

end PositiveDegrees

end TauCeti
