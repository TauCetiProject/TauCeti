/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.TorusLink.Tau
public import TauCeti.LowDimTopology.Heegaard.Grid.Minus.Grading

import Mathlib.Algebra.Field.ZMod

/-!
# The invariant `τ` of a knot grid from the Heegaard diagram of the grid

Let `G` be an `n × n` grid diagram with an odd number of components and `H` its multi-pointed
genus-one Heegaard diagram (`TauCeti.GridDiagram.heegaardRegionSystem`), with the `O`-markings as
`w`-basepoints and the `X`-markings as `z`-basepoints. Keeping the variable `V_c` of the `O`-marking
of each column `c` and setting the variables of the `X`-markings to `0` in the full differential of
`H` gives the minus knot Floer complex of `H`, whose homology is a module over
`𝔽₂[V₀, …, V_{n-1}]` with an `(O-Maslov, Alexander)` bigrading
(`TauCeti.OddComponentGridDiagram.minusHomologyGrading`). This file reads the invariant `τ` off
this homology in the form Ozsváth and Szabó give it for knot Floer homology, minus the top Alexander
degree of a tower, and shows that it is the grid invariant `τ(G)` of Ozsváth, Stipsicz and Szabó
(`TauCeti.GridDiagram.IsKnot.tau`).

* **The Alexander grading.** Coarsening the bigrading along `Prod.snd` gives the Alexander grading
  of the homology of `H` (`TauCeti.OddComponentGridDiagram.alexanderMinusHomologyGrading`), in which
  each variable `V_i` lowers the degree by one
  (`TauCeti.OddComponentGridDiagram.X_smul_mem_alexanderMinusHomologyGrading_piece`). The
  identification of the homology of `H` with the unblocked grid homology `GH⁻(G)`
  (`TauCeti.GridDiagram.aevalFullDifferentialHomologyEquivUnblockedHomology`) carries it to the
  Alexander grading of `GH⁻(G)`
  (`TauCeti.OddComponentGridDiagram.map_alexanderMinusHomologyGrading`).
* **The non-torsion degrees.** For a column `c`, the set
  `TauCeti.OddComponentGridDiagram.minusHomologyNonTorsionDegrees G c` consists of the Alexander
  degrees of the homogeneous classes of the homology of `H` that no power of `V_c` annihilates,
  the classes generating a tower `𝔽₂[V_c] · y`. Two columns on the same component of the link give
  the same set (`TauCeti.OddComponentGridDiagram.minusHomologyNonTorsionDegrees_eq_of_sameCycle`).
* **`τ`.** For a knot grid, `U` acts on `GH⁻(G)` as each variable `V_c`, so the non-torsion degrees
  of the `𝔽₂[U]`-module `GH⁻(G)` are the degrees of the classes of the homology of `H` on which
  `V_c` acts without torsion
  (`TauCeti.GridDiagram.IsKnot.nonTorsionDegrees_eq_minusHomologyNonTorsionDegrees`). Hence
  `τ(G)` is minus the supremum of these degrees
  (`TauCeti.GridDiagram.IsKnot.tau_eq_neg_sSup_minusHomologyNonTorsionDegrees`). Every such degree
  is at most `-τ(G)`, and when there is one, `-τ(G)` is the greatest
  (`TauCeti.GridDiagram.IsKnot.isGreatest_minusHomologyNonTorsionDegrees_neg_tau`).
* **Torus knots.** For the standard grid of the `(p + 1, q + 1)` torus knot, the greatest such
  degree is `p q / 2`
  (`TauCeti.GridDiagram.isGreatest_minusHomologyNonTorsionDegrees_torusLink`); for the `5 × 5`
  trefoil grid this is `1`.

So the Heegaard Floer description of `τ`, minus the top Alexander degree of a tower of `HFK⁻`, and
the grid description agree on the Heegaard diagram of every knot grid, through an identification
that respects the module structure and the Alexander grading rather than only the ranks. The
comparison is combinatorial: the differential of `H` counts index-one domains, and that each empty
rectangle carries exactly one holomorphic disk modulo translation is analytic and is not formalized
here.

## Main definitions

* `TauCeti.OddComponentGridDiagram.alexanderMinusHomologyGrading`: the Alexander grading of the
  homology with `X = 0`.
* `TauCeti.OddComponentGridDiagram.minusHomologyNonTorsionDegrees`: the Alexander degrees of its
  homogeneous classes on which `V_c` acts without torsion.

## Main results

* `TauCeti.OddComponentGridDiagram.map_alexanderMinusHomologyGrading`: the identification with
  `GH⁻(G)` respects the Alexander gradings.
* `TauCeti.OddComponentGridDiagram.minusHomologyNonTorsionDegrees_eq_of_sameCycle`: the set does
  not depend on the column within a component.
* `TauCeti.GridDiagram.IsKnot.nonTorsionDegrees_eq_minusHomologyNonTorsionDegrees`: for a knot
  grid it is the set of non-torsion degrees of the `𝔽₂[U]`-module `GH⁻(G)`.
* `TauCeti.GridDiagram.IsKnot.tau_eq_neg_sSup_minusHomologyNonTorsionDegrees`,
  `TauCeti.GridDiagram.IsKnot.le_neg_tau_of_mem_minusHomologyNonTorsionDegrees` and
  `TauCeti.GridDiagram.IsKnot.isGreatest_minusHomologyNonTorsionDegrees_neg_tau`: `τ(G)` from the
  homology of the Heegaard diagram.
* `TauCeti.GridDiagram.isGreatest_minusHomologyNonTorsionDegrees_torusLink`: the value for the
  torus knot grids.

## References

* P. Ozsváth and Z. Szabó, *Knot Floer homology and the four-ball genus*, Geom. Topol. **7**
  (2003), [arXiv:math/0301149](https://arxiv.org/abs/math/0301149) (the invariant `τ`).
* C. Manolescu, P. Ozsváth and S. Sarkar, *A combinatorial description of knot Floer homology*,
  Ann. of Math. **169** (2009), [arXiv:math/0607691](https://arxiv.org/abs/math/0607691), §2 (the
  knot Floer complex of the Heegaard diagram of a grid diagram is the grid complex).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical
  Surveys and Monographs 208, 2015, Chapter 6 (`τ` as minus the maximal Alexander grading of a
  homogeneous non-torsion element of `GH⁻`).
-/

public section

open MvPolynomial

namespace TauCeti

namespace OddComponentGridDiagram

open GridDiagram

variable {n : ℕ} [NeZero n] (G : OddComponentGridDiagram n)

local notation "𝔽" => ZMod 2

local notation "A" => MvPolynomial (Fin n) (ZMod 2)

/-- The values of the variables of the markings for the associated graded differential: `V_c` at
the `O`-marking of column `c`, and `0` at every `X`-marking. -/
local notation "g₀" => (Sum.elim MvPolynomial.X 0 : Fin n ⊕ Fin n → A)

/-! ### The Alexander grading of the homology with `X = 0` -/

/-- The **Alexander grading of the homology** of the full differential with `X = 0` of the Heegaard
diagram of a grid diagram with an odd number of components: the coarsening of its
`(O-Maslov, Alexander)` bigrading along the Alexander component. -/
noncomputable def alexanderMinusHomologyGrading :
    InternalGrading 𝔽
      ((G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀).homology
        G.val.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero) ℤ :=
  G.minusHomologyGrading.coarsen Prod.snd

/-- The Alexander grading of the homology with `X = 0` is the coarsening of its bigrading. -/
theorem alexanderMinusHomologyGrading_def :
    G.alexanderMinusHomologyGrading = G.minusHomologyGrading.coarsen Prod.snd :=
  (rfl)

/-- A class of bidegree `(m, a)` has Alexander degree `a`. -/
theorem mem_alexanderMinusHomologyGrading_piece_of_mem {p : ℤ × ℤ}
    {y : (G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀).homology
      G.val.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero}
    (hy : y ∈ G.minusHomologyGrading.piece p) :
    y ∈ G.alexanderMinusHomologyGrading.piece p.2 :=
  G.minusHomologyGrading.mem_coarsen_of_mem Prod.snd hy

/-- A homology class with `X = 0` has Alexander degree `a` exactly when its image in `GH⁻` has
Alexander degree `a`. -/
theorem mem_alexanderMinusHomologyGrading_piece_iff {a : ℤ}
    {y : (G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀).homology
      G.val.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero} :
    y ∈ G.alexanderMinusHomologyGrading.piece a ↔
      G.val.aevalFullDifferentialHomologyEquivUnblockedHomology y ∈
        (G.alexanderUnblockedHomologyGrading 𝔽).piece a := by
  have h := (G.minusHomologyGrading.isHomogeneous_map
    (G.val.aevalFullDifferentialHomologyEquivUnblockedHomology.restrictScalars 𝔽)).coarsen_zero
    Prod.snd
  rw [map_minusHomologyGrading, coarsen_bigradedUnblockedHomologyGrading_snd] at h
  exact (h.linearEquiv_mem_piece_iff a y).symm

/-- **The identification of the homology with `X = 0` with `GH⁻` respects the Alexander
gradings.** Transported along
`TauCeti.GridDiagram.aevalFullDifferentialHomologyEquivUnblockedHomology`, the Alexander grading of
the homology of the full differential with `X = 0` of the Heegaard diagram of a grid diagram is the
Alexander grading of the unblocked grid homology. -/
theorem map_alexanderMinusHomologyGrading :
    G.alexanderMinusHomologyGrading.map
        (G.val.aevalFullDifferentialHomologyEquivUnblockedHomology.restrictScalars 𝔽) =
      G.alexanderUnblockedHomologyGrading 𝔽 :=
  InternalGrading.ext fun a => Submodule.ext fun y => by
    rw [InternalGrading.mem_map_piece_iff, mem_alexanderMinusHomologyGrading_piece_iff,
      LinearEquiv.restrictScalars_symm_apply, LinearEquiv.apply_symm_apply]

/-- **Each variable `V_i` has Alexander degree `-1`**: multiplying a homology class of Alexander
degree `a` by `V_i` gives a class of Alexander degree `a - 1`. -/
theorem X_smul_mem_alexanderMinusHomologyGrading_piece (i : Fin n) {a : ℤ}
    {y : (G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀).homology
      G.val.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero}
    (hy : y ∈ G.alexanderMinusHomologyGrading.piece a) :
    (X i : A) • y ∈ G.alexanderMinusHomologyGrading.piece (a - 1) := by
  rw [mem_alexanderMinusHomologyGrading_piece_iff] at hy ⊢
  rw [map_smul]
  exact G.X_smul_mem_alexanderUnblockedHomologyGrading_piece 𝔽 i hy

/-! ### Degrees of the classes on which a variable acts without torsion -/

/-- The **non-torsion degrees** of the homology with `X = 0` for the variable `V_c`: the Alexander
degrees of the homogeneous classes `y` that no power of `V_c` annihilates, so that
`𝔽₂[V_c] · y` is a tower. -/
def minusHomologyNonTorsionDegrees (c : Fin n) : Set ℤ :=
  {a | ∃ y ∈ G.alexanderMinusHomologyGrading.piece a, ∀ k : ℕ, (X c ^ k : A) • y ≠ 0}

/-- Membership in the non-torsion degrees for `V_c` of the homology with `X = 0`. -/
@[simp]
theorem mem_minusHomologyNonTorsionDegrees {c : Fin n} {a : ℤ} :
    a ∈ G.minusHomologyNonTorsionDegrees c ↔
      ∃ y ∈ G.alexanderMinusHomologyGrading.piece a, ∀ k : ℕ, (X c ^ k : A) • y ≠ 0 :=
  Iff.rfl

/-- The non-torsion degrees for `V_c` of the homology with `X = 0` are those of `GH⁻`: the Alexander
degrees of the homogeneous classes of `GH⁻` that no power of `V_c` annihilates. -/
theorem minusHomologyNonTorsionDegrees_eq (c : Fin n) :
    G.minusHomologyNonTorsionDegrees c =
      {a | ∃ y ∈ (G.alexanderUnblockedHomologyGrading 𝔽).piece a,
        ∀ k : ℕ, (X c ^ k : A) • y ≠ 0} := by
  set e := G.val.aevalFullDifferentialHomologyEquivUnblockedHomology
  ext a
  constructor
  · rintro ⟨y, hy, hk⟩
    refine ⟨e y, G.mem_alexanderMinusHomologyGrading_piece_iff.mp hy,
      fun k h => hk k (e.injective ?_)⟩
    rw [map_smul, h, map_zero]
  · rintro ⟨z, hz, hk⟩
    refine ⟨e.symm z, ?_, fun k h => hk k ?_⟩
    · rw [mem_alexanderMinusHomologyGrading_piece_iff, LinearEquiv.apply_symm_apply]
      exact hz
    · rw [← e.apply_symm_apply z, ← map_smul, h, map_zero]

/-- Powers of variables of the same link component act identically on the homology with `X = 0`. -/
private theorem X_pow_smul_eq_of_sameCycle {c c' : Fin n}
    (h : G.val.componentPerm.SameCycle c c') (k : ℕ)
    (y : (G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀).homology
      G.val.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero) :
    (X c ^ k : A) • y = (X c' ^ k : A) • y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_smul, mul_smul, ih,
      G.val.X_smul_aevalFullDifferentialHomology_eq_of_sameCycle h]

/-- **The non-torsion degrees depend only on the component.** Two columns whose `O`-markings lie on
the same component of the link give the same non-torsion degrees of the homology with `X = 0`. -/
theorem minusHomologyNonTorsionDegrees_eq_of_sameCycle {c c' : Fin n}
    (h : G.val.componentPerm.SameCycle c c') :
    G.minusHomologyNonTorsionDegrees c = G.minusHomologyNonTorsionDegrees c' := by
  ext a
  simp only [mem_minusHomologyNonTorsionDegrees, X_pow_smul_eq_of_sameCycle G h]

end OddComponentGridDiagram

/-! ### `τ` of a knot grid -/

namespace GridDiagram.IsKnot

variable {n : ℕ} [NeZero n] {G : GridDiagram n} (hG : G.IsKnot)

/-- **The non-torsion degrees of `GH⁻` from the Heegaard diagram.** For a knot grid and any column
`c`, the Alexander degrees of the homogeneous non-torsion classes of the `𝔽₂[U]`-module `GH⁻(G)`
are the Alexander degrees of the homogeneous classes of the homology with `X = 0` of the Heegaard
diagram of `G` that no power of `V_c` annihilates. -/
theorem nonTorsionDegrees_eq_minusHomologyNonTorsionDegrees (c : Fin n) :
    letI := hG.unblockedHomologyModule (ZMod 2)
    (hG.alexanderUnblockedHomologyGrading (ZMod 2)).nonTorsionDegrees =
      hG.toOddComponentGridDiagram.minusHomologyNonTorsionDegrees c := by
  let _ := hG.unblockedHomologyModule (ZMod 2)
  have := hG.isScalarTower_unblockedHomology (R := ZMod 2)
  ext a
  rw [InternalGrading.mem_nonTorsionDegrees_iff_forall_X_pow_smul_ne_zero one_ne_zero
      (fun _ _ hy => by simpa using hG.X_smul_mem_alexanderUnblockedHomologyGrading_piece _ hy),
    OddComponentGridDiagram.minusHomologyNonTorsionDegrees_eq]
  refine exists_congr fun y => and_congr ?_ (forall_congr' fun k => ?_)
  · rw [hG.mem_alexanderUnblockedHomologyGrading_piece_iff,
      OddComponentGridDiagram.mem_alexanderUnblockedHomologyGrading_piece_iff]
  · rw [← hG.aeval_smul_unblockedHomology, map_pow, MvPolynomial.aeval_X]

/-- **`τ` of a knot grid from the homology of its Heegaard diagram.** For any column `c`, `τ(G)` is
minus the supremum of the Alexander degrees of the homogeneous classes of the homology with `X = 0`
of the Heegaard diagram of `G` that no power of `V_c` annihilates. -/
theorem tau_eq_neg_sSup_minusHomologyNonTorsionDegrees (c : Fin n) :
    hG.tau (ZMod 2) = -sSup (hG.toOddComponentGridDiagram.minusHomologyNonTorsionDegrees c) := by
  let _ := hG.unblockedHomologyModule (ZMod 2)
  rw [tau_def, InternalGrading.supNonTorsionDegree_def,
    hG.nonTorsionDegrees_eq_minusHomologyNonTorsionDegrees c]

/-- Every Alexander degree of a homogeneous class of the homology with `X = 0` of the Heegaard
diagram of a knot grid that no power of `V_c` annihilates is at most `-τ(G)`. -/
theorem le_neg_tau_of_mem_minusHomologyNonTorsionDegrees {c : Fin n} {a : ℤ}
    (ha : a ∈ hG.toOddComponentGridDiagram.minusHomologyNonTorsionDegrees c) :
    a ≤ -hG.tau (ZMod 2) := by
  let _ := hG.unblockedHomologyModule (ZMod 2)
  exact hG.le_neg_tau (ZMod 2) <| by
    rwa [hG.nonTorsionDegrees_eq_minusHomologyNonTorsionDegrees c]

/-- **`-τ(G)` is the top degree of a tower in the homology of the Heegaard diagram.** If the
homology with `X = 0` of the Heegaard diagram of a knot grid has a homogeneous class that no power
of `V_c` annihilates, then `-τ(G)` is the greatest Alexander degree of such a class. -/
theorem isGreatest_minusHomologyNonTorsionDegrees_neg_tau {c : Fin n}
    (hne : (hG.toOddComponentGridDiagram.minusHomologyNonTorsionDegrees c).Nonempty) :
    IsGreatest (hG.toOddComponentGridDiagram.minusHomologyNonTorsionDegrees c)
      (-hG.tau (ZMod 2)) := by
  let _ := hG.unblockedHomologyModule (ZMod 2)
  rw [← hG.nonTorsionDegrees_eq_minusHomologyNonTorsionDegrees c] at hne ⊢
  exact hG.isGreatest_nonTorsionDegrees_neg_tau (ZMod 2)
    ((InternalGrading.nonTorsionDegrees_nonempty_iff _).mp hne)

end GridDiagram.IsKnot

/-! ### Torus knot grids -/

namespace GridDiagram

variable {p q : ℕ}

/-- **The top tower of the homology of the Heegaard diagram of a torus knot grid.** On the
standard grid of the `(p + 1, q + 1)` torus knot, the greatest Alexander degree of a homogeneous
class of the homology with `X = 0` of its Heegaard diagram that no power of `V_c` annihilates is
`p q / 2`. -/
theorem isGreatest_minusHomologyNonTorsionDegrees_torusLink (hG : (torusLink p q).IsKnot)
    (c : Fin (p + 1 + (q + 1))) :
    IsGreatest (hG.toOddComponentGridDiagram.minusHomologyNonTorsionDegrees c)
      ((p * q / 2 : ℕ) : ℤ) := by
  have h := hG.isGreatest_minusHomologyNonTorsionDegrees_neg_tau (c := c) ?_
  · rwa [tau_torusLink hG (ZMod 2), neg_neg] at h
  · let _ := hG.unblockedHomologyModule (ZMod 2)
    rw [← hG.nonTorsionDegrees_eq_minusHomologyNonTorsionDegrees c]
    exact ⟨_, hG.alexanderℤ_X_mem_nonTorsionDegrees even_card_unblockedRectangles_torusLink_X⟩

end GridDiagram

end TauCeti
