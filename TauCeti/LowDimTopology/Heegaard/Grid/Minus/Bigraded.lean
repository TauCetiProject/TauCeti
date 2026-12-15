/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.Bigraded.Finite
public import TauCeti.KnotTheory.Grid.Move.Bigraded
public import TauCeti.LowDimTopology.Heegaard.Grid.Minus.Grading
public import TauCeti.LowDimTopology.Heegaard.Knot.Full.Grading

/-!
# The bigraded homology with `X = 0` of the Heegaard diagram of a knot grid

Let `G` be an `n × n` grid diagram with an odd number of components, in particular a knot, and `H`
its multi-pointed genus-one Heegaard diagram. The `(O-Maslov, Alexander)` bigrading of the chain
group of `H` (`TauCeti.OddComponentGridDiagram.minusChainGrading`), in which `V^e · x` has bidegree
`(M_O(x) - 2 |e|, A(x) - |e|)`, and the induced bigrading of the homology of the full differential
with `X = 0` (`TauCeti.OddComponentGridDiagram.minusHomologyGrading`), which the identification
with `GH⁻(G)` carries to the bigrading of `GH⁻(G)`, are set up in
`TauCeti.LowDimTopology.Heegaard.Grid.Minus.Grading`. This file adds:

* the `O`-Maslov component of the bigrading is the Maslov grading of the full complex of `H`
  pointed at the `O`-markings
  (`TauCeti.OddComponentGridDiagram.coarsenGrading_minusChainGrading_fst`), for the Maslov grading
  `M_O` (`TauCeti.GridDiagram.isMaslovGrading_maslovO`), so the Maslov data on the Heegaard side is
  that of the diagram itself, not only the transported grid data;
* each variable acts in bidegree `(-2, -1)` on chains and on homology classes, and each bigraded
  piece of the homology is finite-dimensional;
* by the invariance of the bigraded `GH⁻` of a knot, the bigraded dimensions depend only on the
  knot: knot grids related by grid moves have the same bigraded dimensions
  (`TauCeti.GridDiagram.IsKnot.finrank_minusHomologyGrading_piece_eq_of_movesTo`). Unlike the hat
  homology, which gains a two-dimensional factor `V` with each grid stabilization, the homology
  with one variable for each `O`-marking has no stabilization factor, in accordance with the
  identification of the homology with `HFK⁻` of the knot by Manolescu, Ozsváth and Sarkar. For a
  grid diagram of the unknot it is one-dimensional in bidegree `(0, 0)` and nonzero in every
  bidegree `(-2 k, -k)`.

## Main results

* `TauCeti.OddComponentGridDiagram.coarsenGrading_minusChainGrading_fst`: the `O`-Maslov component
  of the bigrading is the Maslov grading `TauCeti.HeegaardRegionSystem.fullGradedPiece` of the
  diagram pointed at the `O`-markings.
* `TauCeti.OddComponentGridDiagram.X_smul_mem_minusHomologyGrading_piece`: the variables act in
  bidegree `(-2, -1)`.
* `TauCeti.GridDiagram.IsKnot.finrank_minusHomologyGrading_piece_eq_of_movesTo` and
  `IsKnot.finrank_minusHomologyGrading_piece_eq_bigradedUnblockedHomologyPieceFinrank`: for knot
  grids the bigraded dimensions are invariant under grid moves and compute the bigraded
  `GH⁻` invariant of the knot.

## References

* C. Manolescu, P. Ozsváth and S. Sarkar, *A combinatorial description of knot Floer homology*,
  Ann. of Math. **169** (2009), [arXiv:math/0607691](https://arxiv.org/abs/math/0607691), §2,
  where the knot Floer complex of the multi-pointed Heegaard diagram of a grid diagram, with its
  Maslov and Alexander gradings, is identified with the grid complex, and its homology with `HFK⁻`
  of the knot.
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical Surveys
  and Monographs **208**, AMS, 2015, Theorem 5.3.1, the invariance of the bigraded `GH⁻` of a knot.
-/

public section

namespace TauCeti

namespace OddComponentGridDiagram

open GridDiagram

variable {n : ℕ} [NeZero n] (G : OddComponentGridDiagram n)

local notation "𝔽" => ZMod 2

local notation "A" => MvPolynomial (Fin n) (ZMod 2)

/-- The identification of chains of grid states with chains of generators, over `𝔽₂[V]`. -/
local notation "ι" => Finsupp.domLCongr (M := A) (R := A) (gridStateEquivGenerator G.val)

/-- The values of the variables of the markings for the associated graded differential: `V_c` at
the `O`-marking of column `c`, and `0` at every `X`-marking. -/
local notation "g₀" => (Sum.elim MvPolynomial.X 0 : Fin n ⊕ Fin n → A)

/-! ### The bigrading of the chain group -/

/-- The chain `a V^e · g` of a generator `g` has bidegree `(M_O(x) - 2 |e|, A(x) - |e|)`, for `x`
the grid state of `g`. -/
theorem single_monomial_mem_minusChainGrading_piece (g : G.val.heegaardRegionSystem.Generator)
    (e : Fin n →₀ ℕ) (a : 𝔽) :
    Finsupp.single g (MvPolynomial.monomial e a) ∈
      G.minusChainGrading.piece
        (G.monomialBidegree (G.val.gridStateEquivGenerator.symm g) e) := by
  obtain ⟨x, rfl⟩ := G.val.gridStateEquivGenerator.surjective g
  have h := G.single_monomial_mem_bigradedChainMinusPiece 𝔽 x e a
  rw [← G.domLCongr_mem_minusChainGrading_piece_iff] at h
  simpa [Finsupp.domLCongr_apply, Finsupp.domCongr_apply] using h

/-- **The variables have bidegree `(-2, -1)`** on the chain group of the Heegaard diagram of a
grid diagram: multiplying a chain of bidegree `p` by the variable `V_c` of an `O`-marking lowers
its `O`-Maslov grading by two and its Alexander grading by one. -/
theorem X_smul_mem_minusChainGrading_piece (i : Fin n) {p : ℤ × ℤ}
    {c : G.val.heegaardRegionSystem.Generator →₀ A} (hc : c ∈ G.minusChainGrading.piece p) :
    (MvPolynomial.X i : A) • c ∈ G.minusChainGrading.piece (p - (2, 1)) := by
  obtain ⟨c, rfl⟩ := (ι).surjective c
  rw [G.domLCongr_mem_minusChainGrading_piece_iff] at hc
  rw [← map_smul, G.domLCongr_mem_minusChainGrading_piece_iff]
  exact G.X_smul_mem_bigradedChainMinusPiece i hc

/-- **The `O`-Maslov component of the bigrading is the Maslov grading of the Heegaard diagram.**
Forgetting the Alexander grading, the bigrading of the chain group is the grading of the full
complex of the Heegaard diagram pointed at its `O`-markings
(`TauCeti.HeegaardRegionSystem.fullGradedPiece`), in which `V^e · g` has degree
`gr(g) - 2 |e|`, for the Maslov grading `gr = M_O` of that diagram
(`TauCeti.GridDiagram.isMaslovGrading_maslovO`). -/
theorem coarsenGrading_minusChainGrading_fst (q : ℤ) :
    coarsenGrading G.minusChainGrading.piece Prod.fst q =
      (G.val.heegaardRegionSystem.withBasepoints fun c =>
          G.val.heegaardRegionSystem.basepoint (Sum.inl c)).fullGradedPiece (ZMod 2)
        (fun g => G.val.maslovO (G.val.gridStateEquivGenerator.symm g)) q := by
  apply le_antisymm
  · refine coarsenGrading_le_iff.2 fun p hp c hc => ?_
    rw [mem_minusChainGrading_piece_iff] at hc
    rw [HeegaardRegionSystem.mem_fullGradedPiece_iff]
    intro g e he
    have h := congrArg Prod.fst (hc (G.val.gridStateEquivGenerator.symm g) e (by
      rw [Equiv.apply_symm_apply]
      exact MvPolynomial.mem_support_iff.2 he))
    rw [monomialBidegree_fst, hp] at h
    rw [maslovO_eq_intCast, ← h]
    push_cast
    ring
  · intro c hc
    rw [HeegaardRegionSystem.mem_fullGradedPiece_iff] at hc
    rw [← Finsupp.sum_single c]
    refine Submodule.finsuppSum_mem _ _ _ _ fun g _ => ?_
    rw [(c g).as_sum, Finsupp.single_finsetSum]
    refine Submodule.sum_mem _ fun e he => ?_
    have hq : (G.monomialBidegree (G.val.gridStateEquivGenerator.symm g) e).1 = q := by
      have h := hc g e (MvPolynomial.mem_support_iff.1 he)
      rw [maslovO_eq_intCast] at h
      rw [monomialBidegree_fst]
      exact_mod_cast h
    exact hq ▸ mem_coarsenGrading_of_mem Prod.fst
      (G.single_monomial_mem_minusChainGrading_piece g e _)

/-! ### The bigrading of the homology -/

/-- **The variables act on the homology with `X = 0` in bidegree `(-2, -1)`.** -/
theorem X_smul_mem_minusHomologyGrading_piece (i : Fin n) {p : ℤ × ℤ}
    {y : (G.val.heegaardRegionSystem.aevalFullDifferential 1 g₀).homology
      G.val.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero}
    (hy : y ∈ G.minusHomologyGrading.piece p) :
    (MvPolynomial.X i : A) • y ∈ G.minusHomologyGrading.piece (p - (2, 1)) := by
  simpa [MvPolynomial.X] using
    G.monomial_smul_mem_minusHomologyGrading_piece (Finsupp.single i 1) 1 hy

/-- Each bigraded piece of the homology with `X = 0` is finite-dimensional over `𝔽₂`, as the
corresponding piece of `GH⁻` is. -/
instance finite_minusHomologyGrading_piece (p : ℤ × ℤ) :
    Module.Finite 𝔽 (G.minusHomologyGrading.piece p) :=
  have e := (Submodule.equivMapOfInjective _
    (G.val.aevalFullDifferentialHomologyEquivUnblockedHomology.restrictScalars 𝔽).injective
    (G.minusHomologyGrading.piece p)).trans (LinearEquiv.ofEq _ _ (by
      rw [← InternalGrading.map_piece, map_minusHomologyGrading,
        bigradedUnblockedHomologyGrading_piece]))
  Module.Finite.equiv e.symm

end OddComponentGridDiagram

namespace GridDiagram.IsKnot

variable {n m : ℕ} [NeZero n] [NeZero m] {G : GridDiagram n} {G' : GridDiagram m}

/-- **The bigraded homology with `X = 0` of a knot grid is a knot invariant.** If two knot grid
diagrams are related by grid moves, the homologies with `X = 0` of their Heegaard diagrams have
the same dimension in every `(O-Maslov, Alexander)` bidegree. Unlike the hat homology, which gains
a factor `V` with each extra pair of basepoints, the homology with one variable for each
`O`-marking has no stabilization factor, in accordance with its identification with `HFK⁻` by
Manolescu–Ozsváth–Sarkar. -/
theorem finrank_minusHomologyGrading_piece_eq_of_movesTo (hG : G.IsKnot) (hG' : G'.IsKnot)
    (h : G.MovesTo G') (p : ℤ × ℤ) :
    Module.finrank (ZMod 2) (hG.toOddComponentGridDiagram.minusHomologyGrading.piece p) =
      Module.finrank (ZMod 2) (hG'.toOddComponentGridDiagram.minusHomologyGrading.piece p) := by
  rw [OddComponentGridDiagram.finrank_minusHomologyGrading_piece,
    OddComponentGridDiagram.finrank_minusHomologyGrading_piece,
    ← hG.bigradedUnblockedHomologyGrading_piece, ← hG'.bigradedUnblockedHomologyGrading_piece]
  exact hG.finrank_bigradedUnblockedHomologyGrading_piece_eq_of_movesTo (ZMod 2) hG' h p

/-- **The bigraded homology with `X = 0` computes the bigraded `GH⁻` invariant of the knot.** For a
knot grid diagram presenting the grid knot `L`, the homology with `X = 0` of its Heegaard diagram
has, in each `(O-Maslov, Alexander)` bidegree, the dimension
`TauCeti.GridLink.IsKnot.bigradedUnblockedHomologyPieceFinrank` of `L`. -/
theorem finrank_minusHomologyGrading_piece_eq_bigradedUnblockedHomologyPieceFinrank
    {L : GridLink} (hL : L.IsKnot) (hG : G.IsKnot) (h : G.toGridLink = L) (p : ℤ × ℤ) :
    Module.finrank (ZMod 2) (hG.toOddComponentGridDiagram.minusHomologyGrading.piece p) =
      hL.bigradedUnblockedHomologyPieceFinrank (ZMod 2) p := by
  rw [OddComponentGridDiagram.finrank_minusHomologyGrading_piece,
    ← hG.bigradedUnblockedHomologyGrading_piece,
    hL.bigradedUnblockedHomologyPieceFinrank_eq_of_toGridLink_eq (ZMod 2) hG h]

/-- For a grid diagram of the unknot, the homology with `X = 0` of its Heegaard diagram is
one-dimensional in bidegree `(0, 0)`. -/
theorem finrank_minusHomologyGrading_piece_zero_of_toGridLink_eq_unknot (hG : G.IsKnot)
    (h : G.toGridLink = GridLink.unknot) :
    Module.finrank (ZMod 2) (hG.toOddComponentGridDiagram.minusHomologyGrading.piece (0, 0)) =
      1 := by
  rw [finrank_minusHomologyGrading_piece_eq_bigradedUnblockedHomologyPieceFinrank
    GridLink.isKnot_unknot hG h, GridLink.bigradedUnblockedHomologyPieceFinrank_unknot_zero]

/-- For a grid diagram of the unknot, the homology with `X = 0` of its Heegaard diagram vanishes
outside the bidegrees `(2 a, a)` with `a ≤ 0` and `(2 a + 1, a)` with `a < 0`, the monomial cones of
the two grid states of the `2 × 2` unknot grid. -/
theorem finrank_minusHomologyGrading_piece_eq_zero_of_toGridLink_eq_unknot (hG : G.IsKnot)
    (h : G.toGridLink = GridLink.unknot) {p : ℤ × ℤ}
    (hp : ¬ ((p.snd ≤ 0 ∧ p.fst = 2 * p.snd) ∨ (p.snd < 0 ∧ p.fst = 2 * p.snd + 1))) :
    Module.finrank (ZMod 2) (hG.toOddComponentGridDiagram.minusHomologyGrading.piece p) = 0 := by
  rw [finrank_minusHomologyGrading_piece_eq_bigradedUnblockedHomologyPieceFinrank
    GridLink.isKnot_unknot hG h,
    GridLink.bigradedUnblockedHomologyPieceFinrank_unknot_eq_zero (ZMod 2) hp]

/-- **Nonvanishing along the diagonal `(-2 k, -k)` for the unknot.** For a grid diagram of the
unknot, the homology with `X = 0` of its Heegaard diagram is nonzero in every bidegree
`(-2 k, -k)`. -/
theorem finrank_minusHomologyGrading_piece_pos_of_toGridLink_eq_unknot (hG : G.IsKnot)
    (h : G.toGridLink = GridLink.unknot) (k : ℕ) :
    0 < Module.finrank (ZMod 2)
      (hG.toOddComponentGridDiagram.minusHomologyGrading.piece (-2 * (k : ℤ), -(k : ℤ))) := by
  rw [finrank_minusHomologyGrading_piece_eq_bigradedUnblockedHomologyPieceFinrank
    GridLink.isKnot_unknot hG h]
  exact GridLink.bigradedUnblockedHomologyPieceFinrank_unknot_neg_two_mul_neg_pos (ZMod 2) k

end GridDiagram.IsKnot

end TauCeti
