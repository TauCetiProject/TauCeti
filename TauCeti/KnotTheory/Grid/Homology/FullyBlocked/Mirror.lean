/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bigraded.Inversion
public import TauCeti.KnotTheory.Grid.Homology.FullyBlocked.InternalGrading
import TauCeti.Algebra.Module.GradedModule.Transpose
import TauCeti.KnotTheory.Grid.Differential.Mirror
import TauCeti.KnotTheory.Grid.Grading.Mirror

/-!
# The mirror duality of fully blocked grid homology

Reflecting a grid diagram `G` of size `n` in a vertical axis gives the diagram `G.mirror` of the
mirror image of its link, and reflects grid states along with it. The reflection reverses the
rectangles counted by the fully blocked differential, so in the bases of grid states the
differential of `G.mirror` is the transpose of the differential of `G`, reindexed by the
reflection of states (`TauCeti.GridDiagram.toMatrix_fullyBlockedDifferential_mirror`): the fully
blocked complex of the mirror is the dual complex. The reflection also moves a state of bidegree
`(m, a)` to bidegree `(1 - n - m, 1 - n - a)` (`TauCeti.OddComponentGridDiagram.bidegree_mirror`).

Over a field, the homology of a transposed complex of finite-dimensional spaces in degree `q` has
the dimension of the homology of the original complex in degree `-q`, for the negated grading
(`TauCeti.InternalGrading.finrank_homology_finsupp_piece_neg_eq_of_transpose`). Reading the
bigrading of fully blocked grid homology `GH~` as a graded homology
(`TauCeti.OddComponentGridDiagram.finrank_bigradedFullyBlockedHomologyPiece_eq`), the
bidegree-`(m, a)` piece of `GH~(G.mirror)` thus has the dimension of the
bidegree-`(1 - n - m, 1 - n - a)` piece of `GH~(G)`. As a statement about Poincaré series, the
series of `GH~(G.mirror)` is the inverted series `(m, a) ↦ (-m, -a)` of `GH~(G)`, shifted by
`(1 - n, 1 - n)`. This is the dimension count behind Ozsváth--Stipsicz--Szabó, Proposition 7.1.2.

## Main results

* `TauCeti.OddComponentGridDiagram.finrank_bigradedFullyBlockedHomologyPiece_mirror`:
  `dim GH~_(m, a)(G.mirror) = dim GH~_(1 - n - m, 1 - n - a)(G)`.
* `TauCeti.OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_mirror`: the same
  statement for Poincaré series.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical Surveys
  and Monographs 208, 2015, Section 7.1 (Proposition 7.1.2).
-/

public section

namespace TauCeti.OddComponentGridDiagram

variable {n : ℕ} (G : OddComponentGridDiagram n)

local notation "F" => ZMod 2

/-- The coefficient of `x` in the fully blocked differential of `y` for the reflected diagram is
the coefficient of `y.mirror` in the differential of `x.mirror` for the original diagram. -/
private theorem fullyBlockedDifferential_mirror_single_apply (x y : GridState n) :
    G.mirror.val.fullyBlockedDifferential (Finsupp.single y 1) x =
      G.val.fullyBlockedDifferential (Finsupp.single x.mirror 1) y.mirror := by
  rw [GridDiagram.fullyBlockedDifferential_single_apply,
    GridDiagram.fullyBlockedDifferential_single_apply,
    ← G.val.fullyBlockedRectangleCount_mirror x.mirror y.mirror, GridState.mirror_mirror,
    GridState.mirror_mirror]

variable [NeZero n]

/-- **Mirror duality of `GH~`.** For a grid diagram of size `n` with an odd number of components,
the bidegree-`(m, a)` piece of fully blocked grid homology of the reflected diagram has the
dimension of the bidegree-`(1 - n - m, 1 - n - a)` piece of fully blocked grid homology of the
original diagram. -/
theorem finrank_bigradedFullyBlockedHomologyPiece_mirror (m a : ℤ) :
    Module.finrank F (G.mirror.bigradedFullyBlockedHomologyPiece (m, a)) =
      Module.finrank F (G.bigradedFullyBlockedHomologyPiece (1 - n - m, 1 - n - a)) := by
  let e : GridState n ≃ GridState n := GridState.mirror_involutive.toPerm _
  have htr (x y : GridState n) : G.mirror.val.fullyBlockedDifferential (Finsupp.single y 1) x =
      G.val.fullyBlockedDifferential (Finsupp.single (e x) 1) (e y) := by
    simp only [e, Function.Involutive.coe_toPerm]
    exact G.fullyBlockedDifferential_mirror_single_apply x y
  have hpiece (p : ℤ × ℤ) : (InternalGrading.finsupp F G.mirror.bidegree).piece p =
      (InternalGrading.finsupp F fun x => -G.bidegree (e x)).piece
        (p - ((1 : ℤ) - n, (1 : ℤ) - n)) := by
    ext c
    simp only [InternalGrading.mem_finsupp_piece_iff]
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    have h := G.bidegree_mirror x.mirror
    rw [GridState.mirror_mirror] at h
    simp only [h, e, Function.Involutive.coe_toPerm]
    obtain ⟨u, v⟩ := G.bidegree x.mirror
    obtain ⟨p₁, p₂⟩ := p
    simp only [Prod.mk_sub_mk, Prod.neg_mk, Prod.ext_iff]
    omega
  have hH : ((InternalGrading.finsupp F G.mirror.bidegree).homology
        G.mirror.isHomogeneous_fullyBlockedDifferential
        G.mirror.val.fullyBlockedDifferential_comp_self_eq_zero).piece (m, a) =
      ((InternalGrading.finsupp F fun x => -G.bidegree (e x)).homology
        (InternalGrading.isHomogeneous_finsupp_neg_of_transpose e
          G.isHomogeneous_fullyBlockedDifferential htr)
        G.mirror.val.fullyBlockedDifferential_comp_self_eq_zero).piece
        ((m, a) - ((1 : ℤ) - n, (1 : ℤ) - n)) := by
    ext y
    rw [InternalGrading.mem_homology_piece_iff, InternalGrading.mem_homology_piece_iff, hpiece]
  rw [G.mirror.finrank_bigradedFullyBlockedHomologyPiece_eq, hH,
    InternalGrading.finrank_homology_finsupp_piece_neg_eq_of_transpose e
      G.isHomogeneous_fullyBlockedDifferential G.val.fullyBlockedDifferential_comp_self_eq_zero
      htr G.mirror.val.fullyBlockedDifferential_comp_self_eq_zero,
    G.finrank_bigradedFullyBlockedHomologyPiece_eq, Prod.mk_sub_mk, Prod.neg_mk, neg_sub, neg_sub]

/-- **Mirror duality of `GH~`, as Poincaré series.** For a grid diagram of size `n` with an odd
number of components, the Poincaré series of `GH~` of the reflected diagram is the inverted series
of `GH~` of the original diagram, shifted by `(1 - n, 1 - n)`. -/
theorem bigradedFullyBlockedHomologyPoincareSeries_mirror :
    G.mirror.bigradedFullyBlockedHomologyPoincareSeries =
      AddMonoidAlgebra.single (1 - (n : ℤ), 1 - (n : ℤ)) 1 *
        Bigraded.invert G.bigradedFullyBlockedHomologyPoincareSeries := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun h => ?_)
  obtain ⟨m, a⟩ := h
  rw [coeff_bigradedFullyBlockedHomologyPoincareSeries,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul, Bigraded.coeff_invert,
    coeff_bigradedFullyBlockedHomologyPoincareSeries,
    finrank_bigradedFullyBlockedHomologyPiece_mirror]
  refine congrArg (fun g => Module.finrank F (G.bigradedFullyBlockedHomologyPiece g)) ?_
  ext <;> simp <;> ring

end TauCeti.OddComponentGridDiagram
