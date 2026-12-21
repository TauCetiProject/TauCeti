/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Finsupp
public import TauCeti.Algebra.Module.GradedModule.Homology
public import TauCeti.KnotTheory.Grid.Homology.FullyBlocked.Bigraded

/-!
# The bigrading of `GH~` as a graded homology

For a grid diagram with an odd number of components, the grid chain module is the free module on
the grid states, and grading each state by its `(O-Maslov, Alexander)` bidegree makes it a graded
module, `TauCeti.InternalGrading.finsupp (ZMod 2) G.bidegree`. Its degree-`g` piece is the image of
the homogeneous piece of bidegree `g`
(`TauCeti.OddComponentGridDiagram.range_bigradedChainInclusion`), and the fully blocked
differential is homogeneous of degree `(-1, 0)` for it
(`TauCeti.OddComponentGridDiagram.isHomogeneous_fullyBlockedDifferential`). So the homology of the
differential carries the graded-homology grading `TauCeti.InternalGrading.homology`.

The identification `TauCeti.GridDiagram.fullyBlockedHomologyEquivLinearMapHomology` of fully
blocked grid homology `GH~` with the homology of its differential carries the bidegree-`g` piece of
`GH~` onto the degree-`g` piece of that grading
(`TauCeti.OddComponentGridDiagram.map_bigradedFullyBlockedHomologyPiece_eq_homology_piece`). This
makes the general results on graded homology of free modules, such as the duality of transposed
complexes in `TauCeti.Algebra.Module.GradedModule.Transpose`, available for `GH~`.

## Main results

* `TauCeti.OddComponentGridDiagram.range_bigradedChainInclusion`: the homogeneous piece of
  bidegree `g` of the grid chains is the degree-`g` piece of the free grading.
* `TauCeti.OddComponentGridDiagram.isHomogeneous_fullyBlockedDifferential`: the fully blocked
  differential lowers the bidegree by `(1, 0)`.
* `TauCeti.OddComponentGridDiagram.map_bigradedFullyBlockedHomologyPiece_eq_homology_piece`: the
  bidegree-`g` piece of `GH~` is the degree-`g` piece of the graded homology of the differential.
* `TauCeti.OddComponentGridDiagram.finrank_bigradedFullyBlockedHomologyPiece_eq`: the two pieces
  have the same dimension.

## References

Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and Links*, Sections 4.3--4.4, for the bigrading
of the fully blocked complex.
-/

public section

namespace TauCeti.OddComponentGridDiagram

variable {n : ℕ} (G : OddComponentGridDiagram n)

local notation "F" => ZMod 2

/-- The image of the homogeneous piece of bidegree `g` in the grid chains is the degree-`g` piece
of the free grading of the grid chains by bidegree: the chains supported on the states of
bidegree `g`. -/
theorem range_bigradedChainInclusion (R : Type*) [Ring R] (g : ℤ × ℤ) :
    LinearMap.range (G.bigradedChainInclusion R g) =
      (InternalGrading.finsupp R G.bidegree).piece g := by
  ext c
  rw [LinearMap.mem_range, InternalGrading.mem_finsupp_piece_iff]
  constructor
  · rintro ⟨c, rfl⟩ x hx
    rw [bigradedChainInclusion_apply] at hx
    split_ifs at hx with h
    · exact h
    · exact absurd rfl hx
  · intro hc
    refine ⟨G.bigradedChainProjection R g c, Finsupp.ext fun x => ?_⟩
    rw [bigradedChainInclusion_apply]
    split_ifs with h
    · rw [bigradedChainProjection_apply]
    · by_contra hx
      exact h (hc x fun h₀ => hx h₀.symm)

/-- The fully blocked differential is homogeneous of degree `(-1, 0)` for the free grading of the
grid chains by bidegree: it lowers the `O`-Maslov grading by one and preserves the Alexander
grading. -/
theorem isHomogeneous_fullyBlockedDifferential :
    LinearMap.IsHomogeneous G.val.fullyBlockedDifferential
      (InternalGrading.finsupp F G.bidegree).piece (InternalGrading.finsupp F G.bidegree).piece
      (-1, 0) := by
  refine LinearMap.isHomogeneous_def.2 fun g c hc => ?_
  rw [← G.range_bigradedChainInclusion] at hc ⊢
  obtain ⟨c, rfl⟩ := hc
  have h := G.fullyBlockedDifferential_bigradedChainInclusion_bigradedChainProjection g
    (G.bigradedChainInclusion F g c)
  rw [bigradedChainProjection_bigradedChainInclusion] at h
  rw [h, show g + (-1, 0) = g - (1, 0) by rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]]
  exact LinearMap.mem_range_self _ _

/-- **`GH~` as a graded homology.** The identification of fully blocked grid homology with the
homology of the fully blocked differential carries the bidegree-`g` piece of `GH~` onto the
degree-`g` piece of the graded homology of the differential, for the free grading of the grid
chains by bidegree. -/
theorem map_bigradedFullyBlockedHomologyPiece_eq_homology_piece (g : ℤ × ℤ) :
    (G.bigradedFullyBlockedHomologyPiece g).map
        G.val.fullyBlockedHomologyEquivLinearMapHomology.toLinearMap =
      ((InternalGrading.finsupp F G.bidegree).homology G.isHomogeneous_fullyBlockedDifferential
        G.val.fullyBlockedDifferential_comp_self_eq_zero).piece g := by
  ext y
  rw [Submodule.mem_map, InternalGrading.mem_homology_piece_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := G.mem_bigradedFullyBlockedHomologyPiece_iff_exists.1 hy
    refine ⟨LinearEquiv.ofEq _ _ G.val.fullyBlockedCycles_eq_ker z, ?_, ?_⟩
    · rw [LinearEquiv.coe_ofEq_apply, ← G.range_bigradedChainInclusion]
      exact hz
    · rw [LinearMap.homologyπ_apply, LinearEquiv.coe_toLinearMap,
        GridDiagram.fullyBlockedHomologyEquivLinearMapHomology_mk]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Submodule.Quotient.mk ((LinearEquiv.ofEq _ _ G.val.fullyBlockedCycles_eq_ker).symm z),
      G.mem_bigradedFullyBlockedHomologyPiece_iff_exists.2 ⟨_, ?_, rfl⟩, ?_⟩
    · rw [LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply, G.range_bigradedChainInclusion]
      exact hz
    · rw [LinearEquiv.coe_toLinearMap, GridDiagram.fullyBlockedHomologyEquivLinearMapHomology_mk,
        LinearEquiv.apply_symm_apply, LinearMap.homologyπ_apply]

/-- The bidegree-`g` piece of `GH~` has the dimension of the degree-`g` piece of the graded
homology of the fully blocked differential. -/
theorem finrank_bigradedFullyBlockedHomologyPiece_eq (g : ℤ × ℤ) :
    Module.finrank F (G.bigradedFullyBlockedHomologyPiece g) =
      Module.finrank F (((InternalGrading.finsupp F G.bidegree).homology
        G.isHomogeneous_fullyBlockedDifferential
        G.val.fullyBlockedDifferential_comp_self_eq_zero).piece g) := by
  rw [← G.map_bigradedFullyBlockedHomologyPiece_eq_homology_piece, LinearEquiv.finrank_map_eq]

end TauCeti.OddComponentGridDiagram
