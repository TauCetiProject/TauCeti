/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Finsupp
public import TauCeti.Algebra.Module.GradedModule.Homology
public import TauCeti.KnotTheory.Grid.Homology.FullyBlocked.Invariance
public import TauCeti.LowDimTopology.Heegaard.Grid.HatDifferential
public import TauCeti.LowDimTopology.Heegaard.StableInvariant
import TauCeti.KnotTheory.Grid.Grading.Complex
import TauCeti.KnotTheory.Grid.StateCardinality

/-!
# The hat homology of the Heegaard diagram of a grid diagram

Let `G` be an `n × n` grid diagram and `H` its multi-pointed genus-one Heegaard diagram
(`TauCeti.GridDiagram.heegaardRegionSystem`), with the `n` markings `O` and the `n` markings `X`
as basepoints and Euler characteristic `1` on every square. Its hat differential counts the
nonnegative domains of Maslov index one avoiding every basepoint, and under the identification of
grid states with generators it is the fully blocked grid differential
(`TauCeti.GridDiagram.hatDifferential_comp_domLCongr`). This file passes that chain-level
identification to homology:

* the hat homology of `H` is the fully blocked grid homology `GH~(G)`
  (`TauCeti.GridDiagram.hatHomologyEquivFullyBlockedHomology`), the class of a cycle going to the
  class of the corresponding chain of grid states;
* for a grid diagram with an odd number of components, in particular a knot, the
  `(O-Maslov, Alexander)` bidegree of grid states bigrades the chain group of `H`, the hat
  differential has bidegree `(-1, 0)`
  (`TauCeti.OddComponentGridDiagram.isHomogeneous_hatDifferential`), and the resulting bigrading
  of the hat homology (`TauCeti.OddComponentGridDiagram.hatHomologyGrading`) is carried to the
  bigrading of `GH~(G)` (`TauCeti.OddComponentGridDiagram.map_hatHomologyGrading`). So the pieces
  of the hat homology have the dimensions recorded by the Poincaré series of `GH~(G)`
  (`TauCeti.OddComponentGridDiagram.finrank_hatHomologyGrading_piece`).

Combined with the invariance of `GH~` this exhibits the basepoint factor of the multi-pointed hat
complex. Each grid stabilization doubles the dimension of the hat homology
(`TauCeti.OddComponentGridDiagram.finrank_hatHomology_of_isStabilization`), and for grid diagrams
of sizes `n` and `m` related by grid moves, `2 ^ m dim = 2 ^ n dim'`
(`TauCeti.OddComponentGridDiagram.two_pow_mul_finrank_hatHomology_eq_of_movesTo`): the dimension of
the hat homology of an `n`-pointed grid is invariant under grid moves only after division by
`2 ^ n`, the factor of the copies of the two-dimensional space `V`. A `2 × 2` grid diagram
presents the unknot; its Heegaard diagram has two generators
(`TauCeti.GridDiagram.card_generator`), the hat differential vanishes, and the hat homology has
dimension `2 = 1 · 2¹` (`TauCeti.GridDiagram.finrank_hatHomology_of_two`).

The comparison is combinatorial: it identifies the hat complex whose differential counts index-one
domains. That each empty rectangle carries exactly one holomorphic disk modulo translation is
analytic and is not formalized here.

## Main definitions

* `TauCeti.GridDiagram.hatHomologyEquivFullyBlockedHomology`: the hat homology of the Heegaard
  diagram of a grid diagram is the fully blocked grid homology.
* `TauCeti.OddComponentGridDiagram.hatChainGrading`: the `(O-Maslov, Alexander)` bigrading of the
  chain group of the Heegaard diagram.
* `TauCeti.OddComponentGridDiagram.hatHomologyGrading`: the induced bigrading of its hat homology.

## Main results

* `TauCeti.OddComponentGridDiagram.map_hatHomologyGrading`: the identification with `GH~` respects
  the bigradings.
* `TauCeti.OddComponentGridDiagram.finrank_hatHomologyGrading_piece`: the bigraded dimensions of
  the hat homology are the coefficients of the Poincaré series of `GH~`.
* `TauCeti.OddComponentGridDiagram.two_pow_mul_finrank_hatHomology_eq_of_movesTo`: the factor
  `2 ^ n` in the dimension of the hat homology of an `n × n` grid.

## References

* C. Manolescu, P. Ozsváth and S. Sarkar, *A combinatorial description of knot Floer homology*,
  Ann. of Math. **169** (2009), [arXiv:math/0607691](https://arxiv.org/abs/math/0607691),
  Theorem 1.1 and §2, identifying the hat complex of the Heegaard diagram of a grid diagram with
  the grid complex, with the factor `V^{n-1}` in bidegrees `(0, 0)` and `(-1, -1)`.
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical Surveys
  and Monographs **208**, AMS (2015), §4.6 and Chapter 5, for the fully blocked grid homology and
  its stabilization factor.
-/

public section

open Module

namespace TauCeti

namespace GridDiagram

variable {n : ℕ} [NeZero n] (G : GridDiagram n)

/-- The identification of chains of grid states with chains of generators. -/
local notation "ι" => Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) (gridStateEquivGenerator G)

/-- The hat differential of the Heegaard diagram of a grid diagram, applied to the chain of grid
states `c`, is the fully blocked grid differential of `c`, read as a chain of generators. -/
theorem hatDifferential_domLCongr (c : GridChain (ZMod 2) n) :
    G.heegaardRegionSystem.hatDifferential 1 (ι c) = ι (G.fullyBlockedDifferential c) :=
  LinearMap.congr_fun G.hatDifferential_comp_domLCongr c

/-- **The hat homology of a grid diagram is its fully blocked grid homology.** Under the
identification of grid states with generators, the hat homology of the Heegaard diagram of a grid
diagram, for Euler characteristic `1` on every square, is the fully blocked grid homology
`GH~(G)`. -/
noncomputable def hatHomologyEquivFullyBlockedHomology :
    G.heegaardRegionSystem.hatHomology 1 G.hatDifferential_comp_self_eq_zero ≃ₗ[ZMod 2]
      G.fullyBlockedHomology :=
  ((ι).homologyEquiv
      G.fullyBlockedDifferential_comp_self_eq_zero G.hatDifferential_comp_self_eq_zero
      G.hatDifferential_comp_domLCongr.symm).symm.trans
    G.fullyBlockedHomologyEquivLinearMapHomology.symm

/-- The chain of generators of a fully blocked cycle is a cycle of the hat differential. -/
theorem domLCongr_mem_ker_hatDifferential {c : GridChain (ZMod 2) n}
    (hc : c ∈ G.fullyBlockedCycles) :
    ι c ∈ LinearMap.ker (G.heegaardRegionSystem.hatDifferential 1) := by
  rw [mem_fullyBlockedCycles] at hc
  rw [LinearMap.mem_ker, hatDifferential_domLCongr, hc, map_zero]

/-- The chain of grid states of a cycle of the hat differential is a fully blocked cycle. -/
theorem domLCongr_symm_mem_fullyBlockedCycles
    {z : G.heegaardRegionSystem.Generator →₀ ZMod 2}
    (hz : z ∈ LinearMap.ker (G.heegaardRegionSystem.hatDifferential 1)) :
    (ι).symm z ∈ G.fullyBlockedCycles := by
  rw [LinearMap.mem_ker] at hz
  rw [mem_fullyBlockedCycles]
  apply (ι).injective
  rw [← hatDifferential_domLCongr, LinearEquiv.apply_symm_apply, hz, map_zero]

/-- The identification of the hat homology with `GH~` sends the class of a cycle `z` of the hat
differential to the class of its chain of grid states. -/
@[simp]
theorem hatHomologyEquivFullyBlockedHomology_mk
    (z : LinearMap.ker (G.heegaardRegionSystem.hatDifferential 1)) :
    G.hatHomologyEquivFullyBlockedHomology (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ⟨(ι).symm z, G.domLCongr_symm_mem_fullyBlockedCycles z.property⟩ := by
  apply G.fullyBlockedHomologyEquivLinearMapHomology.injective
  simp only [hatHomologyEquivFullyBlockedHomology, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, fullyBlockedHomologyEquivLinearMapHomology_mk]
  apply ((ι).homologyEquiv
      G.fullyBlockedDifferential_comp_self_eq_zero G.hatDifferential_comp_self_eq_zero
      G.hatDifferential_comp_domLCongr.symm).injective
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.homologyEquiv_mk]
  congr 1
  ext1
  simp only [LinearEquiv.coe_ofEq_apply, LinearEquiv.apply_symm_apply]

/-- The inverse identification sends the class of a fully blocked cycle `z` to the class of its
chain of generators. -/
@[simp]
theorem hatHomologyEquivFullyBlockedHomology_symm_mk (z : G.fullyBlockedCycles) :
    G.hatHomologyEquivFullyBlockedHomology.symm (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨ι z, G.domLCongr_mem_ker_hatDifferential z.property⟩ := by
  rw [LinearEquiv.symm_apply_eq, hatHomologyEquivFullyBlockedHomology_mk]
  congr 1
  ext1
  simp only [LinearEquiv.symm_apply_apply]

/-- The hat homology of the Heegaard diagram of a grid diagram has the dimension of `GH~(G)`. -/
theorem finrank_hatHomology :
    finrank (ZMod 2) (G.heegaardRegionSystem.hatHomology 1 G.hatDifferential_comp_self_eq_zero) =
      finrank (ZMod 2) G.fullyBlockedHomology :=
  G.hatHomologyEquivFullyBlockedHomology.finrank_eq

/-- The Heegaard diagram of an `n × n` grid diagram has `n!` generators, one for each grid
state. -/
theorem card_generator : Fintype.card G.heegaardRegionSystem.Generator = n.factorial := by
  rw [← Fintype.card_congr G.gridStateEquivGenerator, GridState.card]

/-- In grid size at most two the hat homology of the Heegaard diagram of a grid diagram has
dimension `n!`: the hat differential vanishes. -/
theorem finrank_hatHomology_of_le_two (hn : n ≤ 2) :
    finrank (ZMod 2) (G.heegaardRegionSystem.hatHomology 1 G.hatDifferential_comp_self_eq_zero) =
      n.factorial := by
  rw [finrank_hatHomology, G.finrank_fullyBlockedHomology_of_le_two hn]

/-- **The hat homology of a `2 × 2` grid diagram is two-dimensional.** A `2 × 2` grid diagram
presents the unknot, whose hat knot Floer homology has dimension `1`; its Heegaard diagram has two
pairs of basepoints, and the hat homology is `1 · 2¹`-dimensional, the factor `V` of the extra
pair of basepoints. -/
theorem finrank_hatHomology_of_two (G : GridDiagram 2) :
    finrank (ZMod 2) (G.heegaardRegionSystem.hatHomology 1 G.hatDifferential_comp_self_eq_zero) =
      2 := by
  rw [finrank_hatHomology, G.finrank_fullyBlockedHomology_of_two]

end GridDiagram

namespace OddComponentGridDiagram

open GridDiagram

variable {n m : ℕ} [NeZero n] (G : OddComponentGridDiagram n)

local notation "F" => ZMod 2

/-- The identification of chains of grid states with chains of generators. -/
local notation "ι" => Finsupp.domLCongr (M := F) (R := F) (gridStateEquivGenerator G.val)

/-- The **`(O-Maslov, Alexander)` bigrading of the chain group** of the Heegaard diagram of a grid
diagram with an odd number of components: the generator of a grid state `x` lies in bidegree
`G.bidegree x`. -/
noncomputable def hatChainGrading :
    InternalGrading F (G.val.heegaardRegionSystem.Generator →₀ F) (ℤ × ℤ) :=
  InternalGrading.finsupp F fun g => G.bidegree (G.val.gridStateEquivGenerator.symm g)

/-- A chain of generators has bidegree `p` exactly when every generator in its support comes from
a grid state of bidegree `p`. -/
theorem mem_hatChainGrading_piece_iff {p : ℤ × ℤ}
    {c : G.val.heegaardRegionSystem.Generator →₀ F} :
    c ∈ G.hatChainGrading.piece p ↔
      ∀ g, c g ≠ 0 → G.bidegree (G.val.gridStateEquivGenerator.symm g) = p :=
  InternalGrading.mem_finsupp_piece_iff

/-- The chain of generators of a chain of grid states has bidegree `p` exactly when the chain is
homogeneous of bidegree `p` for the grid bigrading. -/
theorem domLCongr_mem_hatChainGrading_piece_iff {p : ℤ × ℤ} {c : GridChain F n} :
    ι c ∈ G.hatChainGrading.piece p ↔
      c ∈ LinearMap.range (G.bigradedChainInclusion F p) := by
  rw [mem_hatChainGrading_piece_iff]
  refine G.val.gridStateEquivGenerator.surjective.forall.trans ?_
  simp only [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply]
  constructor
  · intro h
    refine ⟨G.bigradedChainProjection F p c, Finsupp.ext fun x => ?_⟩
    rw [bigradedChainInclusion_apply]
    split_ifs with hx
    · rw [bigradedChainProjection_apply]
    · exact (not_not.mp (mt (h x) hx)).symm
  · rintro ⟨d, rfl⟩ x hx
    rw [bigradedChainInclusion_apply] at hx
    split_ifs at hx with h
    · exact h
    · exact absurd rfl hx

/-- **The hat differential has bidegree `(-1, 0)`.** For the `(O-Maslov, Alexander)` bigrading of
the chain group, the hat differential of the Heegaard diagram of a grid diagram lowers the
`O`-Maslov grading by one and preserves the Alexander grading. -/
theorem isHomogeneous_hatDifferential :
    (G.val.heegaardRegionSystem.hatDifferential 1).IsHomogeneous G.hatChainGrading.piece
      G.hatChainGrading.piece (-1, 0) := by
  refine LinearMap.isHomogeneous_def.2 fun p c hc => ?_
  rw [mem_hatChainGrading_piece_iff] at hc ⊢
  intro h hh
  rw [HeegaardRegionSystem.hatDifferential_apply] at hh
  -- Some generator `g` of `c` has a nonzero coefficient to `h`, so a fully blocked rectangle
  -- joins their grid states.
  obtain ⟨g, hg, hgh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  have hcoef := right_ne_zero_of_mul hgh
  obtain ⟨x, rfl⟩ := G.val.gridStateEquivGenerator.surjective g
  obtain ⟨y, rfl⟩ := G.val.gridStateEquivGenerator.surjective h
  rw [hatCoefficient_gridStateEquivGenerator] at hcoef
  have hx := hc _ (Finsupp.mem_support_iff.mp hg)
  simp only [Equiv.symm_apply_apply] at hx ⊢
  rw [G.bidegree_eq_sub_of_fullyBlockedRectangleCount_ne_zero hcoef, hx, sub_eq_add_neg,
    Prod.neg_mk, neg_zero]

/-- The **bigrading of the hat homology** of the Heegaard diagram of a grid diagram with an odd
number of components, by the `O`-Maslov and Alexander gradings of grid states: the piece of
bidegree `p` consists of the classes of cycles of bidegree `p`. -/
noncomputable def hatHomologyGrading :
    InternalGrading F
      (G.val.heegaardRegionSystem.hatHomology 1 G.val.hatDifferential_comp_self_eq_zero)
      (ℤ × ℤ) :=
  G.hatChainGrading.homology G.isHomogeneous_hatDifferential
    G.val.hatDifferential_comp_self_eq_zero

/-- A class of the hat homology has bidegree `p` exactly when it is the class of a cycle of
bidegree `p`. -/
theorem mem_hatHomologyGrading_piece_iff {p : ℤ × ℤ}
    {y : G.val.heegaardRegionSystem.hatHomology 1 G.val.hatDifferential_comp_self_eq_zero} :
    y ∈ G.hatHomologyGrading.piece p ↔
      ∃ z : LinearMap.ker (G.val.heegaardRegionSystem.hatDifferential 1),
        (z : G.val.heegaardRegionSystem.Generator →₀ F) ∈ G.hatChainGrading.piece p ∧
          (G.val.heegaardRegionSystem.hatDifferential 1).homologyπ
            G.val.hatDifferential_comp_self_eq_zero z = y :=
  InternalGrading.mem_homology_piece_iff _ _ _

/-- A class of the hat homology has bidegree `p` exactly when its image in `GH~` has bidegree
`p`. -/
theorem hatHomologyEquivFullyBlockedHomology_mem_bigradedFullyBlockedHomologyPiece_iff
    {p : ℤ × ℤ}
    {y : G.val.heegaardRegionSystem.hatHomology 1 G.val.hatDifferential_comp_self_eq_zero} :
    G.val.hatHomologyEquivFullyBlockedHomology y ∈ G.bigradedFullyBlockedHomologyPiece p ↔
      y ∈ G.hatHomologyGrading.piece p := by
  rw [mem_bigradedFullyBlockedHomologyPiece_iff_exists, mem_hatHomologyGrading_piece_iff]
  constructor
  · rintro ⟨z, hz, hzy⟩
    refine ⟨⟨_, G.val.domLCongr_mem_ker_hatDifferential z.property⟩,
      (G.domLCongr_mem_hatChainGrading_piece_iff).2 hz, ?_⟩
    rw [LinearMap.homologyπ_apply, ← hatHomologyEquivFullyBlockedHomology_symm_mk, hzy,
      LinearEquiv.symm_apply_apply]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨_, G.val.domLCongr_symm_mem_fullyBlockedCycles z.property⟩, ?_,
      by rw [LinearMap.homologyπ_apply, hatHomologyEquivFullyBlockedHomology_mk]⟩
    rw [← G.domLCongr_mem_hatChainGrading_piece_iff, LinearEquiv.apply_symm_apply]
    exact hz

/-- **The identification of the hat homology with `GH~` respects the bigradings.** Transported
along `TauCeti.GridDiagram.hatHomologyEquivFullyBlockedHomology`, the `(O-Maslov, Alexander)`
bigrading of the hat homology of the Heegaard diagram of a grid diagram is the bigrading of the
fully blocked grid homology. -/
theorem map_hatHomologyGrading :
    G.hatHomologyGrading.map G.val.hatHomologyEquivFullyBlockedHomology =
      G.bigradedFullyBlockedHomologyGrading :=
  InternalGrading.ext fun p => Submodule.ext fun y => by
    rw [InternalGrading.mem_map_piece_iff, bigradedFullyBlockedHomologyGrading_piece,
      ← hatHomologyEquivFullyBlockedHomology_mem_bigradedFullyBlockedHomologyPiece_iff,
      LinearEquiv.apply_symm_apply]

/-- **The bigraded dimensions of the hat homology of a grid diagram.** The piece of bidegree `p`
of the hat homology of the Heegaard diagram of a grid diagram has the dimension recorded in
bidegree `p` by the Poincaré series of the fully blocked grid homology. -/
theorem finrank_hatHomologyGrading_piece (p : ℤ × ℤ) :
    finrank F (G.hatHomologyGrading.piece p) =
      G.bigradedFullyBlockedHomologyPoincareSeries.coeff p := by
  rw [coeff_bigradedFullyBlockedHomologyPoincareSeries,
    ← bigradedFullyBlockedHomologyGrading_piece, ← map_hatHomologyGrading,
    InternalGrading.map_piece, LinearEquiv.finrank_map_eq]

/-- The dimension of the hat homology of the Heegaard diagram of a grid diagram is the total
dimension of the Poincaré series of `GH~`. -/
theorem finrank_hatHomology_eq_totalDim :
    finrank F (G.val.heegaardRegionSystem.hatHomology 1 G.val.hatDifferential_comp_self_eq_zero) =
      Bigraded.totalDim G.bigradedFullyBlockedHomologyPoincareSeries := by
  rw [totalDim_bigradedFullyBlockedHomologyPoincareSeries, GridDiagram.finrank_hatHomology]

/-- **The basepoint factor of the hat homology of a grid diagram.** If the `n × n` grid diagram
`G` and the `m × m` grid diagram `G'` are related by grid moves, the dimensions of the hat
homologies of their Heegaard diagrams satisfy `2 ^ m dim = 2 ^ n dim'`: after division by the
factor `2 ^ n` of the `n` pairs of basepoints, the dimension is invariant under grid moves. -/
theorem two_pow_mul_finrank_hatHomology_eq_of_movesTo [NeZero m]
    {G' : OddComponentGridDiagram m} (h : MovesTo G.val G'.val) :
    2 ^ m * finrank F
        (G.val.heegaardRegionSystem.hatHomology 1 G.val.hatDifferential_comp_self_eq_zero) =
      2 ^ n * finrank F
        (G'.val.heegaardRegionSystem.hatHomology 1 G'.val.hatDifferential_comp_self_eq_zero) := by
  rw [finrank_hatHomology_eq_totalDim, finrank_hatHomology_eq_totalDim,
    ← Bigraded.totalDim_mul_W_pow, ← Bigraded.totalDim_mul_W_pow,
    bigradedFullyBlockedHomologyPoincareSeries_mul_W_pow_eq_of_movesTo h]

/-- **A grid stabilization doubles the hat homology.** The hat homology of the Heegaard diagram of
a stabilization of a grid diagram has twice the dimension: the factor `V` of the extra pair of
basepoints. -/
theorem finrank_hatHomology_of_isStabilization {G' : OddComponentGridDiagram (n + 1)}
    (h : IsStabilization G.val G'.val) :
    finrank F
        (G'.val.heegaardRegionSystem.hatHomology 1 G'.val.hatDifferential_comp_self_eq_zero) =
      2 * finrank F
        (G.val.heegaardRegionSystem.hatHomology 1 G.val.hatDifferential_comp_self_eq_zero) := by
  rw [finrank_hatHomology_eq_totalDim, finrank_hatHomology_eq_totalDim,
    bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_of_isStabilization h,
    ← pow_one Bigraded.W, Bigraded.totalDim_mul_W_pow, pow_one]

end OddComponentGridDiagram

end TauCeti
