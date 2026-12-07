/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.HatBigrading
public import TauCeti.KnotTheory.Grid.Homology.Series.FullyBlocked
public import TauCeti.KnotTheory.Grid.SmallGrid.SimplyBlocked.Series
public import TauCeti.LowDimTopology.Heegaard.Grid.SimplyBlocked.Basic

/-!
# The bigrading of the simply blocked comparison for the Heegaard diagram of a grid

Let `G` be an `n × n` grid diagram with an odd number of components, in particular a knot, and `H`
its multi-pointed genus-one Heegaard diagram (`TauCeti.GridDiagram.heegaardRegionSystem`). Fix a
column `i`. The full differential of `H` at the simply blocked values
(`TauCeti.GridDiagram.simplyBlockedValues`), which sets the variables of the `X`-markings and of
the `O`-marking of column `i` to `0` and keeps the variable `V_c` of every other `O`-marking, is the
simply blocked grid differential, and its homology is the homology of the one-variable
specialization of `GC⁻`, the simply blocked grid homology `G-hat` for a knot grid
(`TauCeti.LowDimTopology.Heegaard.Grid.SimplyBlocked.Basic`). This file attaches the
`(O-Maslov, Alexander)` bigrading to that identification.

* **The bigrading.** The monomial `V^e · x` over `𝔽₂[V_c | c ≠ i]`, for a grid state `x` read as a
  generator, has bidegree `(M_O(x) - 2|e|, A(x) - |e|)`
  (`TauCeti.OddComponentGridDiagram.simplyBlockedChainGrading`). The full differential at the
  simply blocked values has bidegree `(-1, 0)`, so its homology is bigraded
  (`TauCeti.OddComponentGridDiagram.simplyBlockedHomologyGrading`), and each surviving variable
  acts in bidegree `(-2, -1)` on chains and on homology classes.
* **The comparison.** The identification of the homology with `G-hat` respects the bigradings
  (`TauCeti.OddComponentGridDiagram.map_simplyBlockedHomologyGrading`), so each bigraded piece has
  the dimension of the corresponding piece of `G-hat`.
* **Knot grids.** For a knot grid the bigraded dimensions are the coefficients of the bigraded
  Poincaré series of `G-hat`, so they are invariant under grid moves, whatever the blocked columns.
  The hat homology of `H`, which also sets the remaining variables to `0`, has in bidegree `p` the
  binomial sum `∑ₖ (n - 1).choose k · dim_(p + (k, k))` of these dimensions: the bigraded
  dimensions of the homology at the simply blocked values tensored with `V ^ (n - 1)`, for the
  two-dimensional `V` with generators in bidegrees `(0, 0)` and `(-1, -1)`. For a grid diagram of
  the unknot the homology at the simply blocked values is one-dimensional, in bidegree `(0, 0)`.

As for the ungraded comparison, the statements are combinatorial: the differentials count index-one
domains. That each empty rectangle carries exactly one holomorphic disk is analytic and is not
formalized here.

## Main definitions

* `TauCeti.OddComponentGridDiagram.simplyBlockedChainGrading`: the `(O-Maslov, Alexander)`
  bigrading of the chain module over `𝔽₂[V_c | c ≠ i]`.
* `TauCeti.OddComponentGridDiagram.simplyBlockedHomologyGrading`: the induced bigrading of the
  homology at the simply blocked values.

## Main results

* `TauCeti.OddComponentGridDiagram.isHomogeneous_aevalFullDifferential_simplyBlockedChainGrading`:
  the full differential at the simply blocked values has bidegree `(-1, 0)`.
* `TauCeti.OddComponentGridDiagram.map_simplyBlockedHomologyGrading`: the identification with
  `G-hat` respects the bigradings.
* `TauCeti.GridDiagram.IsKnot.finrank_simplyBlockedHomologyGrading_piece_eq_coeff` and
  `IsKnot.finrank_simplyBlockedHomologyGrading_piece_eq_of_movesTo`: for knot grids the bigraded
  dimensions are those of `G-hat`, and they are grid-move invariants.
* `TauCeti.GridDiagram.IsKnot.finrank_hatHomologyGrading_piece_eq_sum`: the bigraded dimension
  count of the factor `V ^ (n - 1)` between the hat homology and the homology at the simply blocked
  values.
* `IsKnot.finrank_simplyBlockedHomologyGrading_piece_of_toGridLink_eq_unknot`, with its two cases
  `IsKnot.finrank_simplyBlockedHomologyGrading_piece_zero_of_toGridLink_eq_unknot` and
  `IsKnot.finrank_simplyBlockedHomologyGrading_piece_eq_zero_of_toGridLink_eq_unknot`: for the
  unknot the homology is one copy of `𝔽₂` in bidegree `(0, 0)`.

## References

* C. Manolescu, P. Ozsváth and S. Sarkar, *A combinatorial description of knot Floer homology*,
  Ann. of Math. **169** (2009), [arXiv:math/0607691](https://arxiv.org/abs/math/0607691),
  Theorem 1.1 and §2, identifying the complexes of the multi-pointed Heegaard diagram of a grid
  diagram with the grid complexes, with their Maslov and Alexander gradings and the factor
  `V^{n-1}` in bidegrees `(0, 0)` and `(-1, -1)`.
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical Surveys
  and Monographs **208**, AMS (2015), §4.6, for the bigraded simply blocked grid complex and the
  relation `GH~ ≅ G-hat ⊗ W^{n-1}`.
-/

public section

open MvPolynomial Module

namespace TauCeti

namespace OddComponentGridDiagram

open GridDiagram

variable {n : ℕ} [NeZero n] (G : OddComponentGridDiagram n) (i : Fin n)

local notation "𝔽" => ZMod 2

/-- The coefficient ring `𝔽₂[V_c | c ≠ i]` at the simply blocked values. -/
local notation "A" => MvPolynomial {c : Fin n // c ≠ i} (ZMod 2)

/-- The identification of chains of grid states with chains of generators, over
`𝔽₂[V_c | c ≠ i]`. -/
local notation "ι" => Finsupp.domLCongr (M := A) (R := A) (gridStateEquivGenerator G.val)

/-! ### The bigrading of the chain module -/

/-- The **`(O-Maslov, Alexander)` bigrading of the chain module at the simply blocked values** of
the Heegaard diagram of a grid diagram with an odd number of components, over
`𝔽₂[V_c | c ≠ i]`: the monomial `V^e · x` at the generator of a grid state `x` lies in bidegree
`(M_O(x) - 2|e|, A(x) - |e|)`, its bidegree in the simply blocked grid complex. The variables move
the bidegree, so the pieces are vector spaces over `𝔽₂` and not modules over the polynomial
ring. -/
noncomputable def simplyBlockedChainGrading :
    InternalGrading 𝔽 (G.val.heegaardRegionSystem.Generator →₀ A) (ℤ × ℤ) :=
  (InternalGrading.mk (G.bigradedChainHatPiece 𝔽 i) (G.isInternal_bigradedChainHatPiece 𝔽 i)).map
    ((ι).restrictScalars 𝔽)

/-- A chain of generators has bidegree `p` exactly when every monomial `V^e · x` occurring in it
has bidegree `p`. -/
@[simp]
theorem mem_simplyBlockedChainGrading_piece_iff {p : ℤ × ℤ}
    {c : G.val.heegaardRegionSystem.Generator →₀ A} :
    c ∈ (G.simplyBlockedChainGrading i).piece p ↔
      ∀ x : GridState n, ∀ e ∈ (c (G.val.gridStateEquivGenerator x)).support,
        G.bidegree x - (2 * (e.degree : ℤ), (e.degree : ℤ)) = p := by
  rw [simplyBlockedChainGrading, InternalGrading.mem_map_piece_iff]
  simp only [mem_bigradedChainHatPiece, LinearEquiv.restrictScalars_symm_apply,
    Finsupp.domLCongr_symm, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, Equiv.symm_symm]

/-- The chain of generators of a chain of grid states has bidegree `p` exactly when the chain of
grid states has bidegree `p` in the simply blocked grid complex. -/
theorem domLCongr_mem_simplyBlockedChainGrading_piece_iff {p : ℤ × ℤ}
    {c : GridChainHat 𝔽 n i} :
    ι c ∈ (G.simplyBlockedChainGrading i).piece p ↔ c ∈ G.bigradedChainHatPiece 𝔽 i p :=
  InternalGrading.apply_mem_map_piece_iff _ ((ι).restrictScalars 𝔽) p c

/-- **The full differential at the simply blocked values has bidegree `(-1, 0)`.** For the
`(O-Maslov, Alexander)` bigrading of the chain module, the full differential of the Heegaard
diagram of a grid diagram at the simply blocked values lowers the `O`-Maslov grading by one and
preserves the Alexander grading. -/
theorem isHomogeneous_aevalFullDifferential_simplyBlockedChainGrading :
    (G.val.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i)).IsHomogeneous
      (G.simplyBlockedChainGrading i).piece (G.simplyBlockedChainGrading i).piece (-(1, 0)) := by
  refine LinearMap.isHomogeneous_def.2 fun p c hc => ?_
  obtain ⟨c, rfl⟩ := (ι).surjective c
  rw [domLCongr_mem_simplyBlockedChainGrading_piece_iff] at hc
  rw [G.val.aevalFullDifferential_simplyBlockedValues_domLCongr,
    domLCongr_mem_simplyBlockedChainGrading_piece_iff, ← sub_eq_add_neg]
  exact G.simplyBlockedDifferential_mem_bigradedChainHatPiece hc

/-- **The surviving variables have bidegree `(-2, -1)`** on the chain module at the simply blocked
values: multiplying a chain of bidegree `p` by the variable `V_j` of an `O`-marking other than that
of column `i` lowers its `O`-Maslov grading by two and its Alexander grading by one. -/
theorem X_smul_mem_simplyBlockedChainGrading_piece (j : {c : Fin n // c ≠ i}) {p : ℤ × ℤ}
    {c : G.val.heegaardRegionSystem.Generator →₀ A}
    (hc : c ∈ (G.simplyBlockedChainGrading i).piece p) :
    (X j : A) • c ∈ (G.simplyBlockedChainGrading i).piece (p - (2, 1)) := by
  obtain ⟨c, rfl⟩ := (ι).surjective c
  rw [domLCongr_mem_simplyBlockedChainGrading_piece_iff] at hc
  rw [← map_smul, domLCongr_mem_simplyBlockedChainGrading_piece_iff]
  exact G.X_smul_mem_bigradedChainHatPiece j hc

/-! ### The bigrading of the homology -/

/-- The **bigrading of the homology at the simply blocked values** of the Heegaard diagram of a
grid diagram with an odd number of components: the piece of bidegree `p` consists of the classes
of cycles of bidegree `p`. -/
noncomputable def simplyBlockedHomologyGrading :
    InternalGrading 𝔽
      ((G.val.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i)).homology
        (G.val.aevalFullDifferential_simplyBlockedValues_comp_self_eq_zero i)) (ℤ × ℤ) :=
  (G.simplyBlockedChainGrading i).homology
    (G.isHomogeneous_aevalFullDifferential_simplyBlockedChainGrading i)
    (G.val.aevalFullDifferential_simplyBlockedValues_comp_self_eq_zero i)

/-- A homology class at the simply blocked values has bidegree `p` exactly when it is the class
of a cycle of bidegree `p`. -/
theorem mem_simplyBlockedHomologyGrading_piece_iff {p : ℤ × ℤ}
    {y : (G.val.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i)).homology
      (G.val.aevalFullDifferential_simplyBlockedValues_comp_self_eq_zero i)} :
    y ∈ (G.simplyBlockedHomologyGrading i).piece p ↔
      ∃ z : LinearMap.ker
          (G.val.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i)),
        (z : G.val.heegaardRegionSystem.Generator →₀ A) ∈
            (G.simplyBlockedChainGrading i).piece p ∧
          (G.val.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i)).homologyπ
            (G.val.aevalFullDifferential_simplyBlockedValues_comp_self_eq_zero i) z = y :=
  InternalGrading.mem_homology_piece_iff _ _ _

/-- **The surviving variables act on the homology at the simply blocked values in bidegree
`(-2, -1)`.** -/
theorem X_smul_mem_simplyBlockedHomologyGrading_piece (j : {c : Fin n // c ≠ i}) {p : ℤ × ℤ}
    {y : (G.val.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i)).homology
      (G.val.aevalFullDifferential_simplyBlockedValues_comp_self_eq_zero i)}
    (hy : y ∈ (G.simplyBlockedHomologyGrading i).piece p) :
    (X j : A) • y ∈ (G.simplyBlockedHomologyGrading i).piece (p - (2, 1)) := by
  rw [sub_eq_add_neg]
  refine (G.simplyBlockedChainGrading i).smul_mem_homology_piece
    (G.isHomogeneous_aevalFullDifferential_simplyBlockedChainGrading i)
    (G.val.aevalFullDifferential_simplyBlockedValues_comp_self_eq_zero i) (fun q c hc => ?_) hy
  rw [← sub_eq_add_neg]
  exact G.X_smul_mem_simplyBlockedChainGrading_piece i j hc

/-! ### The comparison with `G-hat` -/

/-- A homology class at the simply blocked values has bidegree `p` exactly when its image in the
homology of the one-variable specialization of `GC⁻` has bidegree `p`. -/
theorem simplyBlockedValuesHomologyEquiv_mem_bigradedHatHomologyPiece_iff {p : ℤ × ℤ}
    {y : (G.val.heegaardRegionSystem.aevalFullDifferential 1 (simplyBlockedValues i)).homology
      (G.val.aevalFullDifferential_simplyBlockedValues_comp_self_eq_zero i)} :
    G.val.simplyBlockedValuesHomologyEquiv i y ∈ G.bigradedHatHomologyPiece 𝔽 i p ↔
      y ∈ (G.simplyBlockedHomologyGrading i).piece p := by
  rw [mem_bigradedHatHomologyPiece_iff, mem_simplyBlockedHomologyGrading_piece_iff]
  constructor
  · rintro ⟨z, hz, hzy⟩
    refine ⟨⟨ι (G.val.simplyBlockedChainEquiv 𝔽 i z), LinearMap.map_mem_ker_of_comp_eq _
        (G.val.aevalFullDifferential_simplyBlockedValues_comp_domLCongr i).symm
        ((G.val.mem_ker_simplyBlockedComplex_d_iff 𝔽 i z).1 z.property)⟩,
      (G.domLCongr_mem_simplyBlockedChainGrading_piece_iff i).2 hz, ?_⟩
    apply (G.val.simplyBlockedValuesHomologyEquiv i).injective
    rw [LinearMap.homologyπ_apply, simplyBlockedValuesHomologyEquiv_mk, ← hzy]
    congr 1
    exact Subtype.ext (by simp only [LinearEquiv.symm_apply_apply])
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨_, G.val.simplyBlockedChainEquiv_symm_domLCongr_symm_mem_ker i z.property⟩, ?_,
      by rw [LinearMap.homologyπ_apply, simplyBlockedValuesHomologyEquiv_mk]⟩
    rw [LinearEquiv.apply_symm_apply, ← G.domLCongr_mem_simplyBlockedChainGrading_piece_iff,
      LinearEquiv.apply_symm_apply]
    exact hz

/-- **The identification of the homology at the simply blocked values with `G-hat` respects the
bigradings.** Transported along `TauCeti.GridDiagram.simplyBlockedValuesHomologyEquiv`, the
`(O-Maslov, Alexander)` bigrading of the homology at the simply blocked values of the Heegaard
diagram of a grid diagram is the bigrading of the homology of the one-variable specialization of
`GC⁻`, which is `G-hat` for a knot grid. -/
theorem map_simplyBlockedHomologyGrading :
    (G.simplyBlockedHomologyGrading i).map (G.val.simplyBlockedValuesHomologyEquiv i) =
      G.bigradedHatHomologyGrading 𝔽 i :=
  InternalGrading.ext fun p => Submodule.ext fun y => by
    rw [InternalGrading.mem_map_piece_iff, bigradedHatHomologyGrading_piece,
      ← simplyBlockedValuesHomologyEquiv_mem_bigradedHatHomologyPiece_iff,
      LinearEquiv.apply_symm_apply]

/-- **The bigraded dimensions of the homology at the simply blocked values.** The piece of
bidegree `p` of the homology at the simply blocked values of the Heegaard diagram of a grid diagram
has the dimension of the piece of bidegree `p` of the homology of the one-variable specialization of
`GC⁻`. -/
theorem finrank_simplyBlockedHomologyGrading_piece (p : ℤ × ℤ) :
    finrank 𝔽 ((G.simplyBlockedHomologyGrading i).piece p) =
      finrank 𝔽 (G.bigradedHatHomologyPiece 𝔽 i p) := by
  rw [← bigradedHatHomologyGrading_piece, ← map_simplyBlockedHomologyGrading,
    InternalGrading.map_piece, LinearEquiv.finrank_map_eq]

end OddComponentGridDiagram

namespace GridDiagram.IsKnot

variable {n m : ℕ} [NeZero n] [NeZero m] {G : GridDiagram n} {G' : GridDiagram m}

/-- **The bigraded homology at the simply blocked values of a knot grid is `G-hat`.** For a knot
grid diagram, the piece of bidegree `p` of the homology at the simply blocked values of its
Heegaard diagram has the dimension recorded in bidegree `p` by the Poincaré series of the simply
blocked grid homology `G-hat`. -/
theorem finrank_simplyBlockedHomologyGrading_piece_eq_coeff (hG : G.IsKnot) (i : Fin n)
    (p : ℤ × ℤ) :
    finrank (ZMod 2) ((hG.toOddComponentGridDiagram.simplyBlockedHomologyGrading i).piece p) =
      (hG.bigradedSimplyBlockedHomologyPoincareSeries (ZMod 2) i).coeff p := by
  rw [OddComponentGridDiagram.finrank_simplyBlockedHomologyGrading_piece,
    coeff_bigradedSimplyBlockedHomologyPoincareSeries]

/-- **The bigraded homology at the simply blocked values of a knot grid is a knot invariant.** If
two knot grid diagrams are related by grid moves, the homologies at the simply blocked values of
their Heegaard diagrams have the same dimension in every `(O-Maslov, Alexander)` bidegree, for any
choice of the blocked columns `i` and `i'`. -/
theorem finrank_simplyBlockedHomologyGrading_piece_eq_of_movesTo (hG : G.IsKnot)
    (h : G.MovesTo G') (i : Fin n) (i' : Fin m) (p : ℤ × ℤ) :
    finrank (ZMod 2) ((hG.toOddComponentGridDiagram.simplyBlockedHomologyGrading i).piece p) =
      finrank (ZMod 2)
        (((h.isKnot_iff.2 hG).toOddComponentGridDiagram.simplyBlockedHomologyGrading i').piece
          p) := by
  rw [finrank_simplyBlockedHomologyGrading_piece_eq_coeff,
    finrank_simplyBlockedHomologyGrading_piece_eq_coeff,
    bigradedSimplyBlockedHomologyPoincareSeries_eq_of_movesTo hG i i' (ZMod 2) h]

/-- **The bigraded dimensions of the hat homology of a knot grid.** For a knot grid
diagram of size `n` and any blocked column `i`, the piece of bidegree `p` of the hat homology of
its Heegaard diagram has the dimension `∑ₖ (n - 1).choose k · dim_(p + (k, k))`, where
`dim_q` is the dimension of the piece of bidegree `q` of the homology at the simply blocked
values. This is the dimension count of the homology at the simply blocked values tensored with
`V ^ (n - 1)`, for the two-dimensional `V` with generators in bidegrees `(0, 0)` and `(-1, -1)`; no
such isomorphism is constructed here. -/
theorem finrank_hatHomologyGrading_piece_eq_sum (hG : G.IsKnot) (i : Fin n) (p : ℤ × ℤ) :
    finrank (ZMod 2) (hG.toOddComponentGridDiagram.hatHomologyGrading.piece p) =
      ∑ k ∈ Finset.range n, (n - 1).choose k * finrank (ZMod 2)
        ((hG.toOddComponentGridDiagram.simplyBlockedHomologyGrading i).piece
          (p + ((k : ℤ), (k : ℤ)))) := by
  rw [OddComponentGridDiagram.finrank_hatHomologyGrading_piece,
    hG.bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow i, Bigraded.coeff_mul_W_pow,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (NeZero.ne n))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [finrank_simplyBlockedHomologyGrading_piece_eq_coeff]

/-- **The bigraded homology at the simply blocked values of the unknot.** For a grid diagram of
the unknot and any blocked column, the piece of bidegree `p` of the homology at the simply blocked
values of its Heegaard diagram has dimension `1` if `p = (0, 0)` and `0` otherwise. -/
theorem finrank_simplyBlockedHomologyGrading_piece_of_toGridLink_eq_unknot (hG : G.IsKnot)
    (h : G.toGridLink = GridLink.unknot) (i : Fin n) (p : ℤ × ℤ) :
    finrank (ZMod 2) ((hG.toOddComponentGridDiagram.simplyBlockedHomologyGrading i).piece p) =
      if p = 0 then 1 else 0 := by
  rw [finrank_simplyBlockedHomologyGrading_piece_eq_of_movesTo hG
      (movesTo_twoByTwo_of_toGridLink_eq_unknot h) i 0,
    finrank_simplyBlockedHomologyGrading_piece_eq_coeff,
    bigradedSimplyBlockedHomologyPoincareSeries_twoByTwo, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- **The homology at the simply blocked values of the unknot is one-dimensional in bidegree
`(0, 0)`.** For a grid diagram of the unknot and any blocked column, the homology at the simply
blocked values of its Heegaard diagram is one-dimensional in bidegree `(0, 0)`, matching the hat
knot Floer homology of the unknot. -/
theorem finrank_simplyBlockedHomologyGrading_piece_zero_of_toGridLink_eq_unknot (hG : G.IsKnot)
    (h : G.toGridLink = GridLink.unknot) (i : Fin n) :
    finrank (ZMod 2) ((hG.toOddComponentGridDiagram.simplyBlockedHomologyGrading i).piece 0) =
      1 := by
  simp [finrank_simplyBlockedHomologyGrading_piece_of_toGridLink_eq_unknot hG h]

/-- For a grid diagram of the unknot and any blocked column, the homology at the simply blocked
values of its Heegaard diagram vanishes outside bidegree `(0, 0)`. -/
theorem finrank_simplyBlockedHomologyGrading_piece_eq_zero_of_toGridLink_eq_unknot
    (hG : G.IsKnot) (h : G.toGridLink = GridLink.unknot) (i : Fin n) {p : ℤ × ℤ} (hp : p ≠ 0) :
    finrank (ZMod 2) ((hG.toOddComponentGridDiagram.simplyBlockedHomologyGrading i).piece p) =
      0 := by
  simp [finrank_simplyBlockedHomologyGrading_piece_of_toGridLink_eq_unknot hG h, hp]

end GridDiagram.IsKnot

end TauCeti
