/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FrameGram
import TauCeti.LinearAlgebra.Matrix.RowPad
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.UnipotentStabilizer

/-!
# Floor groups and the Bessel subgroup of the split unitary group

Let `R` be a commutative ring with involution and `G_T` the unitary group of the split form
`TauCeti.splitGram ϱ T` on the basis `e₀, …, e_{ϱ-1}, x_i (i ∈ κ), z, e*₀, …, e*_{ϱ-1}`, whose
vectors carry a level and a floor (`TauCeti.splitLevel`, `TauCeti.besselFloor`). This file
defines the subgroups of `G_T` along which the hyperbolic pairs are removed one floor at a time,
and proves the first properties of these groups that a Bruhat decomposition of `G_T` relative to
the unipotent Bessel group `U = TauCeti.besselU ϱ T` rests on (the Weyl elements are in
`TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.SplitWeyl`):

* the tower of floor groups: the fixers `H_l` of the floors below `l` decrease, the groups
  `𝒩_{<l}` (`TauCeti.unipotentBelow`) increase to `U`, and the groups `Q_l`
  (`TauCeti.partialUnitriangularSubgroup`) decrease to `U` and contain `U` and `H_l`;
* the leading principal minors `δ_j` of the frame Gram matrix (`Matrix.frameMinor`) are invariant
  under `γ ↦ s⁻¹ γ s'` for `s, s' ∈ Q_l` and `j ≤ l`, hence constant on the double cosets `U γ U`;
* the Bessel subgroup `S = Q_{ϱ+1}` (`TauCeti.besselS`) normalises `U` and `U⁰`;
* the sum `σ` of the entries just above the diagonal of the frame block
  (`TauCeti.besselSimpleRootSum`) is additive on `S` and vanishes on `H = H_{ϱ+1}`
  (`TauCeti.besselH`), and `σ(u) + star σ(u⁻¹)` is the trace of `C u` for a fixed matrix `C`
  (`TauCeti.besselTraceMatrix`).

## Main definitions

* `TauCeti.unipotentBelow ϱ T l`: the group `𝒩_{<l}` of isometries that are block unitriangular
  when the basis vectors of floor below `l` keep their level and the others get level `ϱ`.
* `TauCeti.floorUnipotent ϱ T l`: the group `𝒩_l = H_l ∩ 𝒩_{<l+1}`.
* `TauCeti.partialUnitriangularSubgroup ϱ T l`: the group `Q_l`; for `l ≤ ϱ + 1` it consists of the
  isometries `g` with `g f_b - f_b ∈ ⟨e_c : c < b⟩` for the frame vectors `f_b`, `b < l`
  (`TauCeti.mem_partialUnitriangularSubgroup_iff_frame`), and for `l ≥ ϱ + 2` it is `U`.
* `TauCeti.besselS ϱ T`, `TauCeti.besselH ϱ T`: the Bessel subgroup `S = Q_{ϱ+1}` and the group
  `H = H_{ϱ+1}` of isometries fixing every `e_a`, `e*_a` and `z`.
* `TauCeti.besselSimpleRootSum γ`: the sum `σ(γ)` of the entries `γ_{f_a, f_{a+1}}`.
* `TauCeti.besselTraceMatrix ϱ T`: the matrix `C` with `tr(C u) = σ(u) + star σ(u⁻¹)`.
* `Matrix.frameMinor T γ j`: the leading principal minor `δ_j(γ)` of the frame Gram matrix.

## Main results

* `TauCeti.floorFixingSubgroup_antitone`, `TauCeti.unipotentBelow_monotone`,
  `TauCeti.partialUnitriangularSubgroup_antitone` and the extreme cases
  `TauCeti.floorFixingSubgroup_zero`, `TauCeti.floorFixingSubgroup_eq_bot`,
  `TauCeti.unipotentBelow_eq_besselU`, `TauCeti.partialUnitriangularSubgroup_zero`,
  `TauCeti.partialUnitriangularSubgroup_eq_besselU`.
* `TauCeti.besselU_le_partialUnitriangularSubgroup`,
  `TauCeti.floorFixingSubgroup_le_partialUnitriangularSubgroup`: `U ⊆ Q_l` and `H_l ⊆ Q_l`;
  `TauCeti.unipotentBelow_le_besselU`, `TauCeti.unipotentBelow_le_partialUnitriangularSubgroup`:
  `𝒩_{<l} ⊆ U ⊆ Q_{l'}`.
* `TauCeti.disjoint_floorFixingSubgroup_unipotentBelow`: `H_l ∩ 𝒩_{<l}` is trivial;
  `TauCeti.prod_ofFn_mem_unipotentBelow`: a product `x₀ ⋯ x_{j-1}` with `x_l ∈ 𝒩_l` lies in
  `𝒩_{<j}`; `TauCeti.mem_floorFixingSubgroup_succ`: an element of `Q_{l+1} ∩ H_l` that fixes `e*_l`
  lies in `H_{l+1}`; `TauCeti.mem_partialUnitriangularSubgroup_succ_of_mem_floorFixingSubgroup`: an
  element of `H_a` that fixes `e_a` lies in `Q_{a+1}`;
  `TauCeti.mem_floorFixingSubgroup_succ_of_apply_z`: an element of `H_ϱ` that fixes `z` lies in
  `H_{ϱ+1}`; `TauCeti.inv_mul_mem_floorFixingSubgroup_succ_of_mulVec_z`: if `s, g ∈ H_ϱ` agree
  on `z`, then `g⁻¹ s ∈ H_{ϱ+1}`; `TauCeti.eq_one_of_mem_besselU_of_forall_apply_eStar`: an
  element of `U` fixing every `e*_b` is `1`.
* `TauCeti.apply_inl_of_mem_partialUnitriangularSubgroup_succ`,
  `TauCeti.apply_inl_of_mem_floorUnipotent`: an element of `Q_{a+1} ∩ H_a`, in particular of `𝒩_a`,
  fixes `e_a`.
* `TauCeti.frameGram_mul_left_castSucc_castSucc`,
  `TauCeti.frameGram_mul_right_castSucc_castSucc`: multiplying `y` on either side by an element of
  `Q_{a+1} ∩ H_a` keeps the diagonal entry `h(f_a, y f_a)`.
* `TauCeti.det_eq_det_toBlock_of_mem_floorFixingSubgroup`: for `s ∈ H_b`, `det s` is the
  determinant of its block on the indices of floor at least `b`.
* `TauCeti.mul_inv_mem_partialUnitriangularSubgroup_succ_of_frameOrbitPoint_eq`: if `σ, τ ∈ H_b`
  have the same orbit point `σ⁻¹ f_b = τ⁻¹ f_b`, then `σ τ⁻¹ ∈ Q_{b+1}`.
* `TauCeti.blockUnitriangular_submatrix_besselFrame_of_mem_besselS`: the frame block
  `s (f_a, f_b)` of `s ∈ S` is upper unitriangular, so it has determinant `1`.
* `TauCeti.transpose_submatrix_mul_sub_mem_span_of_mem_besselS`: for `s ∈ S` and any matrix `A`,
  `A s f_b - A f_b` is a combination of the `A f_c` with `c < b`.
* `Matrix.frameMinor_map`: leading principal minors commute with applying a ring homomorphism.
  In particular, integral frame minors can be computed after reduction to a residue ring.
* `TauCeti.frameMinor_inv_mul_mul`: `δ_j(s⁻¹ γ s') = δ_j(γ)` for `s, s' ∈ Q_l` and `j ≤ l`;
  `TauCeti.frameMinor_inv_mul_mul_of_mem_besselU` is the case of `U`.
* `TauCeti.frameMinor_eq_zero_of_mulVec_eq_zero`: a nonzero vector killed by the frame Gram matrix
  whose coefficients vanish from `j` on forces `δ_j(γ) = 0`.
* `TauCeti.frameMinor_eq_star_of_splitGram_mul_eq`: for a hermitian middle block, if
  `J γ' = γᴴ J`, the leading minors of `γ'` are the conjugates of those of `γ`.
* `TauCeti.apply_eStar_eStar_of_mem_partialUnitriangularSubgroup`: for `s ∈ Q_l` and `b ≤ a` with
  `b < l`, the entry `(e*_b, e*_a)` of `s` is that of `1`.
* `TauCeti.mem_normalizer_besselU_of_mem_blockTriangularGroup`: an isometry with block upper
  triangular matrix normalises `U`.
* `TauCeti.besselS_le_normalizer_besselU`: `S` normalises `U`, so
  `TauCeti.conj_mem_besselU_of_mem_besselS`: `s u s⁻¹ ∈ U` for `s ∈ S` and `u ∈ U`;
  `TauCeti.conj_mem_besselU0_of_mem_besselS`, `TauCeti.besselS_le_normalizer_besselU0`: `S`
  normalises `U⁰`.
* `TauCeti.apply_eStar_col_of_mem_partialUnitriangularSubgroup_of_mem_floorFixingSubgroup`: the
  column `e*_a` of an element of `Q_{a+1} ∩ H_a` is that of `1` on the floors at most `a`, except
  at `e_a`, so that
  `TauCeti.mulVec_single_eStar_mem_of_mem_partialUnitriangularSubgroup_of_mem_floorFixingSubgroup`:
  the image of `e*_a` vanishes on the floors below `a`, is isotropic and pairs with `e_a` to `1`;
  `TauCeti.smul_mulVec_single_inl_mem_of_mem_floorFixingSubgroup`: the same holds for
  `x⁻¹ s e_a` when `s ∈ H_a` has the unit pivot `x = s_{e*_a, e_a}`;
  `TauCeti.inv_mul_mem_floorFixingSubgroup_succ`: if `s ∈ Q_{a+1} ∩ H_a` and `ν ∈ 𝒩_a`
  send `e*_a` to the same vector, then `ν⁻¹ s ∈ H_{a+1}`.
* `TauCeti.besselSimpleRootSum_mul`, `TauCeti.besselSimpleRootSum_pow`,
  `TauCeti.besselSimpleRootSum_inv`, `TauCeti.besselSimpleRootSum_eq_zero_of_mem_besselH`,
  `TauCeti.besselSimpleRootSum_mul_of_mem_frameFixingSubgroup`: `σ` is additive on `S`, vanishes on
  `H`, and is invariant under right multiplication by frame-fixing isometries.
* `TauCeti.trace_besselTraceMatrix_mul`: `tr(C u) = σ(u) + star σ(u⁻¹)` for every `u ∈ G_T`, and
  `TauCeti.trace_besselTraceMatrix_mul_of_mem_besselS`: `tr(C s) = σ(s) - star σ(s)` on `S`.
* `TauCeti.mem_partialUnitriangularSubgroup_of_coe_eq_map`,
  `TauCeti.besselSimpleRootSum_eq_of_coe_eq_map`: `Q_l` (in particular `S`) and `σ` are compatible
  with entrywise ring maps.
* `Matrix.frameMinor_eq_zero_of_apply_inr_besselFrame`: if `γ f_a` vanishes at the rows `.inr i`,
  then `δ_j(γ) = 0` for `j > a`; `Matrix.frameMinor_eq_zero_of_apply_besselFrame_zero`: if `γ`
  maps `e_0` into its own line, then `δ_j(γ) = 0` for `j > 0`.
* `TauCeti.frameEquiv_diagonal_mem_partialUnitriangularSubgroup_iff`: a diagonal change of frame
  between two split forms carries `Q_l` of one onto `Q_l` of the other.

## References

`Matrix.frameMinor_map` is adapted from `New.Filling.leadingMinor_frameGram_map` in
`src/New/Spanning/MainTerm/EnergyEstimate.lean` of leanprover-community/riemann-hypothesis
at `bc0e48a9c6`, from lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC).

The definitions of `𝒩_{<l}`, `𝒩_l`, `Q_l` and `σ`, and the plan of the proofs,
follow the Lean project grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), file `src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean` (declarations
`New.Shape.Form.unipotentBelow`, `New.Floors.FloorGroups.floorUnipotent`,
`New.Shape.Form.partialUnitriangularGroup`,
`New.Floors.FloorGroups.leadingMinor_frameGram_partialUnitriangularGroup_mul`,
`New.simpleRootSum`, `New.simpleRootSum_mul`, `New.besselS_le_normalizer_besselU`,
`New.Floors.FloorGroups.unipotentBelow_le_besselU`,
`New.Floors.FloorGroups.unipotentBelow_le_partialUnitriangularGroup`,
`New.Floors.FloorGroups.eq_one_of_mem_floorGroup_inf`), and file
`src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean` (declarations
`New.Floors.FloorGroups.prod_ofFn_mem_unipotentBelow`,
`New.Floors.FloorGroups.inv_mul_mem_floorGroup_succ`,
`New.Floors.FloorGroups.besselS_le_normalizer_besselU0`). The triviality of an element of `U`
fixing every `e*_b` follows the file `src/Lib/DiscreteSeries/Bruhat/BigCell.lean`, where it is
used. The matrix `C` and its trace formula follow the file
`src/Lib/DiscreteSeries/Bessel/SchurBound.lean` (declarations `New.Filling.besselCharMatrix` and
`New.Filling.trace_besselCharMatrix_mul`).
The compatibility with ring maps follows `New.Filling.ratToFin_mem_besselU_iff` and
`New.Filling.simpleRootSum_ratToAdelic` in the file
`grh/src/New/Spanning/Unfolding/BesselLevelStructure.lean` of grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, generalised to `Q_l` and arbitrary ring maps.
`TauCeti.mem_partialUnitriangularSubgroup_of_coe_eq_map` and
`TauCeti.besselSimpleRootSum_eq_of_coe_eq_map` are adapted from
[Tau Ceti PR #51784](https://github.com/TauCetiProject/TauCeti/pull/51784) by sqrt-of-2.
That an element of `𝒩_a` fixes `e_a` is adapted from `New.Floors.apply_of_mem_floorUnipotent` in
`src/New/Spanning/Frames/RealPlaceGauge.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from grh-lean). The invariance of `h(f_a, y f_a)` under `Q_{a+1} ∩ H_a` is adapted
from `New.Floors.frameGram_diag_mul` in `src/New/Spanning/Frames/Densities.lean` of the same
repository and commit.
`Matrix.frameMinor_eq_zero_of_apply_besselFrame_zero` is adapted from
`New.leadingMinor_frameGram_eq_zero` in `src/New/Spanning/Unfolding/SquareExpansion.lean` of the
same repository and commit.
For the Bruhat decomposition and the Bessel data of a pair of unitary groups compare
* V. Platonov and A. Rapinchuk, *Algebraic groups and number theory* (1994), §7.1;
* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012).
-/

public section

open Matrix

namespace TauCeti

/-! ### The floor groups -/

section Subgroups

variable {R : Type*} [CommRing R] [StarRing R] (ϱ : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
  (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R)

/-- The group `𝒩_{<l}`: the isometries that are block upper unitriangular when the basis vectors
of floor below `l` keep their level and all other basis vectors get the middle level `ϱ`. -/
def unipotentBelow (l : ℕ) : Subgroup (unitaryGroupOf (splitGram ϱ T)) :=
  (unitriangularSubgroup (fun i : BesselIndex ϱ κ ↦ if besselFloor i < l then splitLevel i else ϱ)
    R).subgroupOf _

/-- The group `𝒩_l = H_l ∩ 𝒩_{<l+1}`. -/
def floorUnipotent (l : ℕ) : Subgroup (unitaryGroupOf (splitGram ϱ T)) :=
  floorFixingSubgroup ϱ T l ⊓ unipotentBelow ϱ T (l + 1)

/-- The group `Q_l`: the isometries that agree with the identity matrix at every entry `(i, j)`
with `level j ≤ level i` whose column `j` has floor and level below `l`, and, when `ϱ + 1 < l`, at
every entry with `level j ≤ level i`. For `l ≤ ϱ + 1` these are the isometries `g` with
`g f_b - f_b ∈ ⟨e_c : c < b⟩` for every frame vector `f_b` with `b < l`
(`TauCeti.mem_partialUnitriangularSubgroup_iff_frame`), and for `l ≥ ϱ + 2` this is `U`
(`TauCeti.partialUnitriangularSubgroup_eq_besselU`). -/
def partialUnitriangularSubgroup (l : ℕ) : Subgroup (unitaryGroupOf (splitGram ϱ T)) :=
  (agreeWithOneOn (fun i j : BesselIndex ϱ κ ↦ splitLevel j ≤ splitLevel i ∧
      (besselFloor j < l ∧ splitLevel j < l ∨ ϱ + 1 < l)) R <| by
    -- If `level j ≤ level k`, the entry `(k, j)` is prescribed; otherwise the entry `(i, k)` is,
    -- since the floor of `k` is at most `level k + 1 ≤ level j`.
    intro i k j ⟨hji, hj⟩
    rcases le_or_gt (splitLevel j) (splitLevel k) with hjk | hkj
    · exact .inr ⟨hjk, hj⟩
    · have := besselFloor_le_splitLevel_add_one k
      exact .inl ⟨hkj.le.trans hji, by omega⟩).subgroupOf _

/-- The **Bessel subgroup** `S = Q_{ϱ+1}`: the isometries `s` with `s f_b - f_b` in the span of
the earlier frame vectors, for every vector `f_b` of the frame `(e₀, …, e_{ϱ-1}, z)`. -/
abbrev besselS : Subgroup (unitaryGroupOf (splitGram ϱ T)) :=
  partialUnitriangularSubgroup ϱ T (ϱ + 1)

/-- The group `H = H_{ϱ+1}` of the isometries that fix every `e_a`, every `e*_a` and `z`. -/
abbrev besselH : Subgroup (unitaryGroupOf (splitGram ϱ T)) :=
  floorFixingSubgroup ϱ T (ϱ + 1)

variable {ϱ T}

/-- Membership in `𝒩_{<l}`, entry by entry. -/
@[simp]
theorem mem_unipotentBelow {l : ℕ} {g : unitaryGroupOf (splitGram ϱ T)} :
    g ∈ unipotentBelow ϱ T l ↔ ∀ i j : BesselIndex ϱ κ,
      (if besselFloor j < l then splitLevel j else ϱ) ≤
          (if besselFloor i < l then splitLevel i else ϱ) →
        ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j =
          (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j := by
  rw [unipotentBelow, Subgroup.mem_subgroupOf, mem_unitriangularSubgroup,
    blockUnitriangular_iff_forall_le]

/-- Membership in `𝒩_l`: an element of `H_l` that lies in `𝒩_{<l+1}`. -/
@[simp]
theorem mem_floorUnipotent {l : ℕ} {g : unitaryGroupOf (splitGram ϱ T)} :
    g ∈ floorUnipotent ϱ T l ↔ g ∈ floorFixingSubgroup ϱ T l ∧ g ∈ unipotentBelow ϱ T (l + 1) := by
  rw [floorUnipotent, Subgroup.mem_inf]

/-- Membership in `Q_l`, entry by entry. -/
@[simp]
theorem mem_partialUnitriangularSubgroup {l : ℕ} {g : unitaryGroupOf (splitGram ϱ T)} :
    g ∈ partialUnitriangularSubgroup ϱ T l ↔ ∀ i j : BesselIndex ϱ κ,
      splitLevel j ≤ splitLevel i → besselFloor j < l ∧ splitLevel j < l ∨ ϱ + 1 < l →
        ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j =
          (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j := by
  rw [partialUnitriangularSubgroup, Subgroup.mem_subgroupOf, mem_agreeWithOneOn]
  exact forall₂_congr fun _ _ ↦ and_imp

/-- The column `f_b` of an element of `Q_l`, for a frame vector `f_b` with `b < l`, is that of `1`
at the rows of level at least `b`. -/
theorem apply_besselFrame_of_mem_partialUnitriangularSubgroup {l : ℕ}
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ partialUnitriangularSubgroup ϱ T l)
    {b : Fin (ϱ + 1)} (hb : (b : ℕ) < l) {k : BesselIndex ϱ κ} (hk : (b : ℕ) ≤ splitLevel k) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k
        (besselFrame b) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k (besselFrame b) :=
  mem_partialUnitriangularSubgroup.1 hs k _ (by simpa using hk)
    (.inl ⟨by simpa using hb, by simpa using hb⟩)

/-- The column `f_b` of an element of `Q_l`, for a frame vector `f_b` with `b < l`, is that of `1`
outside the rows `f_a` with `a < b`. -/
theorem apply_besselFrame_of_mem_partialUnitriangularSubgroup_of_forall {l : ℕ}
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ partialUnitriangularSubgroup ϱ T l)
    {b : Fin (ϱ + 1)} (hb : (b : ℕ) < l) {k : BesselIndex ϱ κ}
    (hk : ∀ a, besselFrame a = k → b ≤ a) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k
        (besselFrame b) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k (besselFrame b) :=
  apply_besselFrame_of_mem_partialUnitriangularSubgroup hs hb
    (le_splitLevel_of_forall_inl b.is_le fun c hc ↦
      hk c.castSucc (by rw [besselFrame_castSucc, hc]))

/-- For `l ≤ ϱ + 1`, an isometry `g` lies in `Q_l` exactly when, for every frame vector `f_b` with
`b < l`, the vector `g f_b - f_b` lies in the span of the `e_c` with `c < b`. -/
theorem mem_partialUnitriangularSubgroup_iff_frame {l : ℕ} (hl : l ≤ ϱ + 1)
    {g : unitaryGroupOf (splitGram ϱ T)} :
    g ∈ partialUnitriangularSubgroup ϱ T l ↔ ∀ b : Fin (ϱ + 1), (b : ℕ) < l →
      ∀ i : BesselIndex ϱ κ, (∀ c : Fin ϱ, i = .inl c → (b : ℕ) ≤ c) →
        ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
            (besselFrame b) =
          (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (besselFrame b) := by
  refine ⟨fun h b hb i hi ↦ apply_besselFrame_of_mem_partialUnitriangularSubgroup h hb
    (le_splitLevel_of_forall_inl b.is_le hi), fun h ↦ mem_partialUnitriangularSubgroup.2
      fun i j hji hj ↦ ?_⟩
  obtain ⟨hjf, hjl⟩ := hj.resolve_right (by omega)
  obtain ⟨b, hb, rfl⟩ := exists_besselFrame_eq_of_besselFloor_lt hjf hjl hl
  refine h b hb i fun c hc ↦ ?_
  simpa [hc] using hji

/-- The frame block `s (f_a, f_b)` of an element `s` of the Bessel subgroup `S` is upper
unitriangular: `s f_b - f_b` is a combination of the `f_a` with `a < b`. -/
theorem blockUnitriangular_submatrix_besselFrame_of_mem_besselS
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ besselS ϱ T) :
    (((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix
      besselFrame besselFrame).BlockUnitriangular id :=
  blockUnitriangular_submatrix_of_apply_eq_one_apply _ besselFrame_injective
    fun _ b hk ↦ apply_besselFrame_of_mem_partialUnitriangularSubgroup_of_forall hs b.isLt hk

/-- An element `s` of the Bessel subgroup `S` moves each frame vector `f_b` by earlier frame
vectors; so for every matrix `A`, the vector `A s f_b - A f_b` is a combination of the `A f_c` with
`c < b`. -/
theorem transpose_submatrix_mul_sub_mem_span_of_mem_besselS
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ besselS ϱ T)
    (A : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (b : Fin (ϱ + 1)) :
    ((A * ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)).submatrix
        id besselFrame)ᵀ b - (A.submatrix id besselFrame)ᵀ b ∈
      Submodule.span R ((A.submatrix id besselFrame)ᵀ '' Set.Iio b) := by
  set S := ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
  -- On the frame, `S` is unitriangular: its column `f_b` is `f_b` plus earlier `e_c`.
  have hcol (k : BesselIndex ϱ κ) (b : Fin (ϱ + 1)) (hk : ∀ a, besselFrame a = k → b ≤ a) :
      S k (besselFrame b) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k (besselFrame b) :=
    apply_besselFrame_of_mem_partialUnitriangularSubgroup_of_forall hs b.isLt hk
  have hU := blockUnitriangular_submatrix_besselFrame_of_mem_besselS hs
  rw [submatrix_mul_of_apply_eq_one_apply A S id besselFrame_injective hcol]
  set A' := A.submatrix id besselFrame
  set S' := S.submatrix besselFrame besselFrame
  have hsum : (A' * S')ᵀ b = ∑ a, S' a b • A'ᵀ a := by
    ext i
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [hsum, ← Finset.sum_erase_add _ _ (Finset.mem_univ b), hU.apply_of_eq rfl, one_apply_eq,
    one_smul, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun a ha ↦ ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase ha) with h | h
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, h, rfl⟩)
  · rw [hU.blockTriangular h, zero_smul]
    exact Submodule.zero_mem _

/-! ### The tower of floor groups -/

/-- The fixers `H_l` of the floors below `l` decrease with `l`. -/
theorem floorFixingSubgroup_antitone : Antitone (floorFixingSubgroup ϱ T) :=
  fun _ _ hll' _ hg ↦ (mem_floorFixingSubgroup ϱ T).2 fun i j hj ↦
    (mem_floorFixingSubgroup ϱ T).1 hg i j (hj.trans_le hll')

@[simp]
theorem floorFixingSubgroup_zero : floorFixingSubgroup ϱ T 0 = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ (mem_floorFixingSubgroup ϱ T).2 fun _ _ h ↦ absurd h (Nat.not_lt_zero _)

/-- The fixer `H_l` is trivial for `l ≥ ϱ + 2`, as every floor is at most `ϱ + 1`. -/
theorem floorFixingSubgroup_eq_bot {l : ℕ} (hl : ϱ + 2 ≤ l) : floorFixingSubgroup ϱ T l = ⊥ :=
  eq_bot_iff.2 fun g hg ↦ Subgroup.mem_bot.2 <| Subtype.ext <| Units.ext <| by
    rw [Subgroup.coe_one, Units.val_one]
    exact Matrix.ext fun i j ↦
      (mem_floorFixingSubgroup ϱ T).1 hg i j (by have := besselFloor_le j; omega)

/-- The groups `𝒩_{<l}` increase with `l`. -/
theorem unipotentBelow_monotone : Monotone (unipotentBelow ϱ T) := by
  refine monotone_nat_of_le_succ fun l g hg ↦ mem_unipotentBelow.2 fun i j hij ↦
    mem_unipotentBelow.1 hg i j ?_
  -- The levels at stage `l` are those at stage `l + 1` followed by the monotone map collapsing
  -- the interval `[l, 2ϱ - l]`, which holds the levels of the two vectors of floor `l`, to `ϱ`.
  set φ : ℕ → ℕ := fun x ↦ if l ≤ x ∧ x ≤ 2 * ϱ - l then ϱ else x
  have hφ : Monotone φ := fun x y hxy ↦ by simp only [φ]; split_ifs <;> omega
  have h (k : BesselIndex ϱ κ) : (if besselFloor k < l then splitLevel k else ϱ) =
      φ (if besselFloor k < l + 1 then splitLevel k else ϱ) := by
    rcases k with a | (k | u) | a <;>
      simp only [φ, besselFloor_inl, besselFloor_x, besselFloor_z, besselFloor_eStar,
        splitLevel_inl, splitLevel_middle, splitLevel_eStar] <;>
      split_ifs <;> omega
  rw [h i, h j]
  exact hφ hij

/-- For `l ≥ ϱ` the group `𝒩_{<l}` is the unipotent Bessel group `U`. -/
theorem unipotentBelow_eq_besselU {l : ℕ} (hl : ϱ ≤ l) : unipotentBelow ϱ T l = besselU ϱ T := by
  -- The basis vectors of floor at least `l ≥ ϱ` lie in the middle block, of level `ϱ`.
  have h (i : BesselIndex ϱ κ) :
      (if besselFloor i < l then splitLevel i else ϱ) = splitLevel i := by
    split_ifs with hi
    · rfl
    · exact (splitLevel_eq_of_le_besselFloor (by omega)).symm
  ext g
  simp only [mem_unipotentBelow, mem_besselU_iff_forall_le, h]

/-- The groups `Q_l` decrease with `l`. -/
theorem partialUnitriangularSubgroup_antitone : Antitone (partialUnitriangularSubgroup ϱ T) :=
  fun _ _ hll' _ hg ↦ mem_partialUnitriangularSubgroup.2 fun i j hji hj ↦
    mem_partialUnitriangularSubgroup.1 hg i j hji (by omega)

/-- The group `Q_0` prescribes no entry: it is the whole unitary group. -/
@[simp]
theorem partialUnitriangularSubgroup_zero : partialUnitriangularSubgroup ϱ T 0 = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_partialUnitriangularSubgroup.2 fun _ _ _ h ↦ by omega

/-- For `l ≥ ϱ + 2` the group `Q_l` is the unipotent Bessel group `U`. -/
theorem partialUnitriangularSubgroup_eq_besselU {l : ℕ} (hl : ϱ + 2 ≤ l) :
    partialUnitriangularSubgroup ϱ T l = besselU ϱ T := by
  ext g
  rw [mem_partialUnitriangularSubgroup, mem_besselU_iff_forall_le]
  exact forall₂_congr fun i j ↦ ⟨fun h hji ↦ h hji (.inr (by omega)), fun h hji _ ↦ h hji⟩

/-- The unipotent Bessel group `U` lies in every `Q_l`. -/
theorem besselU_le_partialUnitriangularSubgroup (l : ℕ) :
    besselU ϱ T ≤ partialUnitriangularSubgroup ϱ T l :=
  fun _ hg ↦ mem_partialUnitriangularSubgroup.2 fun i j hji _ ↦
    (mem_besselU_iff_forall_le ϱ T).1 hg i j hji

/-- The fixer `H_l` of the floors below `l` lies in `Q_l`. -/
theorem floorFixingSubgroup_le_partialUnitriangularSubgroup (l : ℕ) :
    floorFixingSubgroup ϱ T l ≤ partialUnitriangularSubgroup ϱ T l :=
  fun _ hg ↦ mem_partialUnitriangularSubgroup.2 fun i j _ hj ↦
    (mem_floorFixingSubgroup ϱ T).1 hg i j (by have := besselFloor_le j; omega)

/-- The group `H` lies in the Bessel subgroup `S`. -/
theorem besselH_le_besselS : besselH ϱ T ≤ besselS ϱ T :=
  floorFixingSubgroup_le_partialUnitriangularSubgroup _

/-- Every `𝒩_{<l}` lies in the unipotent Bessel group `U`. -/
theorem unipotentBelow_le_besselU (l : ℕ) : unipotentBelow ϱ T l ≤ besselU ϱ T :=
  (unipotentBelow_monotone (le_max_left l ϱ)).trans
    (unipotentBelow_eq_besselU (le_max_right l ϱ)).le

/-- Every `𝒩_{<l}` lies in every `Q_{l'}`. -/
theorem unipotentBelow_le_partialUnitriangularSubgroup (l l' : ℕ) :
    unipotentBelow ϱ T l ≤ partialUnitriangularSubgroup ϱ T l' :=
  (unipotentBelow_le_besselU l).trans (besselU_le_partialUnitriangularSubgroup l')

/-- **`H_l ∩ 𝒩_{<l}` is trivial**: an isometry fixing the basis vectors of floor below `l` that is
block unitriangular for the levels of `𝒩_{<l}` is `1`. -/
theorem disjoint_floorFixingSubgroup_unipotentBelow (l : ℕ) :
    Disjoint (floorFixingSubgroup ϱ T l) (unipotentBelow ϱ T l) := by
  refine Subgroup.disjoint_def.2 fun {g} hH hN ↦ Subtype.ext <| Units.ext <| ?_
  rw [Subgroup.coe_one, Units.val_one]
  refine Matrix.ext fun i j ↦ ?_
  by_cases hj : besselFloor j < l
  · exact (mem_floorFixingSubgroup ϱ T).1 hH i j hj
  -- The rows `e_b` with `b < l` are those of `1`; every other row has level at least `ϱ`, the
  -- level of the column `j` at stage `l`.
  rcases i with b | (k | ⟨⟩) | b
  · by_cases hb : (b : ℕ) < l
    · exact apply_inl_row_of_mem_floorFixingSubgroup hH hb j
    · refine mem_unipotentBelow.1 hN _ _ ?_
      simp only [besselFloor_inl, splitLevel_inl]
      split_ifs
      omega
  all_goals
    refine mem_unipotentBelow.1 hN _ _ ?_
    simp only [besselFloor_x, besselFloor_z, besselFloor_eStar, splitLevel_middle,
      splitLevel_eStar]
    split_ifs <;> omega

/-- The group `𝒩_{<0}` is trivial. -/
@[simp] theorem unipotentBelow_zero : unipotentBelow ϱ T 0 = ⊥ :=
  top_disjoint.1 (floorFixingSubgroup_zero (T := T) ▸ disjoint_floorFixingSubgroup_unipotentBelow 0)

/-- For `l ≥ ϱ`, the floor unipotent group `𝒩_l` is trivial. -/
theorem floorUnipotent_eq_bot {l : ℕ} (hl : ϱ ≤ l) : floorUnipotent ϱ T l = ⊥ := by
  rw [floorUnipotent, unipotentBelow_eq_besselU (hl.trans l.le_succ)]
  exact ((disjoint_floorFixingSubgroup_unipotentBelow ϱ).mono (floorFixingSubgroup_antitone hl)
    (unipotentBelow_eq_besselU le_rfl).ge).eq_bot

/-- A product `x₀ ⋯ x_{j-1}` with `x_l ∈ 𝒩_l` lies in `𝒩_{<j}`. -/
theorem prod_ofFn_mem_unipotentBelow {j : ℕ} {x : Fin j → unitaryGroupOf (splitGram ϱ T)}
    (hx : ∀ l : Fin j, x l ∈ floorUnipotent ϱ T l) : (List.ofFn x).prod ∈ unipotentBelow ϱ T j :=
  (unipotentBelow ϱ T j).list_prod_mem fun y hy ↦ by
    obtain ⟨l, rfl⟩ := (List.mem_ofFn' x y).1 hy
    exact unipotentBelow_monotone l.is_lt (mem_floorUnipotent.1 (hx l)).2

/-- An element of `Q_{l+1} ∩ H_l` that fixes `e*_l` when `l < ϱ` lies in `H_{l+1}`. -/
theorem mem_floorFixingSubgroup_succ {l : ℕ} {s : unitaryGroupOf (splitGram ϱ T)}
    (hQ : s ∈ partialUnitriangularSubgroup ϱ T (l + 1)) (hH : s ∈ floorFixingSubgroup ϱ T l)
    (hfix : ∀ a : Fin ϱ, (a : ℕ) = l → ∀ i,
      ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
        (.inr (.inr a)) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inr (.inr a))) :
    s ∈ floorFixingSubgroup ϱ T (l + 1) := by
  refine (mem_floorFixingSubgroup ϱ T).2 fun i j hj ↦ ?_
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
  · exact (mem_floorFixingSubgroup ϱ T).1 hH i j hj
  -- A column `j ≠ e*_l` of floor `l` has level at most `l` and `ϱ`: at the rows of larger level it
  -- is prescribed by `Q_{l+1}`, and the rows of smaller level are rows `e_c` with `c < l`.
  have key (hjl : splitLevel j ≤ l) (hjϱ : splitLevel j ≤ ϱ) :
      ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j =
        (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j := by
    by_cases hji : splitLevel j ≤ splitLevel i
    · exact mem_partialUnitriangularSubgroup.1 hQ i j hji (.inl ⟨by omega, by omega⟩)
    · obtain ⟨c, rfl⟩ := exists_eq_inl_of_splitLevel_lt (not_le.1 hji) hjϱ
      simp only [splitLevel_inl, not_le] at hji
      exact apply_inl_row_of_mem_floorFixingSubgroup hH (by omega) j
  rcases j with b | (k | ⟨⟩) | b
  · simp only [besselFloor_inl] at hj
    exact key ((splitLevel_inl b).trans_le hj.le) ((splitLevel_inl b).trans_le b.is_lt.le)
  · simp only [besselFloor_x] at hj
    exact key ((splitLevel_middle _).trans_le (by omega)) (splitLevel_middle _).le
  · simp only [besselFloor_z] at hj
    exact key ((splitLevel_middle _).trans_le (by omega)) (splitLevel_middle _).le
  · exact hfix b (by simpa using hj) i

/-- An element of `H_ϱ` that fixes `z` lies in `H_{ϱ+1}`: `z` is the only basis vector of
floor `ϱ`. -/
theorem mem_floorFixingSubgroup_succ_of_apply_z {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ floorFixingSubgroup ϱ T ϱ)
    (hz : ∀ i, ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
      (BesselIndex.z ϱ κ) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
        (BesselIndex.z ϱ κ)) :
    s ∈ floorFixingSubgroup ϱ T (ϱ + 1) := by
  rw [mem_floorFixingSubgroup] at hs ⊢
  rintro i (b | (j | ⟨⟩) | b) hj
  · exact hs i _ (by simp)
  · simp at hj
  · exact hz i
  · exact hs i _ (by simp)

/-- If `s, g ∈ H_ϱ` send `z` to the same vector, then `g⁻¹ s ∈ H_{ϱ+1}`. -/
theorem inv_mul_mem_floorFixingSubgroup_succ_of_mulVec_z {s g : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ floorFixingSubgroup ϱ T ϱ) (hg : g ∈ floorFixingSubgroup ϱ T ϱ)
    (h : ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
        Pi.single (BesselIndex.z ϱ κ) 1 =
      ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
        Pi.single (BesselIndex.z ϱ κ) 1) :
    g⁻¹ * s ∈ floorFixingSubgroup ϱ T (ϱ + 1) := by
  refine mem_floorFixingSubgroup_succ_of_apply_z (mul_mem (inv_mem hg) hs)
    (mulVec_single_one_eq_single_one_iff.1 ?_)
  rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, ← h, mulVec_mulVec, Subgroup.coe_inv,
    Units.inv_mul, one_mulVec]

/-- An element of `Q_{a+1} ∩ H_a` fixes `e_a`: its column `e_a` is that of `1`. -/
theorem apply_inl_of_mem_partialUnitriangularSubgroup_succ {a : Fin ϱ}
    {g : unitaryGroupOf (splitGram ϱ T)} (hgQ : g ∈ partialUnitriangularSubgroup ϱ T (a + 1))
    (hgH : g ∈ floorFixingSubgroup ϱ T a) (i : BesselIndex ϱ κ) :
    ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inl a) =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inl a) := by
  by_cases hi : besselFloor i < a
  · -- the rows of floor below `a` are those of `1`
    exact apply_row_of_mem_floorFixingSubgroup a.isLt.le hgH hi _
  · -- in the other rows the level is at least that of `e_a`, and `g` is unitriangular
    refine mem_partialUnitriangularSubgroup.1 hgQ i _ ?_ (Or.inl ?_)
    · have ha := a.isLt
      rcases i with c | (k | u) | c <;> simp at hi ⊢ <;> omega
    · simp

/-- An element of `𝒩_a` fixes `e_a`: its column `e_a` is that of `1`. -/
theorem apply_inl_of_mem_floorUnipotent {a : Fin ϱ} {g : unitaryGroupOf (splitGram ϱ T)}
    (hg : g ∈ floorUnipotent ϱ T a) (i : BesselIndex ϱ κ) :
    ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inl a) =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inl a) := by
  obtain ⟨h_floor, h_unip⟩ := mem_floorUnipotent.1 hg
  exact apply_inl_of_mem_partialUnitriangularSubgroup_succ
    (unipotentBelow_le_partialUnitriangularSubgroup _ _ h_unip) h_floor i

/-- Left multiplication by an element of `Q_{a+1} ∩ H_a` keeps the diagonal entry `h(f_a, y f_a)`
of the frame Gram matrix. -/
theorem frameGram_mul_left_castSucc_castSucc {a : Fin ϱ} {x : unitaryGroupOf (splitGram ϱ T)}
    (hQ : x ∈ partialUnitriangularSubgroup ϱ T (a + 1)) (hH : x ∈ floorFixingSubgroup ϱ T a)
    (y : unitaryGroupOf (splitGram ϱ T)) :
    frameGram T (((x * y : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) a.castSucc a.castSucc =
      frameGram T ((y : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        a.castSucc a.castSucc := by
  have h := apply_eStar_row_of_forall_apply_inl
    (apply_inl_of_mem_partialUnitriangularSubgroup_succ hQ hH)
  rw [frameGram_apply_castSucc, frameGram_apply_castSucc, Subgroup.coe_mul, Units.val_mul,
    Matrix.mul_apply]
  simp [h, Matrix.one_apply]

/-- Right multiplication by an element of `Q_{a+1} ∩ H_a` keeps the diagonal entry
`h(f_a, y f_a)` of the frame Gram matrix. -/
theorem frameGram_mul_right_castSucc_castSucc {a : Fin ϱ} {x : unitaryGroupOf (splitGram ϱ T)}
    (hQ : x ∈ partialUnitriangularSubgroup ϱ T (a + 1)) (hH : x ∈ floorFixingSubgroup ϱ T a)
    (y : unitaryGroupOf (splitGram ϱ T)) :
    frameGram T (((y * x : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) a.castSucc a.castSucc =
      frameGram T ((y : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        a.castSucc a.castSucc := by
  simp only [frameGram_apply, besselFrame_castSucc, Subgroup.coe_mul, Units.val_mul]
  rw [← Matrix.mul_assoc, Matrix.mul_apply]
  simp [apply_inl_of_mem_partialUnitriangularSubgroup_succ hQ hH, Matrix.one_apply]

/-- An element of `H_a` that fixes `e_a` lies in `Q_{a+1}`. -/
theorem mem_partialUnitriangularSubgroup_succ_of_mem_floorFixingSubgroup {a : Fin ϱ}
    {g : unitaryGroupOf (splitGram ϱ T)} (hg : g ∈ floorFixingSubgroup ϱ T a)
    (hga : ∀ i, ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
      (.inl a) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inl a)) :
    g ∈ partialUnitriangularSubgroup ϱ T (a + 1) := by
  have ha := a.isLt
  refine mem_partialUnitriangularSubgroup.2 fun i j _ hj ↦ ?_
  rcases hj with ⟨hjf, hjl⟩ | hj
  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hjf) with hjf | hjf
    · exact (mem_floorFixingSubgroup ϱ T).1 hg i j hjf
    -- The column `j` has floor `a` and level at most `a`, so it is `e_a`.
    · rcases j with c | (m | ⟨⟩) | c
      · obtain rfl : c = a := Fin.ext (by simpa using hjf)
        exact hga i
      · simp at hjf; omega
      · simp at hjf; omega
      · have hc := c.isLt
        simp at hjf hjl; omega
  · omega

/-- For `s ∈ H_b`, `b ≤ ϱ`, the columns of `s` outside the indices of floor at least `b` are those
of `1`, so `det s` is the determinant of its block on those indices. -/
theorem det_eq_det_toBlock_of_mem_floorFixingSubgroup {b : ℕ} (hb : b ≤ ϱ)
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorFixingSubgroup ϱ T b) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).det =
      (((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).toBlock
        (b ≤ splitFloor ·) (b ≤ splitFloor ·)).det :=
  Matrix.det_eq_det_submatrix_of_col_eq_one _ (Function.Embedding.subtype (b ≤ splitFloor ·))
    fun k hk i ↦ (mem_floorFixingSubgroup ϱ T).1 hs i k <|
      (splitFloor_lt_iff_besselFloor_lt hb k).1 <| not_le.1 fun h ↦ hk ⟨⟨k, h⟩, rfl⟩

/-- If `σ, τ ∈ H_b` have the same orbit point `σ⁻¹ f_b = τ⁻¹ f_b`, then `σ τ⁻¹` lies in
`Q_{b+1}`. -/
theorem mul_inv_mem_partialUnitriangularSubgroup_succ_of_frameOrbitPoint_eq {b : Fin (ϱ + 1)}
    {σ τ : unitaryGroupOf (splitGram ϱ T)}
    (hσ : σ ∈ floorFixingSubgroup ϱ T b) (hτ : τ ∈ floorFixingSubgroup ϱ T b)
    (h : frameOrbitPoint b σ = frameOrbitPoint b τ) :
    σ * τ⁻¹ ∈ partialUnitriangularSubgroup ϱ T (b + 1) := by
  have hmem := mul_mem hσ (inv_mem hτ)
  have hfix := mulVec_single_one_eq_single_one_iff.1 <| show
      (((σ * τ⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ Pi.single (besselFrame b) 1 =
          Pi.single (besselFrame b) 1 by
    -- `σ τ⁻¹ f_b = σ (τ⁻¹ f_b) = σ (σ⁻¹ f_b) = f_b`
    rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, ← frameOrbitPoint_def, ← h,
      frameOrbitPoint_def, mulVec_mulVec, Subgroup.coe_inv, Units.mul_inv, one_mulVec]
  induction b using Fin.lastCases with
  | last =>
    rw [besselFrame_last] at hfix
    exact floorFixingSubgroup_le_partialUnitriangularSubgroup _
      (mem_floorFixingSubgroup_succ_of_apply_z hmem hfix)
  | cast a =>
    rw [besselFrame_castSucc] at hfix
    exact mem_partialUnitriangularSubgroup_succ_of_mem_floorFixingSubgroup hmem hfix

/-- An element of `U` that fixes every `e*_b` is `1`: the case of
`TauCeti.eq_one_of_mem_besselU_of_mul_eq` for the columns `e*_b`. -/
theorem eq_one_of_mem_besselU_of_forall_apply_eStar {y : unitaryGroupOf (splitGram ϱ T)}
    (hy : y ∈ besselU ϱ T)
    (h : ∀ (b : Fin ϱ) (i : BesselIndex ϱ κ),
      ((y : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
        (.inr (.inr b)) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inr (.inr b))) :
    y = 1 :=
  eq_one_of_mem_besselU_of_mul_eq hy
    (B := (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id fun b ↦ .inr (.inr b))
    (by ext i b; simpa [Matrix.mul_apply, Matrix.one_apply] using h b i)
    fun a b ↦ by simp [Matrix.one_apply]

end Subgroups

end TauCeti

/-! ### Leading minors of the frame Gram matrix -/

namespace Matrix

open TauCeti

section FrameMinor

variable {R : Type*} [CommRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ]
  (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)

/-- The leading principal minor `δ_j(γ)` of order `j ≤ ϱ + 1` of the frame Gram matrix
`(h(f_a, γ f_b))_{a, b}` of `γ`, for the split form of `T`; `δ_0(γ) = 1`. -/
def frameMinor (j : Fin (ϱ + 2)) : R :=
  ((frameGram T γ).submatrix (Fin.castLE j.is_le) (Fin.castLE j.is_le)).det

theorem frameMinor_def (j : Fin (ϱ + 2)) :
    frameMinor T γ j = ((frameGram T γ).submatrix (Fin.castLE j.is_le) (Fin.castLE j.is_le)).det :=
  (rfl)

/-- The leading principal minors of the frame Gram matrix commute with applying a ring
homomorphism. -/
@[simp] theorem frameMinor_map {R' : Type*} [CommRing R'] (f : R →+* R') (j : Fin (ϱ + 2)) :
    frameMinor (T.map f) (γ.map f) j = f (frameMinor T γ j) := by
  rw [frameMinor_def, frameMinor_def, frameGram_map, f.map_det_submatrix]

/-- `δ_j(γ)` is the minor of `J γ` on the first `j` frame vectors. -/
theorem frameMinor_eq_det_submatrix (j : Fin (ϱ + 2)) :
    frameMinor T γ j = ((splitGram ϱ T * γ).submatrix (besselFrame ∘ Fin.castLE j.is_le)
      (besselFrame ∘ Fin.castLE j.is_le)).det := by
  rw [frameMinor_def]
  congr 1
  ext a b
  simp

@[simp]
theorem frameMinor_zero : frameMinor T γ 0 = 1 := by
  rw [frameMinor_def]
  have : IsEmpty (Fin ((0 : Fin (ϱ + 2)) : ℕ)) := by simp only [Fin.val_zero]; infer_instance
  exact det_isEmpty

/-- The leading minor of full order `ϱ + 1` is the determinant of the frame Gram matrix. -/
theorem frameMinor_last : frameMinor T γ (Fin.last (ϱ + 1)) = (frameGram T γ).det :=
  -- At `j = Fin.last (ϱ + 1)`, `Fin.castLE j.is_le` is the identity of `Fin (ϱ + 1)` by
  -- definition; the dependent index `Fin ↑j` blocks rewriting it with `Fin.castLE_rfl`.
  frameMinor_def T γ _

/-- The leading minor of order `ϱ` omits the last frame vector `z`. -/
theorem frameMinor_castSucc_last :
    frameMinor T γ (Fin.last ϱ).castSucc =
      ((frameGram T γ).submatrix Fin.castSucc Fin.castSucc).det :=
  -- At `j = (Fin.last ϱ).castSucc`, `Fin.castLE j.is_le` is `Fin.castSucc` by definition; the
  -- dependent index `Fin ↑j` blocks a rewrite.
  frameMinor_def T γ _

variable {γ} in
/-- **Frames with a null column.** If the image under `γ` of the frame vector `f_a` has zero
coordinates at every row `.inr i`, then the leading minors `δ_j(γ)` with `j > a` vanish: column
`a` of the frame Gram matrix is zero. -/
theorem frameMinor_eq_zero_of_apply_inr_besselFrame {a : Fin (ϱ + 1)}
    (hγ : ∀ i, γ (.inr i) (besselFrame a) = 0) {j : Fin (ϱ + 2)} (hj : a.val < j.val) :
    frameMinor T γ j = 0 := by
  have h_col (b : Fin (ϱ + 1)) : frameGram T γ b a = 0 := by
    rw [frameGram_col_congr T γ (δ := 0) a (fun i ↦ by rw [hγ, Matrix.zero_apply]) b,
      frameGram_apply, Matrix.mul_zero, Matrix.zero_apply]
  rw [frameMinor_def]
  exact det_eq_zero_of_column_eq_zero ⟨a, hj⟩ fun b ↦ h_col _

variable {γ} in
/-- **Frames whose first vector spans a fixed line.** Let `ϱ > 0`. If `γ` maps the first frame
vector `f_0 = e_0` to a multiple of itself, then the leading minors `δ_j(γ)` of positive order
vanish. -/
theorem frameMinor_eq_zero_of_apply_besselFrame_zero (hϱ : 0 < ϱ)
    (hγ : ∀ i, i ≠ besselFrame 0 → γ i (besselFrame 0) = 0) {j : Fin (ϱ + 2)} (hj : 0 < j.val) :
    frameMinor T γ j = 0 :=
  frameMinor_eq_zero_of_apply_inr_besselFrame T
    (fun i ↦ hγ _ (by simp [besselFrame_eq_inl (b := 0) hϱ])) hj

end FrameMinor

end Matrix

namespace TauCeti

open Matrix

section FrameMinor

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- For `s ∈ Q_l` and `j ≤ l`, the column of `s` at each of the first `j` frame vectors `f_b` is
that of `1` outside the rows `f_a` with `a < b`. -/
theorem apply_besselFrame_castLE_of_mem_partialUnitriangularSubgroup {l j : ℕ}
    (hjϱ : j ≤ ϱ + 1) (hjl : j ≤ l) {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ partialUnitriangularSubgroup ϱ T l)
    (k : BesselIndex ϱ κ) (b : Fin j) (hk : ∀ a, besselFrame (Fin.castLE hjϱ a) = k → b ≤ a) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k
        (besselFrame (Fin.castLE hjϱ b)) =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k (besselFrame (Fin.castLE hjϱ b)) := by
  have hb := b.isLt
  refine apply_besselFrame_of_mem_partialUnitriangularSubgroup_of_forall hs
    (by rw [Fin.val_castLE]; omega) fun a ha ↦ ?_
  rw [Fin.le_iff_val_le_val, Fin.val_castLE]
  by_cases haj : (a : ℕ) < j
  · have hfa : besselFrame (Fin.castLE hjϱ ⟨a, haj⟩) = k := by
      rw [← ha]
      exact congrArg besselFrame (Fin.ext (Fin.val_castLE _ _))
    exact Fin.le_iff_val_le_val.1 (hk _ hfa)
  · omega

/-- **The leading minors of the frame Gram matrix are invariant under `Q_l`.** For `s, s' ∈ Q_l`
and `j ≤ l`, `δ_j(s⁻¹ γ s') = δ_j(γ)`. -/
theorem frameMinor_inv_mul_mul {l : ℕ} {s s' : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ partialUnitriangularSubgroup ϱ T l) (hs' : s' ∈ partialUnitriangularSubgroup ϱ T l)
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (j : Fin (ϱ + 2)) (hj : (j : ℕ) ≤ l) :
    frameMinor T ((((s⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) * γ *
        ((s' : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)) j =
      frameMinor T γ j := by
  set f : Fin j → BesselIndex ϱ κ := besselFrame ∘ Fin.castLE j.is_le with hf_def
  have hf : Function.Injective f := besselFrame_injective.comp (Fin.castLE_injective _)
  -- The first `j` frame vectors, as the columns of `P`; then `δ_j(M)` is the determinant of the
  -- Gram matrix `Pᴴ J (M P)`, to which `Matrix.det_submatrix_castLE_frame_mul_mul` applies.
  set P : Matrix (BesselIndex ϱ κ) (Fin j) R :=
    (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id f
  have hP (N : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) : N * P = N.submatrix id f :=
    mul_submatrix_one (Equiv.refl _) f N
  have hP' (N : Matrix (BesselIndex ϱ κ) (Fin j) R) : Pᴴ * N = N.submatrix f id := by
    rw [conjTranspose_submatrix, conjTranspose_one]
    exact one_submatrix_mul f (Equiv.refl _) N
  have h_minor (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) : frameMinor T M j =
      ((Pᴴ * splitGram ϱ T * (M * P)).submatrix (Fin.castLE le_rfl) (Fin.castLE le_rfl)).det := by
    have h_gram : Pᴴ * splitGram ϱ T * (M * P) = (splitGram ϱ T * M).submatrix f f :=
      calc Pᴴ * splitGram ϱ T * (M * P) = Pᴴ * (splitGram ϱ T * M * P) := by
            simp only [Matrix.mul_assoc]
        _ = ((splitGram ϱ T * M).submatrix id f).submatrix f id := by rw [hP, hP']
        _ = (splitGram ϱ T * M).submatrix f f := by
            rw [submatrix_submatrix, Function.comp_id, Function.id_comp]
    rw [h_gram, Fin.castLE_rfl, submatrix_id_id, frameMinor_eq_det_submatrix, ← hf_def]
  -- The columns of `v ∈ Q_l` at the first `j ≤ l` frame vectors are unitriangular on them, so `v`
  -- moves `P` by the unitriangular matrix `v.submatrix f f`.
  have h_col {v : unitaryGroupOf (splitGram ϱ T)} (hv : v ∈ partialUnitriangularSubgroup ϱ T l) :=
    apply_besselFrame_castLE_of_mem_partialUnitriangularSubgroup j.is_le hj hv
  have h_move {v : unitaryGroupOf (splitGram ϱ T)} (hv : v ∈ partialUnitriangularSubgroup ϱ T l) :
      ((v : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) * P =
        P * ((v : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix
          f f := by
    rw [hP, ← Matrix.one_mul (((v : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id f)]
    exact submatrix_mul_of_apply_eq_one_apply 1 _ id hf (h_col hv)
  rw [h_minor, h_minor γ]
  refine det_submatrix_castLE_frame_mul_mul (s⁻¹).property
    (blockUnitriangular_submatrix_of_apply_eq_one_apply _ hf (h_col hs))
    (blockUnitriangular_submatrix_of_apply_eq_one_apply _ hf (h_col hs')) ?_ (h_move hs') γ le_rfl
  rw [Subgroup.coe_inv, inv_inv]
  exact h_move hs

/-- The leading minors of the frame Gram matrix are constant on the double cosets `U γ U`. -/
theorem frameMinor_inv_mul_mul_of_mem_besselU {u u' : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselU ϱ T) (hu' : u' ∈ besselU ϱ T)
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (j : Fin (ϱ + 2)) :
    frameMinor T ((((u⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) * γ *
        ((u' : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)) j =
      frameMinor T γ j :=
  frameMinor_inv_mul_mul (besselU_le_partialUnitriangularSubgroup (ϱ + 2) hu)
    (besselU_le_partialUnitriangularSubgroup (ϱ + 2) hu') γ j (by have := j.is_le; omega)

omit [StarRing R] [DecidableEq κ] in
/-- If the frame Gram matrix of `γ` kills a nonzero `x` whose coefficients vanish from the index
`j` on, the leading minor `δ_j(γ)` vanishes.

Adapted from `New.Filling.leadingMinor_eq_zero_of_mulVec_eq_zero`
(`src/New/Spanning/RemainingTerms/BorderedDeterminant.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, which descends from
lsernau/grh-lean. -/
theorem frameMinor_eq_zero_of_mulVec_eq_zero [IsDomain R]
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R} {j : Fin (ϱ + 2)} {x : Fin (ϱ + 1) → R}
    (hx : x ≠ 0) (hZx : frameGram T γ *ᵥ x = 0)
    (habove : ∀ b : Fin (ϱ + 1), (j : ℕ) ≤ b → x b = 0) : frameMinor T γ j = 0 := by
  have hpad : rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ) *ᵥ x = 0 :=
    (rowPad_mulVec_eq_iff _ x 0).2 ⟨fun i _ ↦ by rw [hZx],
      fun i hi ↦ habove i (not_lt.1 hi)⟩
  rw [frameMinor_def, ← det_rowPad_lt]
  exact exists_mulVec_eq_zero_iff.1 ⟨x, hx, hpad⟩

omit [DecidableEq κ] in
/-- For a hermitian `T`, if `J γ' = γᴴ J` for the split form `J` of `T`, the leading minors of the
frame Gram matrix of `γ'` are the conjugates of those of `γ`.

Adapted from a step of `New.Filling.HasCellRank.inv`
(`src/New/Spanning/RemainingTerms/BorderedDeterminant.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, which descends from
lsernau/grh-lean. -/
theorem frameMinor_eq_star_of_splitGram_mul_eq {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}
    (hT : T.IsHermitian) {γ γ' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R}
    (h : splitGram ϱ T * γ' = γᴴ * splitGram ϱ T) (j : Fin (ϱ + 2)) :
    frameMinor T γ' j = star (frameMinor T γ j) := by
  rw [frameMinor_def, frameGram_eq_conjTranspose_of_splitGram_mul_eq hT h,
    ← conjTranspose_submatrix, det_conjTranspose, ← frameMinor_def]

end FrameMinor

/-! ### The Bessel subgroup normalises `U` -/

section Normalizer

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- For `s ∈ Q_l` and `a < l`, the row `e*_a` of `s` is that of `1` outside the columns `e*_b` with
`b < a`. -/
theorem apply_eStar_of_mem_partialUnitriangularSubgroup {l : ℕ} {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ partialUnitriangularSubgroup ϱ T l) {a : Fin ϱ} (ha : (a : ℕ) < l)
    {k : BesselIndex ϱ κ} (hk : ∀ b : Fin ϱ, (b : ℕ) < a → k ≠ .inr (.inr b)) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        (.inr (.inr a)) k =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (.inr (.inr a)) k := by
  set S : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R :=
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
  set S' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R :=
    (((s⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
  -- The row `e_a` of `J s = (s⁻¹)ᴴ J` is the row `e*_a` of `s`, and the column `e_a` of
  -- `s⁻¹ ∈ Q_l` is that of `1` at the levels at least `a`.
  have h_form : splitGram ϱ T * S = star S' * splitGram ϱ T := by
    simpa [S, S'] using mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf (s⁻¹).property
  have h_col (x : BesselIndex ϱ κ) (hx : (a : ℕ) ≤ splitLevel x) :
      S' x (.inl a) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) x (.inl a) := by
    rw [← besselFrame_castSucc (κ := κ) a]
    exact apply_besselFrame_of_mem_partialUnitriangularSubgroup (inv_mem hs) (by simpa using ha)
      (by simpa using hx)
  calc S (.inr (.inr a)) k = (splitGram ϱ T * S) (.inl a) k :=
        (splitGram_mul_apply_inl T S a k).symm
    _ = (star S' * splitGram ϱ T) (.inl a) k := by rw [h_form]
    _ = (star (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) * splitGram ϱ T) (.inl a) k := by
        simp only [Matrix.mul_apply, Matrix.star_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : (a : ℕ) ≤ splitLevel x
        · rw [h_col x hx]
        · -- Otherwise `x` is some `e_c` with `c < a`, and the row `e_c` of `J` vanishes at `k`.
          obtain ⟨c, rfl⟩ := exists_eq_inl_of_splitLevel_lt (not_le.1 hx) (by omega)
          simp only [splitLevel_inl, not_le] at hx
          rw [splitGram_apply_inl, Matrix.one_apply_ne (hk c hx).symm, mul_zero, mul_zero]
    _ = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (.inr (.inr a)) k := by
        rw [star_one, Matrix.one_mul, splitGram_apply_inl]

/-- For `s ∈ Q_l` and `b ≤ a` with `b < l`, the entry `(e*_b, e*_a)` of `s` is that of `1`. -/
theorem apply_eStar_eStar_of_mem_partialUnitriangularSubgroup {l : ℕ}
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ partialUnitriangularSubgroup ϱ T l)
    {a b : Fin ϱ} (hb : (b : ℕ) < l) (hba : b ≤ a) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        (.inr (.inr b)) (.inr (.inr a)) =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (.inr (.inr b)) (.inr (.inr a)) :=
  apply_eStar_of_mem_partialUnitriangularSubgroup hs hb fun _ hc h ↦
    (Fin.lt_def.2 hc).not_ge (Sum.inr_injective (Sum.inr_injective h) ▸ hba)

/-- The elements of the Bessel subgroup `S` are block upper triangular for the levels. -/
theorem blockTriangular_of_mem_besselS {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ besselS ϱ T) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).BlockTriangular
      splitLevel := by
  intro i j hij
  rw [← Matrix.one_apply_ne (fun h : i = j ↦ hij.ne (h ▸ rfl))]
  by_cases hj : besselFloor j < ϱ + 1 ∧ splitLevel j < ϱ + 1
  · exact mem_partialUnitriangularSubgroup.1 hs i j hij.le (.inl hj)
  · -- Otherwise `j` has level at least `ϱ`, so `i`, of larger level, is some `e*_a`.
    have hjl : ϱ ≤ splitLevel j := by
      by_cases hf : ϱ ≤ besselFloor j
      · exact (splitLevel_eq_of_le_besselFloor hf).ge
      · omega
    obtain ⟨a, rfl⟩ := exists_eq_eStar_of_lt_splitLevel (hjl.trans_lt hij)
    refine apply_eStar_of_mem_partialUnitriangularSubgroup hs (by omega) fun b hb h ↦ ?_
    subst h
    simp only [splitLevel_eStar] at hij
    omega

/-- An isometry whose matrix is block upper triangular for the levels normalises the unipotent
Bessel group `U`. -/
theorem mem_normalizer_besselU_of_mem_blockTriangularGroup {s : unitaryGroupOf (splitGram ϱ T)}
    (hd : (s : GL (BesselIndex ϱ κ) R) ∈ blockTriangularGroup R splitLevel) :
    s ∈ Subgroup.normalizer (besselU ϱ T : Set (unitaryGroupOf (splitGram ϱ T))) := by
  refine Subgroup.mem_normalizer_iff.2 fun u ↦ ?_
  simp only [mem_besselU, ← mem_unitriangularSubgroup, Subgroup.coe_mul, Subgroup.coe_inv]
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · simpa using conj_mem_unitriangularSubgroup ((blockTriangularGroup R splitLevel).inv_mem hd) hu
  · simpa [mul_assoc] using conj_mem_unitriangularSubgroup hd hu

/-- **The Bessel subgroup normalises the unipotent Bessel group.** -/
theorem besselS_le_normalizer_besselU :
    besselS ϱ T ≤ Subgroup.normalizer (besselU ϱ T : Set (unitaryGroupOf (splitGram ϱ T))) :=
  fun _ hs ↦ mem_normalizer_besselU_of_mem_blockTriangularGroup
    (mem_blockTriangularGroup_iff.2 (blockTriangular_of_mem_besselS hs))

/-- Conjugation by an element of the Bessel subgroup `S` maps `U` into itself. -/
theorem conj_mem_besselU_of_mem_besselS {s u : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ besselS ϱ T) (hu : u ∈ besselU ϱ T) : s * u * s⁻¹ ∈ besselU ϱ T :=
  (Subgroup.mem_normalizer_iff.1 (besselS_le_normalizer_besselU hs) u).1 hu

/-- Conjugation by an element of the Bessel subgroup `S` maps `U⁰` into itself. -/
theorem conj_mem_besselU0_of_mem_besselS {s u : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ besselS ϱ T) (hu : u ∈ besselU0 ϱ T) : s * u * s⁻¹ ∈ besselU0 ϱ T := by
  obtain ⟨hU, hF⟩ := (mem_besselU0 ϱ T).1 hu
  refine (mem_besselU0 ϱ T).2 ⟨conj_mem_besselU_of_mem_besselS hs hU,
    (mem_frameFixingSubgroup ϱ T).2 fun i j ⟨b, hb⟩ ↦ ?_⟩
  subst hb
  -- The column `f_b` of `s⁻¹ ∈ S` is that of `1` off the frame vectors, which `u` fixes, so
  -- `u s⁻¹ f_b = s⁻¹ f_b` and `s u s⁻¹ f_b = f_b`.
  have huv : ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
      ((((s⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ Pi.single (besselFrame b) 1) =
      (((s⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ Pi.single (besselFrame b) 1 := by
    refine mulVec_eq_self_of_forall fun k hk i ↦ ?_
    by_cases hkf : k ∈ Set.range besselFrame
    · exact (mem_frameFixingSubgroup ϱ T).1 hF i k hkf
    · refine absurd ?_ hk
      have hkb : k ≠ besselFrame b := fun h ↦ hkf ⟨b, h.symm⟩
      rw [mulVec_single_one, col_apply,
        apply_besselFrame_of_mem_partialUnitriangularSubgroup_of_forall (inv_mem hs) b.is_lt
          fun a ha ↦ absurd ⟨a, ha⟩ hkf,
        one_apply_ne hkb]
  refine mulVec_single_one_eq_single_one_iff.1 ?_ i
  simp only [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec]
  rw [huv, mulVec_mulVec, Subgroup.coe_inv, Units.mul_inv, one_mulVec]

/-- **`S` normalises `U⁰`.** -/
theorem besselS_le_normalizer_besselU0 :
    besselS ϱ T ≤ Subgroup.normalizer (besselU0 ϱ T : Set (unitaryGroupOf (splitGram ϱ T))) :=
  Subgroup.le_normalizer_iff.2 fun _ hs _ hu ↦ conj_mem_besselU0_of_mem_besselS hs hu

end Normalizer

/-! ### Peeling off a floor -/

section Peeling

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {a : Fin ϱ}

/-- The column `e*_a` of an element of `Q_{a+1} ∩ H_a` is that of `1` on the floors at most `a`,
except at `e_a`. -/
theorem apply_eStar_col_of_mem_partialUnitriangularSubgroup_of_mem_floorFixingSubgroup
    {s : unitaryGroupOf (splitGram ϱ T)} (hQ : s ∈ partialUnitriangularSubgroup ϱ T (a + 1))
    (hH : s ∈ floorFixingSubgroup ϱ T a) {i : BesselIndex ϱ κ} (hi : besselFloor i ≤ a)
    (hia : i ≠ .inl a) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
        (.inr (.inr a)) =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inr (.inr a)) := by
  rcases i with b | (k | ⟨⟩) | b
  · -- The row `e_b`, `b < a`, of an element of `H_a` is that of `1`.
    simp only [besselFloor_inl] at hi
    exact apply_inl_row_of_mem_floorFixingSubgroup hH
      (lt_of_le_of_ne hi fun h ↦ hia (congrArg _ (Fin.ext h))) _
  · simp only [besselFloor_x] at hi
    omega
  · simp only [besselFloor_z] at hi
    omega
  · -- The row `e*_b`, `b ≤ a`, of an element of `Q_{a+1}` is that of `1` outside the `e*_c`,
    -- `c < b`.
    simp only [besselFloor_eStar] at hi
    exact apply_eStar_of_mem_partialUnitriangularSubgroup hQ (by omega) fun c hc h ↦ by
      simp only [Sum.inr.injEq] at h
      omega

/-- The image `s e*_a` of `e*_a` under an element `s` of `Q_{a+1} ∩ H_a` vanishes on the floors
below `a`, is isotropic, and pairs with `e_a` to `1`. -/
theorem mulVec_single_eStar_mem_of_mem_partialUnitriangularSubgroup_of_mem_floorFixingSubgroup
    {s : unitaryGroupOf (splitGram ϱ T)} (hQ : s ∈ partialUnitriangularSubgroup ϱ T (a + 1))
    (hH : s ∈ floorFixingSubgroup ϱ T a) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
        Pi.single (.inr (.inr a)) 1 ∈
      {y | (∀ j, besselFloor j < a → y j = 0) ∧ star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0 ∧
        star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y = 1} := by
  refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
  · have hja : j ≠ .inl a := by rintro rfl; simp at hj
    have hjs : j ≠ .inr (.inr a) := by rintro rfl; simp at hj
    rw [mulVec_single_one, col_apply,
      apply_eStar_col_of_mem_partialUnitriangularSubgroup_of_mem_floorFixingSubgroup hQ hH hj.le
        hja,
      one_apply_ne hjs]
  · rw [(mem_unitaryGroupOf_iff_forall_dotProduct.1 s.property) _ _,
      star_single_eStar_dotProduct_splitGram_mulVec]
    simp
  · rw [star_single_inl_dotProduct_splitGram_mulVec, mulVec_single_one, col_apply,
      apply_eStar_col_of_mem_partialUnitriangularSubgroup_of_mem_floorFixingSubgroup hQ hH
        (by simp) (by simp),
      one_apply_eq]

/-- For an element `s` of `H_a` whose pivot `s_{e*_a, e_a}` is a unit `x`, the vector `x⁻¹ s e_a`
vanishes on the floors below `a`, is isotropic, and pairs with `e_a` to `1`. -/
theorem smul_mulVec_single_inl_mem_of_mem_floorFixingSubgroup {s : unitaryGroupOf (splitGram ϱ T)}
    (hH : s ∈ floorFixingSubgroup ϱ T a) {x : Rˣ}
    (hx : ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
      (.inr (.inr a)) (.inl a) = x) :
    ((x⁻¹ : Rˣ) : R) • (((s : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ Pi.single (.inl a) 1) ∈
      {y | (∀ j, besselFloor j < a → y j = 0) ∧ star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0 ∧
        star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y = 1} := by
  refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
  · rw [Pi.smul_apply, mulVec_single_one, col_apply]
    rcases j with c | (m | ⟨⟩) | c
    · have hc : (c : ℕ) < a := by simpa using hj
      rw [apply_inl_row_of_mem_floorFixingSubgroup hH hc,
        Matrix.one_apply_ne (by simp [Fin.ext_iff]; omega), smul_zero]
    · simp at hj; omega
    · simp at hj; omega
    · rw [apply_eStar_of_mem_floorFixingSubgroup hH (by simpa using hj),
        Matrix.one_apply_ne (by simp), smul_zero]
  · rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
      (mem_unitaryGroupOf_iff_forall_dotProduct.1 s.property),
      star_single_inl_dotProduct_splitGram_mulVec]
    simp
  · rw [star_single_inl_dotProduct_splitGram_mulVec, Pi.smul_apply, mulVec_single_one, col_apply,
      hx, smul_eq_mul, Units.inv_mul]

/-- If `s ∈ Q_{a+1} ∩ H_a` and `ν ∈ 𝒩_a` send `e*_a` to the same vector, then `ν⁻¹ s ∈ H_{a+1}`. -/
theorem inv_mul_mem_floorFixingSubgroup_succ {s ν : unitaryGroupOf (splitGram ϱ T)}
    (hQ : s ∈ partialUnitriangularSubgroup ϱ T (a + 1)) (hH : s ∈ floorFixingSubgroup ϱ T a)
    (hν : ν ∈ floorUnipotent ϱ T a)
    (h : ((ν : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
        Pi.single (.inr (.inr a)) 1 =
      ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
        Pi.single (.inr (.inr a)) 1) :
    ν⁻¹ * s ∈ floorFixingSubgroup ϱ T (a + 1) := by
  obtain ⟨hνH, hνN⟩ := mem_floorUnipotent.1 hν
  refine mem_floorFixingSubgroup_succ
    (mul_mem (inv_mem (unipotentBelow_le_partialUnitriangularSubgroup _ _ hνN)) hQ)
    (mul_mem (inv_mem hνH) hH) fun b hb ↦ ?_
  obtain rfl : b = a := Fin.ext hb
  refine mulVec_single_one_eq_single_one_iff.1 ?_
  rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, ← h]
  rw [mulVec_mulVec, Subgroup.coe_inv, Units.inv_mul, one_mulVec]

end Peeling

/-! ### The sum of the entries just above the diagonal of the frame block -/

section SimpleRootSum

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- The sum `σ(γ) = Σ_{a < ϱ} γ_{f_a, f_{a+1}}` of the entries just above the diagonal of the block
of `γ` on the frame `(e₀, …, e_{ϱ-1}, z)`. -/
def besselSimpleRootSum (γ : unitaryGroupOf (splitGram ϱ T)) : R :=
  ∑ a : Fin ϱ, ((γ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
    (besselFrame a.castSucc) (besselFrame a.succ)

theorem besselSimpleRootSum_def (γ : unitaryGroupOf (splitGram ϱ T)) :
    besselSimpleRootSum γ =
      ∑ a : Fin ϱ, ((γ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        (besselFrame a.castSucc) (besselFrame a.succ) := (rfl)

@[simp]
theorem besselSimpleRootSum_one : besselSimpleRootSum (1 : unitaryGroupOf (splitGram ϱ T)) = 0 := by
  rw [besselSimpleRootSum_def, Subgroup.coe_one, Units.val_one]
  exact Finset.sum_eq_zero fun a _ ↦ Matrix.one_apply_ne
    (besselFrame_injective.ne (Fin.castSucc_lt_succ (i := a)).ne)

/-- **`σ` is additive on the Bessel subgroup.** -/
theorem besselSimpleRootSum_mul {s u : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ besselS ϱ T)
    (hu : u ∈ besselS ϱ T) :
    besselSimpleRootSum (s * u) = besselSimpleRootSum s + besselSimpleRootSum u := by
  simp only [besselSimpleRootSum_def, Subgroup.coe_mul, Units.val_mul, ← Finset.sum_add_distrib]
  -- The column `f_b` of an element of `S` is that of `1` outside the earlier frame vectors, so the
  -- frame blocks of the elements of `S` are unitriangular, and the frame block of `s u` is the
  -- product of those of `s` and `u`.
  have h_col (k : BesselIndex ϱ κ) (b : Fin (ϱ + 1)) :=
    apply_besselFrame_of_mem_partialUnitriangularSubgroup_of_forall hu b.isLt (k := k)
  have h_block := submatrix_mul_of_apply_eq_one_apply
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) _ besselFrame
    besselFrame_injective h_col
  -- One step above the diagonal, the product of unitriangular matrices adds the entries.
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simpa only [← h_block, submatrix_apply] using
    (blockUnitriangular_submatrix_besselFrame_of_mem_besselS hs).mul_apply_of_covBy
      (blockUnitriangular_submatrix_besselFrame_of_mem_besselS hu) (i := a.castSucc)
      (j := a.succ) (by simp)

/-- `σ(s ^ n) = n σ(s)` on the Bessel subgroup. -/
theorem besselSimpleRootSum_pow {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ besselS ϱ T)
    (n : ℕ) : besselSimpleRootSum (s ^ n) = n * besselSimpleRootSum s := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, besselSimpleRootSum_mul (pow_mem hs n) hs, ih]; push_cast; ring

/-- `σ(s⁻¹) = -σ(s)` on the Bessel subgroup. -/
theorem besselSimpleRootSum_inv {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ besselS ϱ T) :
    besselSimpleRootSum s⁻¹ = -besselSimpleRootSum s := by
  have h := besselSimpleRootSum_mul hs (inv_mem hs)
  rw [mul_inv_cancel, besselSimpleRootSum_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- `σ` vanishes on `H`, whose columns at the frame vectors are those of `1`. -/
theorem besselSimpleRootSum_eq_zero_of_mem_besselH {h : unitaryGroupOf (splitGram ϱ T)}
    (hh : h ∈ besselH ϱ T) : besselSimpleRootSum h = 0 := by
  rw [besselSimpleRootSum_def]
  exact Finset.sum_eq_zero fun a _ ↦ ((mem_floorFixingSubgroup ϱ T).1 hh _ _ (by simp)).trans
    (Matrix.one_apply_ne (besselFrame_injective.ne (Fin.castSucc_lt_succ (i := a)).ne))

/-- Right multiplication by a frame-fixing isometry preserves `σ`. -/
theorem besselSimpleRootSum_mul_of_mem_frameFixingSubgroup (u : unitaryGroupOf (splitGram ϱ T))
    {h : unitaryGroupOf (splitGram ϱ T)} (hh : h ∈ frameFixingSubgroup ϱ T) :
    besselSimpleRootSum (u * h) = besselSimpleRootSum u := by
  have hcol := congrArg
    (((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) * ·)
    (mem_frameFixingSubgroup_iff_mul_frameColumns.1 hh)
  rw [← Matrix.mul_assoc, Matrix.mul_submatrix_one (Equiv.refl _) besselFrame,
    Matrix.mul_submatrix_one (Equiv.refl _) besselFrame] at hcol
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simpa only [Subgroup.coe_mul, Units.val_mul, submatrix_apply, Function.comp_apply,
    Equiv.refl_symm, Equiv.coe_refl, id_eq] using congrFun₂ hcol (besselFrame a.castSucc) a.succ

omit [StarRing R] in
variable (ϱ T) in
/-- The matrix `C = Σ_{a < ϱ} (E_{f_{a+1}, f_a} + E_{e*_a, f_{a+1}} J)`, where `J` is the Gram
matrix of the split form, `E_{i, j}` the matrix unit and `f` the frame `(e₀, …, e_{ϱ-1}, z)`. Its
trace against an isometry `u` of the split form is `σ(u) + star σ(u⁻¹)`
(`TauCeti.trace_besselTraceMatrix_mul`). -/
def besselTraceMatrix : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R :=
  ∑ a : Fin ϱ, (single (besselFrame a.succ) (besselFrame a.castSucc) 1 +
    single (.inr (.inr a)) (besselFrame a.succ) 1 * splitGram ϱ T)

omit [StarRing R] in
theorem besselTraceMatrix_def :
    besselTraceMatrix ϱ T = ∑ a : Fin ϱ, (single (besselFrame a.succ) (besselFrame a.castSucc) 1 +
      single (.inr (.inr a)) (besselFrame a.succ) 1 * splitGram ϱ T) := (rfl)

/-- **`σ(u) + star σ(u⁻¹)` is a trace.** For every isometry `u` of the split form,
`tr(C u) = σ(u) + star σ(u⁻¹)` for the fixed matrix `C = TauCeti.besselTraceMatrix ϱ T`. -/
theorem trace_besselTraceMatrix_mul (u : unitaryGroupOf (splitGram ϱ T)) :
    trace (besselTraceMatrix ϱ T *
      ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)) =
      besselSimpleRootSum u + star (besselSimpleRootSum u⁻¹) := by
  -- `J u = star (u⁻¹) J`, and the column `e*_a` of `X J` is the column `e_a` of `X`.
  have hJ : splitGram ϱ T *
      ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      star (((u⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) * splitGram ϱ T := by
    simpa using mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf (u⁻¹).property
  simp only [besselTraceMatrix_def, Finset.sum_mul, add_mul, Matrix.mul_assoc, trace_sum,
    trace_add, trace_single_mul, one_smul, hJ, Finset.sum_add_distrib, besselSimpleRootSum_def,
    star_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- On the Bessel subgroup, `tr(C s) = σ(s) - star σ(s)` for `C = TauCeti.besselTraceMatrix ϱ T`. -/
theorem trace_besselTraceMatrix_mul_of_mem_besselS {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ besselS ϱ T) :
    trace (besselTraceMatrix ϱ T *
      ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)) =
      besselSimpleRootSum s - star (besselSimpleRootSum s) := by
  rw [trace_besselTraceMatrix_mul, besselSimpleRootSum_inv hs, star_neg, sub_eq_add_neg]

section map

variable {S : Type*} [CommRing S] [StarRing S] {T' : Matrix (κ ⊕ Unit) (κ ⊕ Unit) S}
  {f : R →+* S} {γ : unitaryGroupOf (splitGram ϱ T)} {u : unitaryGroupOf (splitGram ϱ T')}

/-- An isometry whose matrix is the entrywise image of an element of `Q_l` under a ring map lies
in `Q_l`. -/
theorem mem_partialUnitriangularSubgroup_of_coe_eq_map {l : ℕ}
    (hmat : ((u : GL (BesselIndex ϱ κ) S) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) S) =
      ((γ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).map f)
    (hγ : γ ∈ partialUnitriangularSubgroup ϱ T l) : u ∈ partialUnitriangularSubgroup ϱ T' l := by
  refine mem_partialUnitriangularSubgroup.mpr fun i j hji hj ↦ ?_
  rw [hmat, Matrix.map_apply, mem_partialUnitriangularSubgroup.mp hγ i j hji hj]
  simp [Matrix.one_apply]

/-- The simple-root sum of an isometry whose matrix is the entrywise image of that of `γ` under a
ring map is the image of the simple-root sum of `γ`. -/
theorem besselSimpleRootSum_eq_of_coe_eq_map
    (hmat : ((u : GL (BesselIndex ϱ κ) S) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) S) =
      ((γ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).map f) :
    besselSimpleRootSum u = f (besselSimpleRootSum γ) := by
  simp only [besselSimpleRootSum_def, map_sum, hmat, Matrix.map_apply]

end map

/-- A change of frame by an invertible diagonal matrix carries `Q_l` of one split form onto `Q_l`
of the other: if `d = diag t` pulls `splitGram ϱ T` back to `splitGram ϱ T'`, then `d⁻¹ g d` lies
in `partialUnitriangularSubgroup ϱ T' l` exactly when `g` lies in
`partialUnitriangularSubgroup ϱ T l`. -/
theorem frameEquiv_diagonal_mem_partialUnitriangularSubgroup_iff
    {T' : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {t : BesselIndex ϱ κ → Rˣ}
    (h : star ((GeneralLinearGroup.diagonal t : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) * splitGram ϱ T *
      (GeneralLinearGroup.diagonal t : GL (BesselIndex ϱ κ) R) = splitGram ϱ T')
    {l : ℕ} {g : unitaryGroupOf (splitGram ϱ T)} :
    unitaryGroupOf.frameEquiv h g ∈ partialUnitriangularSubgroup ϱ T' l ↔
      g ∈ partialUnitriangularSubgroup ϱ T l := by
  simp only [mem_partialUnitriangularSubgroup]
  refine forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [unitaryGroupOf.coe_frameEquiv, diagGL_inv_mul_mul_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp only [one_apply_eq, mul_comm _ (t i : R), ← mul_assoc, Units.mul_inv, one_mul]
  · simp only [one_apply_ne hij, Units.mul_right_eq_zero, Units.mul_left_eq_zero]

end SimpleRootSum

end TauCeti
