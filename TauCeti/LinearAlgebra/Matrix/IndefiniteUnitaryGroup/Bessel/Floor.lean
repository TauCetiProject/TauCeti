/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubringCongruence
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import TauCeti.Data.Matrix.Commute
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Determinant.FrameGram

/-!
# Floor groups, Weyl elements and the Bessel subgroup of the split unitary group

Let `R` be a commutative ring with involution and `G_T` the unitary group of the split form
`TauCeti.splitGram ϱ T` on the basis `e₀, …, e_{ϱ-1}, x_i (i ∈ κ), z, e*₀, …, e*_{ϱ-1}`, whose
vectors carry a level and a floor (`TauCeti.splitLevel`, `TauCeti.besselFloor`). This file
defines the subgroups of `G_T` along which the hyperbolic pairs are removed one floor at a time,
and proves the first properties of these groups that a Bruhat decomposition of `G_T` relative to
the unipotent Bessel group `U = TauCeti.besselU ϱ T` rests on:

* the tower of floor groups: the fixers `H_l` of the floors below `l` decrease, the groups
  `𝒩_{<l}` (`TauCeti.unipotentBelow`) increase to `U`, and the groups `Q_l`
  (`TauCeti.partialUnitriangularSubgroup`) decrease to `U` and contain `U` and `H_l`;
* the leading principal minors `δ_j` of the frame Gram matrix (`Matrix.frameMinor`) are invariant
  under `γ ↦ s⁻¹ γ s'` for `s, s' ∈ Q_l` and `j ≤ l`, hence constant on the double cosets `U γ U`;
* the Weyl elements `w_p` (`TauCeti.splitWeylElement`), which exchange `e_a` and `e*_a` up to
  units for `a < l`, have `δ_j(w_p) = p₀ ⋯ p_{j-1}` for `j ≤ l ≤ ϱ` and commute with `H_l`;
* the Bessel subgroup `S = Q_{ϱ+1}` (`TauCeti.besselS`) normalises `U` and `U⁰`;
* the sum `σ` of the entries just above the diagonal of the frame block
  (`TauCeti.besselSimpleRootSum`) is additive on `S` and vanishes on `H = H_{ϱ+1}`
  (`TauCeti.besselH`), and `σ(u) + star σ(u⁻¹)` is the trace of `C u` for a fixed matrix `C`
  (`TauCeti.besselTraceMatrix`);
* for a subring `𝒪` and a unit `g`, the `h ∈ H` with `h y ∈ U K_𝒪(g)` form a single right coset
  of `H ∩ K_𝒪(g)` when there is one, where `K_𝒪(g)` (`TauCeti.besselCongruenceSubgroup`) is the
  principal congruence subgroup of `G_T` of level `g` over `𝒪`.

## Main definitions

* `TauCeti.unipotentBelow ϱ T l`: the group `𝒩_{<l}` of isometries that are block unitriangular
  when the basis vectors of floor below `l` keep their level and the others get level `ϱ`.
* `TauCeti.floorUnipotent ϱ T l`: the group `𝒩_l = H_l ∩ 𝒩_{<l+1}`.
* `TauCeti.partialUnitriangularSubgroup ϱ T l`: the group `Q_l`; for `l ≤ ϱ + 1` it consists of the
  isometries `g` with `g f_b - f_b ∈ ⟨e_c : c < b⟩` for the frame vectors `f_b`, `b < l`
  (`TauCeti.mem_partialUnitriangularSubgroup_iff_frame`), and for `l ≥ ϱ + 2` it is `U`.
* `TauCeti.besselS ϱ T`, `TauCeti.besselH ϱ T`: the Bessel subgroup `S = Q_{ϱ+1}` and the group
  `H = H_{ϱ+1}` of isometries fixing every `e_a`, `e*_a` and `z`.
* `TauCeti.splitWeylElement l p T`: the Weyl element `w_p` with `e_a ↦ p_a e*_a` and
  `e*_a ↦ (star p_a)⁻¹ e_a` for `a < l`, fixing the other basis vectors.
* `TauCeti.splitWeylRatio l p q`: the diagonal of `w_q⁻¹ w_p`.
* `TauCeti.besselSimpleRootSum γ`: the sum `σ(γ)` of the entries `γ_{f_a, f_{a+1}}`.
* `TauCeti.besselTraceMatrix ϱ T`: the matrix `C` with `tr(C u) = σ(u) + star σ(u⁻¹)`.
* `Matrix.frameMinor T γ j`: the leading principal minor `δ_j(γ)` of the frame Gram matrix.
* `TauCeti.besselCongruenceSubgroup ϱ T 𝒪 g`: the subgroup `K_𝒪(g)` of `G_T`.

## Main results

* `TauCeti.floorFixingSubgroup_antitone`, `TauCeti.unipotentBelow_monotone`,
  `TauCeti.partialUnitriangularSubgroup_antitone` and the extreme cases
  `TauCeti.floorFixingSubgroup_zero`, `TauCeti.floorFixingSubgroup_eq_bot`,
  `TauCeti.unipotentBelow_eq_besselU`, `TauCeti.partialUnitriangularSubgroup_eq_besselU`.
* `TauCeti.besselU_le_partialUnitriangularSubgroup`,
  `TauCeti.floorFixingSubgroup_le_partialUnitriangularSubgroup`: `U ⊆ Q_l` and `H_l ⊆ Q_l`;
  `TauCeti.unipotentBelow_le_besselU`, `TauCeti.unipotentBelow_le_partialUnitriangularSubgroup`:
  `𝒩_{<l} ⊆ U ⊆ Q_{l'}`.
* `TauCeti.disjoint_floorFixingSubgroup_unipotentBelow`: `H_l ∩ 𝒩_{<l}` is trivial;
  `TauCeti.prod_ofFn_mem_unipotentBelow`: a product `x₀ ⋯ x_{j-1}` with `x_l ∈ 𝒩_l` lies in
  `𝒩_{<j}`; `TauCeti.mem_floorFixingSubgroup_succ`: an element of `Q_{l+1} ∩ H_l` that fixes `e*_l`
  lies in `H_{l+1}`; `TauCeti.mem_partialUnitriangularSubgroup_succ_of_mem_floorFixingSubgroup`: an
  element of `H_a` that fixes `e_a` lies in `Q_{a+1}`;
  `TauCeti.eq_one_of_mem_besselU_of_forall_apply_eStar`: an element of `U` fixing every `e*_b` is
  `1`.
* `TauCeti.frameMinor_inv_mul_mul`: `δ_j(s⁻¹ γ s') = δ_j(γ)` for `s, s' ∈ Q_l` and `j ≤ l`;
  `TauCeti.frameMinor_inv_mul_mul_of_mem_besselU` is the case of `U`.
* `TauCeti.frameMinor_splitWeylElement`, `TauCeti.commute_splitWeylElement`: the leading minors
  of `w_p`, and `w_p` commutes with `H_l`; `TauCeti.splitWeylElement_inv`: `w_p⁻¹ = w_{star p}`;
  `TauCeti.splitWeylElement_congr`: `w_p` depends only on the `p_a` with `a < l`;
  `TauCeti.inv_splitWeylElement_mul_splitWeylElement_succ_mem_floorFixingSubgroup`,
  `TauCeti.inv_splitWeylElement_mul_splitWeylElement_succ_mulVec_single_inl`: the quotient of the
  Weyl elements of the first `a` and `a + 1` pairs fixes the floors below `a` and sends `e_a` to
  `p_a e*_a`.
* `TauCeti.coe_inv_splitWeylElement_mul_splitWeylElement`: the quotient `w_q⁻¹ w_p` of two Weyl
  elements of the first `l` pairs is diagonal, with entries `p_a / q_a` at `e_a` and
  `star (q_a / p_a)` at `e*_a` for `a < l`, and `1` elsewhere.
* `TauCeti.frameMinor_inv_mul_splitWeylElement_mul_mul`: for `u, u' ∈ U`, `σ ∈ H_l` and
  `j ≤ min(l + 1, ϱ)`, `δ_j(u⁻¹ w_p σ u')` is the product of the `p_a`, `a < min(j, l)`, times the
  pivot `σ_{e*_l, e_l}` when `j = l + 1`; `TauCeti.splitWeylElement_mul_apply_inl`: `w_p σ` sends
  `e_c` to `p_c e*_c` for `c < l`.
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
* `TauCeti.besselSimpleRootSum_mul`, `TauCeti.besselSimpleRootSum_inv`,
  `TauCeti.besselSimpleRootSum_eq_zero_of_mem_besselH`: `σ` is additive on `S` and vanishes on `H`.
* `TauCeti.trace_besselTraceMatrix_mul`: `tr(C u) = σ(u) + star σ(u⁻¹)` for every `u ∈ G_T`, and
  `TauCeti.trace_besselTraceMatrix_mul_of_mem_besselS`: `tr(C s) = σ(s) - star σ(s)` on `S`.
* `TauCeti.mem_besselCongruenceSubgroup_one`: `K_𝒪(1)` is the group of isometries that, with
  their inverses, have entries in `𝒪`; `TauCeti.splitWeylElement_mem_besselCongruenceSubgroup_one`:
  `w_p ∈ K_𝒪(1)` when the `p_a` are units of a subring `𝒪` stable under the involution.
* `TauCeti.mul_inv_mem_besselCongruenceSubgroup`: if `u h y` and `u' h' y` lie in `K_𝒪(g)` with
  `u, u' ∈ U` and `h, h' ∈ H`, then `h' h⁻¹ ∈ K_𝒪(g)`.
* `TauCeti.setOf_exists_mul_mem_besselCongruenceSubgroup_eq`: given one `h₀ ∈ H` with
  `h₀ y ∈ U K_𝒪(g)`, the `h ∈ H` with `h y ∈ U K_𝒪(g)` form the right coset `(H ∩ K_𝒪(g)) h₀`.

## References

The definitions of `𝒩_{<l}`, `𝒩_l`, `Q_l`, the Weyl elements and `σ`, and the plan of the proofs,
follow the Lean project grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), file `src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean` (declarations
`New.Shape.Form.unipotentBelow`, `New.Floors.FloorGroups.floorUnipotent`,
`New.Shape.Form.partialUnitriangularGroup`, `New.Floors.FloorGroups.weylElem`,
`New.Floors.FloorGroups.leadingMinor_frameGram_partialUnitriangularGroup_mul`,
`New.Floors.FloorGroups.leadingMinor_frameGram_weylElem`, `New.Floors.FloorGroups.commute_weylElem`,
`New.simpleRootSum`, `New.simpleRootSum_mul`, `New.besselS_le_normalizer_besselU`,
`New.besselH_apply_eq_or`, `New.mem_unitaryLevel_of_besselU_mul`,
`New.div_mem_unitaryLevel_of_besselU_mul`, `New.Floors.FloorGroups.unipotentBelow_le_besselU`,
`New.Floors.FloorGroups.unipotentBelow_le_partialUnitriangularGroup`,
`New.Floors.FloorGroups.eq_one_of_mem_floorGroup_inf`), and file
`src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean` (declarations
`New.Floors.FloorGroups.prod_ofFn_mem_unipotentBelow`,
`New.Floors.FloorGroups.inv_mul_mem_floorGroup_succ`,
`New.Floors.FloorGroups.besselS_le_normalizer_besselU0`). The leading minors of `w_p σ`, the
dependence of `w_p` on its parameters and the integrality of `w_p` follow the file
`src/Lib/DiscreteSeries/Bruhat/BigCell.lean` (declarations `New.Filling.coe_weylElem_mul`,
`New.Filling.frameGram_weylElem_mul`, `New.Filling.leadingMinor_weylElem_mul`,
`New.Filling.weylElem_congr`, `New.Filling.weylOn_mem_intGL`), as does the triviality of an
element of `U` fixing every `e*_b`, which is used there.
The quotient of two Weyl elements follows the file `src/New/Spanning/Frames/Lengths.lean`
(declarations `New.Floors.weylRatio`, `New.Floors.coe_weylRatio`), and the matrix `C` and its trace
formula the file `src/Lib/DiscreteSeries/Bessel/SchurBound.lean` (declarations
`New.Filling.besselCharMatrix` and `New.Filling.trace_besselCharMatrix_mul`).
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

/-- An element of `U` that fixes every `e*_b` is `1`: by the isometry property its rows at the
`e_b` are those of `1`, so it fixes the `e_b` too and lies in `H_ϱ ∩ 𝒩_{<ϱ}`. -/
theorem eq_one_of_mem_besselU_of_forall_apply_eStar {y : unitaryGroupOf (splitGram ϱ T)}
    (hy : y ∈ besselU ϱ T)
    (h : ∀ (b : Fin ϱ) (i : BesselIndex ϱ κ),
      ((y : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
        (.inr (.inr b)) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inr (.inr b))) :
    y = 1 := by
  refine Subgroup.disjoint_def.1 (disjoint_floorFixingSubgroup_unipotentBelow ϱ)
    ((mem_floorFixingSubgroup ϱ T).2 fun i k hk ↦ ?_) ((unipotentBelow_eq_besselU le_rfl).ge hy)
  rcases k with b | (m | ⟨⟩) | b
  · by_cases hi : (b : ℕ) ≤ splitLevel i
    · exact (mem_besselU_iff_forall_le ϱ T).1 hy i _ (by simpa using hi)
    · obtain ⟨c, rfl⟩ := exists_eq_inl_of_splitLevel_lt (not_le.1 hi) b.is_lt.le
      exact apply_inl_row_of_forall_apply_eStar (h c) _
  · simp at hk
  · simp at hk
  · exact h b i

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

end FrameMinor

end Matrix

namespace TauCeti

open Matrix

section FrameMinor

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- For `s ∈ Q_l` and `j ≤ l`, the column of `s` at each of the first `j` frame vectors `f_b` is
that of `1` outside the rows `f_a` with `a < b`. -/
private theorem apply_besselFrame_castLE_of_mem_partialUnitriangularSubgroup {l j : ℕ}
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

end FrameMinor

/-! ### Weyl elements -/

section Weyl

variable {R : Type*} [CommRing R] [StarRing R] (ϱ : ℕ) {μ : Type*} [DecidableEq μ]

/-- The matrix of the Weyl element of the first `l` hyperbolic pairs with parameters `p`: it sends
`e_a ↦ p_a e*_a` and `e*_a ↦ (star p_a)⁻¹ e_a` for `a < l`, and fixes the other basis vectors. -/
def splitWeylMatrix (l : ℕ) (p : Fin ϱ → Rˣ) : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R :=
  fromBlocks (diagonal fun a ↦ if (a : ℕ) < l then 0 else 1)
    (fromCols 0 (diagonal fun a ↦ if (a : ℕ) < l then (((star (p a))⁻¹ : Rˣ) : R) else 0))
    (fromRows 0 (diagonal fun a ↦ if (a : ℕ) < l then (p a : R) else 0))
    (fromBlocks 1 0 0 (diagonal fun a ↦ if (a : ℕ) < l then 0 else 1))

variable {ϱ} (l : ℕ) (p : Fin ϱ → Rˣ)

@[simp] lemma splitWeylMatrix_inl_inl (a b : Fin ϱ) :
    splitWeylMatrix (μ := μ) ϱ l p (.inl a) (.inl b) =
      diagonal (fun a : Fin ϱ ↦ if (a : ℕ) < l then (0 : R) else 1) a b := (rfl)
@[simp] lemma splitWeylMatrix_inl_middle (a : Fin ϱ) (j : μ) :
    splitWeylMatrix ϱ l p (.inl a) (.inr (.inl j)) = 0 := (rfl)
@[simp] lemma splitWeylMatrix_inl_eStar (a b : Fin ϱ) :
    splitWeylMatrix (μ := μ) ϱ l p (.inl a) (.inr (.inr b)) =
      diagonal (fun a : Fin ϱ ↦ if (a : ℕ) < l then (((star (p a))⁻¹ : Rˣ) : R) else 0) a b :=
  (rfl)
@[simp] lemma splitWeylMatrix_middle_inl (i : μ) (b : Fin ϱ) :
    splitWeylMatrix ϱ l p (.inr (.inl i)) (.inl b) = 0 := (rfl)
@[simp] lemma splitWeylMatrix_middle_middle (i j : μ) :
    splitWeylMatrix ϱ l p (.inr (.inl i)) (.inr (.inl j)) = (1 : Matrix μ μ R) i j := (rfl)
@[simp] lemma splitWeylMatrix_middle_eStar (i : μ) (b : Fin ϱ) :
    splitWeylMatrix ϱ l p (.inr (.inl i)) (.inr (.inr b)) = 0 := (rfl)
@[simp] lemma splitWeylMatrix_eStar_inl (a b : Fin ϱ) :
    splitWeylMatrix (μ := μ) ϱ l p (.inr (.inr a)) (.inl b) =
      diagonal (fun a : Fin ϱ ↦ if (a : ℕ) < l then (p a : R) else 0) a b := (rfl)
@[simp] lemma splitWeylMatrix_eStar_middle (a : Fin ϱ) (j : μ) :
    splitWeylMatrix ϱ l p (.inr (.inr a)) (.inr (.inl j)) = 0 := (rfl)
@[simp] lemma splitWeylMatrix_eStar_eStar (a b : Fin ϱ) :
    splitWeylMatrix (μ := μ) ϱ l p (.inr (.inr a)) (.inr (.inr b)) =
      diagonal (fun a : Fin ϱ ↦ if (a : ℕ) < l then (0 : R) else 1) a b := (rfl)

/-- Outside the exchanged pairs, the column `e_b` of the Weyl matrix is that of `1`. -/
theorem splitWeylMatrix_apply_inl_of_not_lt {b : Fin ϱ} (hb : ¬(b : ℕ) < l) (i : SplitIndex ϱ μ) :
    splitWeylMatrix ϱ l p i (.inl b) =
      (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) i (.inl b) := by
  rcases i with a | j | a <;> simp [diagonal_apply, Matrix.one_apply] <;> grind

/-- Outside the exchanged pairs, the row `e_a` of the Weyl matrix is that of `1`. -/
theorem splitWeylMatrix_inl_apply_of_not_lt {a : Fin ϱ} (ha : ¬(a : ℕ) < l) (j : SplitIndex ϱ μ) :
    splitWeylMatrix ϱ l p (.inl a) j =
      (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) (.inl a) j := by
  rcases j with b | k | b <;> simp [diagonal_apply, Matrix.one_apply] <;> grind

/-- Outside the exchanged pairs, the column `e*_b` of the Weyl matrix is that of `1`. -/
theorem splitWeylMatrix_apply_eStar_of_not_lt {b : Fin ϱ} (hb : ¬(b : ℕ) < l)
    (i : SplitIndex ϱ μ) :
    splitWeylMatrix ϱ l p i (.inr (.inr b)) =
      (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) i (.inr (.inr b)) := by
  rcases i with a | j | a <;> simp [diagonal_apply, Matrix.one_apply] <;> grind

/-- Outside the exchanged pairs, the row `e*_a` of the Weyl matrix is that of `1`. -/
theorem splitWeylMatrix_eStar_apply_of_not_lt {a : Fin ϱ} (ha : ¬(a : ℕ) < l)
    (j : SplitIndex ϱ μ) :
    splitWeylMatrix ϱ l p (.inr (.inr a)) j =
      (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) (.inr (.inr a)) j := by
  rcases j with b | k | b <;> simp [diagonal_apply, Matrix.one_apply] <;> grind

/-- A column of the middle block of the Weyl matrix is that of `1`. -/
theorem splitWeylMatrix_apply_middle (i : SplitIndex ϱ μ) (j : μ) :
    splitWeylMatrix ϱ l p i (.inr (.inl j)) =
      (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) i (.inr (.inl j)) := by
  rcases i with a | k | a <;> simp [Matrix.one_apply]

/-- A row of the middle block of the Weyl matrix is that of `1`. -/
theorem splitWeylMatrix_middle_apply (i : μ) (j : SplitIndex ϱ μ) :
    splitWeylMatrix ϱ l p (.inr (.inl i)) j =
      (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) (.inr (.inl i)) j := by
  rcases j with b | k | b <;> simp [Matrix.one_apply]

/-- The conjugate transpose of the Weyl matrix is the Weyl matrix with the inverse parameters. -/
theorem star_splitWeylMatrix :
    star (splitWeylMatrix (μ := μ) ϱ l p) = splitWeylMatrix ϱ l fun a ↦ (p a)⁻¹ := by
  ext (a | i | a) (b | j | b) <;>
    simp [Matrix.star_apply, diagonal_apply, Matrix.one_apply, eq_comm, apply_ite star] <;>
    split_ifs <;> simp_all

/-- The Weyl matrix of the first `l` pairs depends only on the parameters `p_a` with `a < l`. -/
theorem splitWeylMatrix_congr {q : Fin ϱ → Rˣ} (h : ∀ a : Fin ϱ, (a : ℕ) < l → p a = q a) :
    splitWeylMatrix (μ := μ) ϱ l p = splitWeylMatrix ϱ l q := by
  ext (a | i | a) (b | j | b) <;> simp only [splitWeylMatrix_inl_inl, splitWeylMatrix_inl_middle,
    splitWeylMatrix_inl_eStar, splitWeylMatrix_middle_inl, splitWeylMatrix_middle_middle,
    splitWeylMatrix_middle_eStar, splitWeylMatrix_eStar_inl, splitWeylMatrix_eStar_middle,
    splitWeylMatrix_eStar_eStar, diagonal_apply] <;> split_ifs <;> simp_all

omit [DecidableEq μ] in
/-- The diagonal of the quotient `w_q⁻¹ w_p` of two Weyl matrices of the first `l` pairs: the
entry at `e_a` is `p_a / q_a` and the entry at `e*_a` is `star (q_a / p_a)` for `a < l`, and every
other entry is `1`. -/
def splitWeylRatio (p q : Fin ϱ → Rˣ) : SplitIndex ϱ μ → R :=
  Sum.elim (fun a ↦ if (a : ℕ) < l then ((p a / q a : Rˣ) : R) else 1)
    (Sum.elim (fun _ ↦ 1) fun a ↦ if (a : ℕ) < l then star ((q a / p a : Rˣ) : R) else 1)

omit [DecidableEq μ] in
@[simp] lemma splitWeylRatio_inl (q : Fin ϱ → Rˣ) (a : Fin ϱ) :
    splitWeylRatio (μ := μ) l p q (.inl a) = if (a : ℕ) < l then ((p a / q a : Rˣ) : R) else 1 :=
  (rfl)
omit [DecidableEq μ] in
@[simp] lemma splitWeylRatio_middle (q : Fin ϱ → Rˣ) (i : μ) :
    splitWeylRatio l p q (.inr (.inl i)) = 1 := (rfl)
omit [DecidableEq μ] in
@[simp] lemma splitWeylRatio_eStar (q : Fin ϱ → Rˣ) (a : Fin ϱ) :
    splitWeylRatio (μ := μ) l p q (.inr (.inr a)) =
      if (a : ℕ) < l then star ((q a / p a : Rˣ) : R) else 1 := (rfl)

variable [Fintype μ]

/-- For a subring `𝒪` stable under `star`, the Weyl matrix of the first `l` pairs has entries in
`𝒪` when `p_a` and `p_a⁻¹` lie in `𝒪` for `a < l`. -/
theorem splitWeylMatrix_mem_matrix {𝒪 : Subring R} (h𝒪 : ∀ x ∈ 𝒪, star x ∈ 𝒪)
    (hp : ∀ a : Fin ϱ, (a : ℕ) < l → (p a : R) ∈ 𝒪 ∧ (((p a)⁻¹ : Rˣ) : R) ∈ 𝒪) :
    splitWeylMatrix (μ := μ) ϱ l p ∈ 𝒪.matrix := by
  refine Subring.mem_matrix.2 fun i j ↦ ?_
  rcases i with a | i | a <;> rcases j with b | j | b <;>
    simp only [splitWeylMatrix_inl_inl, splitWeylMatrix_inl_middle,
    splitWeylMatrix_inl_eStar, splitWeylMatrix_middle_inl, splitWeylMatrix_middle_middle,
    splitWeylMatrix_middle_eStar, splitWeylMatrix_eStar_inl, splitWeylMatrix_eStar_middle,
    splitWeylMatrix_eStar_eStar, diagonal_apply, Matrix.one_apply] <;>
    (try split_ifs) <;> simp_all [Units.coe_star_inv]

/-- Left multiplication by the Weyl matrix, in the row `e_a`. -/
theorem splitWeylMatrix_mul_apply_inl (M : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) (a : Fin ϱ)
    (k : SplitIndex ϱ μ) :
    (splitWeylMatrix (μ := μ) ϱ l p * M) (.inl a) k =
      if (a : ℕ) < l then (((star (p a))⁻¹ : Rˣ) : R) * M (.inr (.inr a)) k
      else M (.inl a) k := by
  by_cases ha : (a : ℕ) < l <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, diagonal_apply, ha]

/-- Left multiplication by the Weyl matrix, in a row of the middle block. -/
theorem splitWeylMatrix_mul_apply_middle (M : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) (i : μ)
    (k : SplitIndex ϱ μ) :
    (splitWeylMatrix (μ := μ) ϱ l p * M) (.inr (.inl i)) k = M (.inr (.inl i)) k := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Left multiplication by the Weyl matrix, in the row `e*_a`. -/
theorem splitWeylMatrix_mul_apply_eStar (M : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) (a : Fin ϱ)
    (k : SplitIndex ϱ μ) :
    (splitWeylMatrix (μ := μ) ϱ l p * M) (.inr (.inr a)) k =
      if (a : ℕ) < l then (p a : R) * M (.inl a) k else M (.inr (.inr a)) k := by
  by_cases ha : (a : ℕ) < l <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, diagonal_apply, ha]

/-- Right multiplication by the Weyl matrix, in the column `e_b`. -/
theorem mul_splitWeylMatrix_apply_inl (M : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R)
    (i : SplitIndex ϱ μ) (b : Fin ϱ) :
    (M * splitWeylMatrix (μ := μ) ϱ l p) i (.inl b) =
      if (b : ℕ) < l then M i (.inr (.inr b)) * (p b : R) else M i (.inl b) := by
  by_cases hb : (b : ℕ) < l <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, diagonal_apply, hb]

/-- Right multiplication by the Weyl matrix, in a column of the middle block. -/
theorem mul_splitWeylMatrix_apply_middle (M : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R)
    (i : SplitIndex ϱ μ) (j : μ) :
    (M * splitWeylMatrix (μ := μ) ϱ l p) i (.inr (.inl j)) = M i (.inr (.inl j)) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Right multiplication by the Weyl matrix, in the column `e*_b`. -/
theorem mul_splitWeylMatrix_apply_eStar (M : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R)
    (i : SplitIndex ϱ μ) (b : Fin ϱ) :
    (M * splitWeylMatrix (μ := μ) ϱ l p) i (.inr (.inr b)) =
      if (b : ℕ) < l then M i (.inl b) * (((star (p b))⁻¹ : Rˣ) : R)
      else M i (.inr (.inr b)) := by
  by_cases hb : (b : ℕ) < l <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, diagonal_apply, hb]

/-- The Weyl matrix with the conjugate parameters is the inverse of the Weyl matrix. -/
theorem splitWeylMatrix_mul_splitWeylMatrix_star :
    splitWeylMatrix (μ := μ) ϱ l p * splitWeylMatrix ϱ l (star p) = 1 := by
  have key (a : Fin ϱ) : star (((p a)⁻¹ : Rˣ) : R) * star (p a : R) = 1 := by
    simpa using Units.inv_mul (star (p a))
  ext (a | i | a) k
  · rw [splitWeylMatrix_mul_apply_inl]
    by_cases ha : (a : ℕ) < l <;> rcases k with b | j | b <;>
      simp [ha, diagonal_apply, Matrix.one_apply, key]
  · rw [splitWeylMatrix_mul_apply_middle]
    rcases k with b | j | b <;> simp [Matrix.one_apply]
  · rw [splitWeylMatrix_mul_apply_eStar]
    by_cases ha : (a : ℕ) < l <;> rcases k with b | j | b <;>
      simp [ha, diagonal_apply, Matrix.one_apply]

/-- The Weyl matrix is an isometry of the split form, for every middle block `T`. -/
theorem star_splitWeylMatrix_mul_splitGram_mul_splitWeylMatrix (T : Matrix μ μ R) :
    star (splitWeylMatrix ϱ l p) * splitGram ϱ T * splitWeylMatrix ϱ l p = splitGram ϱ T := by
  have key (a : Fin ϱ) : star (p a : R) * star (((p a)⁻¹ : Rˣ) : R) = 1 := by
    simpa using Units.mul_inv (star (p a))
  ext (a | i | a) k
  · rw [Matrix.mul_assoc, star_splitWeylMatrix, splitWeylMatrix_mul_apply_inl,
      splitGram_mul_apply_eStar, splitGram_mul_apply_inl]
    by_cases ha : (a : ℕ) < l <;> rcases k with b | j | b <;>
      simp [ha, diagonal_apply, Matrix.one_apply, key]
  · rw [Matrix.mul_assoc, star_splitWeylMatrix, splitWeylMatrix_mul_apply_middle,
      splitGram_mul_apply_middle]
    rcases k with b | j | b <;> simp [Matrix.one_apply]
  · rw [Matrix.mul_assoc, star_splitWeylMatrix, splitWeylMatrix_mul_apply_eStar,
      splitGram_mul_apply_inl, splitGram_mul_apply_eStar]
    by_cases ha : (a : ℕ) < l <;> rcases k with b | j | b <;>
      simp [ha, diagonal_apply, Matrix.one_apply]

/-- The quotient `w_q⁻¹ w_p` of two Weyl matrices of the first `l` pairs is diagonal: `w_p` sends
`e_a` to `p_a e*_a` and `w_q⁻¹` sends `e*_a` back to `q_a⁻¹ e_a`, and similarly for `e*_a`. -/
theorem splitWeylMatrix_star_mul_splitWeylMatrix (q : Fin ϱ → Rˣ) :
    splitWeylMatrix (μ := μ) ϱ l (star q) * splitWeylMatrix ϱ l p =
      diagonal (splitWeylRatio l p q) := by
  ext (a | i | a) k
  · rw [splitWeylMatrix_mul_apply_inl]
    by_cases ha : (a : ℕ) < l <;> rcases k with b | j | b <;>
      simp [ha, diagonal_apply, div_eq_inv_mul]
  · rw [splitWeylMatrix_mul_apply_middle]
    rcases k with b | j | b <;> simp [diagonal_apply, Matrix.one_apply]
  · rw [splitWeylMatrix_mul_apply_eStar]
    by_cases ha : (a : ℕ) < l <;> rcases k with b | j | b <;>
      simp [ha, diagonal_apply, div_eq_mul_inv]

variable (T : Matrix μ μ R)

/-- The **Weyl element** `w_p` of the first `l` hyperbolic pairs: the isometry with
`e_a ↦ p_a e*_a` and `e*_a ↦ (star p_a)⁻¹ e_a` for `a < l`, fixing the other basis vectors. -/
def splitWeylElement : unitaryGroupOf (splitGram ϱ T) :=
  ⟨⟨splitWeylMatrix ϱ l p, splitWeylMatrix ϱ l (star p),
      splitWeylMatrix_mul_splitWeylMatrix_star l p, by
      simpa using splitWeylMatrix_mul_splitWeylMatrix_star l (star p)⟩,
    mem_unitaryGroupOf_iff.2 (star_splitWeylMatrix_mul_splitGram_mul_splitWeylMatrix l p T)⟩

@[simp]
theorem coe_splitWeylElement :
    ((splitWeylElement l p T : GL (SplitIndex ϱ μ) R) :
        Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) =
      splitWeylMatrix ϱ l p :=
  (rfl)

/-- The inverse of the Weyl element `w_p` is the Weyl element `w_{star p}`. -/
@[simp]
theorem splitWeylElement_inv : (splitWeylElement l p T)⁻¹ = splitWeylElement l (star p) T :=
  inv_eq_of_mul_eq_one_right <| Subtype.ext <| Units.ext <| by
    simpa only [Subgroup.coe_mul, Units.val_mul, coe_splitWeylElement, Subgroup.coe_one,
      Units.val_one] using splitWeylMatrix_mul_splitWeylMatrix_star l p

/-- The quotient `w_q⁻¹ w_p` of two Weyl elements of the first `l` hyperbolic pairs is the
diagonal isometry with entries `p_a / q_a` at `e_a` and `star (q_a / p_a)` at `e*_a` for `a < l`,
and `1` elsewhere. -/
theorem coe_inv_splitWeylElement_mul_splitWeylElement (q : Fin ϱ → Rˣ) :
    ((((splitWeylElement l q T)⁻¹ * splitWeylElement l p T : unitaryGroupOf (splitGram ϱ T)) :
        GL (SplitIndex ϱ μ) R) : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) =
      diagonal (splitWeylRatio l p q) := by
  rw [splitWeylElement_inv, Subgroup.coe_mul, Units.val_mul, coe_splitWeylElement,
    coe_splitWeylElement, splitWeylMatrix_star_mul_splitWeylMatrix]

end Weyl

section WeylFloor

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- The entry `(e_a, e_b)` of `J w_p σ`, for `σ ∈ H_l` and `a, b ≤ l` with `a, b < ϱ`: the leading
block of order `min(l + 1, ϱ)` of the frame Gram matrix of `w_p σ` is diagonal, with the entries
`p_a` for `a < l` and, when `l < ϱ`, the pivot `σ_{e*_l, e_l}` at `l`. -/
theorem splitGram_mul_splitWeylElement_mul_apply_inl_inl {l : ℕ} (p : Fin ϱ → Rˣ)
    {σ : unitaryGroupOf (splitGram ϱ T)} (hσ : σ ∈ floorFixingSubgroup ϱ T l) {a b : Fin ϱ}
    (ha : (a : ℕ) ≤ l) (hb : (b : ℕ) ≤ l) :
    (splitGram ϱ T * ((splitWeylElement l p T * σ : unitaryGroupOf (splitGram ϱ T)) :
        GL (BesselIndex ϱ κ) R)) (.inl a) (.inl b) =
      if a = b then
        if (a : ℕ) < l then (p a : R) else
          ((σ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
            (.inr (.inr a)) (.inl a)
      else 0 := by
  rw [Subgroup.coe_mul, Units.val_mul, coe_splitWeylElement, splitGram_mul_apply_inl,
    splitWeylMatrix_mul_apply_eStar]
  split_ifs with hal hab hab
  · rw [apply_inl_row_of_mem_floorFixingSubgroup hσ hal, hab, Matrix.one_apply_eq, mul_one]
  · rw [apply_inl_row_of_mem_floorFixingSubgroup hσ hal,
      Matrix.one_apply_ne (by simpa using hab), mul_zero]
  · rw [hab]
  · -- `a = l`, so `b < l` and `σ` fixes `e_b`
    have hbl : (b : ℕ) < l := by
      have : (a : ℕ) ≠ b := fun h ↦ hab (Fin.ext h)
      omega
    rw [(mem_floorFixingSubgroup ϱ T).1 hσ _ _ (by simpa using hbl),
      Matrix.one_apply_ne (by simp)]

/-- **The leading minors of `u⁻¹ w_p σ u'`.** For `u, u' ∈ U`, `σ ∈ H_l` and `j ≤ min(l + 1, ϱ)`,
the leading minor `δ_j(u⁻¹ w_p σ u')` is the product of the `p_a` for `a < min(j, l)`, times the
pivot `σ_{e*_l, e_l}` when `j = l + 1`. -/
theorem frameMinor_inv_mul_splitWeylElement_mul_mul {l : ℕ} (p : Fin ϱ → Rˣ)
    {u u' σ : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ besselU ϱ T) (hu' : u' ∈ besselU ϱ T)
    (hσ : σ ∈ floorFixingSubgroup ϱ T l) (j : Fin (ϱ + 2)) (hjϱ : (j : ℕ) ≤ ϱ)
    (hj : (j : ℕ) ≤ l + 1) :
    frameMinor T (((u⁻¹ * splitWeylElement l p T * σ * u' : unitaryGroupOf (splitGram ϱ T)) :
        GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) j =
      ∏ a : Fin j, if (a : ℕ) < l then (p (Fin.castLE hjϱ a) : R) else
        ((σ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
          (.inr (.inr (Fin.castLE hjϱ a))) (.inl (Fin.castLE hjϱ a)) := by
  have h_coe : (((u⁻¹ * splitWeylElement l p T * σ * u' : unitaryGroupOf (splitGram ϱ T)) :
      GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      (((u⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *
      (((splitWeylElement l p T * σ : unitaryGroupOf (splitGram ϱ T)) :
        GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *
      ((u' : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) := by
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]
  -- The first `j` frame vectors are `e_a`, and the block of `J w_p σ` on them is diagonal.
  rw [h_coe, frameMinor_inv_mul_mul_of_mem_besselU hu hu', frameMinor_def, ← det_diagonal]
  congr 1
  ext a b
  have ha := a.isLt
  have hb := b.isLt
  rw [submatrix_apply, frameGram_apply,
    besselFrame_eq_inl (b := Fin.castLE j.is_le a) (by simp; omega),
    besselFrame_eq_inl (b := Fin.castLE j.is_le b) (by simp; omega),
    splitGram_mul_splitWeylElement_mul_apply_inl_inl p hσ (by simp; omega) (by simp; omega),
    diagonal_apply]
  have hcast (c : Fin j) : (⟨(Fin.castLE j.is_le c : ℕ), by simp; omega⟩ : Fin ϱ) =
      Fin.castLE hjϱ c := Fin.ext (by simp)
  rw [hcast a, hcast b]
  simp only [(Fin.castLE_injective hjϱ).eq_iff, Fin.val_castLE]

/-- **The leading minors of a Weyl element.** For `j ≤ ϱ` and `j ≤ l`, the leading minor of order
`j` of the frame Gram matrix of the Weyl element `w_p` of the first `l` pairs is `p₀ ⋯ p_{j-1}`. -/
theorem frameMinor_splitWeylElement {l : ℕ} (p : Fin ϱ → Rˣ) (j : Fin (ϱ + 2))
    (hjϱ : (j : ℕ) ≤ ϱ) (hj : (j : ℕ) ≤ l) :
    frameMinor T ((splitWeylElement l p T : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) j =
      ∏ a : Fin j, (p (Fin.castLE hjϱ a) : R) := by
  have h := frameMinor_inv_mul_splitWeylElement_mul_mul (T := T) p (one_mem _) (one_mem _)
    (one_mem (floorFixingSubgroup ϱ T l)) j hjϱ (by omega)
  rw [inv_one, one_mul, mul_one, mul_one] at h
  rw [h]
  exact Finset.prod_congr rfl fun a _ ↦ by
    have ha : (a : ℕ) < l := by omega
    simp [ha]

/-- **A Weyl element commutes with the fixer of its floors.** The Weyl element of the first `l`
hyperbolic pairs commutes with every element of `H_l`. -/
theorem commute_splitWeylElement {l : ℕ} (p : Fin ϱ → Rˣ) {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ floorFixingSubgroup ϱ T l) : Commute (splitWeylElement l p T) s := by
  set W : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R := splitWeylMatrix ϱ l p
  set S : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R :=
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
  -- At a basis vector `k` of an exchanged pair `a < l` the row and the column of `s` are those of
  -- `1`; at any other `k` the row and the column of `W` are.
  have h_supp (k : BesselIndex ϱ κ) :
      ((∀ i, W i k = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i k) ∧
          ∀ j, W k j = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k j) ∨
        ((∀ i, S i k = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i k) ∧
          ∀ j, S k j = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k j) := by
    rcases k with a | x | a
    · by_cases ha : (a : ℕ) < l
      · exact .inr ⟨fun i ↦ (mem_floorFixingSubgroup ϱ T).1 hs i _ (by simpa using ha),
          apply_inl_row_of_mem_floorFixingSubgroup hs ha⟩
      · exact .inl ⟨splitWeylMatrix_apply_inl_of_not_lt l p ha,
          splitWeylMatrix_inl_apply_of_not_lt l p ha⟩
    · exact .inl ⟨fun i ↦ splitWeylMatrix_apply_middle l p i x, splitWeylMatrix_middle_apply l p x⟩
    · by_cases ha : (a : ℕ) < l
      · exact .inr ⟨fun i ↦ (mem_floorFixingSubgroup ϱ T).1 hs i _ (by simpa using ha),
          apply_eStar_of_mem_floorFixingSubgroup hs ha⟩
      · exact .inl ⟨splitWeylMatrix_apply_eStar_of_not_lt l p ha,
          splitWeylMatrix_eStar_apply_of_not_lt l p ha⟩
  refine Subtype.ext <| Units.ext ?_
  simp only [Subgroup.coe_mul, Units.val_mul, coe_splitWeylElement]
  exact Matrix.mul_comm_of_forall_apply_eq_one_apply h_supp

/-- The column `e_c` of `w_p σ`, for `σ ∈ H_l` and `c < l`, is `p_c e*_c`. -/
theorem splitWeylElement_mul_apply_inl {l : ℕ} (p : Fin ϱ → Rˣ)
    {σ : unitaryGroupOf (splitGram ϱ T)} (hσ : σ ∈ floorFixingSubgroup ϱ T l)
    (k : BesselIndex ϱ κ) {c : Fin ϱ} (hc : (c : ℕ) < l) :
    (((splitWeylElement l p T * σ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k (.inl c) =
      if k = .inr (.inr c) then (p c : R) else 0 := by
  have hfix := (mem_floorFixingSubgroup ϱ T).1 hσ
  rw [Subgroup.coe_mul, Units.val_mul, coe_splitWeylElement, Matrix.mul_apply,
    Finset.sum_eq_single (.inl c) (fun m _ hm ↦ by
      rw [hfix _ _ (by simpa using hc), Matrix.one_apply_ne hm, mul_zero]) (by simp),
    hfix _ _ (by simpa using hc), Matrix.one_apply_eq, mul_one]
  rcases k with d | m | d
  · obtain rfl | hdc := eq_or_ne d c
    · simp [hc]
    · simp [hdc]
  · simp
  · obtain rfl | hdc := eq_or_ne d c
    · simp [hc]
    · simp [hdc]

/-- The quotient `w_p⁻¹ w'_p` of the Weyl elements of the first `a` and `a + 1` pairs fixes the
basis vectors of floor below `a`. -/
theorem inv_splitWeylElement_mul_splitWeylElement_succ_mem_floorFixingSubgroup (p : Fin ϱ → Rˣ)
    (a : Fin ϱ) :
    (splitWeylElement a p T)⁻¹ * splitWeylElement (a + 1) p T ∈ floorFixingSubgroup ϱ T a := by
  refine (mem_floorFixingSubgroup ϱ T).2 fun i k hk ↦ ?_
  rw [Subgroup.coe_mul, Units.val_mul, splitWeylElement_inv, coe_splitWeylElement,
    coe_splitWeylElement]
  rcases k with c | (m | ⟨⟩) | c
  · have hc : c < a := Fin.lt_def.2 (by simpa using hk)
    rw [mul_splitWeylMatrix_apply_inl]
    rcases i with d | m | d
    · obtain rfl | hdc := eq_or_ne d c
      · simp [hc, lt_asymm hc]
      · simp [hdc]
    · simp
    · obtain rfl | hdc := eq_or_ne d c
      · simp [hc, hc.le]
      · simp [hdc]
  · simp at hk; omega
  · simp at hk; omega
  · have hc : c < a := Fin.lt_def.2 (by simpa using hk)
    have key : star (p c : R) * star (((p c)⁻¹ : Rˣ) : R) = 1 := by
      simpa using Units.mul_inv (star (p c))
    rw [mul_splitWeylMatrix_apply_eStar]
    rcases i with d | m | d
    · obtain rfl | hdc := eq_or_ne d c
      · simp [hc, hc.le]
      · simp [hdc]
    · simp
    · obtain rfl | hdc := eq_or_ne d c
      · simp [hc.le, key, not_le.2 hc]
      · simp [hdc]

/-- The quotient `w_p⁻¹ w'_p` of the Weyl elements of the first `a` and `a + 1` pairs sends `e_a`
to `p_a e*_a`. -/
theorem inv_splitWeylElement_mul_splitWeylElement_succ_mulVec_single_inl (p : Fin ϱ → Rˣ)
    (a : Fin ϱ) :
    ((((splitWeylElement a p T)⁻¹ * splitWeylElement (a + 1) p T :
        unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ Pi.single (.inl a) 1 =
      (p a : R) • Pi.single (.inr (.inr a)) 1 := by
  ext i
  rw [mulVec_single_one, col_apply, Subgroup.coe_mul, Units.val_mul, splitWeylElement_inv,
    coe_splitWeylElement, coe_splitWeylElement, mul_splitWeylMatrix_apply_inl,
    splitWeylMatrix_apply_eStar_of_not_lt _ _ (lt_irrefl _)]
  rcases i with d | m | d <;> simp [Matrix.one_apply, Pi.single_apply]

/-- The Weyl element of the first `l` pairs depends only on the parameters `p_a` with `a < l`. -/
theorem splitWeylElement_congr {l : ℕ} {p q : Fin ϱ → Rˣ}
    (h : ∀ a : Fin ϱ, (a : ℕ) < l → p a = q a) :
    splitWeylElement l p T = splitWeylElement l q T :=
  Subtype.ext <| Units.ext <| by
    simpa only [coe_splitWeylElement] using splitWeylMatrix_congr l p h

end WeylFloor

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

/-- **The Bessel subgroup normalises the unipotent Bessel group.** -/
theorem besselS_le_normalizer_besselU :
    besselS ϱ T ≤ Subgroup.normalizer (besselU ϱ T : Set (unitaryGroupOf (splitGram ϱ T))) := by
  intro s hs
  have hd : (s : GL (BesselIndex ϱ κ) R) ∈ blockTriangularGroup R splitLevel :=
    mem_blockTriangularGroup_iff.2 (blockTriangular_of_mem_besselS hs)
  refine Subgroup.mem_normalizer_iff.2 fun u ↦ ?_
  simp only [mem_besselU, ← mem_unitriangularSubgroup, Subgroup.coe_mul, Subgroup.coe_inv]
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · simpa using conj_mem_unitriangularSubgroup ((blockTriangularGroup R splitLevel).inv_mem hd) hu
  · simpa [mul_assoc] using conj_mem_unitriangularSubgroup hd hu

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
        (besselFrame a.castSucc) (besselFrame a.succ) :=
  (rfl)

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
  have h_col {v : unitaryGroupOf (splitGram ϱ T)} (hv : v ∈ besselS ϱ T) (k : BesselIndex ϱ κ)
      (b : Fin (ϱ + 1)) :=
    apply_besselFrame_of_mem_partialUnitriangularSubgroup_of_forall hv b.isLt (k := k)
  have h_tri {v : unitaryGroupOf (splitGram ϱ T)} (hv : v ∈ besselS ϱ T) :=
    blockUnitriangular_submatrix_of_apply_eq_one_apply _ besselFrame_injective (h_col hv)
  have h_block := submatrix_mul_of_apply_eq_one_apply
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) _ besselFrame
    besselFrame_injective (h_col hu)
  -- One step above the diagonal, the product of unitriangular matrices adds the entries.
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simpa only [← h_block, submatrix_apply] using
    (h_tri hs).mul_apply_of_covBy (h_tri hu) (i := a.castSucc) (j := a.succ)
      (by simp)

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
  simp only [besselTraceMatrix_def, Finset.sum_mul, add_mul, Matrix.mul_assoc, trace_sum, trace_add,
    trace_single_mul, one_smul, hJ, Finset.sum_add_distrib, besselSimpleRootSum_def, star_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- On the Bessel subgroup, `tr(C s) = σ(s) - star σ(s)` for `C = TauCeti.besselTraceMatrix ϱ T`. -/
theorem trace_besselTraceMatrix_mul_of_mem_besselS {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ besselS ϱ T) : trace (besselTraceMatrix ϱ T *
      ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)) =
      besselSimpleRootSum s - star (besselSimpleRootSum s) := by
  rw [trace_besselTraceMatrix_mul, besselSimpleRootSum_inv hs, star_neg, sub_eq_add_neg]

end SimpleRootSum

/-! ### Principal congruence subgroups and the group `H` -/

section Congruence

variable {R : Type*} [CommRing R] [StarRing R] (ϱ : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
  (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R)

/-- The **principal congruence subgroup** `K_𝒪(g)` of `G_T` of level `g` over a subring `𝒪`: the
isometries `γ` with entries in `𝒪`, whose inverse has entries in `𝒪`, and such that `g⁻¹ (γ - 1)`
has every entry in `𝒪`. -/
def besselCongruenceSubgroup (𝒪 : Subring R) (g : Rˣ) : Subgroup (unitaryGroupOf (splitGram ϱ T)) :=
  (subringCongruenceSubgroup (BesselIndex ϱ κ) 𝒪 ((g⁻¹ : Rˣ) : R)).subgroupOf _

variable {ϱ T}

/-- Membership in `K_𝒪(g)`: as an element of `GL`, the isometry lies in the congruence subgroup of
level `g` over `𝒪`. -/
@[simp]
theorem mem_besselCongruenceSubgroup {𝒪 : Subring R} {g : Rˣ}
    {γ : unitaryGroupOf (splitGram ϱ T)} :
    γ ∈ besselCongruenceSubgroup ϱ T 𝒪 g ↔
      (γ : GL (BesselIndex ϱ κ) R) ∈
        subringCongruenceSubgroup (BesselIndex ϱ κ) 𝒪 ((g⁻¹ : Rˣ) : R) :=
  Subgroup.mem_subgroupOf

/-- `K_𝒪(1) = G_T ∩ GL(𝒪)`: an isometry lies in `K_𝒪(1)` exactly when it and its inverse have
entries in `𝒪`. -/
theorem mem_besselCongruenceSubgroup_one {𝒪 : Subring R} {γ : unitaryGroupOf (splitGram ϱ T)} :
    γ ∈ besselCongruenceSubgroup ϱ T 𝒪 1 ↔
      ((γ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) ∈ 𝒪.matrix ∧
      (((γ⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) ∈ 𝒪.matrix := by
  rw [mem_besselCongruenceSubgroup, mem_subringCongruenceSubgroup, Subgroup.coe_inv, inv_one,
    Units.val_one, one_smul]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, sub_mem h.1 (one_mem _)⟩⟩

/-- For a subring `𝒪` stable under `star`, the Weyl element of the first `l` pairs lies in
`K_𝒪(1)` when `p_a` and `p_a⁻¹` lie in `𝒪` for `a < l`. -/
theorem splitWeylElement_mem_besselCongruenceSubgroup_one {𝒪 : Subring R}
    (h𝒪 : ∀ x ∈ 𝒪, star x ∈ 𝒪) {l : ℕ} {p : Fin ϱ → Rˣ}
    (hp : ∀ a : Fin ϱ, (a : ℕ) < l → (p a : R) ∈ 𝒪 ∧ (((p a)⁻¹ : Rˣ) : R) ∈ 𝒪) :
    splitWeylElement l p T ∈ besselCongruenceSubgroup ϱ T 𝒪 1 := by
  rw [mem_besselCongruenceSubgroup_one, splitWeylElement_inv, coe_splitWeylElement,
    coe_splitWeylElement]
  refine ⟨splitWeylMatrix_mem_matrix l p h𝒪 hp, splitWeylMatrix_mem_matrix l _ h𝒪 fun a ha ↦ ?_⟩
  simpa [Units.coe_star_inv] using And.intro (h𝒪 _ (hp a ha).1) (h𝒪 _ (hp a ha).2)

/-- For `u ∈ U` and `h ∈ H`, every entry of `h` is the entry at the same place of `u h` or of
`1`. -/
theorem apply_eq_or_of_mem_besselH {u h : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ besselU ϱ T)
    (hh : h ∈ besselH ϱ T) (i j : BesselIndex ϱ κ) :
    ((h : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j =
        ((u * h : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) i j ∨
      ((h : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j =
        (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j := by
  by_cases hj : besselFloor j < ϱ + 1
  · exact .inr ((mem_floorFixingSubgroup ϱ T).1 hh i j hj)
  rcases i with a | i | a
  · exact .inr (apply_inl_row_of_mem_floorFixingSubgroup hh (by omega) j)
  · -- In a middle row, `u` agrees with `1` up to the columns `e*_b`, where `h` vanishes.
    refine .inl ?_
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
    conv_lhs => rw [← Matrix.one_mul (((h : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : splitLevel k ≤ ϱ
    · rw [(mem_besselU_iff_forall_le ϱ T).1 hu _ k (by simpa using hk)]
    · obtain ⟨b, rfl⟩ := exists_eq_eStar_of_lt_splitLevel (not_le.1 hk)
      have hbj : (.inr (.inr b) : BesselIndex ϱ κ) ≠ j := fun h' ↦
        hj (by rw [← h', besselFloor_eStar]; omega)
      rw [apply_eStar_of_mem_floorFixingSubgroup hh (by omega), Matrix.one_apply_ne hbj, mul_zero,
        mul_zero]
  · exact .inr (apply_eStar_of_mem_floorFixingSubgroup hh (by omega) j)

/-- If `u h ∈ K_𝒪(g)` with `u ∈ U` and `h ∈ H`, then `h ∈ K_𝒪(g)`. -/
theorem mem_besselCongruenceSubgroup_of_besselU_mul {𝒪 : Subring R} {g : Rˣ}
    {u h : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ besselU ϱ T) (hh : h ∈ besselH ϱ T)
    (huh : u * h ∈ besselCongruenceSubgroup ϱ T 𝒪 g) : h ∈ besselCongruenceSubgroup ϱ T 𝒪 g := by
  -- `(u h)⁻¹ = (h⁻¹ u⁻¹ h) h⁻¹` has the same shape, since `H` normalises `U`; so every entry of
  -- `h` and of `h⁻¹` is an entry of `u h`, of `(u h)⁻¹` or of `1`.
  have hconj : h⁻¹ * u⁻¹ * h ∈ besselU ϱ T := by
    simpa using conj_mem_besselU_of_mem_besselS (besselH_le_besselS (inv_mem hh)) (inv_mem hu)
  have hinv : h⁻¹ * u⁻¹ * h * h⁻¹ = (u * h)⁻¹ := by group
  obtain ⟨h₁, h₂, h₃⟩ := mem_subringCongruenceSubgroup.1 (mem_besselCongruenceSubgroup.1 huh)
  rw [Subring.mem_matrix] at h₁ h₂ h₃
  have h₀ : ∀ i j, (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j ∈ 𝒪 :=
    Subring.mem_matrix.1 (one_mem _)
  refine mem_besselCongruenceSubgroup.2 (mem_subringCongruenceSubgroup.2
    ⟨Subring.mem_matrix.2 fun i j ↦ ?_, Subring.mem_matrix.2 fun i j ↦ ?_,
      Subring.mem_matrix.2 fun i j ↦ ?_⟩)
  · rcases apply_eq_or_of_mem_besselH hu hh i j with e | e <;> rw [e]
    exacts [h₁ i j, h₀ i j]
  · have e := apply_eq_or_of_mem_besselH hconj (inv_mem hh) i j
    rw [hinv] at e
    rw [← Subgroup.coe_inv]
    rcases e with e | e <;> rw [e]
    · simpa using h₂ i j
    · exact h₀ i j
  · rw [Matrix.smul_apply, Matrix.sub_apply]
    rcases apply_eq_or_of_mem_besselH hu hh i j with e | e <;> rw [e]
    · simpa [Matrix.sub_apply] using h₃ i j
    · simp

/-- **The `H`-part of an element of `U K_𝒪(g)` is determined up to `H ∩ K_𝒪(g)`.** If `h, h' ∈ H`,
`u, u' ∈ U` and `y ∈ G_T` satisfy `u h y ∈ K_𝒪(g)` and `u' h' y ∈ K_𝒪(g)`, then
`h' h⁻¹ ∈ K_𝒪(g)`. So the `h ∈ H` with `h y ∈ U K_𝒪(g)` lie in a single right coset of
`H ∩ K_𝒪(g)`, which they fill (`TauCeti.setOf_exists_mul_mem_besselCongruenceSubgroup_eq`). -/
theorem mul_inv_mem_besselCongruenceSubgroup {𝒪 : Subring R} {g : Rˣ}
    {h h' u u' y : unitaryGroupOf (splitGram ϱ T)} (hh : h ∈ besselH ϱ T)
    (hh' : h' ∈ besselH ϱ T) (hu : u ∈ besselU ϱ T) (hu' : u' ∈ besselU ϱ T)
    (hy : u * h * y ∈ besselCongruenceSubgroup ϱ T 𝒪 g)
    (hy' : u' * h' * y ∈ besselCongruenceSubgroup ϱ T 𝒪 g) :
    h' * h⁻¹ ∈ besselCongruenceSubgroup ϱ T 𝒪 g := by
  have hd : h' * h⁻¹ ∈ besselH ϱ T := mul_mem hh' (inv_mem hh)
  -- `(u' h' y) (u h y)⁻¹ = v (h' h⁻¹)` with `v = u' (h' h⁻¹) u⁻¹ (h' h⁻¹)⁻¹ ∈ U`.
  have hconj : h' * h⁻¹ * u⁻¹ * (h' * h⁻¹)⁻¹ ∈ besselU ϱ T :=
    conj_mem_besselU_of_mem_besselS (besselH_le_besselS hd) (inv_mem hu)
  have h_eq : u' * (h' * h⁻¹ * u⁻¹ * (h' * h⁻¹)⁻¹) * (h' * h⁻¹) = u' * h' * y * (u * h * y)⁻¹ := by
    group
  exact mem_besselCongruenceSubgroup_of_besselU_mul (mul_mem hu' hconj) hd
    (h_eq ▸ mul_mem hy' (inv_mem hy))

open scoped Pointwise in
/-- **The `H`-parts of the elements of `U K_𝒪(g)` form one right coset of `H ∩ K_𝒪(g)`.** Given
one `h₀ ∈ H` and `u₀ ∈ U` with `u₀ h₀ y ∈ K_𝒪(g)`, the `h ∈ H` with `h y ∈ U K_𝒪(g)`, that is with
`u h y ∈ K_𝒪(g)` for some `u ∈ U`, are exactly the elements of the right coset `(H ∩ K_𝒪(g)) h₀`.
Without such a witness the set of these `h` may be empty. -/
theorem setOf_exists_mul_mem_besselCongruenceSubgroup_eq {𝒪 : Subring R} {g : Rˣ}
    {h₀ u₀ y : unitaryGroupOf (splitGram ϱ T)} (hh₀ : h₀ ∈ besselH ϱ T) (hu₀ : u₀ ∈ besselU ϱ T)
    (hy : u₀ * h₀ * y ∈ besselCongruenceSubgroup ϱ T 𝒪 g) :
    {h | h ∈ besselH ϱ T ∧ ∃ u ∈ besselU ϱ T, u * h * y ∈ besselCongruenceSubgroup ϱ T 𝒪 g} =
      MulOpposite.op h₀ • ((besselH ϱ T ⊓ besselCongruenceSubgroup ϱ T 𝒪 g :
        Subgroup (unitaryGroupOf (splitGram ϱ T))) : Set (unitaryGroupOf (splitGram ϱ T))) := by
  ext h
  rw [mem_rightCoset_iff, SetLike.mem_coe, Subgroup.mem_inf, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hh, u, hu, hu'⟩
    exact ⟨mul_mem hh (inv_mem hh₀),
      mul_inv_mem_besselCongruenceSubgroup hh₀ hh hu₀ hu hy hu'⟩
  · rintro ⟨hk, hk'⟩
    -- With `k = h h₀⁻¹ ∈ H ∩ K_𝒪(g)`, the element `k u₀ k⁻¹ ∈ U` works, since
    -- `(k u₀ k⁻¹) h y = k (u₀ h₀ y)`.
    have hconj : h * h₀⁻¹ * u₀ * (h * h₀⁻¹)⁻¹ ∈ besselU ϱ T :=
      conj_mem_besselU_of_mem_besselS (besselH_le_besselS hk) hu₀
    refine ⟨by simpa using mul_mem hk hh₀, _, hconj, ?_⟩
    have h_eq : h * h₀⁻¹ * u₀ * (h * h₀⁻¹)⁻¹ * h * y = h * h₀⁻¹ * (u₀ * h₀ * y) := by group
    exact h_eq ▸ mul_mem hk' hy

end Congruence

end TauCeti
