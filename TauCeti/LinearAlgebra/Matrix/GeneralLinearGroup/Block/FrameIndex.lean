/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Unique
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Semilocal
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Parabolic and column-frame stabilizer indices in general linear groups

For an injection `u : r ↪ n` of finite index types and a commutative ring `R`, the two-block
parabolic subgroup `TauCeti.blockTriangularGroup R (fun i ↦ decide (i ∉ Set.range u))` of
`GL n R` acts on the standard basis columns `(1 : Matrix n n R).submatrix id u` through its
`(u, u)`-block. This map is surjective by `BlockTriangularGroup.diagBlocks_surjective`
and its kernel is the column-frame stabilizer. Consequently, the parabolic index times
`Nat.card (GL r R)` equals the
index of the stabilizer (`TauCeti.index_blockTriangularGroup_notMem_range_mul_card`).

Over a field `k`, the stabilizer index equals the number of full-column-rank `n × r` matrices,
`∏ i ∈ Finset.range (Fintype.card r), (Nat.card k ^ Fintype.card n - Nat.card k ^ i)`
(`TauCeti.index_stabilizer_submatrix_one`, valid without assuming `Finite k`). In any field `K`
with `q = (Nat.card k : K) ≠ 0`, this factors as
`q ^ (card n * card r) * ∏ i ∈ Icc (card n - card r + 1) (card n), (1 - q⁻¹ ^ i)`
(`TauCeti.cast_index_stabilizer_submatrix_one`).

## Main results

* `TauCeti.index_blockTriangularGroup_notMem_range_mul_card`: relates the index of the two-block
  parabolic subgroup times `Nat.card (GL r R)` to the index of the column-frame stabilizer.
* `TauCeti.index_blockTriangularGroup_mem_range_mul_card`: the dual version for the opposite
  two-block parabolic subgroup, obtained by inverse transpose.
* `TauCeti.index_stabilizer_submatrix_one`: computes the index of the column-frame stabilizer over
  any field `k`.
* `TauCeti.index_blockTriangularGroup_singleton_eq_geom_sum`: over a finite field `k`, the
  two-block parabolic preserving a coordinate hyperplane has index `∑ j < card n, (Nat.card k) ^ j`.
* `TauCeti.cast_index_stabilizer_submatrix_one`: factored form of the stabilizer index in any
  field `K` with `(Nat.card k : K) ≠ 0`.

## Provenance

Adapted from `New.index_rangeParabolic_mul_card_GL`, `New.index_stabilizer_inclMatrix`, and
`New.cast_index_stabilizer_inclMatrix` in
[BlockEmbeddings.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/BlockEmbeddings.lean)
of `grh-lean` (commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026
Anthropic, PBC), reusing `TauCeti.BlockTriangularGroup.diagBlock`,
`TauCeti.BlockTriangularGroup.diagBlocks_surjective`, and `TauCeti.orbit_submatrix_one`,
`Matrix.submatrix_one_mul_submatrix_one` and `Matrix.mulVec_submatrix_one_injective` from
`TauCeti.LinearAlgebra.Matrix.Submatrix.Basic`, and `TauCeti.blockTriangularGroup`. Generalizes
`index_stabilizer_submatrix_one` to arbitrary fields `k` (dropping `[Finite k]`) and
`cast_index_stabilizer_submatrix_one` from `ℂ` to any field `K` with `(Nat.card k : K) ≠ 0`
(also dropping `[Finite k]`). The coordinate-hyperplane index
`index_blockTriangularGroup_singleton_eq_geom_sum` generalizes the residue-field computation
`New.LValueData.index_rangeParabolic_incl` of
`src/New/OneLift/HeckeValues/CharacterLiftNorm.lean` (same repository and revision) to an arbitrary
finite field `k`.
-/

public section

open Matrix Set

namespace TauCeti

section Parabolic

variable {r n : Type*} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
variable (R : Type*) [CommRing R]

omit [DecidableEq r] in
private theorem mem_blockTriangularGroup_notMem_range_iff (u : r ↪ n)
    [DecidablePred (· ∉ range u)] (x : GL n R) :
    x ∈ blockTriangularGroup R (fun i : n ↦ decide (i ∉ range u)) ↔
      (x : Matrix n n R) * (1 : Matrix n n R).submatrix id u =
        (1 : Matrix n n R).submatrix id u *
          ((1 : Matrix n n R).submatrix u id *
            ((x : Matrix n n R) * (1 : Matrix n n R).submatrix id u)) := by
  rw [mem_blockTriangularGroup_iff, Matrix.BlockTriangular, ← Matrix.ext_iff]
  constructor
  · intro hx i j
    by_cases hi : i ∈ range u
    · obtain ⟨k, rfl⟩ := hi
      classical
      simp [Matrix.mul_apply, Matrix.one_apply, u.injective.eq_iff]
    · have h_ne (k : r) : i ≠ u k := fun h ↦ hi ⟨k, h.symm⟩
      have hlt : decide (u j ∉ range u) < decide (i ∉ range u) := by simp [hi]
      simpa [Matrix.mul_apply, Matrix.one_apply, h_ne] using hx hlt
  · intro hx i j hij
    obtain ⟨⟨k, rfl⟩, hi⟩ : j ∈ range u ∧ i ∉ range u := by simpa [Bool.lt_iff] using hij
    have h_ne (l : r) : i ≠ u l := fun h ↦ hi ⟨l, h.symm⟩
    simpa [Matrix.mul_apply, Matrix.one_apply, h_ne] using hx i k

/-- In `GL n R`, the index of the two-block parabolic subgroup preserving the span of the basis
vectors indexed by `u` times `Nat.card (GL r R)` equals the index of the stabilizer of the
standard basis columns `(1 : Matrix n n R).submatrix id u`. -/
theorem index_blockTriangularGroup_notMem_range_mul_card (u : r ↪ n)
    [DecidablePred (· ∉ range u)] :
    (blockTriangularGroup R fun i : n ↦ decide (i ∉ range u)).index * Nat.card (GL r R) =
      (MulAction.stabilizer (GL n R) ((1 : Matrix n n R).submatrix id u)).index := by
  let A : Matrix n r R := (1 : Matrix n n R).submatrix id u
  let A' : Matrix r n R := (1 : Matrix n n R).submatrix u id
  let P : Subgroup (GL n R) := blockTriangularGroup R fun i : n ↦ decide (i ∉ range u)
  have hA'A : A' * A = 1 := Matrix.submatrix_one_mul_submatrix_one u
  have h_mem (x : GL n R) :
      x ∈ P ↔ (x : Matrix n n R) * A = A * (A' * ((x : Matrix n n R) * A)) :=
    mem_blockTriangularGroup_notMem_range_iff R u x
  classical
  let b : n → Bool := fun i ↦ decide (i ∉ range u)
  let e : r ≃ {i // b i = false} :=
    (Equiv.ofInjective u u.injective).trans
      (Equiv.subtypeEquivRight fun i ↦ by simp [b])
  let block : P →* GL r R :=
    (GeneralLinearGroup.reindex R e).symm.toMonoidHom.comp
      (BlockTriangularGroup.diagBlock b false)
  have h_block (x : P) :
      (block x : Matrix r r R) = A' * ((x : GL n R) : Matrix n n R) * A := by
    simp only [block, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      GeneralLinearGroup.symm_reindex]
    rw [GeneralLinearGroup.reindex_apply, Units.coe_map]
    simp only [MonoidHom.coe_ofClass]
    rw [BlockTriangularGroup.coe_diagBlock]
    ext i j
    simp [Matrix.toSquareBlock, Matrix.reindex_apply, e, A', A,
      Matrix.mul_apply, Matrix.one_apply]
  have h_onto : Function.Surjective block := by
    intro g
    obtain ⟨x, hx⟩ := BlockTriangularGroup.diagBlocks_surjective
      (R := R) (b := b) (Function.update 1 false ((GeneralLinearGroup.reindex R e) g))
    refine ⟨x, ?_⟩
    have hfalse := congrFun hx false
    simp only [BlockTriangularGroup.diagBlocks_apply, Function.update_self] at hfalse
    simpa only [block, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] using congrArg (GeneralLinearGroup.reindex R e).symm hfalse
  have h_le : MulAction.stabilizer (GL n R) A ≤ P := fun x hx ↦ by
    rw [MulAction.mem_stabilizer_iff, GeneralLinearGroup.smul_def] at hx
    rw [h_mem, hx, hA'A, Matrix.mul_one]
  have h_ker : (MulAction.stabilizer (GL n R) A).subgroupOf P = block.ker := by
    ext ⟨x, hx⟩
    rw [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff, GeneralLinearGroup.smul_def,
      MonoidHom.mem_ker, Units.ext_iff]
    rw [h_block]
    simp only [Units.val_one, Matrix.mul_assoc]
    exact ⟨fun h ↦ by rw [h, hA'A], fun h ↦ by rw [(h_mem x).1 hx, h, Matrix.mul_one]⟩
  rw [← Subgroup.relIndex_mul_index h_le, Subgroup.relIndex, h_ker]
  simp [Subgroup.index_ker, MonoidHom.range_eq_top.2 h_onto, mul_comm, P]

/-- In `GL n R`, the index of the two-block parabolic subgroup preserving the span of the basis
vectors outside the image of `u` times `Nat.card (GL r R)` equals the index of the stabilizer of
the standard basis columns `(1 : Matrix n n R).submatrix id u`. -/
theorem index_blockTriangularGroup_mem_range_mul_card (u : r ↪ n)
    [DecidablePred (· ∈ range u)] :
    (blockTriangularGroup R fun i : n ↦ decide (i ∈ range u)).index * Nat.card (GL r R) =
      (MulAction.stabilizer (GL n R) ((1 : Matrix n n R).submatrix id u)).index := by
  classical
  let e : GL n R ≃* GL n R := Matrix.GeneralLinearGroup.inverseTranspose
  have hmap : (blockTriangularGroup R fun i : n ↦ decide (i ∉ range u)).map (e : GL n R →* GL n R) =
      blockTriangularGroup R fun i : n ↦ decide (i ∈ range u) := by
    ext g
    rw [← MulEquiv.toMonoidHom_eq_coe e, Subgroup.mem_map_equiv]
    simp only [e, Matrix.GeneralLinearGroup.inverseTranspose_symm, mem_blockTriangularGroup_iff,
      Matrix.BlockTriangular, Matrix.GeneralLinearGroup.coe_inverseTranspose,
      Matrix.transpose_apply]
    constructor
    · intro hg i j hij
      have hinv := Matrix.blockTriangular_inv_of_blockTriangular
        (b := fun i : n ↦ decide (i ∈ range u)) (M := ((g⁻¹ : GL n R) : Matrix n n R))
        (fun a b hab ↦ hg (by
          simp only [Bool.lt_iff, decide_eq_false_iff_not, decide_eq_true_eq, not_not] at hab ⊢
          exact ⟨hab.2, hab.1⟩))
      simpa [Matrix.coe_units_inv] using hinv hij
    · intro hg i j hij
      have hinv := Matrix.blockTriangular_inv_of_blockTriangular
        (b := fun i : n ↦ decide (i ∈ range u)) (M := (g : Matrix n n R)) hg
      have h' : decide (i ∈ range u) < decide (j ∈ range u) := by
        simp only [Bool.lt_iff, decide_eq_false_iff_not, decide_eq_true_eq, not_not] at hij ⊢
        exact ⟨hij.2, hij.1⟩
      simpa [Matrix.coe_units_inv] using hinv h'
  rw [← hmap, Subgroup.index_map_equiv]
  exact index_blockTriangularGroup_notMem_range_mul_card R u

end Parabolic

section Field

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq n]
variable (k : Type*) [Field k]

/-- Over a field `k`, the stabilizer in `GL n k` of the standard basis columns indexed by
`u : r ↪ n` has index
`∏ i ∈ Finset.range (Fintype.card r), (Nat.card k ^ Fintype.card n - Nat.card k ^ i)` (both sides
are `0` when `k` is infinite and `r` is nonempty, and `1` when `r` is empty). -/
theorem index_stabilizer_submatrix_one (u : r ↪ n) :
    (MulAction.stabilizer (GL n k) ((1 : Matrix n n k).submatrix id u)).index =
      ∏ i ∈ Finset.range (Fintype.card r),
        (Nat.card k ^ Fintype.card n - Nat.card k ^ i) := by
  classical
  have h_orbit : MulAction.orbit (GL n k) ((1 : Matrix n n k).submatrix id u) =
      {b : Matrix n r k | Function.Injective b.mulVecLin} := by
    rw [orbit_submatrix_one u.injective]
    ext A
    exact mem_unimodularFrames_iff_injective_mulVecLin
  by_cases hfin : Finite k
  · cases nonempty_fintype k
    have h_card : Nat.card {b : Matrix n r k | Function.Injective b.mulVecLin} =
        Nat.card {s : Fin (Fintype.card r) → n → k // LinearIndependent k s} := by
      refine Nat.card_congr ?_
      let e₁ : Matrix n r k ≃ (Fin (Fintype.card r) → n → k) :=
        (Matrix.transposeAddEquiv r n k).symm.toEquiv.trans
          ((Fintype.equivFin r).arrowCongr (Equiv.refl (n → k)))
      refine e₁.subtypeEquiv fun b ↦ ?_
      simp only [mem_ofPred_eq, Matrix.coe_mulVecLin, Matrix.mulVec_injective_iff]
      exact (linearIndependent_equiv (Fintype.equivFin r).symm).symm
    have h_le : Fintype.card r ≤ Module.finrank k (n → k) := by
      simpa using Fintype.card_le_of_embedding u
    rw [MulAction.index_stabilizer, h_orbit, ← Nat.card_coe_set_eq,
      h_card, card_linearIndependent h_le]
    simpa only [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card] using
      (Fin.prod_univ_eq_prod_range
        (fun i ↦ Fintype.card k ^ Fintype.card n - Fintype.card k ^ i) (Fintype.card r))
  · have : Infinite k := not_finite_iff_infinite.1 hfin
    rcases isEmpty_or_nonempty r with hr | hr
    · have htop : MulAction.stabilizer (GL n k) ((1 : Matrix n n k).submatrix id u) = ⊤ :=
        eq_top_iff.2 fun _ _ ↦ Subsingleton.elim _ _
      simp [htop]
    · obtain ⟨r₀⟩ := hr
      have h0 : 0 ∈ Finset.range (Fintype.card r) :=
        Finset.mem_range.2 (Fintype.card_pos_iff.2 ⟨r₀⟩)
      have hn : Fintype.card n ≠ 0 := (Fintype.card_pos_iff.2 ⟨u r₀⟩).ne'
      have hprod : ∏ i ∈ Finset.range (Fintype.card r),
          (Nat.card k ^ Fintype.card n - Nat.card k ^ i) = 0 :=
        Finset.prod_eq_zero h0 (by simp [Nat.card_eq_zero_of_infinite, zero_pow hn])
      have : Infinite {b : Matrix n r k | Function.Injective b.mulVecLin} :=
        Matrix.infinite_setOf_injective_mulVecLin u r₀
      rw [MulAction.index_stabilizer, h_orbit, ← Nat.card_coe_set_eq,
        Nat.card_eq_zero_of_infinite, hprod]

/-- Over a field `k`, the index of the stabilizer in `GL n k` of the standard basis columns indexed
by `u : r ↪ n` casts in any field `K` with `q = (Nat.card k : K) ≠ 0` to
`q ^ (card n * card r) * ∏ i ∈ Icc (card n - card r + 1) (card n), (1 - q⁻¹ ^ i)`. -/
theorem cast_index_stabilizer_submatrix_one {K : Type*} [Field K]
    (hq : (Nat.card k : K) ≠ 0) (u : r ↪ n) :
    ((MulAction.stabilizer (GL n k) ((1 : Matrix n n k).submatrix id u)).index : K) =
      (Nat.card k : K) ^ (Fintype.card n * Fintype.card r) *
        ∏ i ∈ Finset.Icc (Fintype.card n - Fintype.card r + 1) (Fintype.card n),
          (1 - (Nat.card k : K)⁻¹ ^ i) := by
  rw [index_stabilizer_submatrix_one]
  have h_le : Fintype.card r ≤ Fintype.card n := Fintype.card_le_of_embedding u
  have hq_pos : 0 < Nat.card k := Nat.pos_of_ne_zero fun h ↦ hq (by simp [h])
  set q := Nat.card k
  set N := Fintype.card n
  set M := Fintype.card r
  have h_factor (i : ℕ) (hi : i ∈ Finset.range M) :
      ((q ^ N - q ^ i : ℕ) : K) = (q : K) ^ N * (1 - (q : K)⁻¹ ^ (N - i)) := by
    have hi_le : i ≤ N := (Finset.mem_range.1 hi).le.trans h_le
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq_pos hi_le), inv_pow, pow_sub₀ _ hq hi_le]
    push_cast
    field_simp
  have h_reindex : ∏ i ∈ Finset.range M, (1 - (q : K)⁻¹ ^ (N - i)) =
      ∏ i ∈ Finset.Icc (N - M + 1) N, (1 - (q : K)⁻¹ ^ i) := by
    have h := Finset.prod_Ico_reflect (fun i ↦ 1 - (q : K)⁻¹ ^ i) 0
      (h_le.trans (Nat.le_succ N))
    have hstart : N + 1 - M = N - M + 1 := by omega
    simpa only [Nat.Ico_zero_eq_range, Nat.sub_zero, hstart, Finset.Ico_add_one_right_eq_Icc]
      using h
  rw [Nat.cast_prod, Finset.prod_congr rfl h_factor, Finset.prod_mul_distrib, h_reindex]
  simp [pow_mul]

/-- Over a finite field `k`, the two-block parabolic subgroup of `GL n k` preserving the span of
the basis vectors other than `k₀` has index `∑ j ∈ Finset.range (Fintype.card n), Nat.card k ^ j`.
-/
theorem index_blockTriangularGroup_singleton_eq_geom_sum [Finite k] (k₀ : n) :
    (blockTriangularGroup k fun i : n ↦ decide (i = k₀)).index =
      ∑ j ∈ Finset.range (Fintype.card n), Nat.card k ^ j := by
  let u : Unit ↪ n := ⟨fun _ ↦ k₀, fun _ _ _ ↦ rfl⟩
  have hrange : ∀ i : n, decide (i ∈ range u) = decide (i = k₀) := fun i ↦
    decide_eq_decide.mpr ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨(), h.symm⟩⟩
  have hmul : (blockTriangularGroup k fun i : n ↦ decide (i = k₀)).index *
      Nat.card (GL Unit k) = Nat.card k ^ Fintype.card n - 1 := by
    have h := index_blockTriangularGroup_mem_range_mul_card k u
    simp only [hrange, index_stabilizer_submatrix_one, Fintype.card_unit, Finset.prod_range_one,
      pow_zero] at h
    exact h
  have hcard : Nat.card (GL Unit k) = Nat.card k - 1 := by
    rw [Nat.card_congr
        (Units.mapEquiv (Matrix.uniqueRingEquiv (m := Unit) (A := k)).toMulEquiv).toEquiv,
      Nat.card_units]
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hgeom : (∑ j ∈ Finset.range (Fintype.card n), Nat.card k ^ j) * (Nat.card k - 1) =
      Nat.card k ^ Fintype.card n - 1 :=
    geom_sum_mul_of_one_le hq.le _
  rw [hcard] at hmul
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hq) (hmul.trans hgeom.symm)

end Field

end TauCeti
