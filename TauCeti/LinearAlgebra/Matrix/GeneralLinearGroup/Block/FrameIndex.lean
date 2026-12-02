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

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.LinearAlgebra.Matrix.Submatrix

/-!
# Parabolic and column-frame stabilizer indices in general linear groups

For an injection `u : r ↪ n` of finite index types and a commutative ring `R`, the two-block
parabolic subgroup `TauCeti.blockTriangularGroup R (fun i ↦ decide (i ∉ Set.range u))` of
`GL n R` acts on the standard basis columns `(1 : Matrix n n R).submatrix id u` through its
`(u, u)`-block, which is surjective onto `GL r R` via `u.extendGL R` and has kernel equal to the
column-frame stabilizer. Consequently, the parabolic index times `Nat.card (GL r R)` equals the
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
* `TauCeti.index_stabilizer_submatrix_one`: computes the index of the column-frame stabilizer over
  any field `k`.
* `TauCeti.cast_index_stabilizer_submatrix_one`: factored form of the stabilizer index in any
  field `K` with `(Nat.card k : K) ≠ 0`.

## Provenance

Adapted from `New.index_rangeParabolic_mul_card_GL`, `New.index_stabilizer_inclMatrix`, and
`New.cast_index_stabilizer_inclMatrix` in
[BlockEmbeddings.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/BlockEmbeddings.lean)
of `grh-lean` (commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026
Anthropic, PBC), reusing `Function.Embedding.extendGL` from
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary`,
`Matrix.submatrix_one_mul_submatrix_one` and `Matrix.mulVec_submatrix_one_injective` from
`TauCeti.LinearAlgebra.Matrix.Submatrix`, and `TauCeti.blockTriangularGroup`. Generalizes
`index_stabilizer_submatrix_one` to arbitrary fields `k` (dropping `[Finite k]`) and
`cast_index_stabilizer_submatrix_one` from `ℂ` to any field `K` with `(Nat.card k : K) ≠ 0`
(also dropping `[Finite k]`).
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
  let block : P →* Matrix r r R :=
    { toFun x := A' * ((x : GL n R) : Matrix n n R) * A
      map_one' := by simp [hA'A]
      map_mul' x y := by
        have hy := (h_mem y).1 y.property
        simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]
        rw [hy, ← Matrix.mul_assoc A' A, hA'A, Matrix.one_mul] }
  have h_ext_mul (g : GL r R) : (u.extendGL R g : Matrix n n R) * A = A * (g : Matrix r r R) := by
    ext i j
    by_cases hi : i ∈ range u
    · obtain ⟨k, rfl⟩ := hi
      simp [A, Matrix.mul_apply, Matrix.one_apply]
    · have h_ne (k : r) : i ≠ u k := fun h ↦ hi ⟨k, h.symm⟩
      simp [A, Matrix.mul_apply, Matrix.one_apply, h_ne,
        u.coe_extendGL_apply_of_notMem_left g hi (u j)]
  have h_onto : Function.Surjective block.toHomUnits := fun g ↦ by
    have h_block : A' * ((u.extendGL R g : Matrix n n R) * A) = g := by
      rw [h_ext_mul, ← Matrix.mul_assoc, hA'A, Matrix.one_mul]
    have hg : u.extendGL R g ∈ P := by rw [h_mem, h_block, h_ext_mul]
    exact ⟨⟨u.extendGL R g, hg⟩, Units.ext (by simpa [block, Matrix.mul_assoc] using h_block)⟩
  have h_le : MulAction.stabilizer (GL n R) A ≤ P := fun x hx ↦ by
    rw [MulAction.mem_stabilizer_iff, GeneralLinearGroup.smul_def] at hx
    rw [h_mem, hx, hA'A, Matrix.mul_one]
  have h_ker : (MulAction.stabilizer (GL n R) A).subgroupOf P = block.toHomUnits.ker := by
    ext ⟨x, hx⟩
    rw [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff, GeneralLinearGroup.smul_def,
      MonoidHom.mem_ker, Units.ext_iff]
    simp only [MonoidHom.coe_toHomUnits, Units.val_one, block, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.mul_assoc]
    exact ⟨fun h ↦ by rw [h, hA'A], fun h ↦ by rw [(h_mem x).1 hx, h, Matrix.mul_one]⟩
  rw [← Subgroup.relIndex_mul_index h_le, Subgroup.relIndex, h_ker, Subgroup.index_ker]
  rw [MonoidHom.range_eq_top.2 h_onto, Subgroup.card_top, mul_comm]

end Parabolic

section Field

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq n]
variable (k : Type*) [Field k]

private theorem orbit_submatrix_one_eq_setOf_injective (u : r ↪ n) :
    MulAction.orbit (GL n k) ((1 : Matrix n n k).submatrix id u) =
      {b : Matrix n r k | Function.Injective b.mulVecLin} := by
  ext b
  simp only [MulAction.mem_orbit_iff, GeneralLinearGroup.smul_def, mem_ofPred_eq]
  constructor
  · rintro ⟨g, rfl⟩
    rw [mulVecLin_mul]
    exact (mulVec_injective_iff_isUnit.2 g.isUnit).comp (Matrix.mulVec_submatrix_one_injective k u)
  · intro hb
    let e : (r → k) ≃ₗ[k] LinearMap.range ((1 : Matrix n n k).submatrix id u).mulVecLin :=
      LinearEquiv.ofInjective _ (Matrix.mulVec_submatrix_one_injective k u)
    obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq
      (e.symm.trans (LinearEquiv.ofInjective b.mulVecLin hb))
    have h_apply (v : r → k) : g (((1 : Matrix n n k).submatrix id u) *ᵥ v) = b *ᵥ v := by
      have hv : (e v : n → k) = ((1 : Matrix n n k).submatrix id u) *ᵥ v := rfl
      rw [← hv]
      simpa [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using (hg (e v)).symm
    refine ⟨Matrix.GeneralLinearGroup.mk'' g.toMatrix' (by simp [← LinearEquiv.coe_det]), ?_⟩
    simp [Matrix.ext_iff_mulVec, ← Matrix.mulVec_mulVec, h_apply]

omit [Fintype n] [DecidableEq n] in
private theorem infinite_setOf_injective_mulVecLin [Infinite k] (u : r ↪ n) (r₀ : r) :
    Infinite {b : Matrix n r k | Function.Injective b.mulVecLin} := by
  classical
  have hne_inf : Infinite (Set.univ \ {(0 : k)} : Set k) :=
    Set.infinite_coe_iff.2 (Set.infinite_univ.sdiff (Set.finite_singleton (0 : k)))
  refine Infinite.of_injective (fun a : (Set.univ \ {(0 : k)} : Set k) ↦
      (⟨a.val • (1 : Matrix n n k).submatrix id u, fun v w hvw ↦ by
        have ha : a.val ≠ 0 := Set.notMem_singleton_iff.1 a.property.2
        exact Matrix.mulVec_submatrix_one_injective k u
          (smul_right_injective (n → k) ha (by simpa [Matrix.smul_mulVec] using hvw))⟩ :
        {b : Matrix n r k | Function.Injective b.mulVecLin})) fun a b hab ↦ ?_
  exact Subtype.ext (by
    simpa [Matrix.one_apply] using congrFun (congrFun (congrArg Subtype.val hab) (u r₀)) r₀)

/-- Over a field `k`, the stabilizer in `GL n k` of the standard basis columns indexed by
`u : r ↪ n` has index
`∏ i ∈ Finset.range (Fintype.card r), (Nat.card k ^ Fintype.card n - Nat.card k ^ i)` (both sides
are `0` when `k` is infinite and `r` is nonempty, and `1` when `r` is empty). -/
theorem index_stabilizer_submatrix_one (u : r ↪ n) :
    (MulAction.stabilizer (GL n k) ((1 : Matrix n n k).submatrix id u)).index =
      ∏ i ∈ Finset.range (Fintype.card r),
        (Nat.card k ^ Fintype.card n - Nat.card k ^ i) := by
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
    rw [MulAction.index_stabilizer, orbit_submatrix_one_eq_setOf_injective, ← Nat.card_coe_set_eq,
      h_card, card_linearIndependent h_le]
    rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card,
      Fin.prod_univ_eq_prod_range fun i ↦ Fintype.card k ^ Fintype.card n - Fintype.card k ^ i]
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
        infinite_setOf_injective_mulVecLin k u r₀
      rw [MulAction.index_stabilizer, orbit_submatrix_one_eq_setOf_injective, ← Nat.card_coe_set_eq,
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
      ∏ i ∈ Finset.Icc (N - M + 1) N, (1 - (q : K)⁻¹ ^ i) :=
    Finset.prod_nbij' (N - ·) (N - ·)
      (fun i hi ↦ Finset.mem_Icc.2 (by have := Finset.mem_range.1 hi; omega))
      (fun i hi ↦ Finset.mem_range.2 (by have := Finset.mem_Icc.1 hi; omega))
      (fun i hi ↦ by have := Finset.mem_range.1 hi; omega)
      (fun i hi ↦ by have := Finset.mem_Icc.1 hi; omega)
      fun _ _ ↦ rfl
  rw [Nat.cast_prod, Finset.prod_congr rfl h_factor, Finset.prod_mul_distrib]
  rw [Finset.prod_const, Finset.card_range, pow_mul, h_reindex]

end Field

end TauCeti
