/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Matrix.submatrix` and `Matrix.submatrix_submatrix` occur in the statements and proofs below.
public import Mathlib.LinearAlgebra.Matrix.Defs
-- `Matrix.submatrix_mul` is used by the product restriction identities below.
public import Mathlib.Data.Matrix.Mul
-- `Subgroup` and the group structure on `Equiv.Perm` are used by `TauCeti.matrixSymmetryGroup`.
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Permutations preserving a square matrix

A permutation `σ` of the index set of a square matrix `M` *preserves* `M` when
`M.submatrix σ σ = M`. This file records the three closure properties
`TauCeti.submatrix_perm_refl`, `TauCeti.submatrix_perm_trans` and `TauCeti.submatrix_perm_symm`,
and packages them as the subgroup `TauCeti.matrixSymmetryGroup` of `Equiv.Perm`. It also reads
off the entries of a reindexed matrix: `A.reindex eₘ eₙ = A'` gives `A' (eₘ a) (eₙ b) = A a b`
(`Matrix.apply_apply_of_reindex_eq`), restricts triple products to chosen rows and columns
(`Matrix.submatrix_mul_mul_submatrix`), and shows that the `n × m` matrix of an injection
`f : m ↪ n` has a left inverse, its transpose (`Matrix.submatrix_one_mul_submatrix_one`), and
therefore has injective `mulVec` (`Matrix.mulVec_submatrix_one_injective`). A left
inverse of a matrix restricts to a left inverse of any injectively indexed family of its columns
(`Matrix.submatrix_mul_submatrix_eq_one`). It also gives the corank-one left-kernel criterion
`Matrix.vecMul_eq_zero_iff_of_null` for a matrix indexed by `Option α` whose `some × some`
submatrix has trivial left kernel, and packages restricting to fixed rows and columns as a linear
map (`Matrix.submatrixLinearMap`).

For the Cartan matrix of a Dynkin diagram these permutations are the diagram symmetries.

For an entrywise twisted transpose `(g ^ σ)ᵀ`, selecting columns of `g` selects rows of a product
`(g ^ σ)ᵀ J` (`Matrix.transpose_map_submatrix_mul`,
`Matrix.transpose_map_submatrix_mul_mul_submatrix`), and a product with a vector vanishing at the
indices `e (β)` of a splitting `e : β ⊕ α ≃ ν` only sees the columns `e (α)`
(`Matrix.mulVec_eq_mulVec_comp_of_comp_eq_zero`).

## Main definitions

* `TauCeti.matrixSymmetryGroup`: the group of permutations preserving a given square matrix.
* `Matrix.submatrixLinearMap`: `Matrix.submatrix` with fixed reindexings, as a linear map.

## Main results

* `Matrix.submatrix_one_mul_submatrix_one`:
  `(1 : Matrix n n α).submatrix f id * (1 : Matrix n n α).submatrix id f = 1`.
* `Matrix.mulVec_submatrix_one_injective`: left multiplication by
  `(1 : Matrix n n α).submatrix id f` is injective over any non-associative semiring `α`.
* `Matrix.submatrix_mul_submatrix_eq_one`: a left inverse restricts to any injectively indexed
  family of columns.

## Provenance

* `Matrix.mulVec_submatrix_one_injective` generalizes `New.inclMatrix_mulVecLin_injective` from
  [BlockEmbeddings.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/BlockEmbeddings.lean)
  of `grh-lean` (commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026
  Anthropic, PBC) from fields to any `[NonAssocSemiring α]` without `[Fintype n]` or
  `[DecidableEq m]`.
-/

public section

namespace TauCeti

variable {B α : Type*} {M : Matrix B B α} {σ τ : Equiv.Perm B}

/-- The identity permutation preserves every square matrix.

This is Mathlib's `Matrix.submatrix_id_id` with the reindexing spelled as `Equiv.refl` rather than
as `id`. The two are equal only by unfolding the coercion `⇑(Equiv.refl B) = id`, which `rw` and
`simp` do not do: a statement carrying `Matrix.submatrix_id_id` where a proof about
`⇑(Equiv.refl B)` is expected is not type-correct at their `implicit` transparency, so no such
statement can be rewritten with. -/
theorem submatrix_perm_refl (M : Matrix B B α) :
    M.submatrix (Equiv.refl B) (Equiv.refl B) = M := by
  rw [Equiv.coe_refl, Matrix.submatrix_id_id]

/-- If `σ` and `τ` preserve a square matrix then so does `σ.trans τ`. -/
theorem submatrix_perm_trans (hσ : M.submatrix σ σ = M) (hτ : M.submatrix τ τ = M) :
    M.submatrix (σ.trans τ) (σ.trans τ) = M := by
  rw [Equiv.coe_trans, ← Matrix.submatrix_submatrix, hτ, hσ]

/-- If `σ` preserves a square matrix then so does `σ.symm`. -/
theorem submatrix_perm_symm (hσ : M.submatrix σ σ = M) : M.submatrix σ.symm σ.symm = M :=
  calc M.submatrix ⇑σ.symm ⇑σ.symm
      = (M.submatrix ⇑σ ⇑σ).submatrix ⇑σ.symm ⇑σ.symm := by rw [hσ]
    _ = M := by rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]

/-- **The symmetry group of a square matrix**: the permutations of its index type which leave it
unchanged when both axes are reindexed along them. -/
def matrixSymmetryGroup (M : Matrix B B α) : Subgroup (Equiv.Perm B) where
  carrier := {σ | M.submatrix σ σ = M}
  one_mem' := submatrix_perm_refl M
  mul_mem' hσ hτ := submatrix_perm_trans hτ hσ
  inv_mem' hσ := submatrix_perm_symm hσ

theorem mem_matrixSymmetryGroup_iff : σ ∈ matrixSymmetryGroup M ↔ M.submatrix σ σ = M :=
  Iff.rfl

end TauCeti

namespace Matrix

/-- **A product restricted to some rows and columns** is the product of the first factor
restricted to those rows and the last factor restricted to those columns:
`(X A Y).submatrix f g = X.submatrix f id * A * Y.submatrix id g`. -/
theorem submatrix_mul_mul_submatrix {l m n o a b R : Type*} [Fintype m] [Fintype n] [Mul R]
    [AddCommMonoid R] (X : Matrix l m R) (A : Matrix m n R) (Y : Matrix n o R)
    (f : a → l) (g : b → o) :
    X.submatrix f id * A * Y.submatrix id g = (X * A * Y).submatrix f g := by
  rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_mul _ _ _ id _
    Function.bijective_id, submatrix_id_id]

/-- If `A.reindex eₘ eₙ = A'`, then `A'` has the entry `A a b` at `(eₘ a, eₙ b)`. For a
permutation `σ` with `A.reindex σ σ = A`, this says `A (σ a) (σ b) = A a b`. -/
theorem apply_apply_of_reindex_eq {l m n o α : Type*} {A : Matrix m n α} {A' : Matrix l o α}
    {eₘ : m ≃ l} {eₙ : n ≃ o} (h : A.reindex eₘ eₙ = A') (a : m) (b : n) :
    A' (eₘ a) (eₙ b) = A a b := by
  subst h
  simp

section SelectRowsColumns

variable {l m n p A B F : Type*} [Fintype m] [Mul B] [AddCommMonoid B] [FunLike F A B] {σ : F}

/-- The rows `f` of `(g ^ σ)ᵀ J` are `((g_{·, f}) ^ σ)ᵀ J`, where `^ σ` applies `σ : A → B` to every
entry. -/
theorem transpose_map_submatrix_mul (g : Matrix m l A) (J : Matrix m n B) (f : p → l) :
    ((g.submatrix id f).map σ)ᵀ * J = ((g.map σ)ᵀ * J).submatrix f id := by
  rw [← submatrix_map, transpose_submatrix]
  simpa only [Equiv.coe_refl, submatrix_id_id] using
    submatrix_mul_equiv (g.map σ)ᵀ J f (Equiv.refl m) id

/-- With `^ σ` applying `σ : A → B` to every entry, `((g_{·, f}) ^ σ)ᵀ J N_{·, h}` is the block
`(f, h)` of `(g ^ σ)ᵀ J N`. -/
theorem transpose_map_submatrix_mul_mul_submatrix {o q : Type*} [Fintype n] (g : Matrix m l A)
    (J : Matrix m n B) (N : Matrix n o B) (f : p → l) (h : q → o) :
    ((g.submatrix id f).map σ)ᵀ * J * N.submatrix id h = ((g.map σ)ᵀ * J * N).submatrix f h := by
  rw [← submatrix_map, transpose_submatrix, submatrix_mul_mul_submatrix]

end SelectRowsColumns

/-- A product `H *ᵥ x`, where `x` vanishes at the indices `e (β)` of a splitting `e : β ⊕ α ≃ ν`,
only involves the columns `e (α)` of `H` and the entries `e (α)` of `x`: `x` is the zero extension
of its entries at `e (α)` (`Matrix.mulVec_extend_zero`). -/
theorem mulVec_eq_mulVec_comp_of_comp_eq_zero {A ν β α m : Type*} [NonUnitalNonAssocSemiring A]
    [Fintype ν] [Fintype α] {H : Matrix m ν A} {x : ν → A} (e : β ⊕ α ≃ ν)
    (hx : x ∘ e ∘ Sum.inl = 0) :
    H *ᵥ x = H.submatrix id (e ∘ Sum.inr) *ᵥ (x ∘ e ∘ Sum.inr) := by
  have hinj : Function.Injective (e ∘ Sum.inr) := e.injective.comp Sum.inr_injective
  have hext : (e ∘ Sum.inr).extend (x ∘ e ∘ Sum.inr) 0 = x := by
    funext j
    obtain ⟨b | a, rfl⟩ := e.surjective j
    · rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ Sum.inr_ne_inl (e.injective ha)]
      exact (congrFun hx b).symm
    · exact hinj.extend_apply _ _ a
  rw [← mulVec_extend_zero hinj, hext]

/-- The `n × m` matrix of an injection `f : m ↪ n` and its transpose compose to the identity of
`m`: the columns of the first are distinct standard basis vectors. -/
theorem submatrix_one_mul_submatrix_one {m n α : Type*} [Fintype n] [DecidableEq m]
    [DecidableEq n] [NonAssocSemiring α] (f : m ↪ n) :
    (1 : Matrix n n α).submatrix f id * (1 : Matrix n n α).submatrix id f = 1 := by
  rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul, submatrix_one_embedding]

/-- Over any non-associative semiring `α`, left multiplication by
`(1 : Matrix n n α).submatrix id f` is injective for every embedding `f : m ↪ n`. -/
theorem mulVec_submatrix_one_injective {m n : Type*} [Fintype m] [DecidableEq n]
    (α : Type*) [NonAssocSemiring α] (f : m ↪ n) :
    Function.Injective ((1 : Matrix n n α).submatrix id f).mulVec := fun _ _ h ↦ by
  classical
  exact funext fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, f.injective.eq_iff] using congrFun h (f i)

/-- A left inverse `T` of `v` restricts to a left inverse of the columns of `v` indexed by an
injective `e`.

The case `e = Fin.castSucc` is adapted from
`New.DiscreteSeries.IsPosition.exists_mul_eq_zero_and_mul_initCols_eq_one` in
`src/New/Appendix/DiscreteSeries/Positions.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem submatrix_mul_submatrix_eq_one {l m n α : Type*} [Fintype n] [DecidableEq l]
    [DecidableEq m] [NonAssocSemiring α] {T : Matrix m n α} {v : Matrix n m α} {e : l → m}
    (he : Function.Injective e) (hT : T * v = 1) : T.submatrix e id * v.submatrix id e = 1 := by
  rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, hT, submatrix_one _ he]

/-- A left null vector `v` of an `Option α`-indexed matrix `A` is `v none • n` whenever `n` is a
left null vector with `n none = 1` and `A.submatrix some some` has trivial left kernel. -/
theorem vecMul_eq_zero_iff_of_null {α R : Type*} [Fintype α] [Ring R]
    {A : Matrix (Option α) (Option α) R} {n v : Option α → R}
    (hsub : ∀ u : α → R, u ᵥ* A.submatrix some some = 0 → u = 0)
    (hn0 : n none = 1) (hnA : n ᵥ* A = 0) :
    v ᵥ* A = 0 ↔ v = v none • n := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [hv, smul_vecMul, hnA, smul_zero]⟩
  set w := v - v none • n with hw
  have hw0 : w none = 0 := by simp [hw, hn0]
  have hwA : w ᵥ* A = 0 := by rw [hw, sub_vecMul, smul_vecMul, hnA, hv, smul_zero, sub_zero]
  have hfin : (w ∘ some) ᵥ* A.submatrix some some = 0 := by
    ext j
    have := congrFun hwA (some j)
    simpa [vecMul, dotProduct, Fintype.sum_option, hw0] using this
  have hsome := hsub _ hfin
  rw [← sub_eq_zero]
  ext k
  rcases k with _ | i
  · exact hw0
  · exact congrFun hsome i

/-- `Matrix.submatrix` with fixed reindexings `r` of the rows and `c` of the columns, as an
`R`-linear map. -/
def submatrixLinearMap (R : Type*) {l m n o α : Type*} [Semiring R] [AddCommMonoid α]
    [Module R α] (r : l → m) (c : o → n) : Matrix m n α →ₗ[R] Matrix l o α where
  toFun A := A.submatrix r c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem submatrixLinearMap_apply (R : Type*) {l m n o α : Type*} [Semiring R] [AddCommMonoid α]
    [Module R α] (r : l → m) (c : o → n) (A : Matrix m n α) :
    submatrixLinearMap R r c A = A.submatrix r c :=
  (rfl)

end Matrix
