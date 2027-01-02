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
(`Matrix.submatrix_mul_mul_submatrix`), evaluates triple products through a reindexed middle factor
(`Matrix.submatrix_mul_reindex_mul_submatrix`), restricts `M *ᵥ v` to chosen rows
(`Matrix.submatrix_id_mulVec`), and shows that the `n × m` matrix of an injection
`f : m ↪ n` has a left inverse, its transpose (`Matrix.submatrix_one_mul_submatrix_one`), and
therefore has injective `mulVec` (`Matrix.mulVec_submatrix_one_injective`); so has every matrix
some of whose rows form the identity matrix (`Matrix.mulVec_injective_of_submatrix_eq_one`). A left
inverse of a matrix restricts to a left inverse of any injectively indexed family of its columns
(`Matrix.submatrix_mul_submatrix_eq_one`). Restricting to fixed rows and columns is linear
(`Matrix.submatrixLinearMap`).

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
* `Matrix.mulVec_submatrix_one_eq_extend`: multiplication by a selection matrix extends a vector
  by zero along the index embedding.
* `Matrix.mulVec_submatrix_one_injective`: left multiplication by
  `(1 : Matrix n n α).submatrix id f` is injective over any non-associative semiring `α`.
* `Matrix.submatrix_mul_submatrix_eq_one`: a left inverse restricts to any injectively indexed
  family of columns.
* `Matrix.submatrix_one_mul_apply_eq_zero`, `Matrix.mul_submatrix_one_apply_eq_zero`,
  `Matrix.apply_eq_zero_of_sub_one_eq_submatrix_one_mul`,
  `Matrix.diagonal_mul_submatrix_one_eq_zero`: row/column support vanishing and diagonal
  annihilation for coordinate-inclusion matrices `(1 : Matrix n n α).submatrix id σ`.
* `Matrix.diagonal_mul_submatrix_one`, `Matrix.submatrix_one_mul_diagonal`: a diagonal matrix with
  constant entry `c` along `σ` scales `(1 : Matrix n n α).submatrix id σ` on the left, and
  `(1 : Matrix n n α).submatrix σ id` on the right, by `c`.
* `Matrix.submatrix_mul_sub_one_of_sub_one_eq_submatrix_one_mul`: if `K - 1` is `u - 1` placed on
  the coordinates in the image of an injective `σ`, then the `σ × σ` block of `K * A - 1` is `u`
  times that of `A`, minus `1`.

## Provenance

* `Matrix.mulVec_submatrix_one_injective` generalizes `New.inclMatrix_mulVecLin_injective` from
  [BlockEmbeddings.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/BlockEmbeddings.lean)
  of `grh-lean` (commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026
  Anthropic, PBC) from fields to any `[NonAssocSemiring α]` without `[Fintype n]` or
  `[DecidableEq m]`.
* `Matrix.submatrix_one_mul_apply_eq_zero`, `Matrix.mul_submatrix_one_apply_eq_zero`,
  `Matrix.apply_eq_zero_of_sub_one_eq_submatrix_one_mul`, and
  `Matrix.diagonal_mul_submatrix_one_eq_zero` are adapted from
  `New.DiscreteSeries.inclMatrix_mul_mul_conjTranspose_apply_eq_zero`,
  `New.DiscreteSeries.apply_eq_zero_of_sub_one_eq_inclMatrix`, and
  `New.DiscreteSeries.intDiagonal_mul_sub_one_eq_zero` in
  `src/New/Appendix/DiscreteSeries/Localization.lean` of `grh-lean`
  (commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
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

/-- Selecting columns of the right factor before multiplication gives the same columns
of the product. The selector `e` may repeat or omit columns. -/
theorem mul_submatrix_id_left {ι κ ρ σ α : Type*} [Fintype κ] [Mul α] [AddCommMonoid α]
    (X : Matrix ι κ α) (T : Matrix κ ρ α) (e : σ → ρ) :
    X * T.submatrix id e = (X * T).submatrix id e := by
  rw [submatrix_mul _ _ id id e Function.bijective_id, submatrix_id_id]

/-- Selecting rows of a matrix before multiplying by a vector selects the same entries of the
product. The selector `e` may repeat or omit rows. -/
theorem submatrix_id_mulVec {ι κ σ α : Type*} [Fintype κ] [NonUnitalNonAssocSemiring α]
    (M : Matrix ι κ α) (e : σ → ι) (v : κ → α) : M.submatrix e id *ᵥ v = (M *ᵥ v) ∘ e :=
  submatrix_mulVec_equiv M v e (Equiv.refl κ)

/-- **A product restricted to some rows and columns** is the product of the first factor
restricted to those rows and the last factor restricted to those columns:
`(X A Y).submatrix f g = X.submatrix f id * A * Y.submatrix id g`. -/
theorem submatrix_mul_mul_submatrix {l m n o a b R : Type*} [Fintype m] [Fintype n] [Mul R]
    [AddCommMonoid R] (X : Matrix l m R) (A : Matrix m n R) (Y : Matrix n o R)
    (f : a → l) (g : b → o) :
    X.submatrix f id * A * Y.submatrix id g = (X * A * Y).submatrix f g := by
  rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_mul _ _ _ id _
    Function.bijective_id, submatrix_id_id]

/-- **A product through a reindexed middle factor**: if the columns of `X`, both sides of `A` and
the rows of `Y` are renumbered along the same equivalences, the product `X A Y` does not change. -/
theorem submatrix_mul_reindex_mul_submatrix {l m n o m' n' R : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] [NonUnitalNonAssocSemiring R] (X : Matrix l m R) (A : Matrix m n R)
    (Y : Matrix n o R) (e : m ≃ m') (e' : n ≃ n') :
    X.submatrix id e.symm * reindex e e' A * Y.submatrix e'.symm id = X * A * Y := by
  rw [reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]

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

/-- Mapping the coefficients of a submatrix of the identity preserves that submatrix. -/
theorem map_submatrix_one {k m n R S F : Type*} [DecidableEq k]
    [Zero R] [One R] [Zero S] [One S] [FunLike F R S] [ZeroHomClass F R S] [OneHomClass F R S]
    (σ : F) (f : m → k) (g : n → k) :
    ((1 : Matrix k k R).submatrix f g).map σ = (1 : Matrix k k S).submatrix f g := by
  rw [← Matrix.submatrix_map, Matrix.map_one _ (map_zero σ) (map_one σ)]

/-- The `n × m` matrix of an injection `f : m ↪ n` and its transpose compose to the identity of
`m`: the columns of the first are distinct standard basis vectors. -/
theorem submatrix_one_mul_submatrix_one {m n α : Type*} [Fintype n] [DecidableEq m]
    [DecidableEq n] [NonAssocSemiring α] (f : m ↪ n) :
    (1 : Matrix n n α).submatrix f id * (1 : Matrix n n α).submatrix id f = 1 := by
  rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul, submatrix_one_embedding]

/-- A selection matrix sends a vector to its zero extension along the chosen index embedding. -/
theorem mulVec_submatrix_one_eq_extend {m n α : Type*} [Fintype m] [DecidableEq n]
    [NonAssocSemiring α] (f : m ↪ n) (v : m → α) :
    ((1 : Matrix n n α).submatrix id f) *ᵥ v = (f : m → n).extend v 0 := by
  classical
  funext i
  by_cases hi : ∃ j, f j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [f.injective.extend_apply]
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply, f.injective.eq_iff]
  · rw [Function.extend_apply' _ _ _ hi]
    have hne (j : m) : i ≠ f j := fun h ↦ hi ⟨j, h.symm⟩
    simp [Matrix.mulVec, dotProduct, hne]

/-- Over any non-associative semiring `α`, left multiplication by
`(1 : Matrix n n α).submatrix id f` is injective for every embedding `f : m ↪ n`. -/
theorem mulVec_submatrix_one_injective {m n : Type*} [Fintype m] [DecidableEq n]
    (α : Type*) [NonAssocSemiring α] (f : m ↪ n) :
    Function.Injective ((1 : Matrix n n α).submatrix id f).mulVec := by
  intro v w h
  funext i
  simpa only [mulVec_submatrix_one_eq_extend, f.injective.extend_apply] using congrFun h (f i)

/-- A matrix `P` whose rows at some `e` form the identity matrix has injective `mulVec`. -/
theorem mulVec_injective_of_submatrix_eq_one {m n α : Type*} [Fintype m] [DecidableEq m]
    [NonAssocSemiring α] {P : Matrix n m α} {e : m → n} (h : P.submatrix e id = 1) :
    Function.Injective P.mulVec := by
  intro x x' hx
  rw [← one_mulVec x, ← one_mulVec x', ← h, submatrix_id_mulVec, submatrix_id_mulVec, hx]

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

/-- Left multiplication by `(1 : Matrix n n α).submatrix id σ` vanishes on every row outside
`Set.range σ`. -/
theorem submatrix_one_mul_apply_eq_zero {m n p α : Type*} [Fintype m] [DecidableEq n]
    [NonAssocSemiring α] {σ : m → n} (B : Matrix m p α) {i : n} (hi : i ∉ Set.range σ) (j : p) :
    ((1 : Matrix n n α).submatrix id σ * B) i j = 0 := by
  simp only [Matrix.mul_apply, submatrix_apply, id_eq, Matrix.one_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hne : i ≠ σ x := fun h ↦ hi ⟨x, h.symm⟩
  simp [hne]

/-- Right multiplication by `(1 : Matrix p p α).submatrix τ id` vanishes on every column outside
`Set.range τ`. -/
theorem mul_submatrix_one_apply_eq_zero {n l p α : Type*} [Fintype l] [DecidableEq p]
    [NonAssocSemiring α] {τ : l → p} (B : Matrix n l α) (i : n) {j : p} (hj : j ∉ Set.range τ) :
    (B * (1 : Matrix p p α).submatrix τ id) i j = 0 := by
  simp only [Matrix.mul_apply, submatrix_apply, id_eq, Matrix.one_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hne : τ x ≠ j := fun h ↦ hj ⟨x, h⟩
  simp [hne]

/-- If `A - 1` is supported on the block `σ(m) × σ(m)` via `(1).submatrix id σ * (u * (1).submatrix
σ id)`, then every off-diagonal entry `A i j` (`i ≠ j`) with `i ∉ Set.range σ` or
`j ∉ Set.range σ` vanishes. -/
theorem apply_eq_zero_of_sub_one_eq_submatrix_one_mul {m n α : Type*} [Fintype m]
    [DecidableEq n] [NonAssocRing α] {σ : m → n} {u : Matrix m m α} {A : Matrix n n α}
    (hA : A - 1 = (1 : Matrix n n α).submatrix id σ * (u * (1 : Matrix n n α).submatrix σ id))
    {i j : n} (hij : i ≠ j) (h : i ∉ Set.range σ ∨ j ∉ Set.range σ) : A i j = 0 := by
  have hsub : (A - 1) i j = A i j := by simp [hij]
  rw [← hsub, hA]
  rcases h with hi | hj
  · exact submatrix_one_mul_apply_eq_zero _ hi j
  · rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun y _ ↦ by
      rw [mul_submatrix_one_apply_eq_zero u y hj, mul_zero]

/-- Multiplying `(1 : Matrix n n α).submatrix id σ` on the left by a diagonal matrix
`Matrix.diagonal d` whose entries are constant (`d (σ x) = c`) along `σ` scales it by `c`. -/
theorem diagonal_mul_submatrix_one {m n α : Type*} [Fintype n] [DecidableEq n]
    [NonAssocSemiring α] {d : n → α} {σ : m → n} {c : α} (hd : ∀ x : m, d (σ x) = c) :
    Matrix.diagonal d * (1 : Matrix n n α).submatrix id σ =
      c • (1 : Matrix n n α).submatrix id σ := by
  ext i x
  by_cases hi : i = σ x <;> simp [diagonal_mul, Matrix.one_apply, hi, hd]

/-- If `K - 1` is `u - 1` placed on the block `σ(m) × σ(m)`, for an injective `σ`, then the block of
`K * A - 1` on these coordinates is `u * a - 1`, for the block `a = A.submatrix σ σ` of `A`. -/
theorem submatrix_mul_sub_one_of_sub_one_eq_submatrix_one_mul {m n α : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] [Ring α] {σ : m → n}
    (hσ : Function.Injective σ) {u : Matrix m m α} {K : Matrix n n α}
    (hK : K - 1 =
      (1 : Matrix n n α).submatrix id σ * ((u - 1) * (1 : Matrix n n α).submatrix σ id))
    (A : Matrix n n α) : (K * A - 1).submatrix σ σ = u * A.submatrix σ σ - 1 := by
  -- `P * B * Q` is the block of `B`, and `P * Q = 1`
  let P := (1 : Matrix n n α).submatrix σ id
  let Q := (1 : Matrix n n α).submatrix id σ
  have h_sel (B : Matrix n n α) : P * B * Q = B.submatrix σ σ := by
    rw [submatrix_mul_mul_submatrix, Matrix.one_mul, Matrix.mul_one]
  have h_one : P * Q = 1 := submatrix_one_mul_submatrix_one ⟨σ, hσ⟩
  calc (K * A - 1).submatrix σ σ
      = P * ((K - 1) * A + A - 1) * Q := by
        rw [h_sel, Matrix.sub_mul, Matrix.one_mul, sub_add_cancel]
    _ = P * Q * ((u - 1) * (P * A * Q)) + P * A * Q - P * Q := by
        rw [hK]
        simp only [P, Q, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
          Matrix.mul_one, Matrix.mul_assoc]
    _ = u * A.submatrix σ σ - 1 := by
        rw [h_one, h_sel, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul, sub_add_cancel]

/-- A diagonal matrix vanishing on `σ(m)` annihilates `(1 : Matrix n n α).submatrix id σ` on the
left. -/
theorem diagonal_mul_submatrix_one_eq_zero {m n α : Type*} [Fintype n] [DecidableEq n]
    [NonAssocSemiring α] {d : n → α} {σ : m → n} (hd : ∀ x : m, d (σ x) = 0) :
    Matrix.diagonal d * (1 : Matrix n n α).submatrix id σ = 0 := by
  rw [diagonal_mul_submatrix_one hd]
  ext
  simp

/-- Multiplying `(1 : Matrix n n α).submatrix σ id` on the right by a diagonal matrix
`Matrix.diagonal d` whose entries are constant (`d (σ x) = c`) along `σ` scales it by `c`. -/
theorem submatrix_one_mul_diagonal {m n α : Type*} [Fintype n] [DecidableEq n]
    [NonAssocSemiring α] {d : n → α} {σ : m → n} {c : α} (hd : ∀ x : m, d (σ x) = c) :
    (1 : Matrix n n α).submatrix σ id * Matrix.diagonal d =
      c • (1 : Matrix n n α).submatrix σ id := by
  ext x i
  by_cases hi : i = σ x <;> simp [mul_diagonal, Matrix.one_apply, hi, eq_comm, hd]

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
