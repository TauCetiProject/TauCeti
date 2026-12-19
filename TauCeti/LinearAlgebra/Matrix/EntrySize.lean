/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Sizes of numbers, vectors and matrices

Let `A` be a commutative ring with involution and `J : Matrix ι ι A` the Gram matrix of a form on
`A^ι`, of rank `r = #ι`. A *size* for `J` (`TauCeti.EntrySize`) is a family of subsets
`A_(i) ⊆ A`, `i ≥ 0`, the numbers of size `i`, such that:

* `A_(i) · A_(j) ⊆ A_(i + j)`;
* a sum of at most `r + 1` numbers of size `i` has size `i + 1`;
* `x` has size `i` if and only if `-x` has, and if and only if `star x` has;
* `0` and `1` have every size;
* the entries of `J` and of `J⁻¹` have size `1`.

A vector or a matrix has size `i` if all its entries have (`TauCeti.EntrySize.vecsOfSize`,
`TauCeti.EntrySize.HasMatrixSize`). The product of a matrix of size `i`, with rows and columns
indexed by the basis, and a vector or matrix of size `j` has size `i + j + 1`
(`TauCeti.EntrySize.HasMatrixSize.mulVec`, `TauCeti.EntrySize.HasMatrixSize.mul`).

The two cases in view are, at a real place, `A_(i) = {x : |x| ≤ L^i}` for a fixed number `L`, and,
at the finite places, `A_(i) = {x : α^i x integral}` for a fixed integral unit `α`. This is
`ShortGRH/PairsOfFramesAtOnePlace` §1.1 of the roadmap, for the Gram matrix `J` of the split form
of a shape.

## Main definitions

* `TauCeti.EntrySize`: a size for the Gram matrix `J`.
* `TauCeti.EntrySize.vecsOfSize`, `TauCeti.EntrySize.HasMatrixSize`: vectors and matrices of
  size `i`.

## Main results

* `TauCeti.EntrySize.mem_ofSize_mono`: a number of size `i` has every larger size.
* `TauCeti.EntrySize.sub_mem_ofSize`: a difference of numbers of size `i` has size `i + 1`.
* `TauCeti.EntrySize.dotProduct_mem_ofSize`: a dot product of vectors of sizes `i` and `j`, indexed
  by the basis, has size `i + j + 1`.
* `TauCeti.EntrySize.HasMatrixSize.mulVec`, `TauCeti.EntrySize.HasMatrixSize.mul`: products.

## Provenance

`New.Floors.Size`, `New.Floors.Size.vecsOfSize`, `New.Floors.Size.HasMatrixSize`,
`New.Floors.Size.HasMatrixSize.mono`, `New.Floors.Size.HasMatrixSize.mulVec` and
`New.Floors.Size.HasMatrixSize.mul` in `New/Spanning/Frames/Lengths.lean` of lsernau/grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC). There the Gram matrix is that of the split form of a shape and the rank is a field of the
shape. Here `J` is any square matrix and the rank is the number of basis vectors.
-/

public section

open Matrix

namespace TauCeti

variable {A ι : Type*} [CommRing A] [StarRing A] [Fintype ι] [DecidableEq ι]

/-- A size for the Gram matrix `J : Matrix ι ι A`: the sets `ofSize i` of numbers of size `i`.
Sizes add under multiplication, a sum of at most `#ι + 1` numbers of size `i` has size `i + 1`,
sizes are invariant under negation and the involution, `0` and `1` have every size, and the entries
of `J` and of `J⁻¹` have size `1`. -/
structure EntrySize (J : Matrix ι ι A) where
  /-- The set `A_(i)` of numbers of size `i`. -/
  ofSize : ℕ → Set A
  /-- Sizes add under multiplication: `A_(i) · A_(j) ⊆ A_(i + j)`. -/
  mul_mem {i j : ℕ} {x y : A} : x ∈ ofSize i → y ∈ ofSize j → x * y ∈ ofSize (i + j)
  /-- A sum of at most `r + 1` numbers of size `i` has size `i + 1`, where `r = #ι` is the rank. -/
  multisetSum_mem {i : ℕ} {s : Multiset A} :
    Multiset.card s ≤ Fintype.card ι + 1 → (∀ x ∈ s, x ∈ ofSize i) → s.sum ∈ ofSize (i + 1)
  /-- `-x` has size `i` exactly when `x` has. -/
  neg_mem_iff {i : ℕ} {x : A} : -x ∈ ofSize i ↔ x ∈ ofSize i
  /-- `star x` has size `i` exactly when `x` has. -/
  star_mem_iff {i : ℕ} {x : A} : star x ∈ ofSize i ↔ x ∈ ofSize i
  /-- `0` has every size. -/
  zero_mem (i : ℕ) : (0 : A) ∈ ofSize i
  /-- `1` has every size. -/
  one_mem (i : ℕ) : (1 : A) ∈ ofSize i
  /-- The entries of the Gram matrix have size `1`. -/
  gram_mem (a b : ι) : J a b ∈ ofSize 1
  /-- The entries of the inverse of the Gram matrix have size `1`. -/
  gram_inv_mem (a b : ι) : J⁻¹ a b ∈ ofSize 1

namespace EntrySize

variable {J : Matrix ι ι A} (S : EntrySize J) {i j : ℕ} {x y : A}

/-- The vectors of size `i`: all entries have size `i`. -/
def vecsOfSize {n : Type*} (i : ℕ) : Set (n → A) := {v | ∀ a, v a ∈ S.ofSize i}

/-- A matrix has size `i` if all its entries have size `i`. -/
def HasMatrixSize {l n : Type*} (i : ℕ) (X : Matrix l n A) : Prop := ∀ a b, X a b ∈ S.ofSize i

variable {S}

theorem mem_vecsOfSize_iff {n : Type*} {v : n → A} : v ∈ S.vecsOfSize i ↔ ∀ a, v a ∈ S.ofSize i :=
  Iff.rfl

/-- A sum of at most `#ι + 1` numbers of size `i`, indexed by a finite type, has size `i + 1`. -/
theorem sum_mem {n : Type*} [Fintype n] {f : n → A} (hn : Fintype.card n ≤ Fintype.card ι + 1)
    (hf : ∀ a, f a ∈ S.ofSize i) : ∑ a, f a ∈ S.ofSize (i + 1) :=
  S.multisetSum_mem (by simpa using hn) (by simpa using hf)

/-- A number of size `i` has every larger size. -/
theorem mem_ofSize_mono (h : x ∈ S.ofSize i) (hij : i ≤ j) : x ∈ S.ofSize j := by
  simpa [Nat.add_sub_cancel' hij] using S.mul_mem h (S.one_mem (j - i))

/-- The negative of a number of size `i` has size `i`. -/
theorem neg_mem (h : x ∈ S.ofSize i) : -x ∈ S.ofSize i :=
  S.neg_mem_iff.2 h

/-- The conjugate of a number of size `i` has size `i`. -/
theorem star_mem (h : x ∈ S.ofSize i) : star x ∈ S.ofSize i :=
  S.star_mem_iff.2 h

/-- The sum of two numbers of size `i` has size `i + 1`, when the rank is positive. -/
theorem add_mem [Nonempty ι] (hx : x ∈ S.ofSize i) (hy : y ∈ S.ofSize i) :
    x + y ∈ S.ofSize (i + 1) := by
  have hcard : Multiset.card ({x, y} : Multiset A) ≤ Fintype.card ι + 1 := by
    simpa using Nat.succ_le_succ (Fintype.card_pos (α := ι))
  have hmem : ∀ z ∈ ({x, y} : Multiset A), z ∈ S.ofSize i := by
    intro z hz
    rcases Multiset.mem_cons.1 hz with rfl | hz
    · exact hx
    · rwa [Multiset.mem_singleton.1 hz]
  simpa using S.multisetSum_mem hcard hmem

/-- The difference of two numbers of size `i` has size `i + 1`, when the rank is positive. -/
theorem sub_mem [Nonempty ι] (hx : x ∈ S.ofSize i) (hy : y ∈ S.ofSize i) :
    x - y ∈ S.ofSize (i + 1) := by
  simpa [sub_eq_add_neg] using add_mem hx (neg_mem hy)

/-- If `v` has size `j` and the entries of `w` on the support of `v` have size `i`, the dot
product of `w` and `v`, indexed by the basis, has size `i + j + 1`. -/
theorem dotProduct_mem_ofSize {v w : ι → A} (hw : ∀ a, v a ≠ 0 → w a ∈ S.ofSize i)
    (hv : v ∈ S.vecsOfSize j) : w ⬝ᵥ v ∈ S.ofSize (i + j + 1) := by
  refine sum_mem (Nat.le_succ _) fun a ↦ ?_
  by_cases ha : v a = 0
  · simpa [ha] using S.zero_mem (i + j)
  · exact S.mul_mem (hw a ha) (hv a)

/-- A matrix of size `i` has every larger size. -/
theorem HasMatrixSize.mono {l n : Type*} {X : Matrix l n A} (h : S.HasMatrixSize i X)
    (hij : i ≤ j) : S.HasMatrixSize j X :=
  fun a b ↦ mem_ofSize_mono (h a b) hij

/-- A vector of size `i` has every larger size. -/
theorem mem_vecsOfSize_mono {n : Type*} {v : n → A} (h : v ∈ S.vecsOfSize i) (hij : i ≤ j) :
    v ∈ S.vecsOfSize j :=
  fun a ↦ mem_ofSize_mono (h a) hij

/-- The identity matrix has every size. -/
theorem HasMatrixSize.one {n : Type*} [DecidableEq n] : S.HasMatrixSize i (1 : Matrix n n A) :=
  fun a b ↦ by
    by_cases h : a = b
    · rw [h, Matrix.one_apply_eq]
      exact S.one_mem i
    · rw [Matrix.one_apply_ne h]
      exact S.zero_mem i

/-- The Gram matrix has size `1`. -/
theorem hasMatrixSize_gram : S.HasMatrixSize 1 J :=
  S.gram_mem

/-- The inverse of the Gram matrix has size `1`. -/
theorem hasMatrixSize_gram_inv : S.HasMatrixSize 1 J⁻¹ :=
  S.gram_inv_mem

/-- The difference of two matrices of size `i` has size `i + 1`, when the rank is positive. -/
theorem HasMatrixSize.sub [Nonempty ι] {l n : Type*} {X Z : Matrix l n A} (hX : S.HasMatrixSize i X)
    (hZ : S.HasMatrixSize i Z) : S.HasMatrixSize (i + 1) (X - Z) :=
  fun a b ↦ sub_mem (hX a b) (hZ a b)

/-- A number of size `i` times a vector of size `j` is a vector of size `i + j`. -/
theorem smul_mem_vecsOfSize {n : Type*} {v : n → A} (hx : x ∈ S.ofSize i)
    (hv : v ∈ S.vecsOfSize j) : x • v ∈ S.vecsOfSize (i + j) :=
  fun a ↦ S.mul_mem hx (hv a)

/-- The product of a matrix of size `i`, with columns indexed by the basis, and a vector of size
`j` is a vector of size `i + j + 1`. -/
theorem HasMatrixSize.mulVec {l : Type*} {X : Matrix l ι A} {v : ι → A} (hX : S.HasMatrixSize i X)
    (hv : v ∈ S.vecsOfSize j) : X *ᵥ v ∈ S.vecsOfSize (i + j + 1) :=
  fun a ↦ dotProduct_mem_ofSize (fun b _ ↦ hX a b) hv

/-- The product of a matrix of size `i`, with columns indexed by the basis, and a matrix of size
`j`, with rows indexed by the basis, has size `i + j + 1`. -/
theorem HasMatrixSize.mul {l n : Type*} {X : Matrix l ι A} {Y : Matrix ι n A}
    (hX : S.HasMatrixSize i X) (hY : S.HasMatrixSize j Y) : S.HasMatrixSize (i + j + 1) (X * Y) :=
  fun a b ↦ by
    rw [mul_apply']
    exact dotProduct_mem_ofSize (fun c _ ↦ hX a c) fun c ↦ hY c b

end EntrySize

end TauCeti
