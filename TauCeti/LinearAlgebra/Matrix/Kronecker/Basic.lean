/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Logic.Equiv.Fin.ProdFin
import TauCeti.Logic.Equiv.Fin.Basic

/-!
# Kronecker products: distributivity, entrywise maps, and block identities

The Kronecker product `⊗ₖₜ[R]` of matrices with entries in two different `R`-modules distributes
over addition in the left factor (`Matrix.add_kroneckerTMul'`); Mathlib states this only when both
factors have the same entry type. Entrywise application of a multiplicative map commutes with
`⊗ₖ`.

A Kronecker product `Matrix.single i j 1 ⊗ₖ X` is the block matrix carrying `X` in the block from
`j` to `i` and zero elsewhere. Such block matrices multiply along chains: the product of
`single (a t) (b t) 1 ⊗ₖ X t` over a chain in which each block starts where the next one ends is
the single block of the product of the `X t`. Over a commutative semiring, `A ⊗ₖ B` acts
factorwise on pure coordinate tensors `p ↦ a p.fst * b p.snd`, and the corresponding bilinear
pairing factors as the product of the two factor pairings. The matrices `A ⊗ₖ 1` and `1 ⊗ₖ B`
commute over a commutative semiring. For `Fin`-indexed matrices whose index pairs are flattened by
`finProdFinEquiv`, `⊗ₖ` is associative, unital and symmetric up to the corresponding reindexings
of `Fin`.

## Main results

* `Matrix.add_kroneckerTMul'`: `(A₁ + A₂) ⊗ₖₜ[R] B = A₁ ⊗ₖₜ[R] B + A₂ ⊗ₖₜ[R] B`.
* `Matrix.map_kronecker`: `(A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f` for multiplicative `f`.
* `Matrix.reindex_finProdFinEquiv_kronecker_assoc`, `Matrix.reindex_finProdFinEquiv_one_kronecker`,
  `Matrix.reindex_finProdFinEquiv_kronecker_one`, `Matrix.reindex_finProdFinEquiv_kronecker_comm`:
  associativity, unit and symmetry laws of `⊗ₖ` on `Fin`-indexed matrices whose index pairs are
  flattened by `finProdFinEquiv`.
* `Matrix.mul_mul_apply_eq_sum_kronecker_transpose`: entrywise expansion of `A * X * B` as a sum
  weighted by `A ⊗ₖ Bᵀ`.
* `Matrix.dotProduct_one_kronecker_mulVec`: the pairing for `1 ⊗ₖ A` is the sum of the
  pairings for `A` on its blocks.
* `Matrix.kronecker_mulVec_mul`: `A ⊗ₖ B` acts on a product vector componentwise.
* `Matrix.sum_sum_kronecker`: the entry sum of `A ⊗ₖ B` is the product of the entry sums.
* `Matrix.single_one_kronecker_mul_single_one_kronecker`: two block matrices multiply blockwise.
* `Matrix.list_prod_ofFn_single_kronecker`: the product of the block matrices along a chain.
* `Matrix.mul_dotProduct_kronecker_mulVec_mul`: the dot product of `A ⊗ₖ B` on pure coordinate
  tensors `p ↦ a p.fst * b p.snd` factors.
* `Matrix.commute_kronecker_one_one_kronecker`: over a commutative semiring, `A ⊗ₖ 1` and `1 ⊗ₖ B`
  commute.
* `TauCeti.diagonal_pairSigns`: the diagonal matrix of the product signs `(r, c) ↦ ε r * ε' c` is
  the Kronecker product of the diagonal matrices of `ε` and `ε'`.

## Main definitions

* `TauCeti.pairSigns ε ε'`: the signs `(r, c) ↦ ε r * ε' c` on the entries of `R × C` matrices.
-/

public section

open scoped Kronecker

namespace Matrix

/-- Left distributivity of `⊗ₖₜ[R]` over `+` when the two factors have different entry types.
Mathlib's `Matrix.add_kroneckerTMul` asks for both factors to have the same entry type. -/
theorem add_kroneckerTMul' {R α β l m n p : Type*} [CommSemiring R] [AddCommMonoid α]
    [AddCommMonoid β] [Module R α] [Module R β] (A₁ A₂ : Matrix l m α) (B : Matrix n p β) :
    (A₁ + A₂) ⊗ₖₜ[R] B = A₁ ⊗ₖₜ[R] B + A₂ ⊗ₖₜ[R] B :=
  kroneckerMap_add_left _ TensorProduct.add_tmul _ _ _

/-- Entrywise application of a multiplicative map commutes with a Kronecker product. -/
@[simp]
theorem map_kronecker {R S l m n p F : Type*} [Mul R] [Mul S] [FunLike F R S]
    [MulHomClass F R S] (A : Matrix l m R) (B : Matrix n p R) (f : F) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f :=
  Matrix.ext fun ⟨i, k⟩ ⟨j, l⟩ ↦ map_mul f (A i j) (B k l)

/-- Entrywise expansion of a two-sided matrix product `A * X * B` as a sum weighted by the
Kronecker product `A ⊗ₖ Bᵀ`. -/
theorem mul_mul_apply_eq_sum_kronecker_transpose {R m₁ m₂ n₁ n₂ : Type*} [CommSemiring R]
    [Fintype m₂] [Fintype n₂] (A : Matrix m₁ m₂ R) (X : Matrix m₂ n₂ R) (B : Matrix n₂ n₁ R)
    (p : m₁) (q : n₁) :
    (A * X * B) p q = ∑ k : m₂ × n₂, (A ⊗ₖ Bᵀ) (p, q) k * X k.1 k.2 := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul, kroneckerMap_apply, transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_right_comm _ _ _

/-- Pairing two vectors against `1 ⊗ₖ A` sums the pairings against `A` on the blocks. -/
theorem dotProduct_one_kronecker_mulVec {R m n n' : Type*} [NonAssocSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype n'] (A : Matrix n n' R)
    (x : m × n → R) (y : m × n' → R) :
    x ⬝ᵥ (((1 : Matrix m m R) ⊗ₖ A) *ᵥ y) =
      ∑ i, (fun j ↦ x (i, j)) ⬝ᵥ (A *ᵥ fun j ↦ y (i, j)) := by
  simp [dotProduct, mulVec, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, Finset.sum_ite_eq]

/-- A Kronecker product acts on a product vector componentwise:
`((A ⊗ₖ B) *ᵥ (fun p ↦ x p.1 * y p.2)) (i, j) = (A *ᵥ x) i * (B *ᵥ y) j`. -/
theorem kronecker_mulVec_mul {R m n m' n' : Type*} [CommSemiring R] [Fintype n] [Fintype n']
    (A : Matrix m n R) (B : Matrix m' n' R) (x : n → R) (y : n' → R) :
    (A ⊗ₖ B) *ᵥ (fun p ↦ x p.1 * y p.2) = fun p ↦ (A *ᵥ x) p.1 * (B *ᵥ y) p.2 := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_mul_mul_comm _ _ _ _

/-- The sum of the entries of a Kronecker product is the product of the sums of the entries of
the two factors. -/
theorem sum_sum_kronecker {R l m n p : Type*} [NonUnitalNonAssocSemiring R] [Fintype l]
    [Fintype m] [Fintype n] [Fintype p] (A : Matrix l m R) (B : Matrix n p R) :
    ∑ x, ∑ y, (A ⊗ₖ B) x y = (∑ i, ∑ j, A i j) * ∑ k, ∑ k', B k k' := by
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, Finset.sum_mul_sum]

variable {R l m : Type*} [Semiring R] [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]

omit [Fintype l] [Fintype m] [DecidableEq m] in
/-- Two block matrices multiply blockwise when the first block ends where the second starts.
Unlike `Matrix.mul_kronecker_mul`, this needs no commutativity: the entries of a matrix unit are
central. -/
theorem single_one_kronecker_mul_single_one_kronecker {l' l'' m' m'' : Type*} [DecidableEq l']
    [DecidableEq l''] [Fintype l'] [Fintype m'] (i : l) (j : l') (k : l'') (X : Matrix m m' R)
    (Y : Matrix m' m'' R) :
    (single i j (1 : R) ⊗ₖ X) * (single j k 1 ⊗ₖ Y) = single i k 1 ⊗ₖ (X * Y) := by
  ext ⟨i', a⟩ ⟨k', c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [single_apply, Matrix.mul_apply, ite_and]
  split_ifs <;> rfl

/-- **A product of block matrices along a chain.** If each block `X t` sits in the block from `b t`
to `a t`, and each starts where the next one ends, then the product is the block of the product of
the `X t`, from the start `b (Fin.last n)` of the last block to the end `a 0` of the first. -/
theorem list_prod_ofFn_single_kronecker {n : ℕ} (a b : Fin (n + 1) → l)
    (X : Fin (n + 1) → Matrix m m R) (h : ∀ i : Fin n, b i.castSucc = a i.succ) :
    (List.ofFn fun t ↦ single (a t) (b t) (1 : R) ⊗ₖ X t).prod =
      single (a 0) (b (Fin.last n)) 1 ⊗ₖ (List.ofFn X).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : b 0 = a (Fin.succ 0) := h 0
    -- Peel off the first block only, so that `ih` applies to the remaining chain.
    rw [List.ofFn_succ, List.prod_cons, ih (fun i ↦ a i.succ) (fun i ↦ b i.succ)
      (fun i ↦ X i.succ) (fun i ↦ h i.succ)]
    simp [h0, single_one_kronecker_mul_single_one_kronecker, List.ofFn_succ]

/-- Over a commutative semiring, the bilinear pairing of `A ⊗ₖ B` on pure coordinate tensors
factors as the product of the pairings for `A` and `B`. -/
theorem mul_dotProduct_kronecker_mulVec_mul {R l m n p : Type*} [CommSemiring R]
    [Fintype l] [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix l m R) (B : Matrix n p R) (u : l → R) (v : n → R) (a : m → R) (b : p → R) :
    (fun q ↦ u q.fst * v q.snd) ⬝ᵥ (A ⊗ₖ B) *ᵥ (fun q ↦ a q.fst * b q.snd) =
      (u ⬝ᵥ A *ᵥ a) * (v ⬝ᵥ B *ᵥ b) := by
  rw [kronecker_mulVec_mul]
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
  exact mul_mul_mul_comm ..

/-- Flattening the index pairs of a triple Kronecker product with `finProdFinEquiv` is associative
up to the `finCongr` reindexing along `Nat.mul_assoc`. -/
theorem reindex_finProdFinEquiv_kronecker_assoc {α : Type*} [Semigroup α] {m n l m' n' l' : ℕ}
    (A : Matrix (Fin m) (Fin m') α) (B : Matrix (Fin n) (Fin n') α)
    (C : Matrix (Fin l) (Fin l') α) :
    reindex finProdFinEquiv finProdFinEquiv
        (A ⊗ₖ reindex finProdFinEquiv finProdFinEquiv (B ⊗ₖ C)) =
      reindex (finCongr (Nat.mul_assoc m n l)) (finCongr (Nat.mul_assoc m' n' l'))
        (reindex finProdFinEquiv finProdFinEquiv
          (reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B) ⊗ₖ C)) := by
  have key : ∀ {m n l : ℕ} (i : Fin (m * (n * l))),
      (Equiv.prodAssoc _ _ _).symm
          (Prod.map id finProdFinEquiv.symm (finProdFinEquiv.symm i)) =
        Prod.map finProdFinEquiv.symm id
          (finProdFinEquiv.symm ((finCongr (Nat.mul_assoc m n l)).symm i)) := by
    intro m n l i
    obtain ⟨⟨a, bc⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨b, c⟩, rfl⟩ := finProdFinEquiv.surjective bc
    rw [Equiv.symm_apply_apply, Prod.map_apply, Equiv.symm_apply_apply,
      ← TauCeti.finProdFinEquiv_assoc, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp
  simp only [reindex_apply, kroneckerMap_submatrix_left, kroneckerMap_submatrix_right,
    submatrix_submatrix, ← kronecker_assoc']
  congr 1 <;> funext i <;> exact key i

/-- Flattening `1 ⊗ₖ B` with `finProdFinEquiv`, where `1` is the `1 × 1` identity matrix, recovers
`B` up to the `finCongr` reindexing along `Nat.one_mul`. -/
theorem reindex_finProdFinEquiv_one_kronecker {α : Type*} [MulZeroOneClass α] {n n' : ℕ}
    (B : Matrix (Fin n) (Fin n') α) :
    reindex (finCongr (Nat.one_mul n)) (finCongr (Nat.one_mul n'))
      (reindex finProdFinEquiv finProdFinEquiv ((1 : Matrix (Fin 1) (Fin 1) α) ⊗ₖ B)) = B := by
  have h : ∀ {n : ℕ} (i : Fin n),
      (finCongr (Nat.one_mul n)).symm i = finProdFinEquiv ((0 : Fin 1), i) := fun i ↦
    (Equiv.symm_apply_eq _).mpr (TauCeti.finProdFinEquiv_zero_left _ i).symm
  ext i j
  simp only [reindex_apply, submatrix_apply, h, Equiv.symm_apply_apply, kroneckerMap_apply,
    one_apply_eq, one_mul]

/-- Flattening `A ⊗ₖ 1` with `finProdFinEquiv`, where `1` is the `1 × 1` identity matrix, recovers
`A` up to the `finCongr` reindexing along `Nat.mul_one`. -/
theorem reindex_finProdFinEquiv_kronecker_one {α : Type*} [MulZeroOneClass α] {n n' : ℕ}
    (A : Matrix (Fin n) (Fin n') α) :
    reindex (finCongr (Nat.mul_one n)) (finCongr (Nat.mul_one n'))
      (reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) α))) = A := by
  have h : ∀ {n : ℕ} (i : Fin n),
      (finCongr (Nat.mul_one n)).symm i = finProdFinEquiv (i, (0 : Fin 1)) := fun i ↦
    (Equiv.symm_apply_eq _).mpr (TauCeti.finProdFinEquiv_zero_right _ i).symm
  ext i j
  simp only [reindex_apply, submatrix_apply, h, Equiv.symm_apply_apply, kroneckerMap_apply,
    one_apply_eq, mul_one]

/-- After flattening with `finProdFinEquiv`, exchanging the Kronecker factors is reindexing along
`TauCeti.finMulCommEquiv`. -/
theorem reindex_finProdFinEquiv_kronecker_comm {α : Type*} [CommMagma α] {m n m' n' : ℕ}
    (A : Matrix (Fin m) (Fin m') α) (B : Matrix (Fin n) (Fin n') α) :
    reindex (TauCeti.finMulCommEquiv : Fin (m * n) ≃ Fin (n * m))
      (TauCeti.finMulCommEquiv : Fin (m' * n') ≃ Fin (n' * m'))
      (reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)) =
      reindex finProdFinEquiv finProdFinEquiv (B ⊗ₖ A) := by
  ext i j
  obtain ⟨⟨b, a⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b', a'⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [reindex_apply, submatrix_apply, TauCeti.finMulCommEquiv_symm,
    TauCeti.finMulCommEquiv_finProdFinEquiv, Equiv.symm_apply_apply, kroneckerMap_apply, mul_comm]

end Matrix

namespace Matrix

/-- For general square matrices `A` and `B`, the Kronecker summands `A ⊗ I` and `I ⊗ B`
commute. The commutativity of `R` cannot be dropped: over `R = Matrix (Fin 2) (Fin 2) ℝ` with
`V = W = Fin 1`, `A = !![!![0, 1; 0, 0]]` and `B = !![!![0, 0; 1, 0]]`, the two products have
single entries `!![1, 0; 0, 0]` and `!![0, 0; 0, 1]` respectively. -/
theorem commute_kronecker_one_one_kronecker {V W R : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W] [CommSemiring R] (A : Matrix V V R) (B : Matrix W W R) :
    Commute (A ⊗ₖ (1 : Matrix W W R)) ((1 : Matrix V V R) ⊗ₖ B) := by
  simp only [Commute, SemiconjBy, ← mul_kronecker_mul, mul_one, one_mul]

end Matrix

namespace TauCeti

open Matrix

variable {R C : Type*}

/-- For sign vectors `ε` on `R` and `ε'` on `C`, the signs `(r, c) ↦ ε r * ε' c` on the entries of
`R × C` matrices: the signs of the hermitian form on maps from a space of signs `ε'` to a space of
signs `ε`, the row index `r ∈ R` being a coordinate of the target and the column index `c ∈ C` a
coordinate of the source. -/
def pairSigns (ε : R → ℤˣ) (ε' : C → ℤˣ) (i : R × C) : ℤˣ := ε i.1 * ε' i.2

/-- The sign of `pairSigns ε ε'` at `(r, c)` is `ε r * ε' c`. -/
@[simp]
theorem pairSigns_apply (ε : R → ℤˣ) (ε' : C → ℤˣ) (r : R) (c : C) :
    pairSigns ε ε' (r, c) = ε r * ε' c :=
  (rfl)

/-- The diagonal matrix of the signs `pairSigns ε ε'` is the Kronecker product of the diagonal
matrices of `ε` and of `ε'`. -/
theorem diagonal_pairSigns {A : Type*} [NonAssocRing A] [DecidableEq R] [DecidableEq C]
    (ε : R → ℤˣ) (ε' : C → ℤˣ) :
    diagonal (fun i ↦ ((pairSigns ε ε' i : ℤ) : A)) =
      diagonal (fun r ↦ ((ε r : ℤ) : A)) ⊗ₖ diagonal (fun c ↦ ((ε' c : ℤ) : A)) := by
  rw [diagonal_kronecker_diagonal]
  congr 1
  ext ⟨r, c⟩
  rw [pairSigns_apply, Units.val_mul, Int.cast_mul]

end TauCeti
