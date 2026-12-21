/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Symmetric association schemes and the Bose–Mesner algebra

A symmetric association scheme with `d` classes on a finite type `X` is a class function
`rel : X → X → Fin (d + 1)` (`TauCeti.IsAssocScheme`) such that class `0` is the diagonal, every
class is symmetric and nonempty, and the number of `z` with `rel x z = i` and `rel z y = j`
depends only on the class of `(x, y)`. This is the definition of Bose and Shimamoto; the
commutative but nonsymmetric schemes of Delsarte's wider definition are not treated.

The class `i` has the real `0/1` adjacency matrix `A_i` (`TauCeti.adjMat`), and the real span of
these matrices is the Bose–Mesner algebra (`TauCeti.bmAlgebra`). The valency `v_i`
(`TauCeti.valency`) and the intersection number `p^k_ij` (`TauCeti.intersectionNumber`) are
defined as averages over all pairs of a class, so that they make sense for every class function;
on a scheme they are the common values of the literature (`IsAssocScheme.valency_eq_card`,
`IsAssocScheme.intersectionNumber_eq_card`).

## Main results

* `TauCeti.mem_bmAlgebra_iff`: a matrix lies in the Bose–Mesner algebra exactly when it is
  constant on every class.
* `IsAssocScheme.adjMat_zero`, `TauCeti.sum_adjMat`, `IsAssocScheme.transpose_adjMat`,
  `TauCeti.adjMat_hadamard_adjMat`: `A_0 = I`, `∑ i, A_i = J`, `A_iᵀ = A_i` and
  `A_i ⊙ A_j = δ_ij A_i`.
* `IsAssocScheme.linearIndependent_adjMat`, `IsAssocScheme.finrank_bmAlgebra`: the `A_i` are
  linearly independent, so the Bose–Mesner algebra has dimension `d + 1`.
* `IsAssocScheme.adjMat_mul_adjMat`: `A_i A_j = ∑ k, p^k_ij A_k`.
* `IsAssocScheme.bmSubalgebra`, `IsAssocScheme.mul_comm_of_mem_bmAlgebra`: the Bose–Mesner algebra
  is a commutative subalgebra, closed under the entrywise product
  (`TauCeti.hadamard_mem_bmAlgebra`) and under transposition; `IsAssocScheme.bmCommRing` is its
  commutative ring structure.
* `IsAssocScheme.intersectionNumber_apply_zero`, `IsAssocScheme.intersectionNumber_zero_left`,
  `IsAssocScheme.intersectionNumber_comm`, `IsAssocScheme.intersectionNumber_mul_valency`:
  `p^0_ij = δ_ij v_j`, `p^k_0j = δ_jk`, `p^k_ij = p^k_ji` and `p^k_ij v_k = p^j_ik v_j`.
* `TauCeti.sum_sum_apply_eq_sum_mul_valency`: summing a class function over `X × X` groups the
  pairs by their relation class: `∑ z, ∑ x, g (rel x z) = ∑ l, |X| v_l g l`.
* `TauCeti.isAssocScheme_ite_eq`: equality and inequality form a scheme with one class on any
  type with at least two points.

## References

* R. C. Bose and T. Shimamoto, *Classification and analysis of partially balanced incomplete
  block designs with two associate classes*, J. Amer. Statist. Assoc. 47 (1952), 151–184.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §11.1 (axioms (i)–(iv)
  and Theorem 11.1.1) and §11.2.
* C. Godsil, *Association Schemes*, lecture notes, University of Waterloo, 2010, §1.1–§1.3.
-/

public section

noncomputable section

open Finset Matrix

namespace TauCeti

variable {X : Type*} {d : ℕ}

/-! ### Adjacency matrices of a class function -/

/-- The adjacency matrix `A_i` of class `i` of a class function `rel`: the real `0/1` matrix of
the relation `rel x y = i`. -/
def adjMat (rel : X → X → Fin (d + 1)) (i : Fin (d + 1)) : Matrix X X ℝ :=
  Matrix.of fun x y => if rel x y = i then 1 else 0

/-- The Bose–Mesner algebra of a class function `rel`: the real span of its adjacency matrices.
For a scheme it is a subalgebra, `IsAssocScheme.bmSubalgebra`. -/
def bmAlgebra (rel : X → X → Fin (d + 1)) : Submodule ℝ (Matrix X X ℝ) :=
  Submodule.span ℝ (Set.range (adjMat rel))

section Matrices

variable (rel : X → X → Fin (d + 1))

@[simp]
theorem adjMat_apply (i : Fin (d + 1)) (x y : X) :
    adjMat rel i x y = if rel x y = i then 1 else 0 := by
  simp [adjMat]

/-- A linear combination of the adjacency matrices is the matrix whose entry at `(x, y)` is the
coefficient of the class of `(x, y)`. -/
theorem sum_smul_adjMat (c : Fin (d + 1) → ℝ) :
    ∑ k, c k • adjMat rel k = Matrix.of fun x y => c (rel x y) := by
  ext x y
  simp [Matrix.sum_apply]

/-- The adjacency matrices sum to the all-ones matrix `J`. -/
@[simp]
theorem sum_adjMat : ∑ i, adjMat rel i = Matrix.of fun _ _ => 1 := by
  ext x y
  simp [Matrix.sum_apply]

/-- The entrywise product of two adjacency matrices: `A_i ⊙ A_j = δ_ij A_i`. -/
theorem adjMat_hadamard_adjMat (i j : Fin (d + 1)) :
    adjMat rel i ⊙ adjMat rel j = if i = j then adjMat rel i else 0 := by
  split_ifs with hij
  · subst hij
    ext x y
    simp
  · ext x y
    simp only [hadamard_apply, adjMat_apply, ite_zero_mul_ite_zero, mul_one, Matrix.zero_apply,
      ite_eq_right_iff, one_ne_zero, imp_false, not_and]
    rintro rfl
    exact hij

/-- Every adjacency matrix lies in the Bose–Mesner algebra. -/
theorem adjMat_mem_bmAlgebra (i : Fin (d + 1)) : adjMat rel i ∈ bmAlgebra rel :=
  Submodule.subset_span (Set.mem_range_self i)

/-- The Bose–Mesner algebra is the real span of the adjacency matrices. -/
theorem bmAlgebra_eq_span : bmAlgebra rel = Submodule.span ℝ (Set.range (adjMat rel)) := by
  rw [bmAlgebra]

/-- A matrix lies in the Bose–Mesner algebra exactly when it is a linear combination of the
adjacency matrices. -/
theorem mem_bmAlgebra_iff_exists_sum {M : Matrix X X ℝ} :
    M ∈ bmAlgebra rel ↔ ∃ c : Fin (d + 1) → ℝ, ∑ k, c k • adjMat rel k = M := by
  rw [bmAlgebra_eq_span, Submodule.mem_span_range_iff_exists_fun]

/-- A matrix lies in the Bose–Mesner algebra exactly when it is constant on every class. -/
theorem mem_bmAlgebra_iff {M : Matrix X X ℝ} :
    M ∈ bmAlgebra rel ↔ ∀ x y x' y', rel x y = rel x' y' → M x y = M x' y' := by
  rw [mem_bmAlgebra_iff_exists_sum]
  constructor
  · rintro ⟨c, rfl⟩ x y x' y' h
    simp [h]
  · intro hM
    classical
    refine ⟨fun k => if h : ∃ p : X × X, rel p.1 p.2 = k then M h.choose.1 h.choose.2 else 0, ?_⟩
    rw [sum_smul_adjMat]
    ext x y
    have h : ∃ p : X × X, rel p.1 p.2 = rel x y := ⟨(x, y), rfl⟩
    simp only [of_apply, h, ↓reduceDIte]
    exact hM _ _ _ _ h.choose_spec

/-- A matrix whose entry at `(x, y)` depends only on the class of `(x, y)` lies in the
Bose–Mesner algebra; for instance the all-ones matrix `J`. -/
theorem matrixOf_mem_bmAlgebra (c : Fin (d + 1) → ℝ) :
    (Matrix.of fun x y => c (rel x y)) ∈ bmAlgebra rel :=
  (mem_bmAlgebra_iff rel).2 fun x y x' y' h => by simp [h]

variable {rel} in
/-- The Bose–Mesner algebra is closed under the entrywise product. -/
theorem hadamard_mem_bmAlgebra {M N : Matrix X X ℝ} (hM : M ∈ bmAlgebra rel)
    (hN : N ∈ bmAlgebra rel) : M ⊙ N ∈ bmAlgebra rel := by
  rw [mem_bmAlgebra_iff] at hM hN ⊢
  intro x y x' y' h
  simp [hM x y x' y' h, hN x y x' y' h]

end Matrices

variable [Fintype X]

/-! ### Schemes, valencies and intersection numbers -/

/-- A symmetric association scheme with `d` classes on a finite type `X`, given by its class
function `rel : X → X → Fin (d + 1)`: class `0` is the diagonal, every class is symmetric and
nonempty, and for all `i`, `j` the number of `z` with `rel x z = i` and `rel z y = j` depends
only on the class of `(x, y)` (Brouwer–Haemers, §11.1, axioms (i)–(iv)). -/
structure IsAssocScheme (rel : X → X → Fin (d + 1)) : Prop where
  /-- Class `0` is the diagonal. -/
  rel_eq_zero_iff : ∀ x y, rel x y = 0 ↔ x = y
  /-- Every class is symmetric. -/
  rel_comm : ∀ x y, rel x y = rel y x
  /-- Every class is nonempty. -/
  exists_rel_eq : ∀ i, ∃ x y, rel x y = i
  /-- The number of `z` with `rel x z = i` and `rel z y = j` depends only on `rel x y`. -/
  card_eq : ∀ i j x y x' y', rel x y = rel x' y' →
    #{z | rel x z = i ∧ rel z y = j} = #{z | rel x' z = i ∧ rel z y' = j}

/-- The valency `v_i` of class `i`: the number of ordered pairs in class `i` divided by `|X|`.
On a scheme it is the number of `y` with `rel x y = i`, for every `x`
(`IsAssocScheme.valency_eq_card`). -/
def valency (rel : X → X → Fin (d + 1)) (i : Fin (d + 1)) : ℝ :=
  (#{p : X × X | rel p.1 p.2 = i} : ℝ) / Fintype.card X

/-- The intersection number `p^k_ij`: the number of triples `(x, y, z)` with `rel x y = k`,
`rel x z = i` and `rel z y = j`, divided by the number of pairs in class `k`. On a scheme it is
the number of such `z` for every pair `(x, y)` in class `k`
(`IsAssocScheme.intersectionNumber_eq_card`). -/
def intersectionNumber (rel : X → X → Fin (d + 1)) (i j k : Fin (d + 1)) : ℝ :=
  (#{t : X × X × X | rel t.1 t.2.1 = k ∧ rel t.1 t.2.2 = i ∧ rel t.2.2 t.2.1 = j} : ℝ) /
    #{p : X × X | rel p.1 p.2 = k}

/-- Unfolds `valency` to its defining quotient. -/
theorem valency_def (rel : X → X → Fin (d + 1)) (i : Fin (d + 1)) :
    valency rel i = (#{p : X × X | rel p.1 p.2 = i} : ℝ) / Fintype.card X :=
  (rfl)

/-- Unfolds `intersectionNumber` to its defining quotient. -/
theorem intersectionNumber_def (rel : X → X → Fin (d + 1)) (i j k : Fin (d + 1)) :
    intersectionNumber rel i j k =
      (#{t : X × X × X | rel t.1 t.2.1 = k ∧ rel t.1 t.2.2 = i ∧ rel t.2.2 t.2.1 = j} : ℝ) /
        #{p : X × X | rel p.1 p.2 = k} :=
  (rfl)

/-- The intersection matrix `L_i` of class `i`, with entries `(L_i)_(k,j) = p^k_(i,j)`. -/
def intersectionMatrix (rel : X → X → Fin (d + 1)) (i : Fin (d + 1)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun k j => intersectionNumber rel i j k

/-- The `(k, j)` entry of the intersection matrix `L_i` is the intersection number `p^k_ij`. -/
@[simp]
theorem intersectionMatrix_apply (rel : X → X → Fin (d + 1)) (i k j : Fin (d + 1)) :
    intersectionMatrix rel i k j = intersectionNumber rel i j k :=
  (rfl)

section Counting

variable (rel : X → X → Fin (d + 1))

/-- The `(x, y)` entry of `A_i A_j` counts the `z` with `rel x z = i` and `rel z y = j`. -/
theorem adjMat_mul_adjMat_apply_eq_card (i j : Fin (d + 1)) (x y : X) :
    (adjMat rel i * adjMat rel j) x y = #{z | rel x z = i ∧ rel z y = j} := by
  simp only [Matrix.mul_apply, adjMat_apply, ite_zero_mul_ite_zero, mul_one, sum_boole]

/-- The row of `A_i` at `x` has as many ones as there are `y` with `rel x y = i`. -/
theorem sum_adjMat_apply (i : Fin (d + 1)) (x : X) :
    ∑ y, adjMat rel i x y = #{y | rel x y = i} := by
  simp

/-- `|X| v_i` is the number of ordered pairs in class `i`. -/
theorem card_mul_valency (i : Fin (d + 1)) :
    (Fintype.card X : ℝ) * valency rel i = #{p : X × X | rel p.1 p.2 = i} := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp
  · rw [valency, mul_div_cancel₀]
    exact_mod_cast Fintype.card_ne_zero

/-- Summing a class function over `X × X` groups the pairs by their relation class: class `l`
occurs `|X| v_l` times. -/
theorem sum_sum_apply_eq_sum_mul_valency (g : Fin (d + 1) → ℝ) :
    (∑ z : X, ∑ x : X, g (rel x z)) =
      ∑ l : Fin (d + 1), (Fintype.card X : ℝ) * valency rel l * g l := by
  have hprod : (∑ z : X, ∑ x : X, g (rel x z)) = ∑ p : X × X, g (rel p.1 p.2) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hprod, ← Finset.sum_fiberwise' (Finset.univ : Finset (X × X))
    (fun p : X × X => rel p.1 p.2) g]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← card_mul_valency]

/-- Counting the pairs in class `k`. -/
private theorem card_pairs_eq_sum (k : Fin (d + 1)) :
    #{p : X × X | rel p.1 p.2 = k} = ∑ x, #{y | rel x y = k} := by
  simp only [card_filter, Fintype.sum_prod_type]

/-- If every `x` has exactly `c` partners `y` with `rel x y = i`, the valency of class `i` is `c`;
the relation need not be a scheme. -/
theorem valency_eq_of_forall_card_filter_eq [Nonempty X] {i : Fin (d + 1)} {c : ℕ}
    (h : ∀ x, #{y | rel x y = i} = c) : valency rel i = c := by
  rw [← mul_right_inj' (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := X))), card_mul_valency,
    card_pairs_eq_sum]
  simp [h]

/-- Counting the triples `(x, y, z)` with `(x, y)` in class `k` fibrewise over `(x, y)`. -/
private theorem card_triples_eq_sum (i j k : Fin (d + 1)) :
    (#{t : X × X × X | rel t.1 t.2.1 = k ∧ rel t.1 t.2.2 = i ∧ rel t.2.2 t.2.1 = j} : ℝ) =
      ∑ x, ∑ y, adjMat rel k x y * #{z | rel x z = i ∧ rel z y = j} := by
  simp only [card_filter, Fintype.sum_prod_type, Nat.cast_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : rel x y = k <;> simp [h]

/-- `#{(x, y) | rel x y = k} p^k_ij` is the number of triples `(x, y, z)` with `rel x y = k`,
`rel x z = i` and `rel z y = j`. -/
theorem card_mul_intersectionNumber (i j k : Fin (d + 1)) :
    (#{p : X × X | rel p.1 p.2 = k} : ℝ) * intersectionNumber rel i j k =
      #{t : X × X × X | rel t.1 t.2.1 = k ∧ rel t.1 t.2.2 = i ∧ rel t.2.2 t.2.1 = j} := by
  rcases eq_or_ne #{p : X × X | rel p.1 p.2 = k} 0 with h0 | h0
  · simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, Prod.forall] at h0
    simp [h0]
  · rw [intersectionNumber, mul_div_cancel₀]
    exact_mod_cast h0

/-- Summing a matrix that is constant on class `k` against `A_k`. -/
private theorem sum_adjMat_mul_of_eq {k : Fin (d + 1)} {f : X → X → ℝ} {c : ℝ}
    (hf : ∀ x y, rel x y = k → f x y = c) :
    ∑ x, ∑ y, adjMat rel k x y * f x y = #{p : X × X | rel p.1 p.2 = k} * c := by
  have : ∀ x y, adjMat rel k x y * f x y = (if rel x y = k then 1 else 0) * c := by
    intro x y
    by_cases hxy : rel x y = k <;> simp [hxy, hf x y]
  simp only [this, ← sum_mul, sum_boole, card_pairs_eq_sum, Nat.cast_sum]

end Counting

namespace IsAssocScheme

variable {rel : X → X → Fin (d + 1)}

/-- The underlying type of a scheme is nonempty. -/
theorem nonempty (h : IsAssocScheme rel) : Nonempty X := by
  obtain ⟨x, -, -⟩ := h.exists_rel_eq 0
  exact ⟨x⟩

/-- The underlying type of a scheme has nonzero cardinality. -/
theorem card_ne_zero (h : IsAssocScheme rel) : Fintype.card X ≠ 0 :=
  have := h.nonempty
  Fintype.card_ne_zero

/-- The underlying type of a scheme has nonzero cardinality, as a real number. -/
theorem natCast_card_ne_zero (h : IsAssocScheme rel) : (Fintype.card X : ℝ) ≠ 0 := by
  exact_mod_cast h.card_ne_zero

/-- Every point is in class `0` with itself. -/
theorem rel_self (h : IsAssocScheme rel) (x : X) : rel x x = 0 :=
  (h.rel_eq_zero_iff x x).2 rfl

/-- The adjacency matrix of class `0` is the identity. -/
theorem adjMat_zero [DecidableEq X] (h : IsAssocScheme rel) : adjMat rel 0 = 1 := by
  ext x y
  simp [Matrix.one_apply, h.rel_eq_zero_iff]

/-- Every adjacency matrix of a scheme is symmetric. -/
@[simp]
theorem transpose_adjMat (h : IsAssocScheme rel) (i : Fin (d + 1)) :
    (adjMat rel i)ᵀ = adjMat rel i := by
  ext x y
  rw [transpose_apply, adjMat_apply, adjMat_apply, h.rel_comm]

/-- Every adjacency matrix of a scheme is symmetric. -/
theorem isSymm_adjMat (h : IsAssocScheme rel) (i : Fin (d + 1)) : (adjMat rel i).IsSymm :=
  h.transpose_adjMat i

/-- Every adjacency matrix of a scheme is nonzero. -/
theorem adjMat_ne_zero (h : IsAssocScheme rel) (i : Fin (d + 1)) : adjMat rel i ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := h.exists_rel_eq i
  intro h0
  simpa [hxy] using congr_fun (congr_fun h0 x) y

/-- The adjacency matrices of a scheme are linearly independent. -/
theorem linearIndependent_adjMat (h : IsAssocScheme rel) : LinearIndependent ℝ (adjMat rel) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  obtain ⟨x, y, rfl⟩ := h.exists_rel_eq k
  rw [sum_smul_adjMat] at hc
  simpa using congr_fun (congr_fun hc x) y

/-- The Bose–Mesner algebra of a scheme with `d` classes has dimension `d + 1`. -/
theorem finrank_bmAlgebra (h : IsAssocScheme rel) : Module.finrank ℝ (bmAlgebra rel) = d + 1 := by
  rw [bmAlgebra_eq_span, finrank_span_eq_card h.linearIndependent_adjMat, Fintype.card_fin]

/-- On a scheme, the valency `v_i` is the number of `y` with `rel x y = i`, for every `x`. -/
theorem valency_eq_card (h : IsAssocScheme rel) (i : Fin (d + 1)) (x : X) :
    valency rel i = #{y | rel x y = i} := by
  have hrow : ∀ x', #{y | rel x' y = i} = #{y | rel x y = i} := by
    intro x'
    have hc := h.card_eq i i x' x' x x (by rw [h.rel_self, h.rel_self])
    simpa only [h.rel_comm _ x', h.rel_comm _ x, and_self] using hc
  have : Nonempty X := ⟨x⟩
  exact valency_eq_of_forall_card_filter_eq rel hrow

/-- On a scheme, every class has nonzero valency. -/
theorem valency_ne_zero (h : IsAssocScheme rel) (i : Fin (d + 1)) : valency rel i ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := h.exists_rel_eq i
  rw [h.valency_eq_card i x, Nat.cast_ne_zero]
  exact Finset.card_ne_zero.2 ⟨y, by simp [hxy]⟩

/-- On a scheme, the intersection number `p^k_ij` is the number of `z` with `rel x z = i` and
`rel z y = j`, for every pair `(x, y)` in class `k`. -/
theorem intersectionNumber_eq_card (h : IsAssocScheme rel) {i j k : Fin (d + 1)} {x y : X}
    (hxy : rel x y = k) : intersectionNumber rel i j k = #{z | rel x z = i ∧ rel z y = j} := by
  have hpos : (#{p : X × X | rel p.1 p.2 = k} : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.2 ⟨(x, y), by simp [hxy]⟩).ne'
  rw [← mul_right_inj' hpos, card_mul_intersectionNumber, card_triples_eq_sum,
    sum_adjMat_mul_of_eq rel fun x' y' h' => by rw [h.card_eq i j x' y' x y (h'.trans hxy.symm)]]

/-- On a scheme, `p^k_ij ≠ 0` for the class `k` of `(x, y)` exactly when some `z` satisfies
`rel x z = i` and `rel z y = j`. -/
theorem intersectionNumber_ne_zero_iff (h : IsAssocScheme rel) {i j : Fin (d + 1)} {x y : X} :
    intersectionNumber rel i j (rel x y) ≠ 0 ↔ ∃ z, rel x z = i ∧ rel z y = j := by
  rw [h.intersectionNumber_eq_card rfl, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, card_pos,
    filter_nonempty_iff]
  simp

/-- On a scheme, the `(x, y)` entry of `A_i A_j` is `p^k_ij` for the class `k` of `(x, y)`. -/
theorem adjMat_mul_adjMat_apply (h : IsAssocScheme rel) (i j : Fin (d + 1)) (x y : X) :
    (adjMat rel i * adjMat rel j) x y = intersectionNumber rel i j (rel x y) := by
  rw [h.intersectionNumber_eq_card rfl, adjMat_mul_adjMat_apply_eq_card]

/-- The product of two adjacency matrices of a scheme: `A_i A_j = ∑ k, p^k_ij A_k`. -/
theorem adjMat_mul_adjMat (h : IsAssocScheme rel) (i j : Fin (d + 1)) :
    adjMat rel i * adjMat rel j = ∑ k, intersectionNumber rel i j k • adjMat rel k := by
  rw [sum_smul_adjMat]
  ext x y
  rw [h.adjMat_mul_adjMat_apply, of_apply]

/-- Class `0` of a scheme has valency `1`. -/
@[simp]
theorem valency_zero (h : IsAssocScheme rel) : valency rel 0 = 1 := by
  obtain ⟨x⟩ := h.nonempty
  rw [h.valency_eq_card 0 x, Nat.cast_eq_one, card_eq_one]
  exact ⟨x, by ext y; simp [h.rel_eq_zero_iff, eq_comm]⟩

/-- On a scheme, every row of `A_i` has `v_i` ones. -/
theorem sum_adjMat_apply_eq_valency (h : IsAssocScheme rel) (i : Fin (d + 1)) (x : X) :
    ∑ y, adjMat rel i x y = valency rel i := by
  rw [sum_adjMat_apply, h.valency_eq_card i x]

/-! ### The Bose–Mesner algebra of a scheme -/

/-- Every matrix in the Bose–Mesner algebra of a scheme is symmetric. -/
theorem transpose_eq_self_of_mem_bmAlgebra (h : IsAssocScheme rel) {M : Matrix X X ℝ}
    (hM : M ∈ bmAlgebra rel) : Mᵀ = M := by
  ext x y
  exact (mem_bmAlgebra_iff rel).1 hM y x x y (h.rel_comm y x)

/-- The Bose–Mesner algebra of a scheme is closed under transposition. -/
theorem transpose_mem_bmAlgebra (h : IsAssocScheme rel) {M : Matrix X X ℝ}
    (hM : M ∈ bmAlgebra rel) : Mᵀ ∈ bmAlgebra rel := by
  rwa [h.transpose_eq_self_of_mem_bmAlgebra hM]

/-- The identity matrix lies in the Bose–Mesner algebra of a scheme. -/
theorem one_mem_bmAlgebra [DecidableEq X] (h : IsAssocScheme rel) : 1 ∈ bmAlgebra rel :=
  h.adjMat_zero ▸ adjMat_mem_bmAlgebra rel 0

/-- The Bose–Mesner algebra of a scheme is closed under matrix multiplication. -/
theorem mul_mem_bmAlgebra (h : IsAssocScheme rel) {M N : Matrix X X ℝ}
    (hM : M ∈ bmAlgebra rel) (hN : N ∈ bmAlgebra rel) : M * N ∈ bmAlgebra rel := by
  obtain ⟨a, rfl⟩ := (mem_bmAlgebra_iff_exists_sum rel).1 hM
  obtain ⟨b, rfl⟩ := (mem_bmAlgebra_iff_exists_sum rel).1 hN
  simp only [sum_mul, mul_sum, smul_mul_smul_comm, h.adjMat_mul_adjMat]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (adjMat_mem_bmAlgebra rel k))

/-- The Bose–Mesner algebra of a scheme is commutative: any two of its elements commute. -/
theorem mul_comm_of_mem_bmAlgebra (h : IsAssocScheme rel) {M N : Matrix X X ℝ}
    (hM : M ∈ bmAlgebra rel) (hN : N ∈ bmAlgebra rel) : M * N = N * M := by
  rw [← h.transpose_eq_self_of_mem_bmAlgebra (h.mul_mem_bmAlgebra hM hN), transpose_mul,
    h.transpose_eq_self_of_mem_bmAlgebra hM, h.transpose_eq_self_of_mem_bmAlgebra hN]

/-- The adjacency matrices of a scheme commute. -/
theorem adjMat_mul_comm (h : IsAssocScheme rel) (i j : Fin (d + 1)) :
    adjMat rel i * adjMat rel j = adjMat rel j * adjMat rel i :=
  h.mul_comm_of_mem_bmAlgebra (adjMat_mem_bmAlgebra rel i) (adjMat_mem_bmAlgebra rel j)

/-- The Bose–Mesner algebra of a scheme as a subalgebra of `Matrix X X ℝ`. -/
def bmSubalgebra [DecidableEq X] (h : IsAssocScheme rel) : Subalgebra ℝ (Matrix X X ℝ) :=
  (bmAlgebra rel).toSubalgebra h.one_mem_bmAlgebra fun _ _ => h.mul_mem_bmAlgebra

/-- The underlying submodule of `IsAssocScheme.bmSubalgebra` is `TauCeti.bmAlgebra`. -/
@[simp]
theorem toSubmodule_bmSubalgebra [DecidableEq X] (h : IsAssocScheme rel) :
    Subalgebra.toSubmodule h.bmSubalgebra = bmAlgebra rel :=
  Submodule.toSubalgebra_toSubmodule _ _ _

/-- Membership in `IsAssocScheme.bmSubalgebra` is membership in `TauCeti.bmAlgebra`. -/
@[simp]
theorem mem_bmSubalgebra [DecidableEq X] (h : IsAssocScheme rel) {M : Matrix X X ℝ} :
    M ∈ h.bmSubalgebra ↔ M ∈ bmAlgebra rel :=
  Submodule.mem_toSubalgebra

/-- The Bose–Mesner algebra of a scheme as a commutative ring, extending the ring structure of the
subalgebra `IsAssocScheme.bmSubalgebra` by `IsAssocScheme.mul_comm_of_mem_bmAlgebra`. It is not an
instance, as it depends on the proof `h`; bring it into scope with `let := h.bmCommRing`. -/
abbrev bmCommRing [DecidableEq X] (h : IsAssocScheme rel) : CommRing h.bmSubalgebra :=
  { (inferInstance : Ring h.bmSubalgebra) with
    mul_comm := fun a b ↦ Subtype.ext <| h.mul_comm_of_mem_bmAlgebra
      ((h.mem_bmSubalgebra).1 a.property) ((h.mem_bmSubalgebra).1 b.property) }

/-! ### Identities between intersection numbers -/

/-- `p^k_ij = p^k_ji` on a scheme. -/
theorem intersectionNumber_comm (h : IsAssocScheme rel) (i j k : Fin (d + 1)) :
    intersectionNumber rel i j k = intersectionNumber rel j i k := by
  obtain ⟨x, y, rfl⟩ := h.exists_rel_eq k
  rw [← h.adjMat_mul_adjMat_apply, h.adjMat_mul_comm, h.adjMat_mul_adjMat_apply]

/-- `p^k_0j = δ_jk` on a scheme. -/
theorem intersectionNumber_zero_left (h : IsAssocScheme rel) (j k : Fin (d + 1)) :
    intersectionNumber rel 0 j k = if j = k then 1 else 0 := by
  classical
  obtain ⟨x, y, rfl⟩ := h.exists_rel_eq k
  rw [← h.adjMat_mul_adjMat_apply, h.adjMat_zero, Matrix.one_mul, adjMat_apply]
  simp only [eq_comm]

/-- `p^k_i0 = δ_ik` on a scheme. -/
theorem intersectionNumber_zero_right (h : IsAssocScheme rel) (i k : Fin (d + 1)) :
    intersectionNumber rel i 0 k = if i = k then 1 else 0 := by
  rw [h.intersectionNumber_comm, h.intersectionNumber_zero_left]

/-- `p^0_ij = δ_ij v_j` on a scheme. -/
theorem intersectionNumber_apply_zero (h : IsAssocScheme rel) (i j : Fin (d + 1)) :
    intersectionNumber rel i j 0 = if i = j then valency rel j else 0 := by
  obtain ⟨x⟩ := h.nonempty
  rw [h.intersectionNumber_eq_card (h.rel_self x), h.valency_eq_card j x]
  simp only [h.rel_comm _ x]
  split_ifs with hij
  · simp [hij]
  · simp only [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies,
      not_and]
    rintro z rfl
    exact hij

/-- On a scheme, the trace of `A_k A_i A_j` is `|X| v_k p^k_ij`. -/
theorem trace_adjMat_mul_adjMat_mul_adjMat (h : IsAssocScheme rel) (i j k : Fin (d + 1)) :
    (adjMat rel k * (adjMat rel i * adjMat rel j)).trace =
      Fintype.card X * valency rel k * intersectionNumber rel i j k := by
  have hsum := sum_adjMat_mul_of_eq rel (k := k) (f := fun x y => (adjMat rel i * adjMat rel j) y x)
    (c := intersectionNumber rel i j k) fun x y hxy => by
      rw [h.adjMat_mul_adjMat_apply, h.rel_comm, hxy]
  rw [card_mul_valency, ← hsum]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply]

/-- `p^k_ij v_k = p^j_ik v_j` on a scheme (Brouwer–Haemers, Theorem 11.1.1 (iii)). -/
theorem intersectionNumber_mul_valency (h : IsAssocScheme rel) (i j k : Fin (d + 1)) :
    intersectionNumber rel i j k * valency rel k =
      intersectionNumber rel i k j * valency rel j := by
  have htr : (adjMat rel k * (adjMat rel i * adjMat rel j)).trace =
      (adjMat rel j * (adjMat rel i * adjMat rel k)).trace := by
    rw [← trace_transpose]
    simp only [transpose_mul, h.transpose_adjMat, Matrix.mul_assoc]
  rw [h.trace_adjMat_mul_adjMat_mul_adjMat, h.trace_adjMat_mul_adjMat_mul_adjMat] at htr
  apply mul_left_cancel₀ (Nat.cast_ne_zero.2 h.card_ne_zero : (Fintype.card X : ℝ) ≠ 0)
  linear_combination htr

end IsAssocScheme

/-! ### The scheme with one class -/

/-- On a type with at least two points, equality and inequality form a symmetric association
scheme with one class. -/
theorem isAssocScheme_ite_eq [DecidableEq X] [Nontrivial X] :
    IsAssocScheme (d := 1) fun x y : X => if x = y then 0 else 1 where
  rel_eq_zero_iff x y := by split_ifs <;> simp [*]
  rel_comm x y := by simp only [eq_comm]
  exists_rel_eq i := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    fin_cases i
    · exact ⟨x, x, by simp⟩
    · exact ⟨x, y, by simp [hxy]⟩
  card_eq i j x y x' y' hxy := by
    -- Some permutation of `X` maps `(x, y)` to `(x', y')`, and permutations preserve the classes.
    obtain ⟨σ, rfl, rfl⟩ : ∃ σ : Equiv.Perm X, σ x = x' ∧ σ y = y' := by
      by_cases hxy' : x = y
      · subst hxy'
        have : x' = y' := by simpa [eq_comm] using hxy
        exact ⟨Equiv.swap x x', by simp, by simp [this]⟩
      · have hx'y' : x' ≠ y' := by simpa [hxy'] using hxy
        obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair ![x, y] ![x', y']
          (Matrix.injective_pair_iff_ne.2 hxy') (Matrix.injective_pair_iff_ne.2 hx'y')
        exact ⟨σ, hσ 0, hσ 1⟩
    exact card_equiv σ fun z => by simp

end TauCeti
