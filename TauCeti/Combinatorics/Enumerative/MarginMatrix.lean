/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Data.Matrix.Marginals
import Mathlib.Data.Matrix.Basic
import TauCeti.Data.Finsupp.OrderedCoupling.Existence
import TauCeti.Data.Finsupp.Prod

/-!
# Finite sets of matrices with prescribed margins

Let `M` be an additive commutative monoid in which every element has finitely many decompositions as
a sum of two elements (`Finset.HasAntidiagonal`), such as `ℕ`. For finite types `ι` and `κ` and
functions `r : ι → M` and `c : κ → M`, the matrices over `M` with row sums `r` and column sums `c`,
the condition `Matrix.HasMarginals`, form the finite set `TauCeti.marginMatrices r c`. It is empty
unless `r` and `c` have the same total (`Matrix.HasMarginals.sum_eq`). If `M` is also linearly
ordered, cancellative and canonically ordered, as `ℕ` is, then it is nonempty as soon as the two
totals agree: the staircase coupling of `r` and `c` (`Finsupp.exists_nonneg_isChain_mapDomain`) is
such a matrix.

These matrices are the `ι`-tuples of rows, the `i`-th one in the antidiagonal `Finset.piAntidiag`
of `r i`, that satisfy the conditions on the columns.

## Main definitions

* `TauCeti.marginMatrices r c`: the finite set of matrices with row sums `r` and column sums `c`.

## Main results

* `TauCeti.mem_marginMatrices`: membership is the predicate `Matrix.HasMarginals`.
* `TauCeti.marginMatrices_nonempty_iff`: such a matrix exists exactly when the totals of `r` and `c`
  agree.
* `TauCeti.card_marginMatrices`: its cardinality is that of the subtype of such matrices.
* `TauCeti.card_marginMatrices_comp_equiv`: the cardinality does not depend on the labels of the
  rows and columns.
* `TauCeti.card_marginMatrices_comm`: the cardinality is symmetric in the row and column sums.
-/

public section

open Finset

namespace TauCeti

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [AddCommMonoid M] [HasAntidiagonal M] [DecidableEq M]

/-- The finite set of **matrices with row sums `r` and column sums `c`**, over an additive
commutative monoid in which every element has finitely many decompositions as a sum of two elements,
such as `ℕ`. -/
def marginMatrices (r : ι → M) (c : κ → M) : Finset (Matrix ι κ M) :=
  {A ∈ (Fintype.piFinset fun i => piAntidiag univ (r i)).map Matrix.of.toEmbedding |
    ∀ j, ∑ i, A i j = c j}

/-- The matrices with row sums `r` and column sums `c`, as the tuples of rows in the antidiagonals
of the `r i` that satisfy the conditions on the columns. -/
theorem marginMatrices_def (r : ι → M) (c : κ → M) :
    marginMatrices r c =
      {A ∈ (Fintype.piFinset fun i : ι => piAntidiag (univ : Finset κ) (r i)).map
          Matrix.of.toEmbedding | ∀ j, ∑ i, A i j = c j} :=
  (rfl)

/-- A matrix belongs to `marginMatrices r c` exactly when its row sums are `r` and its column sums
are `c`, in the sense of `Matrix.HasMarginals`. -/
@[simp]
theorem mem_marginMatrices {r : ι → M} {c : κ → M} {A : Matrix ι κ M} :
    A ∈ marginMatrices r c ↔ A.HasMarginals r c := by
  obtain ⟨B, rfl⟩ := Matrix.of.surjective A
  simp [marginMatrices_def]

/-- **Matrices with prescribed margins exist exactly when the two totals agree**: over a linearly
ordered cancellative monoid with a canonical order, such as `ℕ`, there is a matrix with row sums `r`
and column sums `c` if and only if `∑ i, r i = ∑ j, c j`. -/
theorem marginMatrices_nonempty_iff [LinearOrder M] [IsOrderedCancelAddMonoid M]
    [CanonicallyOrderedAdd M] {r : ι → M} {c : κ → M} :
    (marginMatrices r c).Nonempty ↔ ∑ i, r i = ∑ j, c j := by
  refine ⟨fun ⟨_, hA⟩ => (mem_marginMatrices.1 hA).sum_eq, fun h => ?_⟩
  -- A coupling of the two margins, for any linear orders of the labels, is such a matrix.
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  let : LinearOrder κ := LinearOrder.lift' _ (Fintype.equivFin κ).injective
  obtain ⟨w, -, -, hrow, hcol⟩ := Finsupp.exists_nonneg_isChain_mapDomain
    (Finsupp.equivFunOnFinite.symm r) (Finsupp.equivFunOnFinite.symm c) _root_.zero_le
    _root_.zero_le (by simpa [Finsupp.sum_fintype] using h)
  refine ⟨.of fun i j => w (i, j), mem_marginMatrices.2 <|
    (Matrix.hasMarginals_def _ _ _).2 ⟨fun i => ?_, fun j => ?_⟩⟩
  · simp only [Matrix.of_apply]
    rw [← Finsupp.mapDomain_fst_apply, hrow, Finsupp.coe_equivFunOnFinite_symm]
  · simp only [Matrix.of_apply]
    rw [← Finsupp.mapDomain_snd_apply, hcol, Finsupp.coe_equivFunOnFinite_symm]

/-- The number of matrices with row sums `r` and column sums `c`, as the cardinality of a
subtype. -/
theorem card_marginMatrices (r : ι → M) (c : κ → M) :
    #(marginMatrices r c) = Nat.card {A : Matrix ι κ M // A.HasMarginals r c} := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_marginMatrices)

/-- Relabelling the rows and the columns does not change the number of matrices with given row and
column sums. -/
theorem card_marginMatrices_comp_equiv {ι' κ' : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype κ']
    [DecidableEq κ'] (e : ι' ≃ ι) (e' : κ' ≃ κ) (r : ι → M) (c : κ → M) :
    #(marginMatrices (r ∘ e) (c ∘ e')) = #(marginMatrices r c) := by
  refine (card_equiv (Matrix.reindex e.symm e'.symm) fun A => ?_).symm
  simp only [mem_marginMatrices, Matrix.reindex_apply, Equiv.symm_symm,
    Matrix.hasMarginals_submatrix_equiv]

/-- Transposition: exchanging the row sums and the column sums does not change the number of
matrices. -/
theorem card_marginMatrices_comm (r : ι → M) (c : κ → M) :
    #(marginMatrices r c) = #(marginMatrices c r) :=
  card_equiv (Matrix.transposeAddEquiv ι κ M).toEquiv fun A => by
    simp only [mem_marginMatrices, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv,
      Matrix.transposeAddEquiv_apply, Matrix.hasMarginals_transpose]

end TauCeti
