/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Data.Finsupp.OrderedCoupling.Existence
import TauCeti.Data.Finsupp.Prod

/-!
# Matrices of natural numbers with partition margins

For partitions `μ` and `ν` of `n`, the number `N_{μν}` of matrices of natural numbers with one row
for each part of `μ` and one column for each part of `ν`, whose row sums are the parts of `μ` and
whose column sums are the parts of `ν`, both read in decreasing order, is
`Nat.Partition.natMatrixCount μ ν`. It is the transition matrix from the products `h_μ` of complete
homogeneous symmetric functions to the monomial symmetric functions, `h_μ = ∑_ν N_{μν} m_ν`
(`TauCeti.hsymmPart_eq_sum_natMatrixCount_smul_msymm`), the row of a matrix recording the
monomial taken from each factor `h_{μᵢ}`.

Transposing a matrix exchanges its margins, so `N_{μν} = N_{νμ}`, and `N_{μν}` is never zero: a
matrix of natural numbers with prescribed row and column sums exists as soon as the two totals
agree, for instance the staircase coupling of the two margins
(`Finsupp.exists_nonneg_isChain_mapDomain`).

## Main definitions

* `Nat.Partition.natMatrixCount μ ν`: the number `N_{μν}` of matrices of natural numbers with row
  sums the parts of `μ` and column sums the parts of `ν`.

## Main results

* `Nat.Partition.natMatrixCount_eq_card`: the count is the cardinality of a finite set of matrices,
  those whose rows lie in the antidiagonals `Finset.piAntidiag` of the parts of `μ`.
* `Nat.Partition.natMatrixCount_comm`: `N_{μν} = N_{νμ}`.
* `Nat.Partition.natMatrixCount_pos`: `0 < N_{μν}`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 6: the transition matrix from the `h_μ` to the `m_ν` counts matrices of natural
  numbers with prescribed margins, and is symmetric.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Proposition 7.5.1.
-/

public section

open Finset

namespace Nat.Partition

open YoungDiagram (ofPartition)

variable {n : ℕ}

/-- The number `N_{μν}` of **matrices of natural numbers with margins `μ` and `ν`**: matrices with
one row for each part of `μ` and one column for each part of `ν`, whose row sums are the parts of
`μ` and whose column sums are the parts of `ν`, both in decreasing order. It is the coefficient of
the monomial symmetric polynomial `m_ν` in the product `h_μ` of complete homogeneous symmetric
polynomials. -/
noncomputable def natMatrixCount (μ ν : n.Partition) : ℕ :=
  Nat.card {A : Fin μ.parts.card → Fin ν.parts.card → ℕ //
    (∀ i, ∑ j, A i j = (ofPartition μ).rowLen i) ∧ ∀ j, ∑ i, A i j = (ofPartition ν).rowLen j}

/-- `N_{μν}` counts the matrices of natural numbers with row sums the parts of `μ` and column sums
the parts of `ν`. -/
theorem natMatrixCount_def (μ ν : n.Partition) :
    natMatrixCount μ ν = Nat.card {A : Fin μ.parts.card → Fin ν.parts.card → ℕ //
      (∀ i, ∑ j, A i j = (ofPartition μ).rowLen i) ∧
        ∀ j, ∑ i, A i j = (ofPartition ν).rowLen j} :=
  (rfl)

/-- **`N_{μν}` as the cardinality of a finite set**: the matrices counted by `N_{μν}` are those
whose rows lie in the antidiagonals of the parts of `μ` and whose column sums are the parts of
`ν`. -/
theorem natMatrixCount_eq_card (μ ν : n.Partition) :
    natMatrixCount μ ν = #{A ∈ Fintype.piFinset fun i : Fin μ.parts.card =>
      piAntidiag univ ((ofPartition μ).rowLen i) |
        ∀ j : Fin ν.parts.card, ∑ i, A i j = (ofPartition ν).rowLen j} := by
  rw [natMatrixCount_def, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun A => ?_)
  simp [Fintype.mem_piFinset, mem_piAntidiag]

/-- **`N_{μν}` is symmetric**: transposing a matrix exchanges its row and column sums. -/
theorem natMatrixCount_comm (μ ν : n.Partition) : natMatrixCount μ ν = natMatrixCount ν μ := by
  rw [natMatrixCount_def, natMatrixCount_def]
  exact Nat.card_congr
    { toFun := fun A => ⟨fun j i => A.val i j, A.property.2, A.property.1⟩
      invFun := fun A => ⟨fun i j => A.val j i, A.property.2, A.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **`N_{μν}` is positive**: a matrix of natural numbers with row sums the parts of `μ` and
column sums the parts of `ν` exists, since both margins sum to `n`. -/
theorem natMatrixCount_pos (μ ν : n.Partition) : 0 < natMatrixCount μ ν := by
  have hsum (ξ : n.Partition) :
      (Finsupp.equivFunOnFinite.symm fun i : Fin ξ.parts.card => (ofPartition ξ).rowLen i).sum
        (fun _ r => r) = n := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.coe_equivFunOnFinite_symm,
      Fin.sum_univ_eq_sum_range (fun i => (ofPartition ξ).rowLen i),
      ← YoungDiagram.card_eq_sum_range_rowLen _ (YoungDiagram.colLen_zero_ofPartition ξ).le,
      YoungDiagram.card_ofPartition]
  -- A coupling of the two margins, read as a matrix, has the required row and column sums.
  obtain ⟨w, -, -, hrow, hcol⟩ := Finsupp.exists_nonneg_isChain_mapDomain _ _
    _root_.zero_le _root_.zero_le ((hsum μ).trans (hsum ν).symm)
  rw [natMatrixCount_eq_card, Finset.card_pos]
  refine ⟨fun i j => w (i, j), ?_⟩
  simp only [mem_filter, Fintype.mem_piFinset, mem_piAntidiag, mem_univ, ne_eq, implies_true,
    and_true]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [← Finsupp.mapDomain_fst_apply, hrow, Finsupp.coe_equivFunOnFinite_symm]
  · rw [← Finsupp.mapDomain_snd_apply, hcol, Finsupp.coe_equivFunOnFinite_symm]

end Nat.Partition
