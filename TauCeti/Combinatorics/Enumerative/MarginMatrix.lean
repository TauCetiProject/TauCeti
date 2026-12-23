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
import TauCeti.Data.Finsupp.EmbDomain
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

Over a monoid such as `ℕ`, in which nonzero elements do not add up to zero, a finitely supported
function on `α × β`, for arbitrary types `α` and `β`, vanishes outside the rows and columns whose
sum is nonzero. So counting the finitely supported matrices with prescribed row and column sums
reduces to finite matrices (`Finsupp.marginsEquivMatrix`).

## Main definitions

* `TauCeti.marginMatrices r c`: the finite set of matrices with row sums `r` and column sums `c`.
* `Finsupp.marginsEquivMatrix`: the finitely supported functions on `α × β` with given row and
  column sums, as the matrices indexed by finite types that contain the supports of these sums.

## Main results

* `TauCeti.mem_marginMatrices`: membership is the predicate `Matrix.HasMarginals`.
* `TauCeti.marginMatrices_nonempty_iff`: such a matrix exists exactly when the totals of `r` and `c`
  agree.
* `TauCeti.card_marginMatrices`: its cardinality is that of the subtype of such matrices.
* `TauCeti.card_marginMatrices_comp_equiv`: the cardinality does not depend on the labels of the
  rows and columns.
* `TauCeti.card_marginMatrices_comm`: the cardinality is symmetric in the row and column sums.
* `TauCeti.natCard_hasMarginals_and_le_one`: the matrices with entries `0` and `1` and given row
  and column sums, counted as families of sets of columns.
* `Finsupp.natCard_margins_and_forall`: the number of finitely supported matrices with given row
  and column sums, all of whose entries satisfy a condition, is that of finite matrices.

## References

* `Finsupp.marginsEquivMatrix` and `Finsupp.natCard_margins_and_forall` play the role of
  `ncard_supportedNatMatrices_of_subset` in
  `EnumerativeCombinatorics/SymmetricFunction/Cauchy/KernelProduct.lean` of
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`), which counts the matrices of natural
  numbers with given row and column sums by those supported on a finite set of positions in `ℕ × ℕ`.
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
  exact ⟨_, mem_marginMatrices.2 <| Matrix.hasMarginals_of_iff_mapDomain.2
    ⟨by rw [hrow, Finsupp.coe_equivFunOnFinite_symm],
      by rw [hcol, Finsupp.coe_equivFunOnFinite_symm]⟩⟩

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

/-- **`0`-`1` matrices as families of sets**: reading the `i`-th row of a `0`-`1` matrix as the set
of columns where it has a one, the `0`-`1` matrices with row sums `r` and column sums `c` are the
families of sets of columns, the `i`-th with `r i` elements, in which each column `j` lies in
exactly `c j` of the sets. -/
theorem natCard_hasMarginals_and_le_one (r : ι → ℕ) (c : κ → ℕ) :
    Nat.card {A : Matrix ι κ ℕ // A.HasMarginals r c ∧ ∀ i j, A i j ≤ 1} =
      #{S ∈ Fintype.piFinset fun i => powersetCard (r i) univ | ∀ j, #{i | j ∈ S i} = c j} := by
  -- An entry that is at most `1` is the indicator of being `1`.
  have hind {A : Matrix ι κ ℕ} (hA : ∀ i j, A i j ≤ 1) (i : ι) (j : κ) :
      (if A i j = 1 then 1 else 0) = A i j := by
    have := hA i j
    split_ifs <;> omega
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun A := ⟨fun i => {j | A.val i j = 1}, ?_⟩
      invFun S := ⟨.of fun i j => if j ∈ S.val i then 1 else 0, ?_⟩
      left_inv A := ?_
      right_inv S := ?_ }
  · obtain ⟨hr, hc⟩ := (Matrix.hasMarginals_def _ _ _).1 A.property.1
    simp only [mem_filter, Fintype.mem_piFinset, mem_powersetCard_univ, mem_univ, true_and,
      card_filter, hind A.property.2]
    exact ⟨hr, hc⟩
  · obtain ⟨S, hS⟩ := S
    simp only [mem_filter, Fintype.mem_piFinset, mem_powersetCard_univ] at hS
    simp only [Matrix.hasMarginals_def, Matrix.of_apply, sum_boole, Nat.cast_id, filter_univ_mem]
    exact ⟨hS, fun i j => by split_ifs <;> omega⟩
  · ext i j
    simpa using hind A.property.2 i j
  · ext i j
    simp

end TauCeti

namespace Finsupp

variable {α β ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid M]
  [Subsingleton (AddUnits M)]

/-- **Finitely supported matrices with prescribed margins are finite matrices**: over a monoid `M`
in which no two nonzero elements add up to zero, such as `ℕ`, let `a` and `b` be finitely supported
on `α` and `β`, and let `f : ι ↪ α` and `g : κ ↪ β` be embeddings of finite types whose ranges
contain their supports. Restriction to the rows `f i` and the columns `g j` identifies the finitely
supported functions on `α × β` with row sums `a` and column sums `b` with the `ι × κ` matrices with
row sums `a ∘ f` and column sums `b ∘ g`. -/
noncomputable def marginsEquivMatrix (a : α →₀ M) (b : β →₀ M) (f : ι ↪ α) (g : κ ↪ β)
    (ha : ↑a.support ⊆ Set.range f) (hb : ↑b.support ⊆ Set.range g) :
    {A : α × β →₀ M // A.mapDomain Prod.fst = a ∧ A.mapDomain Prod.snd = b} ≃
      {B : Matrix ι κ M // B.HasMarginals (a ∘ f) (b ∘ g)} where
  toFun A := ⟨.of fun i j => A.val (f i, g j), by
    obtain ⟨A, rfl, rfl⟩ := A
    obtain ⟨A', rfl⟩ := mem_range_embDomain_prodMap_of_support_mapDomain_subset ha hb
    simp only [embDomain_prodMap_apply_mk]
    exact Matrix.hasMarginals_of_iff_mapDomain.2
      ⟨(embDomain_eq_iff_of_support_subset ha).1 (mapDomain_fst_embDomain_prodMap ..).symm,
        (embDomain_eq_iff_of_support_subset hb).1 (mapDomain_snd_embDomain_prodMap ..).symm⟩⟩
  invFun B := ⟨(equivFunOnFinite.symm fun p => B.val p.1 p.2).embDomain (f.prodMap g), by
    rw [mapDomain_fst_embDomain_prodMap, mapDomain_snd_embDomain_prodMap,
      embDomain_eq_iff_of_support_subset ha, embDomain_eq_iff_of_support_subset hb,
      ← Matrix.hasMarginals_of_iff_mapDomain]
    simpa using B.property⟩
  left_inv A := by
    obtain ⟨A, rfl, rfl⟩ := A
    obtain ⟨A', rfl⟩ := mem_range_embDomain_prodMap_of_support_mapDomain_subset ha hb
    refine Subtype.ext ((embDomain_inj ..).2 ?_)
    ext ⟨i, j⟩
    simp
  right_inv B := by
    ext i j
    simp

/-- The entries of the finite matrix of a finitely supported one. -/
@[simp]
theorem coe_marginsEquivMatrix_apply (a : α →₀ M) (b : β →₀ M) (f : ι ↪ α) (g : κ ↪ β)
    (ha : ↑a.support ⊆ Set.range f) (hb : ↑b.support ⊆ Set.range g)
    (A : {A : α × β →₀ M // A.mapDomain Prod.fst = a ∧ A.mapDomain Prod.snd = b}) (i : ι) (j : κ) :
    (marginsEquivMatrix a b f g ha hb A).val i j = A.val (f i, g j) :=
  (rfl)

/-- The finitely supported matrix of a finite one is its extension by zero. -/
@[simp]
theorem coe_marginsEquivMatrix_symm_apply (a : α →₀ M) (b : β →₀ M) (f : ι ↪ α) (g : κ ↪ β)
    (ha : ↑a.support ⊆ Set.range f) (hb : ↑b.support ⊆ Set.range g)
    (B : {B : Matrix ι κ M // B.HasMarginals (a ∘ f) (b ∘ g)}) :
    ((marginsEquivMatrix a b f g ha hb).symm B).val =
      (equivFunOnFinite.symm fun p => B.val p.1 p.2).embDomain (f.prodMap g) :=
  (rfl)

/-- **Counting finitely supported matrices with prescribed margins and entries**: over a monoid `M`
in which no two nonzero elements add up to zero, such as `ℕ`, let `P` be a condition on the entries
that `0` satisfies. The finitely supported functions on `α × β` with row sums `a`, column sums `b`
and all values in `P` are as many as the `ι × κ` matrices with row sums `a ∘ f`, column sums `b ∘ g`
and all entries in `P`, when the ranges of `f` and `g` contain the supports of `a` and `b`. -/
theorem natCard_margins_and_forall (a : α →₀ M) (b : β →₀ M) (f : ι ↪ α) (g : κ ↪ β)
    (ha : ↑a.support ⊆ Set.range f) (hb : ↑b.support ⊆ Set.range g) (P : M → Prop) (hP : P 0) :
    Nat.card {A : α × β →₀ M //
        (A.mapDomain Prod.fst = a ∧ A.mapDomain Prod.snd = b) ∧ ∀ p, P (A p)} =
      Nat.card {B : Matrix ι κ M // B.HasMarginals (a ∘ f) (b ∘ g) ∧ ∀ i j, P (B i j)} := by
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans <|
    ((marginsEquivMatrix a b f g ha hb).subtypeEquiv fun A => ?_).trans <|
    Equiv.subtypeSubtypeEquivSubtypeInter _ fun B : Matrix ι κ M => ∀ i j, P (B i j))
  simp only [coe_marginsEquivMatrix_apply]
  refine ⟨fun h i j => h _, fun h p => ?_⟩
  obtain ⟨A, rfl, rfl⟩ := A
  obtain ⟨A', rfl⟩ := mem_range_embDomain_prodMap_of_support_mapDomain_subset ha hb
  by_cases hp : p ∈ Set.range (f.prodMap g)
  · obtain ⟨⟨i, j⟩, rfl⟩ := hp
    simpa using h i j
  · rwa [embDomain_of_notMem_range _ _ _ hp]

end Finsupp
