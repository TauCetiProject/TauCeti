/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Rank.Closed
public import TauCeti.LinearAlgebra.Matrix.Rank.Corner
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Semicontinuity of the rank, and rank invariance for continuous families of idempotents

A continuous family of finite matrices has rank at least its rank at a given point throughout
some neighbourhood of that point. In other words, the rank is lower semicontinuous, and so are the
ranks of the lower left corners of a square matrix. For idempotents, the same bound for the complementary
idempotents forces equality. Consequently the rank is locally constant, and constant on every
preconnected parameter domain.

In particular, a continuous family of products of commuting idempotents has constant rank on a
preconnected domain. This applies to the product of an isotypic projection with a commuting
projection selecting a subrepresentation, so its multiplicity can be computed at any one
parameter. No inner product, self-adjointness or characteristic-zero assumption is needed.

The proofs use the closed rank bounds and the complementary-rank identity from
`TauCeti.LinearAlgebra.Matrix.Rank`.
-/

public section

open Filter Set
open scoped Topology

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
variable {X : Type*} [TopologicalSpace X]

/-- Near a point of continuity, the rank of a finite matrix is at least its rank at that point.
This includes rectangular matrices and rank zero. -/
theorem ContinuousAt.eventually_le_matrix_rank {m n : Type*} [Finite m] [Finite n]
    {A : X → Matrix m n K} {x : X} (hA : ContinuousAt A x) :
    ∀ᶠ y in 𝓝 x, (A x).rank ≤ (A y).rank := by
  by_cases hr : (A x).rank = 0
  · exact Eventually.of_forall fun _ ↦ by simp [hr]
  have hopen := (Matrix.isClosed_setOfPred_rank_le (K := K) (m := m) (n := n)
    ((A x).rank - 1)).isOpen_compl
  have hx : A x ∈ {B : Matrix m n K | B.rank ≤ (A x).rank - 1}ᶜ := by
    simp only [mem_compl_iff, mem_ofPred_eq]
    omega
  filter_upwards [hA.eventually (hopen.mem_nhds hx)] with y hy
  omega

/-- **The rank of a matrix is lower semicontinuous**: every matrix has a neighbourhood on which the
rank does not drop. -/
theorem Matrix.lowerSemicontinuous_rank {m n : Type*} [Finite m] [Finite n] :
    LowerSemicontinuous (rank : Matrix m n K → ℕ) :=
  fun _ _ hp ↦ continuousAt_id.eventually_le_matrix_rank.mono fun _ ↦ hp.trans_le

/-- The ranks of the lower left corners of a square matrix are lower semicontinuous. -/
theorem Matrix.lowerSemicontinuous_cornerRank {n : ℕ} (i j : Fin (n + 1)) :
    LowerSemicontinuous fun A : Matrix (Fin n) (Fin n) K ↦ A.cornerRank i j := by
  simp only [cornerRank_def]
  refine lowerSemicontinuous_rank.comp (continuous_matrix fun a b ↦ ?_)
  by_cases h : i ≤ a.castSucc ∧ b.castSucc < j
  · simpa [h] using continuous_id.matrix_elem a b
  · simpa [h] using continuous_const

/-- The rank of a continuous family of idempotent matrices is locally constant over any
topological field with closed points. -/
theorem Continuous.isLocallyConstant_matrix_rank {n : Type*} [Fintype n]
    {P : X → Matrix n n K} (hP : Continuous P) (hidem : ∀ x, IsIdempotentElem (P x)) :
    IsLocallyConstant (fun x ↦ (P x).rank) := by
  classical
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_
  have hcomp : Continuous (fun y ↦ 1 - P y) := continuous_const.sub hP
  filter_upwards [hP.continuousAt.eventually_le_matrix_rank,
    hcomp.continuousAt.eventually_le_matrix_rank] with y hy hcy
  have hx := Matrix.IsIdempotentElem.rank_one_sub_add_rank (hidem x)
  have hy' := Matrix.IsIdempotentElem.rank_one_sub_add_rank (hidem y)
  omega

/-- A continuous family of idempotent matrices has the same rank at every two points of a
preconnected domain. Continuity and idempotence are only required on that domain. -/
theorem ContinuousOn.matrix_rank_eq_of_isIdempotentElem {n : Type*} [Fintype n]
    {P : X → Matrix n n K} {s : Set X} (hP : ContinuousOn P s)
    (hidem : ∀ x ∈ s, IsIdempotentElem (P x)) (hs : IsPreconnected s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : (P x).rank = (P y).rank := by
  have hc := (continuousOn_iff_continuous_domRestrict.mp hP).isLocallyConstant_matrix_rank
    (fun z : s ↦ hidem z z.property)
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  exact hc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- The rank of the product of two continuous families of commuting idempotents is constant
on a preconnected domain. For orthogonal projections this is the dimension of their common
range. -/
theorem ContinuousOn.matrix_rank_mul_eq_of_isIdempotentElem {n : Type*} [Fintype n]
    {P Q : X → Matrix n n K} {s : Set X} (hP : ContinuousOn P s) (hQ : ContinuousOn Q s)
    (hPid : ∀ x ∈ s, IsIdempotentElem (P x)) (hQid : ∀ x ∈ s, IsIdempotentElem (Q x))
    (hcomm : ∀ x ∈ s, Commute (P x) (Q x)) (hs : IsPreconnected s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    (P x * Q x).rank = (P y * Q y).rank := by
  exact (hP.mul hQ).matrix_rank_eq_of_isIdempotentElem
    (fun z hz ↦ (hPid z hz).mul_of_commute (hcomm z hz) (hQid z hz)) hs hx hy
