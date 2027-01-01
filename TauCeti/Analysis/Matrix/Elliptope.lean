/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# The elliptope

The **elliptope** is the set of real positive semidefinite matrices with unit diagonal, also
called correlation matrices. These are exactly the Gram matrices `X i j = ⟪u i, u j⟫` of
families of unit vectors. Their entries lie in `[-1, 1]`, so the elliptope is compact.

## Main definitions

* `TauCeti.elliptope`: the positive semidefinite real matrices with unit diagonal.

## Main results

* `TauCeti.mem_elliptope_iff_exists_eq_gram`: the elliptope consists of the Gram matrices of
  families of unit vectors.
* `TauCeti.isClosed_elliptope`, `TauCeti.isCompact_elliptope`: it is closed and compact.
* `Matrix.isCompact_setOf_posSemidef_diag_mem`: more generally, the real or complex positive
  semidefinite matrices whose diagonal entries lie in given compact sets form a compact set.

## References

* M. Laurent and S. Poljak, *On a positive semidefinite relaxation of the cut polytope*, Linear
  Algebra Appl. **223/224** (1995), 439–461.
-/

public section

open Matrix Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {ι : Type*}

variable (ι) in
/-- The **elliptope**: the real positive semidefinite matrices with unit diagonal. It is the
feasible set of the semidefinite relaxation of Max-Cut, and consists of the Gram matrices of
families of unit vectors (`TauCeti.mem_elliptope_iff_exists_eq_gram`). -/
def elliptope : Set (Matrix ι ι ℝ) :=
  {X | X.PosSemidef ∧ ∀ i, X i i = 1}

theorem mem_elliptope_iff {X : Matrix ι ι ℝ} :
    X ∈ elliptope ι ↔ X.PosSemidef ∧ ∀ i, X i i = 1 :=
  Iff.rfl

/-- The Gram matrix of a family of unit vectors lies in the elliptope. -/
theorem gram_mem_elliptope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ι → E} (hu : ∀ i, ‖u i‖ = 1) : gram ℝ u ∈ elliptope ι :=
  ⟨posSemidef_gram ℝ u, fun i ↦ by simp [hu]⟩

/-- The elliptope is closed. -/
theorem isClosed_elliptope : IsClosed (elliptope ι) := by
  simp only [elliptope, ofPred_and, ofPred_forall]
  exact isClosed_setOfPred_posSemidef.inter <| isClosed_iInter fun i ↦
    isClosed_eq (continuous_id.matrix_elem i i) continuous_const

/-- The elliptope consists of the Gram matrices of families of unit vectors in the Euclidean
space `EuclideanSpace ℝ ι`. -/
theorem mem_elliptope_iff_exists_eq_gram [Fintype ι] {X : Matrix ι ι ℝ} :
    X ∈ elliptope ι ↔ ∃ u : ι → EuclideanSpace ℝ ι, (∀ i, ‖u i‖ = 1) ∧ X = gram ℝ u := by
  refine ⟨fun ⟨hX, hdiag⟩ ↦ ?_, fun ⟨u, hu, hX⟩ ↦ hX ▸ gram_mem_elliptope hu⟩
  obtain ⟨u, rfl⟩ := posSemidef_iff_exists_eq_gram.mp hX
  refine ⟨u, fun i ↦ ?_, rfl⟩
  have h := hdiag i
  rw [gram_apply, real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

open scoped ComplexOrder in
/-- **Positive semidefinite matrices with bounded diagonal.** The real or complex positive
semidefinite matrices whose diagonal entries lie in given compact sets form a compact set. The index
type may be infinite. -/
theorem _root_.Matrix.isCompact_setOf_posSemidef_diag_mem {𝕜 : Type*} [RCLike 𝕜] {B : ι → Set 𝕜}
    (hB : ∀ i, IsCompact (B i)) :
    IsCompact {M : Matrix ι ι 𝕜 | M.PosSemidef ∧ ∀ i, M i i ∈ B i} := by
  choose D hD using fun i ↦ (hB i).isBounded.exists_norm_le
  have hbox : IsCompact (Set.pi univ fun i : ι ↦ Set.pi univ fun j : ι ↦
      Metric.closedBall (0 : 𝕜) √(|D i| * |D j|)) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  refine hbox.of_isClosed_subset ?_ fun M hM i _ j _ ↦ ?_
  · simp only [ofPred_and, ofPred_forall]
    exact isClosed_setOfPred_posSemidef.inter <| isClosed_iInter fun i ↦
      (hB i).isClosed.preimage (continuous_id.matrix_elem i i)
  · have hle (i : ι) : RCLike.re (M i i) ≤ |D i| :=
      (RCLike.re_le_norm _).trans ((hD i _ (hM.2 i)).trans (le_abs_self _))
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← RCLike.normSq_eq_def']
    exact (hM.1.normSq_le i j).trans <|
      mul_le_mul (hle i) (hle j) (RCLike.nonneg_iff.1 hM.1.diag_nonneg).1 (abs_nonneg _)

/-- The elliptope is compact. -/
theorem isCompact_elliptope : IsCompact (elliptope ι) :=
  Matrix.isCompact_setOf_posSemidef_diag_mem fun _ ↦ isCompact_singleton

end TauCeti
