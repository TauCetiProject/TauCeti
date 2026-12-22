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

/-- The elliptope is compact: it is closed, and its entries lie in `[-1, 1]`. -/
theorem isCompact_elliptope : IsCompact (elliptope ι) := by
  have hK : IsCompact (Set.pi univ fun _ : ι ↦ Set.pi univ fun _ : ι ↦ Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hK.of_isClosed_subset isClosed_elliptope fun X hX i _ j _ ↦ abs_le.1 ?_
  simpa using hX.1.norm_le_one_of_apply_self_eq_one (hX.2 i) (hX.2 j)

end TauCeti
