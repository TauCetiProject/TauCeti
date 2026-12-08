/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Idempotents
import Mathlib.LinearAlgebra.DirectSum.Finite
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Cochran's theorem: the algebraic form

Let `A : ι → Module.End K V` be a finite family of endomorphisms of a finite-dimensional vector
space with `∑ i, A i = 1`. Cochran's theorem says that, over a field of characteristic zero, the
following are equivalent:

* every `A i` is idempotent;
* `A i * A j = 0` for all `i ≠ j`;
* the ranks add up to the dimension: `∑ i, finrank K (range (A i)) = finrank K V`.

These are the decompositions `V = ⨁ i, range (A i)` of the space into the ranges of a complete
family of orthogonal idempotents (Mathlib's `CompleteOrthogonalIdempotents`). In statistics the
`A i` are the matrices of quadratic forms `⟪x, A i x⟫` summing to `‖x‖²`, and the theorem is the
algebraic half of Cochran's theorem on the independence and chi-squared laws of such forms of a
standard Gaussian vector.

The three implications are proved separately, each under its own hypotheses.

* Orthogonality gives idempotence in any ring: this is Mathlib's
  `CompleteOrthogonalIdempotents.iff_ortho_complete`.
* Additivity of the ranks gives orthogonality over any division ring
  (`Module.End.completeOrthogonalIdempotents_of_sum_finrank_range_le`). The ranges span `V`, so
  their dimensions adding up makes them an internal direct sum; then `A i (A j x)` is the `i`-th
  component of `A j x ∈ range (A j)`, which vanishes for `i ≠ j`.
* Idempotence gives additivity of the ranks in characteristic zero
  (`Module.End.sum_finrank_range_eq_finrank_of_isIdempotentElem`). An idempotent has trace equal
  to its rank, so the ranks add up to the trace of the identity in `K`, and characteristic zero
  lifts this equation to `ℕ`. Over a field of characteristic `p`, the sum of `p + 1` copies of the
  identity of a line is the identity, and these copies are idempotent but neither orthogonal nor
  of total rank `1`.

For symmetric endomorphisms of a finite-dimensional inner product space satisfying these
conditions, the ranges are moreover pairwise orthogonal and each `A i` is the orthogonal
projection onto its range (`OrthogonalIdempotents.pairwise_isOrtho_range` and
`LinearMap.IsSymmetricProjection.coe_starProjection_range`, in
`TauCeti.Analysis.InnerProductSpace.Symmetric.Projection`).

## Main results

* `Module.End.completeOrthogonalIdempotents_of_sum_finrank_range_le`: endomorphisms summing to
  the identity whose ranks add up to at most the dimension are complete orthogonal idempotents.
* `Module.End.sum_finrank_range_eq_finrank_of_isIdempotentElem`: in characteristic zero,
  idempotent endomorphisms summing to the identity have ranks adding up to the dimension.
* `Module.End.tfae_isIdempotentElem_of_sum_eq_one`: Cochran's theorem, the equivalence of the
  three conditions.

## References

* W. G. Cochran, *The distribution of quadratic forms in a normal system, with applications to
  the analysis of covariance*, Proc. Cambridge Philos. Soc. 30 (1934), 178–191.
-/

public section

open Module LinearMap

namespace Module.End

variable {K V ι : Type*} [AddCommGroup V] [Fintype ι]

section DivisionRing

variable [DivisionRing K] [Module K V] [FiniteDimensional K V] {A : ι → Module.End K V}

/-- Endomorphisms of a finite-dimensional vector space that sum to the identity and whose ranks
add up to at most the dimension form a complete family of orthogonal idempotents: each is
idempotent and the product of any two distinct ones is zero. No assumption on the characteristic
is needed. -/
theorem completeOrthogonalIdempotents_of_sum_finrank_range_le (hsum : ∑ i, A i = 1)
    (hrank : ∑ i, finrank K (range (A i)) ≤ finrank K V) :
    CompleteOrthogonalIdempotents A := by
  classical
  -- Every `x = ∑ i, A i x`, so the ranges span `V`, and by the rank count they are independent.
  have hx (x : V) : ∑ i, A i x = x := by
    rw [← LinearMap.sum_apply, hsum, one_apply_eq_self]
  have htop : ⨆ i, range (A i) = ⊤ := eq_top_iff.2 fun x _ ↦
    hx x ▸ Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i (mem_range_self _ x)
  have hind := (TauCeti.isInternal_of_iSup_eq_top_of_sum_finrank_le htop hrank).submodule_iSupIndep
  refine CompleteOrthogonalIdempotents.iff_ortho_complete.2 ⟨fun i j hij ↦ ?_, hsum⟩
  ext x
  -- `A i y` lies in `range (A i)`, and `A i y = y - ∑ k ≠ i, A k y` lies in the span of the
  -- other ranges, since `y = A j x` lies in `range (A j)` with `j ≠ i`.
  set y := A j x
  have hmem : ∀ k ∈ Finset.univ.erase i, A k y ∈ ⨆ k, ⨆ (_ : k ≠ i), range (A k) :=
    fun k hk ↦ Submodule.mem_iSup_of_mem k <|
      Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hk) (mem_range_self _ y)
  have hother : A i y ∈ ⨆ k, ⨆ (_ : k ≠ i), range (A k) := by
    have hy : A i y = y - ∑ k ∈ Finset.univ.erase i, A k y := by
      rw [eq_sub_iff_add_eq, Finset.add_sum_erase _ (fun k ↦ A k y) (Finset.mem_univ i), hx]
    rw [hy]
    exact Submodule.sub_mem _
      (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hij.symm (mem_range_self _ x)))
      (Submodule.sum_mem _ hmem)
  exact Submodule.disjoint_def.1 (hind i) _ (mem_range_self _ y) hother

end DivisionRing

section Field

variable [Field K] [CharZero K] [Module K V] [FiniteDimensional K V] {A : ι → Module.End K V}

/-- In characteristic zero, idempotent endomorphisms of a finite-dimensional vector space that sum
to the identity have ranks adding up to the dimension: each has trace equal to its rank, and the
traces add up to the trace of the identity. -/
theorem sum_finrank_range_eq_finrank_of_isIdempotentElem (hsum : ∑ i, A i = 1)
    (hidem : ∀ i, IsIdempotentElem (A i)) :
    ∑ i, finrank K (range (A i)) = finrank K V := by
  have htrace : ((∑ i, finrank K (range (A i)) : ℕ) : K) = trace K V (∑ i, A i) := by
    rw [Nat.cast_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ ((hidem i).isProj_range).trace.symm
  rwa [hsum, trace_one, Nat.cast_inj] at htrace

/-- **Cochran's theorem, algebraic form.** For a finite family of endomorphisms of a
finite-dimensional vector space over a field of characteristic zero that sum to the identity,
the following are equivalent: every member is idempotent; the product of any two distinct
members is zero; the ranks of the members add up to the dimension. -/
theorem tfae_isIdempotentElem_of_sum_eq_one (hsum : ∑ i, A i = 1) :
    List.TFAE [∀ i, IsIdempotentElem (A i), Pairwise (A · * A · = 0),
      ∑ i, finrank K (range (A i)) = finrank K V] := by
  tfae_have 1 → 3 := sum_finrank_range_eq_finrank_of_isIdempotentElem hsum
  tfae_have 3 → 2 := fun h ↦
    (completeOrthogonalIdempotents_of_sum_finrank_range_le hsum h.le).ortho
  tfae_have 2 → 1 := fun h ↦
    (CompleteOrthogonalIdempotents.iff_ortho_complete.2 ⟨h, hsum⟩).idem
  tfae_finish

end Field

end Module.End
