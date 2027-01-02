/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.ApproximationDomain
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.SuccessiveMinima

/-!
# Basic properties of successive minima of an approximation domain

For forms independent at the infinite places and at the places of `S₀`, and a positive level, the
successive minima over the number field are positive and nondecreasing below the ambient dimension
and are realized by one linearly independent family. This family supplies simultaneous
infinite-place bounds for the balancing argument and the estimates on individual minima.
-/

public section

open Module NumberField NumberField.mixedEmbedding

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

open scoped Pointwise in
/-- **A family realizing the successive minima of an approximation domain.** For forms
independent at the infinite places and at `S₀` and a level `Q > 0`, there are `card ι` linearly
independent vectors `x l` of the lattice `approxModule S₀ L c Q` whose mixed embeddings lie in the
dilate of `approxBody L c Q` by the `l`-th successive minimum over `K`. Read at the infinite places
with `TauCeti.NumberField.mixedEmbedding_mem_smul_approxBody_iff`, this is
`v (L v i (x l)) ≤ μ l · Q ^ c v i`. -/
theorem exists_linearIndependent_mem_smul_successiveMinimum_approx
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : 0 < Q) :
    ∃ x : Fin (Fintype.card ι) → ι → K, LinearIndependent K x ∧
      ∀ l, x l ∈ approxModule S₀ L c Q ∧ (fun j ↦ mixedEmbedding K (x l j)) ∈
        (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l • approxBody L c Q := by
  let _ := discreteTopology_mixedImage_approxModule hLfin c Q
  refine Submodule.exists_linearIndependent_mem_smul_successiveMinimum
    (isBounded_approxBody hLinf c Q) (isClosed_approxBody L c Q)
    (absorbent_nhds_zero (approxBody_mem_nhds_zero L c hQ)) ?_
  rw [span_approxModule_eq_top S₀ L c hQ.ne', finrank_top, finrank_fintype_fun_eq_card]

/-- Below `card ι`, the successive minima over `K` of an approximation domain of positive level,
with forms independent at the infinite places and at `S₀`, are positive. -/
theorem successiveMinimum_approx_pos {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLFin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) {l : ℕ} (hl : l < Fintype.card ι) :
    0 < (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l := by
  let _ := discreteTopology_mixedImage_approxModule hLFin c Q
  refine Submodule.successiveMinimum_pos (isBounded_approxBody hLInf c Q)
    (absorbent_nhds_zero (approxBody_mem_nhds_zero L c hQ)) ?_
  rwa [span_approxModule_eq_top S₀ L c hQ.ne', finrank_top, finrank_fintype_fun_eq_card]

/-- Below `#ι`, the successive minima over `K` of an approximation domain of positive level are
nondecreasing. The forms need not be independent. -/
theorem monotoneOn_successiveMinimum_approx (S₀ : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    MonotoneOn ((approxModule S₀ L c Q).successiveMinimum (approxBody L c Q))
      (Set.Iio (Fintype.card ι)) := by
  have h := Submodule.monotoneOn_successiveMinimum (Λ := approxModule S₀ L c Q)
    (absorbent_nhds_zero (approxBody_mem_nhds_zero L c hQ))
  refine h.mono fun l hl ↦ lt_rank_of_lt_finrank ?_
  rwa [span_approxModule_eq_top S₀ L c hQ.ne', finrank_top, finrank_fintype_fun_eq_card]

end TauCeti.NumberField
