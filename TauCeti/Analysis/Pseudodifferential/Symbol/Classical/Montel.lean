/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Montel
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Topology
import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.Montel
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Complete
import TauCeti.Analysis.Pseudodifferential.Symbol.Topology.Montel

/-!
# The classical symbols form a Montel space

For finite-dimensional `V` and `W`, every closed bounded set of classical symbols of order `m` on
`ℝⁿ × ℝⁿ` with values in `V →L[ℂ] W` is compact (`TauCeti.ClassicalSymbol.instMontelSpace`).

The symbols of order `m` themselves do not have this property: a bounded set is only relatively
compact in the symbols of every larger order
(`TauCeti.Symbol.isCompact_closure_image_inclusion`). For a classical symbol `a ∼ ∑ⱼ χ(ξ) a_{m-j}`
the loss of order is recovered from the expansion. The remainder after `N` terms, of order `m - N`,
is the sum of the cut-off term `χ(ξ) a_{m-N}` and of the remainder after `N + 1` terms, of order
`m - N - 1`. On a bounded set the first summand stays in a compact set because the homogeneous
symbols form a Montel space, and the second because its order is smaller.

## References

* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Chapter 34.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

open Bornology Set Topology

namespace TauCeti.ClassicalSymbol

open HomogeneousSymbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {m : ℝ}

/-- The remainders after `N` terms of a bounded set of classical symbols stay in a compact set of
symbols of order `m - N`. -/
private theorem isCompact_closure_image_remainder (χ : FrequencyCutoff (CoordinateSpace n))
    {s : Set (ClassicalSymbol n V W m)} (hs : IsVonNBounded ℂ s) (N : ℕ) :
    IsCompact (closure ((fun a ↦ a.remainder χ N) '' s)) := by
  have hlt : m - (N + 1 : ℕ) < m - N := by push_cast; linarith
  have h₁ := Symbol.isCompact_closure_image_inclusion hlt
    (hs.image (remainderCLM n V W m χ (N + 1)))
  have h₂ := MontelSpace.isCompact_of_isClosed_of_isVonNBounded ℂ isClosed_closure
    (hs.image (termCLM n V W m N)).closure
  refine (h₁.add (h₂.image (continuous_cutoffSymbol V W _ χ))).closure_of_subset ?_
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨_, subset_closure (mem_image_of_mem _ (mem_image_of_mem _ ha)), _,
    mem_image_of_mem _ (subset_closure (mem_image_of_mem _ ha)), Symbol.ext <| funext fun q ↦ ?_⟩
  simp only [Finset.sum_range_succ, remainderCLM_apply, termCLM_apply, Symbol.coefficient_add,
    Pi.add_apply, Symbol.coefficient_inclusion, coefficient_remainder, coefficient_cutoffSymbol]
  abel

/-- **The classical symbols form a Montel space.** For finite-dimensional `V` and `W`, every closed
bounded set of classical symbols of order `m` with values in `V →L[ℂ] W` is compact. -/
instance instMontelSpace : MontelSpace ℂ (ClassicalSymbol n V W m) where
  heine_borel s hsc hs := by
    let χ : FrequencyCutoff (CoordinateSpace n) := default
    have hemb : IsClosedEmbedding (termsRemaindersCLM n V W m χ) :=
      ⟨(isInducing_termsRemaindersCLM χ).isEmbedding, isClosed_range_termsRemaindersCLM χ⟩
    -- The terms and the remainders of the members of `s` each stay in a compact set.
    have hc := (isCompact_univ_pi fun j ↦ MontelSpace.isCompact_of_isClosed_of_isVonNBounded ℂ
      isClosed_closure (hs.image (termCLM n V W m j)).closure).prod
        (isCompact_univ_pi (isCompact_closure_image_remainder χ hs))
    rw [hemb.isCompact_iff]
    refine hc.of_isClosed_subset (hemb.isClosedMap s hsc) ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [termsRemaindersCLM_apply]
    exact ⟨fun j _ ↦ subset_closure ⟨a, ha, by simp⟩, fun N _ ↦ subset_closure ⟨a, ha, rfl⟩⟩

end TauCeti.ClassicalSymbol
