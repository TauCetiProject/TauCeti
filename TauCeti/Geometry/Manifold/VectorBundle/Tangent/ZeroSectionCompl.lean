/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Topology.VectorBundle.ZeroSection

/-!
# The nonzero tangent vectors of a σ-compact manifold

On a σ-compact manifold modelled on a finite-dimensional real space, the nonzero tangent vectors
are a countable union of compact sets
(`TangentBundle.exists_isCompact_ne_zero_iff_exists_mem`). This is the tangent-bundle case of
`TauCeti.isSigmaCompact_zeroSectionCompl`: the manifold is locally compact, and a σ-compact
locally compact manifold is second countable.
-/

public section

open Bundle Set

namespace TangentBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- **The nonzero tangent vectors of a σ-compact manifold form a σ-compact set.** On a σ-compact
manifold modelled on a finite-dimensional real space, there are countably many compact sets `L n`
of tangent vectors whose union is the set of nonzero tangent vectors. -/
theorem exists_isCompact_ne_zero_iff_exists_mem [SigmaCompactSpace M] :
    ∃ L : ℕ → Set (TangentBundle I M), (∀ n, IsCompact (L n)) ∧
      ∀ x (w : TangentSpace I x), w ≠ 0 ↔ ∃ n, (⟨x, w⟩ : TangentBundle I M) ∈ L n := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨L, hLc, hL⟩ := TauCeti.isSigmaCompact_zeroSectionCompl E (TangentSpace (M := M) I)
  refine ⟨L, hLc, fun x w ↦ ?_⟩
  rw [← mem_iUnion (s := L), hL]
  exact (TauCeti.mem_zeroSectionCompl (F := E) (E := TangentSpace (M := M) I)
    (v := ⟨x, w⟩)).symm

end TangentBundle
