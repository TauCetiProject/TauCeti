/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Sequences

/-!
# Compactness of the group of linear isometries

The linear isometries of a finite-dimensional normed space over a locally compact,
nontrivially normed field form a compact set
of continuous linear maps: they lie in the closed unit ball of the operator norm, which is compact,
and a limit of linear isometries preserves norms, hence is again a linear isometry. So every
sequence of linear isometries has a subsequence converging in operator norm to a linear isometry
(`TauCeti.LinearIsometryEquiv.exists_tendsto_subseq`).

## Main results

* `TauCeti.LinearIsometryEquiv.isCompact_range_toContinuousLinearMap`: compactness of the set
  of linear isometry equivalences, viewed as continuous linear maps.
* `TauCeti.LinearIsometryEquiv.exists_tendsto_subseq`: every sequence of linear isometry
  equivalences has a subsequence converging in operator norm to a linear isometry equivalence.
-/

public section

open Filter Metric Topology

namespace TauCeti.LinearIsometryEquiv

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- Linear isometry equivalences of a finite-dimensional normed space over a locally compact
field form a compact set of continuous linear maps in the operator norm topology. -/
theorem isCompact_range_toContinuousLinearMap :
    IsCompact (Set.range fun e : E ≃ₗᵢ[𝕜] E ↦ (e : E →L[𝕜] E)) := by
  have hrange : (Set.range fun e : E ≃ₗᵢ[𝕜] E ↦ (e : E →L[𝕜] E)) =
      {T : E →L[𝕜] E | ∀ x, ‖T x‖ = ‖x‖} := by
    ext T
    constructor
    · rintro ⟨e, rfl⟩ x
      exact e.norm_map x
    · intro hT
      let li : E →ₗᵢ[𝕜] E := ⟨T.toLinearMap, hT⟩
      refine ⟨li.toLinearIsometryEquiv rfl, ?_⟩
      ext x
      simp [li, LinearIsometry.toLinearIsometryEquiv_apply]
  have hclosed : IsClosed (Set.range fun e : E ≃ₗᵢ[𝕜] E ↦ (e : E →L[𝕜] E)) := by
    rw [hrange, Set.ofPred_forall]
    exact isClosed_iInter fun (x : E) ↦ isClosed_eq
      ((ContinuousLinearMap.apply 𝕜 E x : (E →L[𝕜] E) →L[𝕜] E).continuous.norm)
      continuous_const
  have := FiniteDimensional.proper 𝕜 (E →L[𝕜] E)
  refine (isCompact_closedBall (0 : E →L[𝕜] E) 1).of_isClosed_subset hclosed ?_
  rintro T ⟨e, rfl⟩
  exact mem_closedBall_zero_iff.2 e.toLinearIsometry.norm_toContinuousLinearMap_le

/-- Every sequence of linear isometry equivalences of a finite-dimensional normed space over a
locally compact field has a subsequence converging in operator norm to a linear isometry
equivalence. -/
theorem exists_tendsto_subseq (e : ℕ → E ≃ₗᵢ[𝕜] E) :
    ∃ (f : E ≃ₗᵢ[𝕜] E) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j ↦ (e (φ j) : E →L[𝕜] E)) atTop (𝓝 (f : E →L[𝕜] E)) := by
  obtain ⟨T, ⟨f, rfl⟩, φ, hφ, hT⟩ :=
    (isCompact_range_toContinuousLinearMap (𝕜 := 𝕜) (E := E)).tendsto_subseq
      (fun j ↦ Set.mem_range_self (e j))
  exact ⟨f, φ, hφ, hT⟩

end TauCeti.LinearIsometryEquiv
