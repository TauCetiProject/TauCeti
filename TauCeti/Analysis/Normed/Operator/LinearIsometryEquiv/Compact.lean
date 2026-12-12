/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Sequences

/-!
# Compactness of linear isometries

The linear isometries into a finite-dimensional normed space over a locally compact,
nontrivially normed field form a compact set of continuous linear maps. If an isometry exists,
the domain is finite-dimensional too, and these maps lie in the compact closed unit ball of the
operator norm. A limit of linear isometries preserves norms, hence is again a linear isometry.
So every sequence of linear isometries has a subsequence
converging in operator norm to a linear isometry (`TauCeti.LinearIsometry.exists_tendsto_subseq`).
The same holds for linear isometry equivalences of a finite-dimensional space with itself.

## Main results

* `TauCeti.LinearIsometry.range_toContinuousLinearMap_eq_setOf_norm_map`: linear isometries
  correspond to norm-preserving continuous linear maps.
* `TauCeti.LinearIsometry.isCompact_range_toContinuousLinearMap`: compactness of the set
  of linear isometries into a finite-dimensional space, viewed as continuous linear maps.
* `TauCeti.LinearIsometry.exists_tendsto_subseq`: subsequence convergence in operator norm
  for sequences of linear isometries into a finite-dimensional space.
* `TauCeti.LinearIsometryEquiv.isCompact_range_toContinuousLinearMap`: compactness of the set
  of linear isometry equivalences, viewed as continuous linear maps.
* `TauCeti.LinearIsometryEquiv.exists_tendsto_subseq`: every sequence of linear isometry
  equivalences has a subsequence converging in operator norm to a linear isometry equivalence.
-/

public section

open Filter Metric Topology

namespace TauCeti

namespace LinearIsometry

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]

/-- Linear isometries correspond exactly to norm-preserving continuous linear maps. -/
theorem range_toContinuousLinearMap_eq_setOf_norm_map
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] :
    (Set.range fun f : E →ₗᵢ[𝕜] F ↦ f.toContinuousLinearMap) =
      {T : E →L[𝕜] F | ∀ x, ‖T x‖ = ‖x‖} := by
  ext T
  constructor
  · rintro ⟨f, rfl⟩ x
    exact f.norm_map x
  · intro hT
    exact ⟨⟨T.toLinearMap, hT⟩, rfl⟩

variable [LocallyCompactSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- Linear isometries into a finite-dimensional normed space over a locally compact field
form a compact set of continuous linear maps in the operator norm topology. -/
theorem isCompact_range_toContinuousLinearMap :
    IsCompact (Set.range fun f : E →ₗᵢ[𝕜] F ↦ f.toContinuousLinearMap) := by
  cases isEmpty_or_nonempty (E →ₗᵢ[𝕜] F) with
  | inl h =>
    rw [Set.range_eq_empty_iff.mpr h]
    exact isCompact_empty
  | inr h =>
    obtain ⟨f⟩ := h
    have := FiniteDimensional.of_injective f.toLinearMap f.injective
    have hclosed : IsClosed (Set.range fun f : E →ₗᵢ[𝕜] F ↦ f.toContinuousLinearMap) := by
      rw [range_toContinuousLinearMap_eq_setOf_norm_map, Set.ofPred_forall]
      exact isClosed_iInter fun (x : E) ↦ isClosed_eq
        ((ContinuousLinearMap.apply 𝕜 F x : (E →L[𝕜] F) →L[𝕜] F).continuous.norm)
        continuous_const
    have := FiniteDimensional.proper 𝕜 (E →L[𝕜] F)
    refine (isCompact_closedBall (0 : E →L[𝕜] F) 1).of_isClosed_subset hclosed ?_
    rintro T ⟨g, rfl⟩
    exact mem_closedBall_zero_iff.2 g.norm_toContinuousLinearMap_le

/-- Every sequence of linear isometries into a finite-dimensional normed space over a locally
compact field has a subsequence converging in operator norm to a linear isometry. -/
theorem exists_tendsto_subseq (e : ℕ → E →ₗᵢ[𝕜] F) :
    ∃ (f : E →ₗᵢ[𝕜] F) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j ↦ (e (φ j)).toContinuousLinearMap) atTop (𝓝 f.toContinuousLinearMap) := by
  obtain ⟨T, ⟨f, rfl⟩, φ, hφ, hT⟩ :=
    (isCompact_range_toContinuousLinearMap (𝕜 := 𝕜) (E := E) (F := F)).tendsto_subseq
      (fun j ↦ Set.mem_range_self (e j))
  exact ⟨f, φ, hφ, hT⟩

end LinearIsometry

namespace LinearIsometryEquiv

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- In finite dimension, the linear isometry equivalences of a space with itself correspond
exactly to its norm-preserving continuous linear endomorphisms. -/
theorem range_toContinuousLinearMap_eq_setOf_norm_map :
    (Set.range fun e : E ≃ₗᵢ[𝕜] E ↦ (e : E →L[𝕜] E)) =
      {T : E →L[𝕜] E | ∀ x, ‖T x‖ = ‖x‖} := by
  ext T
  constructor
  · rintro ⟨e, rfl⟩ x
    exact e.norm_map x
  · intro hT
    let li : E →ₗᵢ[𝕜] E := ⟨T.toLinearMap, hT⟩
    refine ⟨li.toLinearIsometryEquiv rfl, ?_⟩
    ext x
    simp [li, _root_.LinearIsometry.toLinearIsometryEquiv_apply]

variable [LocallyCompactSpace 𝕜]

/-- Linear isometry equivalences of a finite-dimensional normed space over a locally compact
field form a compact set of continuous linear maps in the operator norm topology. -/
theorem isCompact_range_toContinuousLinearMap :
    IsCompact (Set.range fun e : E ≃ₗᵢ[𝕜] E ↦ (e : E →L[𝕜] E)) := by
  rw [range_toContinuousLinearMap_eq_setOf_norm_map,
    ← LinearIsometry.range_toContinuousLinearMap_eq_setOf_norm_map]
  exact LinearIsometry.isCompact_range_toContinuousLinearMap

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

end LinearIsometryEquiv

end TauCeti
