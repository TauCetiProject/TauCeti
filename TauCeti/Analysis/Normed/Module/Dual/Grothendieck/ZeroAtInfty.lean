/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Dual.Grothendieck.Basic
public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.ZeroAtInfty
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Reflexive

/-!
# The Grothendieck property and operators into `c₀`

A real or complex Banach space is Grothendieck if and only if every bounded operator from it into
`c₀` is weakly compact. Such an operator corresponds to a weak-star null sequence of functionals,
its coordinates, and it is weakly compact exactly when this sequence is weakly null. For a
Grothendieck space the operators into `C₀(ι, 𝕜)` are weakly compact for every discrete index type
`ι`, countable or not. Since the identity of `C₀(ι, 𝕜)` is not weakly compact when `ι` is infinite,
these spaces are not Grothendieck.

## Main results

* `TauCeti.IsGrothendieck.isWeaklyCompact`: every bounded operator from a Grothendieck space into
  `C₀(ι, 𝕜)` is weakly compact.
* `TauCeti.isGrothendieck_iff_forall_isWeaklyCompact`: a Banach space is Grothendieck iff every
  bounded operator from it into `C₀(ℕ, 𝕜)` is weakly compact.
* `ZeroAtInftyContinuousMap.not_isGrothendieck`: `C₀(ι, 𝕜)` is not Grothendieck for infinite `ι`.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  master's thesis, TU Delft, 2019, Theorem 1.27.
  <https://resolver.tudelft.nl/uuid:fbb37593-56dd-46ce-af07-92689af74d77>
* P. van den Bosch, the corresponding Apache-2.0 Lean formalization.
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Banach/Theorem127.lean>
* P. Meyer-Nieberg, *Banach Lattices*, Springer, 1991, Proposition 5.3.10.
-/

public section

open Filter Function Set Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

variable {𝕜 E ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace ι] [DiscreteTopology ι]

namespace TauCeti

/-- Every bounded operator from a Grothendieck space into `C₀(ι, 𝕜)`, for a discrete index type
`ι`, is weakly compact. -/
theorem IsGrothendieck.isWeaklyCompact (hE : IsGrothendieck 𝕜 E) (T : E →L[𝕜] C₀(ι, 𝕜)) :
    T.IsWeaklyCompact := by
  rw [ContinuousLinearMap.isWeaklyCompact_iff_tendsto_evalCLM_comp,
    ← map_zero (toWeakSpace 𝕜 (StrongDual 𝕜 E)), tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro Φ
  rw [map_zero]
  by_contra hΦ
  -- Otherwise `Φ` stays away from zero on infinitely many coordinates. Enumerate some of them.
  obtain ⟨s, hs, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hΦ
  let e := (frequently_cofinite_iff_infinite.1 hfreq).natEmbedding
  have he : Injective fun n ↦ (e n : ι) := Subtype.val_injective.comp e.injective
  have hnull : Tendsto (fun n ↦ Φ ((evalCLM 𝕜 (e n : ι)).comp T)) atTop (𝓝 0) :=
    isGrothendieck_iff_forall_eval_tendsto_zero.1 hE _ (fun y ↦ by
      simpa [comp_def, Nat.cofinite_eq_atTop] using
        (T y).tendsto_cofinite.comp he.tendsto_cofinite) Φ
  obtain ⟨n, hn⟩ := (hnull.eventually hs).exists
  exact (e n).property hn

/-- A Banach space is Grothendieck if and only if every bounded operator from it into
`C₀(ℕ, 𝕜)` is weakly compact. -/
theorem isGrothendieck_iff_forall_isWeaklyCompact [CompleteSpace E] :
    IsGrothendieck 𝕜 E ↔ ∀ T : E →L[𝕜] C₀(ℕ, 𝕜), T.IsWeaklyCompact := by
  refine ⟨fun hE T ↦ hE.isWeaklyCompact T, fun h ↦ ?_⟩
  rw [isGrothendieck_iff_forall_eval_tendsto_zero]
  intro u hu Φ
  -- A weak-star null sequence is bounded, so it is the coordinate sequence of an operator.
  have hbdd : BddAbove (range fun n ↦ ‖u n‖) := by
    obtain ⟨C, hC⟩ := banach_steinhaus fun y ↦
      let ⟨C, hC⟩ := (hu y).norm.bddAbove_range
      ⟨C, fun n ↦ hC (mem_range_self n)⟩
    exact ⟨C, forall_mem_range.2 hC⟩
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_apply_eq hbdd fun y ↦ by
    simpa only [Nat.cofinite_eq_atTop] using hu y
  have hTu (n : ℕ) : (evalCLM 𝕜 n).comp T = u n :=
    ContinuousLinearMap.ext fun y ↦ by simp [hT]
  have hweak := ContinuousLinearMap.isWeaklyCompact_iff_tendsto_evalCLM_comp.1 (h T)
  rw [← map_zero (toWeakSpace 𝕜 (StrongDual 𝕜 E)),
    tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak
  simpa only [hTu, map_zero, Nat.cofinite_eq_atTop] using hweak Φ

end TauCeti

/-- For an infinite discrete index type `ι`, the space `C₀(ι, 𝕜)` is not Grothendieck. -/
theorem ZeroAtInftyContinuousMap.not_isGrothendieck [Infinite ι] :
    ¬ TauCeti.IsGrothendieck 𝕜 C₀(ι, 𝕜) := fun h ↦
  not_surjective_inclusionInDoubleDual <| ContinuousLinearMap.isWeaklyCompact_id_iff.1 <|
    h.isWeaklyCompact (ContinuousLinearMap.id 𝕜 C₀(ι, 𝕜))
