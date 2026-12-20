/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Analysis.Normed.Module.Submodule.DistanceGap
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange

/-!
# The rank of a continuous family of projections

Let `p : B → F →L[𝕜] F` be a continuous family of idempotent operators on a Banach space `F`.
Near any `x₀`, the intertwiner `TauCeti.intertwiner (p x₀) (p x)`, which is
`p x * p x₀ + (1 - p x) * (1 - p x₀)`, is invertible, since it equals `1` at `x₀` and the units of
`F →L[𝕜] F` form an open set. It then carries the range of `p x₀`
isomorphically onto the range of `p x` (`ContinuousLinearMap.IsIdempotentElem.rangeEquiv`), so
the ranges of nearby projections are isomorphic and the rank of the family is locally constant.
No compactness, separation or finite-dimensionality is assumed of the base or the fibres.

## Main results

* `TauCeti.isOpen_setOf_isUnit_intertwiner`: the intertwining operator of a continuous family is
  invertible on an open set, and `TauCeti.continuousOn_inverse_intertwiner`: its inverse is
  continuous there.
* `TauCeti.eventually_nonempty_continuousLinearEquiv_range`: the ranges of nearby projections in
  a continuous family are isomorphic.
* `TauCeti.isLocallyConstant_finrank_range`: the rank of a continuous family of projections is
  locally constant.
* `ContinuousLinearMap.IsIdempotentElem.eventually_gap_range_le`: the gap between the ranges of an
  idempotent `P` and a nearby idempotent `Q` is at most `2 ‖(P - Q) P‖`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer, Chapter I, §4.6.
-/

public section

open Topology Filter
open scoped Ring

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : B → F →L[𝕜] F}

/-- The intertwiner `intertwiner (p x₀) (p x) = p x * p x₀ + (1 - p x) * (1 - p x₀)` of a
continuous family of operators depends continuously on `x`. -/
theorem continuous_intertwiner (hp : Continuous p) (x₀ : B) :
    Continuous fun x ↦ intertwiner (p x₀) (p x) := by
  simp only [intertwiner_def]
  exact (hp.mul continuous_const).add ((continuous_const.sub hp).mul continuous_const)

variable [CompleteSpace F]

/-- The points at which the intertwiner `intertwiner (p x₀) (p x)` of a continuous family of
operators is invertible form an open set. -/
theorem isOpen_setOf_isUnit_intertwiner (hp : Continuous p) (x₀ : B) :
    IsOpen {x | IsUnit (intertwiner (p x₀) (p x))} :=
  Units.isOpen.preimage (continuous_intertwiner hp x₀)

/-- The inverse of the intertwiner `intertwiner (p x₀) (p x)` of a continuous family of operators
depends continuously on `x` where the intertwiner is invertible. -/
theorem continuousOn_inverse_intertwiner (hp : Continuous p) (x₀ : B) :
    ContinuousOn (fun x ↦ (intertwiner (p x₀) (p x))⁻¹ʳ)
      {x | IsUnit (intertwiner (p x₀) (p x))} :=
  fun _ hx ↦ ((NormedRing.inverse_continuousAt hx.unit).comp_of_eq
    (continuous_intertwiner hp x₀).continuousAt hx.unit_spec.symm).continuousWithinAt

/-- The ranges of nearby projections in a continuous family are isomorphic. -/
theorem eventually_nonempty_continuousLinearEquiv_range (hp : Continuous p)
    (hidem : ∀ x, IsIdempotentElem (p x)) (x₀ : B) :
    ∀ᶠ x in 𝓝 x₀, Nonempty ((p x₀).range ≃L[𝕜] (p x).range) := by
  filter_upwards [(isOpen_setOf_isUnit_intertwiner hp x₀).mem_nhds
    (hidem x₀).isUnit_intertwiner_self] with x (hx : IsUnit (intertwiner (p x₀) (p x)))
  exact ⟨ContinuousLinearMap.IsIdempotentElem.rangeEquiv (hidem x₀) (hidem x) hx⟩

/-- **The rank of a continuous family of projections is locally constant.** -/
theorem isLocallyConstant_finrank_range (hp : Continuous p)
    (hidem : ∀ x, IsIdempotentElem (p x)) :
    IsLocallyConstant fun x ↦ Module.finrank 𝕜 ((p x).range) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x₀ ↦
    (eventually_nonempty_continuousLinearEquiv_range hp hidem x₀).mono fun _ ⟨e⟩ ↦
      e.toLinearEquiv.finrank_eq.symm

end TauCeti

open TauCeti

/-- **The gap between the ranges of nearby projections.** For an idempotent operator `P` on a
Banach space and every idempotent `Q` near `P`, the gap between the ranges of `P` and `Q` is at most
`2 ‖(P - Q) P‖`. Only the difference of `P` and `Q` on the range of `P` enters. -/
theorem ContinuousLinearMap.IsIdempotentElem.eventually_gap_range_le {𝕜 F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {P : F →L[𝕜] F} (hP : IsIdempotentElem P) :
    ∀ᶠ Q in 𝓝 P, IsIdempotentElem Q → Submodule.gap P.range Q.range ≤ 2 * ‖(P - Q) * P‖ := by
  filter_upwards [(isOpen_setOf_isUnit_intertwiner continuous_id P).mem_nhds
    hP.isUnit_intertwiner_self, Metric.closedBall_mem_nhds P one_half_pos] with Q
    (hu : IsUnit (intertwiner P Q)) hPQ hQ
  rw [mem_closedBall_iff_norm'] at hPQ
  have hfix {w : F} (hw : w ∈ P.range) : P w = w :=
    ContinuousLinearMap.IsIdempotentElem.apply_coe_range hP ⟨w, hw⟩
  -- Each `w` in the range of `P` is close to `Q w`.
  have hle {w : F} (hw : w ∈ P.range) : ‖w - Q w‖ ≤ ‖(P - Q) * P‖ * ‖w‖ := by
    simpa [hfix hw] using ((P - Q) * P).le_opNorm w
  refine (Submodule.gap_le_iff _ _).2 ⟨Submodule.directedGap_le (by positivity) fun w hw hw₁ ↦ ?_,
    Submodule.directedGap_le (by positivity) fun y hy hy₁ ↦ ?_⟩
  · refine (Metric.infDist_le_dist_of_mem (Q.mem_range_self w)).trans ?_
    rw [dist_eq_norm]
    refine (hle hw).trans ?_
    rw [hw₁, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) one_le_two
  · -- Each `y` in the range of `Q` is `Q w` for some `w` in the range of `P` with `‖w‖ ≤ 2 ‖y‖`.
    obtain ⟨⟨w, hw⟩, hwy⟩ := (rangeEquiv hP hQ hu).surjective ⟨y, hy⟩
    have hy' : Q w = y := by
      simpa [intertwiner_def, hfix hw] using congr(($hwy : F))
    have hw2 : ‖w‖ ≤ 2 := by
      have h1 : ‖w - Q w‖ ≤ 1 / 2 * ‖w‖ := by
        simpa [hfix hw] using (P - Q).le_of_opNorm_le hPQ w
      linarith [norm_le_norm_add_norm_sub' w (Q w), hy' ▸ hy₁]
    refine (Metric.infDist_le_dist_of_mem hw).trans ?_
    rw [dist_comm, dist_eq_norm, ← hy', mul_comm 2]
    exact (hle hw).trans (by gcongr)
