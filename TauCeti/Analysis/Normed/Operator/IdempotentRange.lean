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

The distance between the ranges is controlled too: when `‖p - q‖ < 1`, the gap between the ranges
of two projections `p` and `q` is at most `(1 - ‖p - q‖)⁻¹ ‖(p - q) p‖`. The factor `‖(p - q) p‖` is
at most `‖p‖` times the norm of the restriction of `p - q` to the range of `p`.

## Main results

* `TauCeti.isOpen_setOf_isUnit_intertwiner`: the intertwining operator of a continuous family is
  invertible on an open set, and `TauCeti.continuousOn_inverse_intertwiner`: its inverse is
  continuous there.
* `TauCeti.eventually_nonempty_continuousLinearEquiv_range`: the ranges of nearby projections in
  a continuous family are isomorphic.
* `TauCeti.isLocallyConstant_finrank_range`: the rank of a continuous family of projections is
  locally constant.
* `ContinuousLinearMap.IsIdempotentElem.exists_eventually_norm_conj_restrict_sub_restrict_le`:
  if `T` preserves the range of `p` and `S` commutes with a projection `q` near `p`, then `S` on
  the range of `q` is conjugate to an operator on the range of `p` whose distance to `T` is at most
  a constant times the norm of `T - S` on the range of `p`.
* `ContinuousLinearMap.IsIdempotentElem.gap_range_le`: the gap between the ranges of two nearby
  projections.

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

open TauCeti in
/-- **Comparison of two operators on the ranges of nearby projections.** Let `p` be an idempotent
operator on a Banach space. There is a constant `c` such that, for every idempotent `q` near `p`,
some isomorphism `e` from the range of `p` onto the range of `q` has the following property: if `T`
preserves the range of `p` and `S` commutes with `q`, then `e⁻¹ S e` differs from `T` on the range
of `p` by at most `c ‖(T - S)|_{range p}‖`. The bound does not involve `‖p - q‖`. -/
theorem ContinuousLinearMap.IsIdempotentElem.exists_eventually_norm_conj_restrict_sub_restrict_le
    {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] {p : F →L[𝕜] F} (hp : IsIdempotentElem p) :
    ∃ c : ℝ, ∀ᶠ q in 𝓝 p, ∀ hq : IsIdempotentElem q, ∃ e : p.range ≃L[𝕜] q.range,
      ∀ (T S : F →L[𝕜] F) (hT : ∀ x ∈ p.range, T x ∈ p.range) (hSq : Commute S q),
        ‖e.conjContinuousAlgEquiv.symm (S.restrict
            ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).1
              ((commute_iff hq).1 hSq.symm).1)) - T.restrict hT‖ ≤
          c * ‖(T - S) ∘L p.range.subtypeL‖ := by
  have hU₀ : IsUnit (intertwiner p p) := hp.isUnit_intertwiner_self
  have hcont : ContinuousAt (fun q ↦ ‖(intertwiner p q)⁻¹ʳ‖ * ‖q‖) p :=
    (((continuousOn_inverse_intertwiner continuous_id p).continuousAt
      ((isOpen_setOf_isUnit_intertwiner continuous_id p).mem_nhds hU₀)).norm).mul
      continuous_norm.continuousAt
  refine ⟨‖(intertwiner p p)⁻¹ʳ‖ * ‖p‖ + 1, ?_⟩
  filter_upwards [(isOpen_setOf_isUnit_intertwiner continuous_id p).mem_nhds hU₀,
    hcont.eventually_le_const (lt_add_one _)] with q (hU : IsUnit (intertwiner p q)) hc hq
  refine ⟨rangeEquiv hp hq hU, fun T S hT hSq ↦ ?_⟩
  have hS : ∀ x ∈ q.range, S x ∈ q.range :=
    (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).1 ((commute_iff hq).1 hSq.symm).1
  -- On the range of `p` the intertwiner `U` is `q`, so `U⁻¹ S U - T = U⁻¹ q (S - T)` there.
  have hUp (x : p.range) : intertwiner p q x = q x := by
    simp [intertwiner_def, apply_coe_range hp x]
  have key (x : p.range) :
      (((rangeEquiv hp hq hU).conjContinuousAlgEquiv.symm (S.restrict hS) - T.restrict hT) x : F) =
        -(intertwiner p q)⁻¹ʳ (q ((T - S) x)) := by
    have hTx : (intertwiner p q)⁻¹ʳ (q (T x)) = T x := by
      rw [← hUp ⟨T x, hT x x.property⟩]
      exact congr($(Ring.inverse_mul_cancel _ hU) (T x))
    have hSx : S (q x) = q (S x) := congr($hSq.eq x)
    simp [hUp, hSx, hTx]
  refine (opNorm_le_bound _ (by positivity) fun x ↦ ?_).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  calc _ = ‖(intertwiner p q)⁻¹ʳ (q ((T - S) x))‖ := by rw [← Submodule.norm_coe, key, norm_neg]
    _ ≤ ‖(intertwiner p q)⁻¹ʳ‖ * (‖q‖ * (‖(T - S) ∘L p.range.subtypeL‖ * ‖x‖)) :=
      le_opNorm_of_le _ (le_opNorm_of_le _ (((T - S) ∘L p.range.subtypeL).le_opNorm x))
    _ = _ := by ring

/-- **The gap between the ranges of nearby projections.** If `p` and `q` are continuous projections
with `‖p - q‖ < 1`, the gap between their ranges is at most `(1 - ‖p - q‖)⁻¹ ‖(p - q) p‖`. The
second factor involves `p - q` on the range of `p` only. -/
theorem ContinuousLinearMap.IsIdempotentElem.gap_range_le {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {p q : F →L[𝕜] F} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (h : ‖p - q‖ < 1) :
    p.range.gap q.range ≤ (1 - ‖p - q‖)⁻¹ * ‖(p - q) * p‖ := by
  have hpos : 0 < 1 - ‖p - q‖ := sub_pos.2 h
  have hle (x : F) (hx : ‖x‖ = 1) : ‖(p - q) (p x)‖ ≤ ‖(p - q) * p‖ :=
    ((p - q) * p).unit_le_opNorm x hx.le
  refine (Submodule.gap_le_iff _ _).2 ⟨Submodule.directedGap_le (by positivity) fun u hu hu₁ ↦ ?_,
    Submodule.directedGap_le (by positivity) fun y hy hy₁ ↦ ?_⟩
  · -- approximate `u = p u` by `q u`
    have hpu : p u = u := ContinuousLinearMap.IsIdempotentElem.apply_coe_range hp ⟨u, hu⟩
    have hu₂ := hle u hu₁
    rw [hpu, sub_apply, hpu] at hu₂
    refine (Metric.infDist_le_dist_of_mem (LinearMap.mem_range_self _ u)).trans ?_
    rw [dist_eq_norm]
    exact hu₂.trans (le_mul_of_one_le_left (norm_nonneg _)
      ((one_le_inv₀ hpos).2 (sub_le_self _ (norm_nonneg _))))
  · -- approximate `y = q y` by `p y`; the error `z` satisfies `z = -(p - q) z - (p - q) (p y)`
    have hqy : q y = y := ContinuousLinearMap.IsIdempotentElem.apply_coe_range hq ⟨y, hy⟩
    have hppy : p (p y) = p y :=
      ContinuousLinearMap.IsIdempotentElem.apply_coe_range hp ⟨p y, LinearMap.mem_range_self _ y⟩
    refine (Metric.infDist_le_dist_of_mem (LinearMap.mem_range_self _ y)).trans ?_
    rw [dist_eq_norm, coe_coe, le_inv_mul_iff₀ hpos]
    have hz : y - p y = -((p - q) (y - p y)) - (p - q) (p y) := by
      simp [hqy, hppy]
    have h₁ : ‖y - p y‖ ≤ ‖(p - q) (y - p y)‖ + ‖(p - q) (p y)‖ := by
      conv_lhs => rw [hz]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_neg])
    linarith [(p - q).le_opNorm (y - p y), hle y hy₁]
