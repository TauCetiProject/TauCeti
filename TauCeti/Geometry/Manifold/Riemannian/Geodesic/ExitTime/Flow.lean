/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ExitTime
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gluing
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness

/-!
# The exit time along a geodesic, and non-trapping manifolds

Let `γ` be a geodesic of a Riemannian manifold `M`, possibly with boundary, on `[0, T]`, with
initial data `z = (x, v)`, and let `0 ≤ t ≤ T`. Write `φ_t z = (γ t, γ'(t))` for its position
and velocity at time `t`, the velocity being one-sided at `t = T`. The exit time
`τ = TauCeti.Manifold.exitTime` decreases at unit rate along the geodesic, and the exit time of
the reversed vector increases at unit rate:

`τ(γ t, γ'(t)) = τ(x, v) - t`, `τ(γ t, -γ'(t)) = τ(x, -v) + t`.

The first identity holds because a geodesic leaving `φ_t z` continues `γ`, and conversely every
geodesic leaving `z` past time `t` passes through `φ_t z`: geodesics glue at a common position and
velocity, and are determined by their initial data on a Hausdorff manifold. The second is the
first for the reversed geodesic `s ↦ γ (t - s)`. These are the flow identities of the exit time;
on a compact manifold with strictly convex boundary they are what makes `τ(x, v) - τ(x, -v)`
decrease at rate `2` along the geodesic flow.

A manifold is **non-trapping** (`TauCeti.Manifold.IsNonTrapping`) when every unit tangent vector
has finite exit time; by homogeneity of the exit time, equivalently every nonzero tangent vector
does. A nonempty compact manifold without boundary, in positive dimension, is not non-trapping:
there every geodesic is defined for all time.

## Main results

* `TauCeti.Manifold.exitTime_curveVelocityLiftWithin`: `τ(γ t, γ'(t)) = τ(x, v) - t` along a
  geodesic `γ` on `[0, T]` with initial data `(x, v)`, for `0 ≤ t ≤ T`.
* `TauCeti.Manifold.exitTime_mk_neg_curveVelocityWithin`: `τ(γ t, -γ'(t)) = τ(x, -v) + t`.
* `TauCeti.Manifold.IsNonTrapping` and `TauCeti.Manifold.isNonTrapping_iff_forall_ne_zero`:
  non-trapping manifolds, through unit or through nonzero tangent vectors.
* `TauCeti.Manifold.exitTime_eq_top_of_isGeodesicallyCompleteAt`,
  `TauCeti.Manifold.exitTime_eq_top_of_compactSpace` and
  `TauCeti.Manifold.not_isNonTrapping_of_compactSpace`: every exit time at a point of geodesic
  completeness is infinite, so on a compact manifold without boundary every exit time is infinite,
  and such a manifold is not non-trapping when it is nonempty and of positive dimension.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Definitions 3.1.1 and 3.1.3, Section 3.1.
-/

public section

open Bundle Set
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section Flow

variable [T2Space M] [IsManifold I 3 M]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {T t : ℝ}

/-- **The exit time decreases at unit rate along a geodesic.** If `γ` is a geodesic on `[0, T]`
with initial data `z = (x, v)` and `0 ≤ t ≤ T`, then `τ(γ t, γ'(t)) = τ(x, v) - t`, the velocity
at `t` taken within `[0, T]`. -/
theorem exitTime_curveVelocityLiftWithin {z : TangentBundle I M}
    (hγ : IsGeodesicCurveOnFrom I γ (Icc 0 T) z.proj z.snd) (ht : t ∈ Icc 0 T) :
    exitTime I (curveVelocityLiftWithin I γ (Icc 0 T) t) = exitTime I z - ENNReal.ofReal t := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [curveVelocityLiftWithin_apply, hγ.initial_eq, ENNReal.ofReal_zero, tsub_zero]
  set w := curveVelocityLiftWithin I γ (Icc 0 T) t with hw
  refine le_antisymm (exitTime_le_iff.2 fun S hS β hβ ↦ ?_) (tsub_le_iff_right.2 ?_)
  · -- A geodesic leaving `w` on `[0, S]` continues `γ` to a geodesic on `[0, t + S]`.
    refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_
    rw [← ENNReal.ofReal_add hS.le ht0.le, add_comm]
    exact ofReal_le_exitTime (hγ.concat ht hw.symm hβ)
  · -- A geodesic leaving `z` on `[0, T']` with `t < T'` passes through `w` at time `t`.
    refine exitTime_le_iff.2 fun T' _ δ hδ ↦ ?_
    rcases le_or_gt T' t with hT't | htT'
    · exact (ENNReal.ofReal_le_ofReal hT't).trans le_add_self
    have hδt := hδ.isGeodesicCurveOn.isGeodesicCurveOnFrom_comp_affine 1 t
      (uniqueDiffOn_Icc (sub_pos.2 htT')) (fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      ⟨le_rfl, (sub_pos.2 htT').le⟩
    rw [one_smul] at hδt
    have hδw : TotalSpace.mk' E (δ t) (curveVelocityWithin I δ (Icc 0 T') t) = w := by
      rw [← curveVelocityLiftWithin_apply, hw]
      exact (hγ.curveVelocityLiftWithin_Icc_eq hδ ht htT'.le).symm
    have hle := ofReal_le_exitTime (z := w)
      ⟨hδt.isGeodesicCurveOn, hδt.zero_mem, hδt.initial_eq.trans hδw⟩
    calc ENNReal.ofReal T' = ENNReal.ofReal (T' - t) + ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_add (sub_pos.2 htT').le ht0.le, sub_add_cancel]
      _ ≤ exitTime I w + ENNReal.ofReal t := by gcongr

/-- **The exit time of the reversed velocity increases at unit rate along a geodesic.** If `γ` is
a geodesic on `[0, T]` with initial data `z = (x, v)` and `0 ≤ t ≤ T`, then
`τ(γ t, -γ'(t)) = τ(x, -v) + t`, the velocity at `t` taken within `[0, T]`. -/
theorem exitTime_mk_neg_curveVelocityWithin {z : TangentBundle I M}
    (hγ : IsGeodesicCurveOnFrom I γ (Icc 0 T) z.proj z.snd) (ht : t ∈ Icc 0 T) :
    exitTime I (TotalSpace.mk' E (γ t) (-curveVelocityWithin I γ (Icc 0 T) t)) =
      exitTime I (TotalSpace.mk' E z.proj (-z.snd)) + ENNReal.ofReal t := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [ENNReal.ofReal_zero, add_zero]
    exact congrArg (fun w : TangentBundle I M ↦ exitTime I (TotalSpace.mk' E w.proj (-w.snd)))
      hγ.initial_eq
  -- The reversed geodesic `s ↦ γ (t - s)` on `[0, t]` leaves `(γ t, -γ'(t))` and reaches
  -- `(x, -v)` at time `t`.
  have hmaps : MapsTo (fun r : ℝ ↦ -1 * r + t) (Icc 0 t) (Icc 0 T) :=
    fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1, ht.2]⟩
  have hζ := hγ.isGeodesicCurveOn.isGeodesicCurveOnFrom_comp_affine (-1) t (uniqueDiffOn_Icc ht0)
    hmaps ⟨le_rfl, ht0.le⟩
  rw [neg_one_smul] at hζ
  have hend : curveVelocityLiftWithin I (γ ∘ fun r ↦ -1 * r + t) (Icc 0 t) t =
      TotalSpace.mk' E z.proj (-z.snd) := by
    rw [curveVelocityLiftWithin_apply,
      curveVelocityWithin_comp ((hasDerivAt_const_mul (-1)).add_const t).hasDerivWithinAt hmaps
        (hγ.isGeodesicCurveOn.mdifferentiableOn _ (hmaps ⟨ht0.le, le_rfl⟩))
        (uniqueDiffOn_Icc ht0 t ⟨ht0.le, le_rfl⟩),
      neg_one_smul, Function.comp_apply, show -1 * t + t = 0 by ring]
    exact congrArg (fun w : TangentBundle I M ↦ TotalSpace.mk' E w.proj (-w.snd)) hγ.initial_eq
  have hflow := exitTime_curveVelocityLiftWithin
    (z := TotalSpace.mk' E (γ t) (-curveVelocityWithin I γ (Icc 0 T) t)) hζ ⟨ht0.le, le_rfl⟩
  rw [← hend, hflow, tsub_add_cancel_of_le (ofReal_le_exitTime hζ)]

end Flow

section NonTrapping

variable [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- A Riemannian manifold is **non-trapping** when every unit tangent vector has finite exit
time: every unit-speed geodesic leaves `M` in finite time. -/
def IsNonTrapping : Prop :=
  ∀ z : TangentBundle I M, ‖z.snd‖ = 1 → exitTime I z < ⊤

/-- Non-trapping restated: every unit tangent vector has finite exit time. -/
theorem isNonTrapping_iff :
    IsNonTrapping I M ↔ ∀ z : TangentBundle I M, ‖z.snd‖ = 1 → exitTime I z < ⊤ :=
  Iff.rfl

/-- A manifold is non-trapping exactly when every nonzero tangent vector has finite exit time,
by homogeneity of the exit time. -/
theorem isNonTrapping_iff_forall_ne_zero :
    IsNonTrapping I M ↔ ∀ z : TangentBundle I M, z.snd ≠ 0 → exitTime I z < ⊤ := by
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ h z fun h0 ↦ by simp [h0] at hz⟩
  have hn : 0 < ‖z.snd‖ := norm_pos_iff.2 hz
  have hunit := h (TotalSpace.mk' E z.proj (‖z.snd‖⁻¹ • z.snd))
    (by simp [norm_smul, inv_mul_cancel₀ hn.ne'])
  rw [exitTime_mk_smul (inv_pos.2 hn)] at hunit
  refine lt_top_iff_ne_top.2 fun htop ↦ ?_
  rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at hunit
  exact lt_irrefl _ hunit

end NonTrapping

section Complete

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A tangent vector at a point of geodesic completeness has infinite exit time: its geodesic is
defined on an open interval containing `0` and `T`, for every `T`. -/
theorem exitTime_eq_top_of_isGeodesicallyCompleteAt {z : TangentBundle I M}
    (h : IsGeodesicallyCompleteAt I M z.proj) : exitTime I z = ⊤ := by
  refine exitTime_eq_top_iff.2 fun T hT ↦ ?_
  obtain ⟨γ, a, b, hγ, hT'⟩ :=
    mem_geodesicInterval_iff.1 (h.geodesicInterval_eq_univ z.snd ▸ mem_univ T)
  exact ⟨γ, hγ.mono (uniqueDiffOn_Icc hT)
    (Icc_subset_Ioo hγ.zero_mem.1 hT'.2) ⟨le_rfl, hT.le⟩⟩

variable [I.Boundaryless] [T2Space M]

/-- **A compact manifold without boundary traps every geodesic**: every tangent vector has
infinite exit time. -/
theorem exitTime_eq_top_of_compactSpace [CompactSpace M] (z : TangentBundle I M) :
    exitTime I z = ⊤ :=
  exitTime_eq_top_of_isGeodesicallyCompleteAt (isGeodesicallyCompleteAt_of_compactSpace z.proj)

/-- A nonempty compact manifold without boundary, of positive dimension, is not non-trapping. -/
theorem not_isNonTrapping_of_compactSpace [CompactSpace M] [Nonempty M] [Nontrivial E] :
    ¬ IsNonTrapping I M := fun h ↦ by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hlt := isNonTrapping_iff_forall_ne_zero.1 h (TotalSpace.mk' E x v) hv
  rw [exitTime_eq_top_of_compactSpace] at hlt
  exact lt_irrefl _ hlt

end Complete

end TauCeti.Manifold
