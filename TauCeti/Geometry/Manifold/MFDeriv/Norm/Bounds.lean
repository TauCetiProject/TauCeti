/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Analysis.Normed.Operator.LowerBound
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Norm
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.VectorBundle.Coordinates.Apply

/-!
# Two-sided bounds for injective differentials on compact sets

Let `f : M → N` be a map between manifolds with continuous Riemannian metrics which is `C¹` on a
compact set `s` with unique derivatives, for instance a closed coordinate simplex of the dimension
of `M`. If the derivative of `f` within `s` is injective at every point of `s`, then it stretches
all tangent vectors at points of `s` by factors between two positive constants
(`ContMDiffOn.exists_mul_norm_le_norm_mfderivWithin_le`). The local form is
`ContMDiffWithinAt.exists_eventually_mul_norm_le_norm_mfderivWithin_le`. The derivative within `s`
is used so that the bounds hold up to the boundary of `s`, where `f` need not be differentiable.
-/

public section

open Bundle Filter Set
open scoped Manifold Topology

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
  {f : M → N} {s : Set M} {x₀ : M}

/-- Near a point of `s` at which the derivative within `s` is injective, the derivatives of a `C¹`
map within `s` stretch tangent vectors by factors between two positive constants. -/
theorem ContMDiffWithinAt.exists_eventually_mul_norm_le_norm_mfderivWithin_le
    (hf : ContMDiffWithinAt I J 1 f s x₀) (hs : UniqueMDiffOn I s) (hx₀ : x₀ ∈ s)
    (hinj : Function.Injective (mfderivWithin I J f s x₀)) :
    ∃ α > 0, ∃ β, ∀ᶠ x in 𝓝[s] x₀, ∀ v : TangentSpace I x,
      α * ‖v‖ ≤ ‖mfderivWithin I J f s x v‖ ∧ ‖mfderivWithin I J f s x v‖ ≤ β * ‖v‖ := by
  let e := trivializationAt E (TangentSpace I) x₀
  let e' := trivializationAt F (TangentSpace J) (f x₀)
  have hx₀e : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hy₀e : f x₀ ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f x₀)
  obtain ⟨c, hc, C, hbd⟩ := (TauCeti.isContinuousTangentNorm_norm I M).eventually_bounds e hx₀e
  obtain ⟨c', hc', C', hbd'⟩ :=
    (TauCeti.isContinuousTangentNorm_norm J N).eventually_bounds e' hy₀e
  simp only [coe_normSeminorm] at hbd hbd'
  -- The derivative read in the trivializations at `x₀` and `f x₀`.
  let A : M → E →L[ℝ] F := inTangentCoordinates I J id f (mfderivWithin I J f s) x₀
  have hAapply {x : M} (hx : f x ∈ e'.baseSet) (v : E) :
      e'.symmL ℝ (f x) (A x v) = mfderivWithin I J f s x (e.symmL ℝ x v) :=
    ContinuousLinearMap.symmL_inCoordinates_apply hx (mfderivWithin I J f s x) v
  have hker : (A x₀).ker = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv ↦ by
    rw [ContinuousLinearMap.coe_coe] at hv
    have h₀ : mfderivWithin I J f s x₀ (e.symmL ℝ x₀ v) = 0 := by
      rw [← hAapply hy₀e v, hv, map_zero]
    have hle := (hbd.self_of_nhds v).1
    rw [hinj (h₀.trans (map_zero _).symm), norm_zero] at hle
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right hle hc)
  have hA : Tendsto A (𝓝[s] x₀) (𝓝 (A x₀)) :=
    (hf.mfderivWithin_const (m := 0) (by simp) hx₀ hs).continuousWithinAt
  -- Near `x₀` it is bounded below with a constant `a` and above with a constant `b`.
  obtain ⟨K, -, hK⟩ := (A x₀).exists_antilipschitzWith hker
  rw [ContinuousLinearMap.coe_coe] at hK
  set a : ℝ := ((K : ℝ) + 1)⁻¹
  set b : ℝ := ‖A x₀‖ + 1
  refine ⟨c' * a / (|C| + 1), by positivity, |C'| * b / c, ?_⟩
  filter_upwards [hA.eventually hK.eventually_nhds_mul_norm_le_norm_apply_le,
    nhdsWithin_le_nhds hbd, hf.continuousWithinAt.eventually hbd',
    nhdsWithin_le_nhds (e.open_baseSet.mem_nhds hx₀e),
    hf.continuousWithinAt.eventually (e'.open_baseSet.mem_nhds hy₀e)] with x hxA hxe hxe' hx hfx w
  -- Read `w` in the trivialization at `x₀`.
  obtain ⟨v, rfl⟩ : ∃ v, e.symmL ℝ x v = w := ⟨_, e.symmL_continuousLinearMapAt hx w⟩
  rw [← hAapply hfx v, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
    le_div_iff₀ hc]
  constructor
  · calc c' * a * ‖e.symmL ℝ x v‖ ≤ c' * a * ((|C| + 1) * ‖v‖) := by
          gcongr
          exact (hxe v).2.trans (by gcongr; linarith [le_abs_self C])
      _ = c' * (a * ‖v‖) * (|C| + 1) := by ring
      _ ≤ ‖e'.symmL ℝ (f x) (A x v)‖ * (|C| + 1) := by
          gcongr
          exact (mul_le_mul_of_nonneg_left (hxA v).1 hc'.le).trans (hxe' (A x v)).1
  · calc ‖e'.symmL ℝ (f x) (A x v)‖ * c ≤ |C'| * (b * ‖v‖) * c := by
          gcongr
          exact (hxe' (A x v)).2.trans
            (mul_le_mul (le_abs_self C') (hxA v).2 (norm_nonneg _) (abs_nonneg _))
      _ = |C'| * b * (c * ‖v‖) := by ring
      _ ≤ |C'| * b * ‖e.symmL ℝ x v‖ := by gcongr; exact (hxe v).1

/-- **Injective differentials on a compact set are uniformly bounded above and below.** Let `f` be
`C¹` on a compact set `s` with unique derivatives, between manifolds with continuous Riemannian
metrics. If the derivative of `f` within `s` is injective at every point of `s`, then there are
constants `α > 0` and `β` with `α ‖v‖ ≤ ‖df v‖ ≤ β ‖v‖` for every tangent vector `v` at a point of
`s`, where `df` is the derivative within `s`. -/
theorem ContMDiffOn.exists_mul_norm_le_norm_mfderivWithin_le (hf : ContMDiffOn I J 1 f s)
    (hs : UniqueMDiffOn I s) (hsc : IsCompact s)
    (hinj : ∀ x ∈ s, Function.Injective (mfderivWithin I J f s x)) :
    ∃ α > 0, ∃ β, ∀ x ∈ s, ∀ v : TangentSpace I x,
      α * ‖v‖ ≤ ‖mfderivWithin I J f s x v‖ ∧ ‖mfderivWithin I J f s x v‖ ≤ β * ‖v‖ := by
  -- Enlarging the pair `(α, β)`, for the reversed order on `α`, keeps the bounds.
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩
  obtain ⟨⟨α, β⟩, h⟩ := hsc.exists_forall_of_forall_exists_eventually
    (α := (Ioi (0 : ℝ))ᵒᵈ × ℝ) (r := (· ≤ ·))
    (p := fun c x ↦ ∀ v : TangentSpace I x,
      ((OrderDual.ofDual c.1 : Ioi (0 : ℝ)) : ℝ) * ‖v‖ ≤ ‖mfderivWithin I J f s x v‖ ∧
        ‖mfderivWithin I J f s x v‖ ≤ c.2 * ‖v‖)
    (fun c d hcd x hx v ↦
      ⟨(mul_le_mul_of_nonneg_right (Subtype.coe_le_coe.2 (OrderDual.ofDual_le_ofDual.2 hcd.1))
        (norm_nonneg v)).trans (hx v).1,
        (hx v).2.trans (mul_le_mul_of_nonneg_right hcd.2 (norm_nonneg v))⟩)
    fun x hx ↦ by
      obtain ⟨α, hα, β, h⟩ :=
        (hf x hx).exists_eventually_mul_norm_le_norm_mfderivWithin_le hs hx (hinj x hx)
      exact ⟨(OrderDual.toDual ⟨α, hα⟩, β), h⟩
  exact ⟨(OrderDual.ofDual α).val, (OrderDual.ofDual α).property, β, h⟩
