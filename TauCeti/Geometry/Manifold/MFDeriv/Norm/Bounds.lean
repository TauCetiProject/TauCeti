/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Norm
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.VectorBundle.Riemannian.LinearFamily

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
  have hx₀e : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  obtain ⟨c, hc, C, hbd⟩ := (TauCeti.isContinuousTangentNorm_norm I M).eventually_bounds e hx₀e
  simp only [coe_normSeminorm] at hbd
  -- The derivative, read in the trivialization at `x₀` of the source, is a family of linear maps
  -- `E → T_{f x} N` over `s`.
  let φ (x : s) : E →L[ℝ] TangentSpace J (f x) :=
    (mfderivWithin I J f s x).comp (e.symmL ℝ (x : M))
  have hsymm : ContinuousOn (fun p : M × E ↦ (⟨p.1, e.symmL ℝ p.1 p.2⟩ : TangentBundle I M))
      (e.baseSet ×ˢ univ) :=
    e.continuousOn_symm.congr fun p hp ↦ by simp only [e.symmL_apply hp.1]
  have hφ (v : E) : ContinuousAt
      (fun p : s × E ↦ TotalSpace.mk' F (f p.1) (φ p.1 p.2)) (⟨x₀, hx₀⟩, v) := by
    have hv : ContinuousAt
        (fun p : s × E ↦ (⟨p.1, e.symmL ℝ p.1 p.2⟩ : TangentBundle I M)) (⟨x₀, hx₀⟩, v) :=
      (hsymm.continuousAt ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hx₀e, mem_univ v⟩)).comp
        (f := fun p : s × E ↦ ((p.1 : M), p.2)) (by fun_prop)
    -- By definition, `tangentMapWithin I J f s` sends `⟨x, e.symmL ℝ x v⟩` to `⟨f x, φ x v⟩`.
    exact (hf.continuousWithinAt_tangentMapWithin (x₀ := ⟨x₀, e.symmL ℝ x₀ v⟩) hx₀ le_rfl
      hs).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hv, .of_forall fun p ↦ p.1.property⟩)
  have hφi : Function.Injective (φ ⟨x₀, hx₀⟩) :=
    hinj.comp (Function.LeftInverse.injective (e.continuousLinearMapAt_symmL (R := ℝ) hx₀e))
  obtain ⟨a, ha, b, hab⟩ := TauCeti.exists_pos_eventually_mul_norm_le_norm_le_mul_norm
    (f := fun x : s ↦ f x) hφ hφi
  refine ⟨a / (|C| + 1), by positivity, |b| / c, ?_⟩
  have hab' : ∀ᶠ x in 𝓝[s] x₀, ∀ v : E, a * ‖v‖ ≤ ‖mfderivWithin I J f s x (e.symmL ℝ x v)‖ ∧
      ‖mfderivWithin I J f s x (e.symmL ℝ x v)‖ ≤ b * ‖v‖ :=
    (eventually_nhds_subtype_iff s ⟨x₀, hx₀⟩ _).1 hab
  filter_upwards [hab', nhdsWithin_le_nhds hbd,
    nhdsWithin_le_nhds (e.open_baseSet.mem_nhds hx₀e)] with x hxab hxe hx w
  -- Read `w` in the trivialization at `x₀`.
  obtain ⟨v, rfl⟩ : ∃ v, e.symmL ℝ x v = w := ⟨_, e.symmL_continuousLinearMapAt hx w⟩
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity), le_div_iff₀ hc]
  constructor
  · calc a * ‖e.symmL ℝ x v‖ ≤ a * ((|C| + 1) * ‖v‖) := by
          gcongr
          exact (hxe v).2.trans (by gcongr; linarith [le_abs_self C])
      _ = a * ‖v‖ * (|C| + 1) := by ring
      _ ≤ ‖mfderivWithin I J f s x (e.symmL ℝ x v)‖ * (|C| + 1) := by gcongr; exact (hxab v).1
  · calc ‖mfderivWithin I J f s x (e.symmL ℝ x v)‖ * c ≤ |b| * ‖v‖ * c := by
          gcongr
          exact (hxab v).2.trans (by gcongr; exact le_abs_self b)
      _ = |b| * (c * ‖v‖) := by ring
      _ ≤ |b| * ‖e.symmL ℝ x v‖ := by gcongr; exact (hxe v).1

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
