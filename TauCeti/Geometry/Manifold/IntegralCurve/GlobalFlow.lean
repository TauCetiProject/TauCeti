/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Diffeomorph
public import TauCeti.Geometry.Manifold.Flow.Complete
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Diffeomorphism.Group
import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Chart.Basic

/-!
# The flow of a complete vector field

A `C¹` vector field `v` on a boundaryless manifold is **complete** when its maximal integral curves
are all defined for all time. Its maximal integral curves then assemble into a flow of `ℝ` on the
manifold, and this file packages them as a Mathlib `Flow`. Every `C¹` vector field on a compact
boundaryless manifold is complete (`isCompleteVectorField_of_compactSpace`).

A field that is not complete may still have maximal integral curves through the points of a set `K`
that are defined for all time and stay in `K`. These curves then form a flow of `ℝ` on `K`
(`TauCeti.globalFlowOn`), to which the topological dynamics of Mathlib's `Flow` applies; a typical
use is a compact invariant region of a field that blows up elsewhere, such as the slab
`M × [0, 1]` of a continuation field on `M × ℝ`.

## Main declarations

* `TauCeti.globalFlow`: the flow of a complete `C¹` vector field;
  `TauCeti.flowOf_eq_globalFlow`: it agrees with the maximal flow `flowOf`.
* `TauCeti.isMIntegralCurve_globalFlow`: its orbits are integral curves of the field.
* `TauCeti.apply_globalFlow_eq_sub`: a function `f` with `df(v) = -1` on a band decreases at unit
  speed along the flow while the flow stays in the band;
  `TauCeti.apply_globalFlow_eq_sub_of_forall_mem`: the same forward or backward up to a time `s`,
  along a flow line staying where `df(v) = -1` between `0` and `s`.
* `TauCeti.globalFlow_eq_of_isMIntegralCurve`: every integral curve is an orbit.
* `TauCeti.forall_globalFlow_eq_self_iff`, `TauCeti.exists_globalFlow_ne_self`: a point is fixed at
  all times exactly when the field vanishes there.
* `TauCeti.contMDiff_globalFlow_uncurry`: for a complete `C^n` field, the flow is jointly `C^n` in
  time and space.
* `TauCeti.mfderiv_globalFlow_apply_self`: the differential of the time-`t` map preserves the
  field.
* `TauCeti.globalFlowDiffeomorph`: for a complete `C^n` field, the time-`t` map is a `C^n`
  diffeomorphism; `TauCeti.globalFlowDiffeomorph_symm_apply`: its inverse is the time-`(-t)` map.
* `TauCeti.globalFlowDiffeomorphHom`: the flow as a homomorphism from the additive group `ℝ` to
  the group of `C^n` self-diffeomorphisms.
* `TauCeti.globalFlowOn`: the flow on a set `K` of a field that need not be complete, when its
  maximal integral curves through `K` are defined for all time and stay in `K`;
  `TauCeti.coe_globalFlowOn_apply`: it is the maximal integral curve, read in `K`;
  `TauCeti.globalFlowOn_eq_restrict`: for a complete field it is the restriction of `globalFlow`.
* `TauCeti.eventually_exists_flowOf_one_eq` uses `bumpChartField` to move to nearby points;
  `TauCeti.exists_flowOf_one_eq` uses local diffeomorphisms to extend this to a preconnected
  manifold.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, Springer, 2012, Theorems 9.12 and 9.16.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x}

/-- The flow of a complete `C¹` vector field: `globalFlow v hv hcomplete t x` is the value at time
`t` of the integral curve of `v` through `x`. -/
noncomputable def globalFlow (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hcomplete : IsCompleteVectorField v) : Flow ℝ M where
  toFun t x := maximalIntegralCurve v x t
  cont' := by
    have h := contMDiffOn_maximalIntegralCurve (n := 1) le_rfl hv
    rw [maximalIntegralCurveFlowDomain_eq_univ
      hcomplete.maximalIntegralCurveInterval_eq_univ, contMDiffOn_univ] at h
    exact h.continuous.comp continuous_swap
  map_add' t₁ t₂ x := by
    rw [add_comm, maximalIntegralCurve_add hv (hcomplete.mem_maximalIntegralCurveInterval _ _)
      (hcomplete.mem_maximalIntegralCurveInterval _ _)]
  map_zero' x := maximalIntegralCurve_zero

variable (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
  (hcomplete : IsCompleteVectorField v)
include hv hcomplete

/-- The flow at time `t` is the maximal integral curve at time `t`. -/
@[simp]
theorem globalFlow_apply (t : ℝ) (x : M) :
    globalFlow v hv hcomplete t x = maximalIntegralCurve v x t := by
  rw [globalFlow]

/-- For a complete `C¹` vector field, the maximal flow `flowOf v` is the global flow. -/
theorem flowOf_eq_globalFlow : flowOf v = globalFlow v hv hcomplete := by
  funext t x
  rw [flowOf_apply, globalFlow_apply]

/-- The orbits of the flow are integral curves of the field. -/
theorem isMIntegralCurve_globalFlow (x : M) :
    IsMIntegralCurve (fun t ↦ globalFlow v hv hcomplete t x) v := by
  simp only [globalFlow_apply]
  exact isMIntegralCurve_maximalIntegralCurve_of_eq_univ hv
    (hcomplete.maximalIntegralCurveInterval_eq_univ x)

/-- Where the flow line of `x` lies in a set on which `df(v) = -1`, the function
`u ↦ f (ψ_u x) + u` has derivative `0`, for the flow `ψ` of `v`. -/
theorem hasDerivAt_apply_globalFlow_add {f : M → ℝ} {U : Set M}
    (hvU : ∀ y ∈ U, mvfderiv I f y (v y) = -1) {x : M} {u : ℝ}
    (hu : globalFlow v hv hcomplete u x ∈ U) :
    HasDerivAt (fun w ↦ f (globalFlow v hv hcomplete w x) + w) 0 u := by
  set γ : ℝ → M := fun w ↦ globalFlow v hv hcomplete w x
  have hmd : MDifferentiableAt I 𝓘(ℝ) f (γ u) :=
    mdifferentiableAt_of_mvfderiv_apply_ne_zero (by rw [hvU _ hu]; norm_num)
  have h := Manifold.hasDerivAt_comp_curve hmd (isMIntegralCurve_globalFlow hv hcomplete x u)
  rw [hvU _ hu] at h
  have h' := h.add (hasDerivAt_id' u)
  rwa [neg_add_cancel] at h'

/-- **Unit-speed descent along a flow.** Let `v` be a complete `C¹` vector field with
`df(v) = -1` on an open set `U` containing the band `a ≤ f ≤ b`. If `f x ≤ b`, then `f` decreases
at unit speed along the flow line of `x` until it reaches the level `a`. -/
theorem apply_globalFlow_eq_sub {f : M → ℝ} {a b : ℝ} (hf : Continuous f) {U : Set M}
    (hU : IsOpen U) (hvU : ∀ y ∈ U, mvfderiv I f y (v y) = -1)
    (hband : ∀ y, a ≤ f y → f y ≤ b → y ∈ U)
    {x : M} {t : ℝ} (ht : 0 ≤ t) (hxt : a ≤ f x - t) (hxb : f x ≤ b) :
    f (globalFlow v hv hcomplete t x) = f x - t := by
  set γ : ℝ → M := fun u ↦ globalFlow v hv hcomplete u x
  have hγ : Continuous γ := (globalFlow v hv hcomplete).continuous continuous_id continuous_const
  -- The set of times at which the unit-speed identity holds is closed and contains `0`; near any
  -- such time before `t` the flow line stays in `U`, where `f ∘ γ + id` has zero derivative.
  let S := {u : ℝ | f (γ u) = f x - u}
  have hS : IsClosed S := isClosed_eq (hf.comp hγ) (continuous_const.sub continuous_id)
  suffices Icc 0 t ⊆ S from this ⟨ht, le_rfl⟩
  refine (hS.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin ?_ ?_
  · simp only [S, γ, mem_ofPred_eq, Flow.map_zero_apply, sub_zero]
  rintro u ⟨hu, hu0, hut⟩
  have hu' : f (γ u) = f x - u := hu
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hγ) u
    (hband _ (by rw [hu']; linarith) (by rw [hu']; linarith))
  have hderiv : ∀ s ∈ Metric.ball u ε, HasDerivAt (fun w ↦ f (γ w) + w) 0 s := fun s hs ↦
    hasDerivAt_apply_globalFlow_add hv hcomplete hvU (hball hs)
  have hconst : ∀ s ∈ Metric.ball u ε, f (γ s) + s = f (γ u) + u := fun s hs ↦
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball u ε).isPreconnected
      (fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hderiv w hw).deriv) hs (Metric.mem_ball_self hε)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds u hε)] with s hs
  simp only [S, mem_ofPred_eq]
  linarith [hconst s hs]

/-- **Unit-speed descent between two times.** Let `v` be a complete `C¹` vector field with
`df(v) = -1` on a set `U`. If the flow line of `x` stays in `U` at all times between `0` and `s`,
then `f (ψ_s x) = f x - s`, for `s` of either sign. -/
theorem apply_globalFlow_eq_sub_of_forall_mem {f : M → ℝ} {U : Set M}
    (hvU : ∀ y ∈ U, mvfderiv I f y (v y) = -1) {x : M} {s : ℝ}
    (hxU : ∀ w ∈ uIcc 0 s, globalFlow v hv hcomplete w x ∈ U) :
    f (globalFlow v hv hcomplete s x) = f x - s := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [Flow.map_zero_apply, sub_zero]
  -- `f (ψ_w x) + w` has zero derivative on the segment `uIcc 0 s`, which has nonempty interior.
  have hderiv := fun w hw ↦ hasDerivAt_apply_globalFlow_add hv hcomplete hvU (hxU w hw)
  have huniq : UniqueDiffOn ℝ (uIcc 0 s) := uniqueDiffOn_Icc (inf_lt_sup.2 hs.symm)
  have hconst := (convex_uIcc 0 s).is_const_of_fderivWithin_eq_zero
    (fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ by
      rw [(hderiv w hw).hasFDerivAt.hasFDerivWithinAt.fderivWithin (huniq w hw)]
      simp)
    left_mem_uIcc right_mem_uIcc
  rw [Flow.map_zero_apply, add_zero] at hconst
  linarith

/-- Every integral curve of the field is an orbit of the flow. -/
theorem globalFlow_eq_of_isMIntegralCurve {γ : ℝ → M} (hγ : IsMIntegralCurve γ v) (t : ℝ) :
    globalFlow v hv hcomplete t (γ 0) = γ t := by
  rw [← flowOf_eq_globalFlow hv hcomplete]
  exact flowOf_eq_of_isMIntegralCurve hv hγ t

/-- A point is stationary under the complete flow exactly when the vector field vanishes there.

This is not a simp lemma: `globalFlow_apply` already rewrites flow evaluations to the maximal
integral curve. -/
theorem forall_globalFlow_eq_self_iff (x : M) :
    (∀ t, globalFlow v hv hcomplete t x = x) ↔ v x = 0 := by
  constructor
  · intro h
    have hγ : IsMIntegralCurve (fun _ : ℝ ↦ x) v := by
      rw [← funext h]
      exact isMIntegralCurve_globalFlow hv hcomplete x
    calc
      v x = Manifold.curveVelocityWithin I (fun _ : ℝ ↦ x) univ 0 :=
        (Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
          (hγ 0).hasMFDerivWithinAt uniqueDiffWithinAt_univ).symm
      _ = 0 := Manifold.curveVelocityWithin_const x
  · intro h t
    exact globalFlow_eq_of_isMIntegralCurve hv hcomplete (isMIntegralCurve_const h) t

/-- A point is non-stationary under the complete flow if and only if the vector field does not
vanish there. -/
theorem exists_globalFlow_ne_self_iff (x : M) :
    (∃ t : ℝ, globalFlow v hv hcomplete t x ≠ x) ↔ v x ≠ 0 := by
  simpa only [not_forall] using (forall_globalFlow_eq_self_iff hv hcomplete x).not

/-- If the vector field does not vanish at `x`, then `x` is non-stationary under the complete
flow. -/
theorem exists_globalFlow_ne_self {x : M} (hv0 : v x ≠ 0) :
    ∃ t : ℝ, globalFlow v hv hcomplete t x ≠ x :=
  (exists_globalFlow_ne_self_iff hv hcomplete x).2 hv0

omit hv in
/-- The flow of a complete `C^n` vector field, `1 ≤ n`, is jointly `C^n` in time and space. -/
theorem contMDiff_globalFlow_uncurry {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hvn : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I n
      (fun p : ℝ × M ↦ globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete p.1 p.2) := by
  have h := contMDiffOn_maximalIntegralCurve hn hvn
  rw [maximalIntegralCurveFlowDomain_eq_univ
    hcomplete.maximalIntegralCurveInterval_eq_univ, contMDiffOn_univ] at h
  simp only [globalFlow_apply]
  exact h.comp (contMDiff_snd.prodMk contMDiff_fst)

omit hv in
/-- For a fixed time `t`, the time-`t` map of the flow of a complete `C^n` vector field, `1 ≤ n`,
is `C^n`. -/
theorem contMDiff_globalFlow_apply {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hvn : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (t : ℝ) :
    ContMDiff I I n (globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete t) :=
  (contMDiff_globalFlow_uncurry hcomplete hn hvn).curry_right

/-- **The flow preserves its generating field.** The differential of the time-`t` map of the flow
of a complete `C¹` vector field `v` carries `v` at `x` to `v` at the image of `x`. -/
theorem mfderiv_globalFlow_apply_self (t : ℝ) (x : M) :
    mfderiv I I (globalFlow v hv hcomplete t) x (v x) = v (globalFlow v hv hcomplete t x) := by
  rw [← flowOf_eq_globalFlow hv hcomplete]
  exact mfderiv_flowOf_apply_self hv (hcomplete.mem_flowDomain t x)

omit hv in
/-- The time-`t` map of the flow of a complete `C^n` vector field, `1 ≤ n`, as a `C^n`
diffeomorphism. Its inverse is the time-`(-t)` map. -/
noncomputable def globalFlowDiffeomorph {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hvn : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (t : ℝ) :
    M ≃ₘ^n⟮I, I⟯ M :=
  (globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete).toDiffeomorph
    (contMDiff_globalFlow_apply hcomplete hn hvn) t

omit hv in
/-- The diffeomorphism `globalFlowDiffeomorph` is the time-`t` map of the flow. -/
@[simp]
theorem globalFlowDiffeomorph_apply {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hvn : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (t : ℝ) (x : M) :
    globalFlowDiffeomorph hcomplete hn hvn t x =
      globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete t x := by
  rw [globalFlowDiffeomorph, Flow.coe_toDiffeomorph]

omit hv in
/-- As a function, `globalFlowDiffeomorph` is the time-`t` map of the flow. -/
theorem coe_globalFlowDiffeomorph {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hvn : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (t : ℝ) :
    ⇑(globalFlowDiffeomorph hcomplete hn hvn t) =
      globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete t :=
  funext (globalFlowDiffeomorph_apply hcomplete hn hvn t)

omit hv in
/-- The inverse of `globalFlowDiffeomorph` at time `t` is the time-`(-t)` map of the flow. -/
@[simp]
theorem globalFlowDiffeomorph_symm_apply {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hvn : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (t : ℝ) (x : M) :
    (globalFlowDiffeomorph hcomplete hn hvn t).symm x =
      globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete (-t) x := by
  rw [globalFlowDiffeomorph, Flow.coe_toDiffeomorph_symm]

omit hv in
/-- The flow of a complete `C^n` vector field, `1 ≤ n`, as a homomorphism from the additive group
of times to the group of `C^n` self-diffeomorphisms, written additively as for
`AddAction.toPermHom`: time `s + t` acts as time `s` after time `t`. -/
noncomputable def globalFlowDiffeomorphHom {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hvn : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) :
    ℝ →+ Additive (M ≃ₘ^n⟮I, I⟯ M) :=
  (globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete).toDiffeomorphHom
    (contMDiff_globalFlow_apply hcomplete hn hvn)

omit hv in
/-- The image of a time under `globalFlowDiffeomorphHom` is the time-`t` diffeomorphism. -/
@[simp]
theorem toMul_globalFlowDiffeomorphHom {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hvn : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (t : ℝ) :
    (globalFlowDiffeomorphHom hcomplete hn hvn t).toMul =
      globalFlowDiffeomorph hcomplete hn hvn t :=
  Flow.toMul_toDiffeomorphHom _ t

end TauCeti

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x} {K : Set M}

/-- **The flow of a vector field on an invariant set.** Let `v` be a `C¹` vector field and `K` a
set such that the maximal integral curve of `v` through each point of `K` is defined for all time
and stays in `K`. These curves form a flow of `ℝ` on `K`: `globalFlowOn v hv K hK hKv t x` is the
value at time `t` of the maximal integral curve through `x`. -/
noncomputable def globalFlowOn (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (K : Set M)
    (hK : ∀ x ∈ K, maximalIntegralCurveInterval v x = univ)
    (hKv : ∀ x ∈ K, ∀ t, maximalIntegralCurve v x t ∈ K) : Flow ℝ K where
  toFun t x := ⟨maximalIntegralCurve v x t, hKv x x.property t⟩
  cont' := by
    refine Continuous.subtype_mk ?_ _
    refine (contMDiffOn_maximalIntegralCurve (n := 1) le_rfl hv).continuousOn.comp_continuous
      ((continuous_subtypeVal.comp continuous_snd).prodMk continuous_fst) fun p ↦ ?_
    simp [hK p.snd p.snd.property]
  map_add' t₁ t₂ x := by
    refine Subtype.ext ?_
    simp only
    rw [add_comm,
      maximalIntegralCurve_add hv (by simp [hK x x.property]) (by simp [hK x x.property])]
  map_zero' x := Subtype.ext maximalIntegralCurve_zero

variable (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
  (hK : ∀ x ∈ K, maximalIntegralCurveInterval v x = univ)
  (hKv : ∀ x ∈ K, ∀ t, maximalIntegralCurve v x t ∈ K)

/-- The flow on an invariant set is the maximal integral curve. -/
@[simp]
theorem coe_globalFlowOn_apply (t : ℝ) (x : K) :
    (globalFlowOn v hv K hK hKv t x : M) = maximalIntegralCurve v x t :=
  (rfl)

/-- The orbits of the flow on an invariant set are integral curves of the field. -/
theorem isMIntegralCurve_coe_globalFlowOn (x : K) :
    IsMIntegralCurve (fun t ↦ (globalFlowOn v hv K hK hKv t x : M)) v := by
  simp only [coe_globalFlowOn_apply]
  exact isMIntegralCurve_maximalIntegralCurve_of_eq_univ hv (hK x x.property)

/-- For a complete field, the flow on an invariant set `K` is the restriction to `K` of the flow
`globalFlow` of the field. -/
theorem globalFlowOn_eq_restrict (hcomplete : IsCompleteVectorField v)
    (hinv : IsInvariant (globalFlow v hv hcomplete) K) :
    globalFlowOn v hv K hK hKv = (globalFlow v hv hcomplete).restrict hinv :=
  Flow.ext fun t x ↦ Subtype.ext <| by
    rw [coe_globalFlowOn_apply, Flow.coe_restrict_apply, globalFlow_apply]

end TauCeti

namespace TauCeti

open Filter Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [BoundarylessManifold I M] [IsManifold I ∞ M]

/-- Points near `x` in a neighborhood `V` are reached at time one by a smooth vector field
supported in a compact subset of `V`, using a `bumpChartField` in a chart at `x`. -/
theorem eventually_exists_flowOf_one_eq [FiniteDimensional ℝ E] {V : Set M}
    {x : M} (hV : V ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∃ v : (p : M) → TangentSpace I p,
      ContMDiff I I.tangent ∞ (fun p ↦ (⟨p, v p⟩ : TangentBundle I M)) ∧
        (∃ K ⊆ V, IsCompact K ∧ ∀ z ∉ K, v z = 0) ∧ flowOf v 1 x = y := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let e := extChartAt I x
  have htarget : interior e.target ∩ e.symm ⁻¹' V ∈ 𝓝 (e x) :=
    Filter.inter_mem (isOpen_interior.mem_nhds
      ((I.isInteriorPoint_iff).1 BoundarylessManifold.isInteriorPoint))
      ((continuousAt_extChartAt_symm x).preimage_mem_nhds
        (by rw [extChartAt_to_inv]; exact hV))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 htarget
  let ρ : ContDiffBump (e x) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hρball : closedBall (e x) ρ.rOut ⊆ ball (e x) r :=
    closedBall_subset_ball (by dsimp [ρ]; linarith)
  have hρ : closedBall (e x) ρ.rOut ⊆ e.target :=
    fun p hp ↦ interior_subset (hball (hρball hp)).1
  have hKV : e.symm '' closedBall (e x) ρ.rOut ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hball (hρball hp)).2
  have hnear : e.source ∩ e ⁻¹' ball (e x) ρ.rIn ∈ 𝓝 x :=
    (isOpen_extChartAt_preimage' x isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source x, mem_ball_self ρ.rIn_pos⟩
  filter_upwards [hnear] with y hy
  let d := e y - e x
  let v := bumpChartField x ρ d
  have hv : ContMDiff I I.tangent ∞ (fun p ↦ (⟨p, v p⟩ : TangentBundle I M)) :=
    contMDiff_bumpChartField d (n := ∞) (by simp) hρ
  have hK : IsCompact (e.symm '' closedBall (e x) ρ.rOut) :=
    (isCompact_closedBall _ _).image_of_continuousOn ((continuousOn_extChartAt_symm x).mono hρ)
  have hd : ‖e x - e x‖ + |(1 : ℝ)| * ‖d‖ < ρ.rIn := by
    simpa only [sub_self, norm_zero, abs_one, one_mul, zero_add] using (mem_ball_iff_norm.1 hy.2)
  have hflow := maximalIntegralCurve_bumpChartField_extChartAt_symm d
    (m := ⊤) (n := ∞) (by simp) (by simp) hρ hd
  refine ⟨v, hv, ⟨_, hKV, hK, fun _ hp ↦ bumpChartField_eq_zero d hp⟩, ?_⟩
  rw [e.left_inv (mem_extChartAt_source x), one_smul, add_sub_cancel, e.left_inv hy.1] at hflow
  simpa only [flowOf_apply, v] using hflow

/-- On a preconnected Hausdorff boundaryless smooth manifold of finite dimension, any point
`y` is reached from `x` by the time-one flow of a compactly supported smooth vector field.
Such a vector field is complete by `isCompleteVectorField_of_isCompact_of_eq_zero_off`. -/
theorem exists_flowOf_one_eq [FiniteDimensional ℝ E] [PreconnectedSpace M] (x y : M) :
    ∃ v : (p : M) → TangentSpace I p,
      ContMDiff I I.tangent ∞ (fun p ↦ (⟨p, v p⟩ : TangentBundle I M)) ∧
        (∃ K : Set M, IsCompact K ∧ ∀ z ∉ K, v z = 0) ∧ flowOf v 1 x = y := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let R : Set M := {z | ∃ v : (p : M) → TangentSpace I p,
    ContMDiff I I.tangent ∞ (fun p ↦ (⟨p, v p⟩ : TangentBundle I M)) ∧
      (∃ K : Set M, IsCompact K ∧ ∀ p ∉ K, v p = 0) ∧ flowOf v 1 x = z}
  have hnear : R ∈ 𝓝 x :=
    (eventually_exists_flowOf_one_eq (I := I) univ_mem).mono fun _ hz ↦ by
      obtain ⟨v, hv, ⟨K, _, hK, hvK⟩, h⟩ := hz
      exact ⟨v, hv, ⟨K, hK, hvK⟩, h⟩
  -- Diffeomorphisms fixing the initial point preserve reachability by pullback.
  -- Near any other point, a local flow supported away from the initial point moves it.
  have hloc (z : M) : ∀ᶠ p in 𝓝 z, p ∈ R ↔ z ∈ R := by
    by_cases hz : z = x
    · subst z
      exact Filter.mem_of_superset hnear fun _ hp ↦ iff_of_true hp (mem_of_mem_nhds hnear)
    have hzV : z ∈ ({x} : Set M)ᶜ := hz
    filter_upwards [eventually_exists_flowOf_one_eq (I := I)
      (isClosed_singleton.isOpen_compl.mem_nhds hzV)] with p hp
    obtain ⟨v, hv, ⟨K, hKV, hK, hvK⟩, hmove⟩ := hp
    have hv₁ : ContMDiff I I.tangent 1 (fun q ↦ (⟨q, v q⟩ : TangentBundle I M)) :=
      hv.of_le (by simp)
    have hc : IsCompleteVectorField v :=
      isCompleteVectorField_of_isCompact_of_eq_zero_off hv₁ hK hvK
    let e := globalFlowDiffeomorph hc (by simp) hv 1
    have hvx : v x = 0 := hvK x (fun h ↦ (hKV h) (mem_singleton x))
    have he : e x = x := by
      simpa only [e, globalFlowDiffeomorph_apply] using
        (forall_globalFlow_eq_self_iff hv₁ hc x).2 hvx 1
    have hep : e z = p := by
      simpa only [e, globalFlowDiffeomorph_apply, ← flowOf_eq_globalFlow] using hmove
    have hback : e.symm p = z := by rw [← hep, e.symm_apply_apply]
    have hfix : e.symm x = x := (congrArg e.symm he).symm.trans (e.symm_apply_apply x)
    constructor
    · intro hp
      simpa only [R, mem_ofPred_eq, hfix, hback] using
        e.transport_flowOf_one_eq (x := x) (z := p) hp
    · intro hz
      simpa only [R, mem_ofPred_eq, Diffeomorph.symm_symm, he, hep] using
        e.symm.transport_flowOf_one_eq (x := x) (z := z) hz
  have hopen : IsOpen R := isOpen_iff_mem_nhds.2 fun z hz ↦ (hloc z).mono fun _ hp ↦ hp.2 hz
  have hclosed : IsClosed R :=
    isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz ↦ (hloc z).mono fun _ hp h ↦ hz (hp.1 h))
  have hR : IsClopen R := ⟨hclosed, hopen⟩
  exact Set.eq_univ_iff_forall.1 (hR.eq_univ ⟨x, mem_of_mem_nhds hnear⟩) y

end TauCeti
