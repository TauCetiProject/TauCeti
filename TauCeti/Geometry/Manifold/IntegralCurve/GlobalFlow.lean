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
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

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
  along a flow line staying where `df(v) = -1` between `0` and `s`;
  `TauCeti.globalFlow_mem_and_apply_eq_sub`: the flow stays in a compact relative band
  while the translated value belongs to its defining interval;
  `TauCeti.eventually_apply_globalFlow_eq_sub`: the same descent law holds for nearby
  initial points if the orbit segment stays in the open region where `df(v) = -1`.
* `TauCeti.globalFlow_eq_of_isMIntegralCurve`: every integral curve is an orbit;
  `TauCeti.eqOn_globalFlow_of_isMIntegralCurveOn`: an integral curve on a preconnected set of
  times containing `0` agrees there with the orbit through its value at `0`.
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

/-- Unit-speed descent stays on a compact relative band until the predicted value reaches an
endpoint, even if the same values occur outside the open set defining the band. -/
theorem globalFlow_mem_and_apply_eq_sub {f : M → ℝ} (hf : Continuous f) {U W : Set M}
    (hU : IsOpen U) (hW : IsOpen W) {a b : ℝ}
    (hK : IsCompact (U ∩ f ⁻¹' Icc a b)) (hKW : U ∩ f ⁻¹' Icc a b ⊆ W)
    (hvW : ∀ y ∈ W, mvfderiv I f y (v y) = -1)
    {x : M} (hx : x ∈ U ∩ f ⁻¹' Icc a b) {t : ℝ} (ht : f x - t ∈ Icc a b) :
    ∀ s ∈ uIcc 0 t, globalFlow v hv hcomplete s x ∈ U ∩ f ⁻¹' Icc a b ∧
      f (globalFlow v hv hcomplete s x) = f x - s := by
  let γ := fun s : ℝ ↦ globalFlow v hv hcomplete s x
  have hγ : Continuous γ := (globalFlow v hv hcomplete).continuous continuous_id continuous_const
  let S := {s | γ s ∈ U ∩ f ⁻¹' Icc a b ∧ f (γ s) = f x - s}
  have hS : IsClosed S := (hK.isClosed.preimage hγ).inter
    (isClosed_eq (hf.comp hγ) (continuous_const.sub continuous_id))
  have hzero : 0 ∈ S := by
    simp only [S, γ, mem_ofPred_eq, Flow.map_zero_apply, sub_zero, and_true, eq_self]
    exact hx
  have hnear : ∀ u ∈ uIcc 0 t, u ∈ S → S ∈ 𝓝[uIcc 0 t] u := by
    intro u _ huS
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ((hU.inter hW).preimage hγ) u
      ⟨huS.1.1, hKW huS.1⟩
    have hd (s : ℝ) (hs : s ∈ Metric.ball u ε) :
        HasDerivAt (fun w ↦ f (γ w) + w) 0 s :=
      hasDerivAt_apply_globalFlow_add hv hcomplete hvW (hball hs).2
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds u hε), self_mem_nhdsWithin]
      with s hs hs'
    have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball u ε).isPreconnected
      (fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hd w hw).deriv) hs (Metric.mem_ball_self hε)
    have heq : f (γ s) = f x - s := by linarith [huS.2]
    have hmem : f x - s ∈ Icc a b := by
      rcases mem_uIcc.1 hs' with ⟨hs0, hst⟩ | ⟨hts, hs0⟩ <;>
        exact ⟨by linarith [hx.2.1, ht.1], by linarith [hx.2.2, ht.2]⟩
    exact ⟨⟨(hball hs).1, by simpa only [mem_preimage, heq] using hmem⟩, heq⟩
  let S' : Set (uIcc 0 t) := Subtype.val ⁻¹' S
  have hS' : IsClopen S' := ⟨hS.preimage continuous_subtypeVal, isOpen_iff_mem_nhds.2 fun u hu ↦ by
    have h := hnear u u.property hu
    rwa [nhdsWithin_eq_map_subtypeVal u.property] at h⟩
  let : PreconnectedSpace (uIcc 0 t) := isPreconnected_iff_preconnectedSpace.1
    (convex_uIcc (0 : ℝ) t).isPreconnected
  have hfull := hS'.eq_univ ⟨⟨0, left_mem_uIcc⟩, hzero⟩
  intro s hs
  have h : (⟨s, hs⟩ : uIcc 0 t) ∈ S' := hfull ▸ mem_univ _
  simpa only [S', S, γ, mem_preimage, mem_ofPred_eq] using h

/-- If an orbit segment is contained in an open set on which `df(v) = -1`, the time map lowers
nearby initial values by the same amount. -/
theorem eventually_apply_globalFlow_eq_sub {f : M → ℝ} {W : Set M}
    (hW : IsOpen W) (hvW : ∀ y ∈ W, mvfderiv I f y (v y) = -1)
    {x : M} {t : ℝ} (htraj : ∀ s ∈ uIcc 0 t, globalFlow v hv hcomplete s x ∈ W) :
    ∀ᶠ y in 𝓝 x, f (globalFlow v hv hcomplete t y) = f y - t := by
  let φ := globalFlow v hv hcomplete
  obtain ⟨A, V, _, hV, hTA, hxV, hAV⟩ := generalized_tube_lemma isCompact_uIcc
    (isCompact_singleton (x := x)) (hW.preimage φ.cont') (by
      rintro ⟨s, y⟩ ⟨hs, hy⟩
      obtain rfl := mem_singleton_iff.mp hy
      exact htraj s hs)
  filter_upwards [hV.mem_nhds (hxV rfl)] with y hy
  exact apply_globalFlow_eq_sub_of_forall_mem hv hcomplete hvW fun s hs ↦
    hAV (mk_mem_prod (hTA hs) hy)

/-- Every integral curve of the field is an orbit of the flow. -/
theorem globalFlow_eq_of_isMIntegralCurve {γ : ℝ → M} (hγ : IsMIntegralCurve γ v) (t : ℝ) :
    globalFlow v hv hcomplete t (γ 0) = γ t := by
  rw [← flowOf_eq_globalFlow hv hcomplete]
  exact flowOf_eq_of_isMIntegralCurve hv hγ t

/-- An integral curve of the field on a preconnected set `s` of times containing `0` agrees on `s`
with the orbit of the flow through its value at `0`. -/
theorem eqOn_globalFlow_of_isMIntegralCurveOn {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ v s) (hs : IsPreconnected s) (h0 : 0 ∈ s) :
    EqOn γ (fun t ↦ globalFlow v hv hcomplete t (γ 0)) s :=
  hγ.eqOn_of_isPreconnected ((isMIntegralCurve_globalFlow hv hcomplete (γ 0)).isMIntegralCurveOn s)
    hs h0 (fun t _ ↦ hv (γ t)) (Flow.map_zero_apply _ _).symm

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
