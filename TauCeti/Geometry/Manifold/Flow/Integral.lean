/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Flow.Related
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Order.Interval.Basic

/-!
# Integrals along trajectories and the transport equation

Let `v` be a vector field on a manifold `M`, with maximal flow `φ` (`TauCeti.flowOf`), and let
`f : M → F` be a function with values in a Banach space. The **trajectory integral**

`I(t, x) = ∫₀ᵗ f(φₛ x) ds`

(`TauCeti.flowIntegral v f t x`) integrates `f` along the trajectory of `v` through `x`.
Suppose `M` is Hausdorff, `v` is `C¹` and `f` is continuous along this maximal trajectory. On the
domain of the flow it vanishes at `t = 0`, has time derivative `f(φₜ x)`
(`TauCeti.hasDerivAt_flowIntegral`), and is additive along trajectories,
`I(s + t, x) = I(s, x) + I(t, φₛ x)` (`TauCeti.flowIntegral_add`).

For joint regularity, suppose the manifold has no boundary, the model space is complete,
and both `v` and `f` are `C^n` for `1 ≤ n`. The integral is then `C^n`
jointly in time and point (`TauCeti.contMDiffOn_flowIntegral`): adjoining the equation `r' = f(x)`
to `x' = v(x)` gives the vector field `(r, x) ↦ (f x, v x)` on `F × M`, whose flow is
`(r, x) ↦ (r + I(t, x), φₜ x)`, and the flow of a smooth field is smooth.

The formula for the augmented flow only needs an existing augmented trajectory and interval
integrability of the observable along the base trajectory. If `f` is continuous near the
segment along the base trajectory, base existence suffices. When `f` is continuous on `M`,
the domains agree under projection even for arbitrary fields on charted spaces.

We return to the joint regularity hypotheses for the application to transport.
The trajectory integral solves the **transport equation** `v h = f`, that is `dh(v) = f`, with
prescribed zero values on a hypersurface. Let `ι : S → M` be a map and let `e` be a partial
diffeomorphism from an open subset of `ℝ × S` onto an open subset of `M` that agrees there with the
flow-out `(t, s) ↦ φₜ(ι s)` of `ι`; by the flow-out theorem this is the situation near a
hypersurface to which `v` is transverse. Reading the trajectory integral in the coordinates `e`
gives the function `h(φₜ(ι s)) = ∫₀ᵗ f(φᵤ(ι s)) du` on the target of `e`, which is as regular as
`v` and `f`, vanishes at the points `ι s` with `(0, s)` in the source of `e`, and satisfies
`dh(v) = f` (`TauCeti.exists_mvfderiv_apply_eq_of_flowOut`).

This is how the Reeb-direction equation `R_α h = β(R_α)` of the strict contact Moser method is
solved near a hypersurface transverse to the Reeb field.

## Main definitions

* `TauCeti.flowIntegral v f t x`: the integral of `f` along the trajectory of `v` through `x`
  from time `0` to time `t`.
* `TauCeti.integralField v f`: the augmented vector field `(f, v)` on `F × M`.

## Main results

* `TauCeti.isMIntegralCurveOn_integralField_iff`: the two component equations on any parameter set.
* `IsMIntegralCurveOn.integralField`: lift a solution from any time in an interval by
  integrating an observable continuous along the solution.
* `TauCeti.mem_flowDomain_integralField_iff`: for continuous `f` the time domains agree.
* `TauCeti.hasDerivAt_flowIntegral`: the time derivative assuming continuity on the integration
  segment and a neighbourhood of its moving endpoint.
* For `C¹` fields on Hausdorff manifolds, `TauCeti.flowIntegral_add` gives additivity for
  integrable observables. For an existing augmented trajectory, `TauCeti.flowOf_integralField`
  recovers both components under interval integrability alone.
* For observables continuous along the trajectory near the segment,
  `TauCeti.mem_flowDomain_integralField` gives existence and
  `TauCeti.flowOf_integralField_of_continuousOn` computes the augmented flow.
* `TauCeti.contMDiffOn_flowIntegral`: joint `C^n` regularity on the domain of the flow.
* `TauCeti.exists_mvfderiv_apply_eq_of_flowOut`: the transport equation `dh(v) = f`, with zero
  values on a hypersurface, has a `C^n` solution on the image of a flow-out chart.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 9 (flows, the flow-out theorem, and first-order partial differential
  equations solved along a flow-out).
-/

public section

noncomputable section

open Function Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **trajectory integral** `∫₀ᵗ f(φₛ x) ds` of `f` along the trajectory of the vector field
`v` through `x`, where `φ` is the maximal flow of `v`. If the integrand is continuous along this
trajectory with values in a Banach space, it solves `∂ₜ I = f ∘ φₜ` on the flow domain
(`TauCeti.hasDerivAt_flowIntegral`). -/
def flowIntegral (v : (x : M) → TangentSpace I x) (f : M → F) (t : ℝ) (x : M) : F :=
  ∫ s in (0 : ℝ)..t, f (flowOf v s x)

/-- The trajectory integral is the interval integral of `f` along the trajectory. -/
theorem flowIntegral_def (v : (x : M) → TangentSpace I x) (f : M → F) (t : ℝ) (x : M) :
    flowIntegral v f t x = ∫ s in (0 : ℝ)..t, f (flowOf v s x) :=
  (rfl)

/-- The trajectory integral vanishes at time `0`. -/
@[simp]
theorem flowIntegral_zero (v : (x : M) → TangentSpace I x) (f : M → F) (x : M) :
    flowIntegral v f 0 x = 0 :=
  intervalIntegral.integral_same

section Trajectory

variable {v : (x : M) → TangentSpace I x} {f : M → F}

variable [CompleteSpace F] in
/-- **The time derivative of the trajectory integral** is the value of `f` at the current point:
`∂ₜ ∫₀ᵗ f(φₛ x) ds = f(φₜ x)`, assuming continuity on the integration segment
and near its moving endpoint. This holds even for the totalized flow outside its domain. -/
theorem hasDerivAt_flowIntegral {t : ℝ} {x : M} {U : Set ℝ}
    (hf : ContinuousOn (fun s ↦ f (flowOf v s x)) U) (ht : U ∈ 𝓝 t) (hU : uIcc 0 t ⊆ U) :
    HasDerivAt (fun s ↦ flowIntegral v f s x) (f (flowOf v t x)) t :=
  intervalIntegral.hasDerivAt_primitive hf ht hU

variable [T2Space M] [IsManifold I 1 M]

/-- **Additivity of the trajectory integral.** If the observable is integrable over the two
successive trajectory segments and both flow times are defined, then
`∫₀^(s+t) f(φᵤ x) du = ∫₀ˢ f(φᵤ x) du + ∫₀ᵗ f(φᵤ(φₛ x)) du`. -/
theorem flowIntegral_add (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {s t : ℝ} {x : M} (h₁ : IntervalIntegrable (fun u ↦ f (flowOf v u x)) volume 0 s)
    (h₂ : IntervalIntegrable (fun u ↦ f (flowOf v u x)) volume s (s + t))
    (hs : (s, x) ∈ flowDomain v) (ht : (t, flowOf v s x) ∈ flowDomain v) :
    flowIntegral v f (s + t) x = flowIntegral v f s x + flowIntegral v f t (flowOf v s x) := by
  -- The integral from `s` to `s + t` along the trajectory through `x` is the integral from `0`
  -- to `t` along the trajectory through `φₛ x`.
  have hshift : ∫ u in s..s + t, f (flowOf v u x) = flowIntegral v f t (flowOf v s x) := by
    have h := intervalIntegral.integral_comp_add_left (fun u ↦ f (flowOf v u x)) s (a := 0)
      (b := t)
    rw [add_zero] at h
    rw [← h, flowIntegral_def]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [(flowOf_add hv hs (uIcc_subset_setOf_mem_flowDomain ht hu)).2]
  rw [flowIntegral_def, flowIntegral_def,
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, hshift]

end Trajectory

/-! ### Joint regularity -/

/-- The vector field `(r, x) ↦ (f x, v x)` on `F × M`: the equation `x' = v x` with the equation
`r' = f x` of the trajectory integral adjoined. -/
def integralField (v : (x : M) → TangentSpace I x) (f : M → F) :
    (p : F × M) → TangentSpace (𝓘(ℝ, F).prod I) p :=
  fun p ↦ (f p.2, v p.2)

/-- The field `(f, v)` at `p` is `(f p.2, v p.2)`. -/
@[simp] theorem integralField_apply (v : (x : M) → TangentSpace I x) (f : M → F) (p : F × M) :
    integralField v f p = (f p.2, v p.2) := by
  rfl

variable [IsManifold I 1 M] {v : (x : M) → TangentSpace I x} {f : M → F} in
/-- The field `(f, v)` is as regular as `v` and `f`. -/
theorem contMDiff_integralField {n : ℕ∞ω}
    (hv : CMDiff n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hf : ContMDiff I 𝓘(ℝ, F) n f) :
    ContMDiff (𝓘(ℝ, F).prod I) (𝓘(ℝ, F).prod I).tangent n
      (fun p : F × M ↦ (⟨p, integralField v f p⟩ : TangentBundle (𝓘(ℝ, F).prod I) (F × M))) := by
  have h₁ : ContMDiff (𝓘(ℝ, F).prod I) 𝓘(ℝ, F).tangent n
      (fun p : F × M ↦ (⟨p.1, f p.2⟩ : TangentBundle 𝓘(ℝ, F) F)) :=
    contMDiff_tangentBundle_mk_modelSpace contMDiff_fst (hf.comp contMDiff_snd)
  refine ((contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, F)) (M := F) (I' := I)
    (M' := M)).comp (h₁.prodMk (hv.comp contMDiff_snd))).congr fun p ↦ ?_
  rw [Function.comp_apply, eq_comm, Equiv.symm_apply_eq, equivTangentBundleProd_apply,
    integralField_apply]
  simp only [Function.comp_apply]

variable {v : (x : M) → TangentSpace I x} {f : M → F}

/-- A curve solves the augmented equation on any parameter set precisely when its spatial
component solves the base equation and the derivative of its first component within the set is
`f` evaluated at the spatial component. No regularity or uniqueness assumptions are needed. -/
theorem isMIntegralCurveOn_integralField_iff {γ : ℝ → F × M} {s : Set ℝ} :
    IsMIntegralCurveOn γ (integralField v f) s ↔
      IsMIntegralCurveOn (Prod.snd ∘ γ) v s ∧
        ∀ t ∈ s, HasDerivWithinAt (Prod.fst ∘ γ) (f (γ t).2) s t := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hγ, hd⟩ t ht ↦ ?_⟩
  · exact h.map_of_mfderiv_eq (fun _ _ ↦ mdifferentiableAt_snd) fun _ _ ↦ by rw [mfderiv_snd]; rfl
  · intro t ht
    have hd := Manifold.hasDerivWithinAt_comp_curve mdifferentiableAt_fst (h t ht)
    rw [mvfderiv, mfderiv_fst] at hd
    exact hd
  · exact HasMFDerivWithinAt.prodMk_curve (v := integralField v f (γ t))
      (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 (hd t ht).hasFDerivWithinAt) (hγ t ht)

variable [CompleteSpace F]

/-- Lift a trajectory from time `t₀` in an interval to the augmented field by integrating
the first component. Only continuity along the trajectory is needed. This includes closed
intervals, with derivatives taken within the interval at its endpoints. -/
theorem _root_.IsMIntegralCurveOn.integralField {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ v s) (hc : OrdConnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hf : ContinuousOn (f ∘ γ) s) (r : F) :
    IsMIntegralCurveOn (fun t ↦ (r + ∫ u in t₀..t, f (γ u), γ t))
      (TauCeti.integralField v f) s := by
  refine isMIntegralCurveOn_integralField_iff.mpr ⟨hγ, fun t ht ↦ ?_⟩
  obtain ⟨a, b, hab, h0', ht', hnhds⟩ := hc.exists_Icc_mem_nhdsWithin ht₀ ht
  exact ((intervalIntegral.hasDerivWithinAt_integral (hf.mono hab) h0' ht'
    ).mono_of_mem_nhdsWithin hnhds).const_add r

/-- For continuous `f`, adjoining the equation `r' = f(x)` preserves the time domain of
every initial point, without any uniqueness or regularity assumption on `v`. -/
@[simp high] theorem mem_flowDomain_integralField_iff (hf : Continuous f) {r : F} {x : M} {t : ℝ} :
    (t, (r, x)) ∈ flowDomain (integralField v f) ↔ (t, x) ∈ flowDomain v := by
  rw [mem_flowDomain, mem_flowDomain]
  constructor
  · exact fun ht ↦ mdifferentiable_snd.maximalIntegralCurveInterval_subset
      (X := integralField v f) (Y := v) (fun _ ↦ by rw [mfderiv_snd]; rfl) (r, x) ht
  intro ht
  obtain ⟨γ, a, b, hγ, hγ0, h0, ht', -⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  exact (hγ.integralField ordConnected_Ioo h0 (hf.comp_continuousOn hγ.continuousOn) r
    ).subset_maximalIntegralCurveInterval h0 (by simp [hγ0]) ht'

variable [T2Space M] [IsManifold I 1 M]

/-- The augmented flow exists whenever the base flow exists and the observable is continuous
along the base trajectory on a neighbourhood of the segment between `0` and `t`. -/
theorem mem_flowDomain_integralField
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {t : ℝ} {x : M} {U : Set ℝ}
    (hf : ContinuousOn (fun s ↦ f (flowOf v s x)) U) (hU : U ∈ 𝓝ˢ (uIcc 0 t))
    (ht : (t, x) ∈ flowDomain v) {r : F} :
    (t, (r, x)) ∈ flowDomain (integralField v f) := by
  have h := (isOpen_setOf_mem_flowDomain_left v x).mem_nhdsSet.mpr
    (uIcc_subset_setOf_mem_flowDomain ht)
  obtain ⟨W, ho, hseg, hw⟩ := mem_nhdsSet_iff_exists.mp (Filter.inter_mem h hU)
  obtain ⟨l, u, hsub, hl⟩ := ho.exists_Ioo_subset_of_uIcc_subset hseg
  have hγ := (isMIntegralCurveOn_flowOf hv x).mono (hl.trans (hw.trans inter_subset_left))
  have hlift := hγ.integralField (f := f) ordConnected_Ioo (hsub left_mem_uIcc)
    (hf.mono (hl.trans (hw.trans inter_subset_right))) r
  exact mem_flowDomain.mpr (hlift.subset_maximalIntegralCurveInterval
    (hsub left_mem_uIcc) (by simp) (hsub right_mem_uIcc))

/-- **The flow of the field `(f, v)`.** Along an existing augmented trajectory, interval
integrability of `f` along the base trajectory suffices to recover the first coordinate by
integration. No continuity of `f` is required. -/
theorem flowOf_integralField
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {t : ℝ} {x : M} {r : F}
    (hdom : (t, (r, x)) ∈ flowDomain (integralField v f))
    (hf : IntervalIntegrable (fun s ↦ f (flowOf v s x)) volume 0 t) :
    flowOf (integralField v f) t (r, x) = (r + flowIntegral v f t x, flowOf v t x) := by
  obtain ⟨γ, a, b, hγ, hγ0, h0, ht', heq⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq (mem_flowDomain.mp hdom)
  -- Base uniqueness identifies the second coordinate without regularity of the augmented field.
  obtain ⟨hbase, hfst⟩ := isMIntegralCurveOn_integralField_iff.mp hγ
  have hproj := hbase.eqOn_maximalIntegralCurve hv h0 (congrArg Prod.snd hγ0)
  rw [flowOf_apply, heq, flowOf_apply]
  refine Prod.ext ?_ (hproj ht').symm
  have hderiv (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (Prod.fst ∘ γ) (f (flowOf v s x)) s := by
    have hs' := ordConnected_Ioo.uIcc_subset h0 ht' hs
    rw [flowOf_apply, hproj hs']
    exact (hfst s hs').hasDerivAt (isOpen_Ioo.mem_nhds hs')
  rw [flowIntegral_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf,
    comp_apply, comp_apply, hγ0, add_sub_cancel]

/-- For an observable continuous along the base trajectory near the integration segment, the
augmented flow formula holds throughout the corresponding base domain. -/
theorem flowOf_integralField_of_continuousOn
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {t : ℝ} {x : M} {U : Set ℝ}
    (hf : ContinuousOn (fun s ↦ f (flowOf v s x)) U) (hU : U ∈ 𝓝ˢ (uIcc 0 t))
    (ht : (t, x) ∈ flowDomain v) (r : F) :
    flowOf (integralField v f) t (r, x) = (r + flowIntegral v f t x, flowOf v t x) :=
  flowOf_integralField hv (mem_flowDomain_integralField hv hf hU ht)
    (hf.mono (subset_of_mem_nhdsSet hU)).intervalIntegrable

variable [CompleteSpace E] [BoundarylessManifold I M]

/-- **The trajectory integral is jointly regular.** For a `C^n` vector field `v` and a `C^n`
function `f`, `1 ≤ n`, the trajectory integral `(t, x) ↦ ∫₀ᵗ f(φₛ x) ds` is `C^n` on the domain
of the flow of `v`. -/
theorem contMDiffOn_flowIntegral {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hv : CMDiff n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hf : ContMDiff I 𝓘(ℝ, F) n f) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) n (fun p : ℝ × M ↦ flowIntegral v f p.1 p.2)
      (flowDomain v) := by
  have hv₁ : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) := hv.of_le (by exact_mod_cast hn)
  intro p hp
  -- Near `p`, the trajectory integral is the first component of the flow of `(f, v)` from
  -- `(0, x)`, which is `C^n`.
  have hflow : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) n
      (fun q : ℝ × M ↦ (flowOf (integralField v f) q.1 ((0 : F), q.2)).1) p :=
    contMDiffAt_fst.comp p (contMDiffAt_flowOf_comp hn (contMDiff_integralField hv hf)
      contMDiffAt_fst (contMDiffAt_const.prodMk contMDiffAt_snd)
      ((mem_flowDomain_integralField_iff hf.continuous).mpr hp))
  refine (hflow.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(isOpen_flowDomain hv₁).mem_nhds hp] with q hq
  rw [flowOf_integralField_of_continuousOn hv₁
    (hf.continuous.comp_continuousOn (isMIntegralCurveOn_flowOf hv₁ q.2).continuousOn)
    ((isOpen_setOf_mem_flowDomain_left _ _).mem_nhdsSet.mpr
      (uIcc_subset_setOf_mem_flowDomain hq)) hq 0, zero_add]

/-! ### The transport equation -/

/-- **The transport equation along a flow-out.** Let `v` be a `C^n` vector field and `f` a `C^n`
function, `1 ≤ n`, let `ι : S → M` be a map, and let `e` be a `C^n` partial diffeomorphism
from `ℝ × S` to `M` that agrees on its source with the flow-out `(t, s) ↦ φₜ(ι s)`. Then there is
a function `h`, `C^n` on the target of `e`, with `h(φₜ(ι s)) = ∫₀ᵗ f(φᵤ(ι s)) du` for `(t, s)` in
the source, so that `h` vanishes at `ι s` when `(0, s)` is in the source, and which solves the
transport equation `dh(v) = f` on the target. -/
theorem exists_mvfderiv_apply_eq_of_flowOut {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hv : CMDiff n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hf : ContMDiff I 𝓘(ℝ, F) n f)
    {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] {ι : S → M}
    (e : PartialDiffeomorph (𝓘(ℝ, ℝ).prod J) I (ℝ × S) M n)
    (he : ∀ p ∈ e.source, (p.1, ι p.2) ∈ flowDomain v ∧ e p = flowOf v p.1 (ι p.2)) :
    ∃ h : M → F, ContMDiffOn I 𝓘(ℝ, F) n h e.target ∧
      (∀ p ∈ e.source, h (e p) = flowIntegral v f p.1 (ι p.2)) ∧
      (∀ s, ((0 : ℝ), s) ∈ e.source → h (ι s) = 0) ∧
      ∀ x ∈ e.target, mvfderiv I h x (v x) = f x := by
  have hv₁ : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) := hv.of_le (by exact_mod_cast hn)
  have hc (x : M) := hf.continuous.comp_continuousOn (isMIntegralCurveOn_flowOf hv₁ x).continuousOn
  set G : ℝ × S → F := fun q ↦ flowIntegral v f q.1 (ι q.2) with hG
  -- The chart recovers the initial point by flowing backwards on its source.
  have hι : ContMDiffOn (𝓘(ℝ).prod J) I n (fun p : ℝ × S ↦ ι p.2) e.source := by
    have hneg : ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ) n (fun p : ℝ × S ↦ -p.1) :=
      contDiff_neg.contMDiff.comp contMDiff_fst
    refine ((contMDiffOn_flowOf hn hv).comp
      (hneg.contMDiffOn.prodMk e.contMDiffOn_toFun) ?_).congr ?_
    · intro p hp
      simpa only [mem_preimage, (he p hp).2] using neg_mem_flowDomain_flowOf (he p hp).1
    · exact fun p hp ↦ by simp only [comp_apply, (he p hp).2, flowOf_neg_flowOf hv₁ (he p hp).1]
  have hGsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, F) n G e.source :=
    (contMDiffOn_flowIntegral hn hv hf).comp
      (contMDiff_fst.contMDiffOn.prodMk hι) fun q hq ↦ (he q hq).1
  have hGe (p : ℝ × S) (hp : p ∈ e.source) : G (e.toPartialEquiv.symm (e p)) = G p :=
    congrArg G (e.toPartialEquiv.left_inv hp)
  have hsmooth : ContMDiffOn I 𝓘(ℝ, F) n (G ∘ e.toPartialEquiv.symm) e.target :=
    hGsmooth.comp e.contMDiffOn_invFun fun x hx ↦ e.toPartialEquiv.map_target hx
  refine ⟨G ∘ e.toPartialEquiv.symm, hsmooth, hGe, fun s hs ↦ ?_, fun x hx ↦ ?_⟩
  · have h0 : e (0, s) = ι s := by rw [(he _ hs).2, flowOf_zero]
    rw [← h0, comp_apply, hGe _ hs]
    simp only [hG, flowIntegral_zero]
  · -- Write `x = φ_t(ι s)` with `(t, s) = e⁻¹ x`.
    set p := e.toPartialEquiv.symm x
    have hps : p ∈ e.source := e.toPartialEquiv.map_target hx
    have hxp : e p = x := e.toPartialEquiv.right_inv hx
    obtain ⟨hpdom, hpe⟩ := he p hps
    have hx0 := mem_flowDomain_zero (hv₁ x)
    -- Along the trajectory through `x`, `h(φ_σ x) = I(t, ι s) + I(σ, x)` for small `σ`.
    have hev : (fun σ ↦ (G ∘ e.toPartialEquiv.symm) (flowOf v σ x)) =ᶠ[𝓝 0]
        fun σ ↦ flowIntegral v f p.1 (ι p.2) + flowIntegral v f σ x := by
      have h₁ : ∀ᶠ σ in 𝓝 (0 : ℝ), (p.1 + σ, p.2) ∈ e.source :=
        (Continuous.prodMk (continuous_const.add continuous_id) continuous_const).continuousAt
          |>.preimage_mem_nhds (e.open_source.mem_nhds (by simpa using hps))
      filter_upwards [h₁, (isOpen_setOf_mem_flowDomain_left v x).mem_nhds hx0] with σ hσ₁ hσ₂
      change (σ, x) ∈ flowDomain v at hσ₂
      rw [← hxp, hpe] at hσ₂ ⊢
      rw [(flowOf_add hv₁ hpdom hσ₂).2, ← (he _ hσ₁).2, comp_apply, hGe _ hσ₁, hG]
      exact flowIntegral_add hv₁
        ((hc _).mono (uIcc_subset_setOf_mem_flowDomain hpdom)).intervalIntegrable
        ((hc _).mono ((ordConnected_setOf_mem_flowDomain v _).uIcc_subset
          hpdom (flowOf_add hv₁ hpdom hσ₂).1)).intervalIntegrable hpdom hσ₂
    have hmd := (hsmooth.contMDiffAt (e.open_target.mem_nhds hx)).mdifferentiableAt
      (by simpa using (lt_of_lt_of_le zero_lt_one hn).ne')
    have hcomp := hasDerivAt_comp_flowOf hv₁ hx0 (by rwa [flowOf_zero v])
    have h := (hasDerivAt_flowIntegral (hc x) ((isOpen_setOf_mem_flowDomain_left v x).mem_nhds hx0)
      (uIcc_subset_setOf_mem_flowDomain hx0)).const_add (G p)
    rw [flowOf_zero] at hcomp h
    exact hcomp.unique (h.congr_of_eventuallyEq hev)

end TauCeti
