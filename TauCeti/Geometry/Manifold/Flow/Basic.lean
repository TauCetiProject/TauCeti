/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Manifold.IntegralCurve.Flow
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Dynamics.Flow.PeriodBound
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone

/-!
# The maximal flow of a vector field

This file presents Tau Ceti's maximal integral curves as a partial flow whose arguments are ordered
as time followed by initial point.  The domain and value are adapters for
`maximalIntegralCurveFlowDomain` and `maximalIntegralCurve`, not independent constructions.  The
domain-aware group law records both the value equation and the condition that the composite time
remains in the interval of existence.

On a Hausdorff `C¹` manifold with or without boundary, a prescribed global integral curve agrees
with the maximal flow through its initial point if the field is `C¹` at each point of that curve
(`IsMIntegralCurve.flowOf_eq`). The group law assumes a globally `C¹` field.

On a boundaryless Hausdorff manifold with complete model space, a globally `C¹` field has open
flow domain. For `n ≥ 1`, a `C^n` field on a `C^n` manifold has a jointly `C^n` flow on that
domain. Thus flowing a `C^n` family of points for a `C^n` family of times in the domain gives a
`C^n` family. At time zero, the derivative of the flow is the field in the time direction and
the identity in the space directions, so flowing for a
time `τ` vanishing at `x` has derivative `w ↦ w + dτ_x(w) • v x` at `x`.  Along a trajectory, a
function changes at the rate of its derivative in the direction of the vector field.  The escape
theorem says that a maximal trajectory approaching a finite right endpoint eventually leaves every
compact set.

## Main declarations

* `TauCeti.flowDomain`: the domain of the maximal flow, in `(time, point)` order.
* `TauCeti.flowOf`: the maximal flow, total with junk values outside `flowDomain`, recorded by
  `TauCeti.flowOf_of_notMem`.
* `TauCeti.mem_flowDomain_of_eq_zero`: the flow exists at a rest point for all time.
* `TauCeti.mem_flowDomain_smul_iff`: scaling a field by `c` scales time by `c`, with full domain
  at `c = 0`. Endpoint uniqueness suffices for the value law
  (`TauCeti.flowOf_smul_apply_of_unique`). For C¹ fields on Hausdorff C¹ manifolds,
  `ContMDiff.flowOf_smul` gives equality of the time maps, and `ContMDiff.flowOf_neg` is the case
  of the opposite field.
* `TauCeti.flowDomain_zero_field` and `TauCeti.flowOf_zero_field`: the zero field has full flow
  domain, and its flow fixes every point of a C¹ manifold.
* `TauCeti.ordConnected_setOf_mem_flowDomain`: the times of the flow through a point form an
  interval, and `TauCeti.isLUB_setOf_mem_flowDomain_of_notMem` identifies a finite right endpoint.
* `TauCeti.flowOf_mem_connectedComponent`: the flow keeps every point in its connected component.
* `MDifferentiable.apply_flowOf_of_mfderiv_apply_eq_zero`: the flow preserves every differentiable
  first integral, including for incomplete fields.
* `TauCeti.isMIntegralCurveAt_flowOf`: a trajectory is an integral curve near every time in its
  domain.
* `TauCeti.mfderiv_flowOf_trajectory_apply`, `TauCeti.mfderiv_flowOf_trajectory_zero_apply`: the
  derivative of a trajectory is the field.
* `TauCeti.hasDerivAt_comp_flowOf`: the time derivative of a function along a trajectory.
* `TauCeti.lt_apply_flowOf_of_le_apply`, `TauCeti.apply_flowOf_lt_of_apply_le`: a trajectory
  crosses a level transverse to the field only in the direction of the field.
* `TauCeti.flowOf_add` and `TauCeti.mem_flowDomain_flowOf_iff`: for a globally `C¹` field, the
  domain-aware group law and the times of the flow through a point of a trajectory.
* `TauCeti.mem_flowDomain_flowOf_and_flowOf_eq_add`: splitting a trajectory at an intermediate
  time. More generally, one can restart at any time in the flow domain.
* `TauCeti.neg_mem_flowDomain_flowOf`: the reverse time belongs to the domain at the endpoint,
  even without uniqueness. For a `C¹` field on a Hausdorff `C¹` manifold,
  `TauCeti.flowOf_neg_flowOf` gives the inverse law.
* `TauCeti.mem_flowDomain_of_flowOf_eq_of_ne_zero`: a trajectory with a nonzero return time is
  defined for all real time, and (`TauCeti.periodic_flowOf_of_flowOf_eq`) is periodic with that
  period, so (`TauCeti.mapsTo_flowOf_univ`) a closed orbit that stays in a set up to a positive
  return time stays in it at all times.
* `TauCeti.exists_natCast_mul_eq_of_flowOf_eq`: the positive return times of a point of least
  period `T₀` are the positive multiples of `T₀`.
* `TauCeti.flowOf_ne_flowOf_of_lt`: a trajectory that does not return to its base point on
  `(0, T₀)` has no self-intersections on `(0, T₀]`.
* `TauCeti.isOpen_flowDomain`: a `C¹` field on a boundaryless Banach manifold has open flow domain.
* `TauCeti.contMDiffOn_flowOf`: in this setting, joint `C^n` regularity on the domain for a `C^n`
  field and atlas, `n ≥ 1`.
* `TauCeti.contMDiffAt_flowOf_comp`: flowing `C^n` families of points for `C^n` families of times.
* `TauCeti.mdifferentiableAt_flowOf_prod`, `TauCeti.mdifferentiableAt_flowOf_apply`: joint
  differentiability of the maximal flow and differentiability of its time-`t` maps.
* `TauCeti.isOpen_setOf_mem_flowDomain`: the parameters of a continuous family of times and
  points at which the flow is defined form an open set, and
  `TauCeti.isOpen_setOf_mem_flowDomain_and_flowOf_mem` the times and points whose trajectory is
  defined and in a given open set.
* `ContMDiff.eventually_mem_nhds_flowOf`: a neighbourhood of a point is a neighbourhood of its
  images under the flow for all small times.
* `TauCeti.exists_nullhomotopic_flowOf_comp`: flowing a nullhomotopic map, for times at which the
  flow stays in a set `W`, gives a map nullhomotopic in `W`.
* `TauCeti.mfderiv_flowOf_zero_apply`: the derivative of the flow at time zero.
* `TauCeti.mfderiv_flowOf_zero_apply_eq_self`, `TauCeti.mfderiv_flowOf_zero_eq_one`: the spatial
  derivative of the time-zero flow map is the identity.
* `TauCeti.hasMFDerivAt_flowOf_comp_of_eq_zero`: the derivative of flowing for a time that
  vanishes at the base point.
* `TauCeti.mfderiv_flowOf_comp_apply`: the differential of `(t, s) ↦ φₜ(f s)`.
* `TauCeti.mfderiv_flowOf_comp_prodMk_apply`: the differential of `y ↦ φ_{τ y}(f y)`.
* `IsMIntegralCurveAt.mvfderiv_apply_eq_of_comp_flowOf_eventuallyEq`: scaling by
  `e^(a s)` along a local integral curve of the flow gives derivative `a F`, and
  `TauCeti.mvfderiv_apply_eq_one_of_eventually_apply_flowOf_eq_add`: a function that the flow
  translates at unit speed has derivative `1` along the field, so
  (`TauCeti.isRegularValue_of_apply_flowOf_eq_add`) the values it is translated through are
  regular.
* `TauCeti.mem_flowDomain_and_apply_flowOf_eq_add`: a flow that sweeps the levels of a function
  out of a map translates the function, and
  `TauCeti.range_mfderiv_eq_ker_and_mvfderiv_apply_eq_one`: the tangent images of the map it
  sweeps them out of are then the kernels of the differential of the function, and the field is
  transverse to them.
* `TauCeti.mfderiv_flowOf_apply_self`: the differential of the time-`t` map carries the field to
  itself.
* `TauCeti.mfderiv_flowOf_apply_self_of_flowOf_eq`: at a return the derivative of the flow
  fixes the field vector.
* `TauCeti.flowOf_comp_eventuallyEq`: composition of the germs of two local flow maps.
* `TauCeti.mfderiv_flowOf_add_apply`: the differential of the composition of two local flow maps.
* `TauCeti.mfderiv_flowOf_neg_mfderiv_flowOf_apply`,
  `TauCeti.mfderiv_flowOf_mfderiv_flowOf_neg_apply`: the differential of the time-`(-t)` map at
  `φₜ x` is a two-sided inverse of the differential of the time-`t` map at `x`, so the latter is
  bijective (`TauCeti.bijective_mfderiv_flowOf`), even for incomplete fields, and indeed an
  invertible continuous linear map (`TauCeti.isInvertible_mfderiv_flowOf`).
* `TauCeti.exists_pos_period_le_nhds_flowOf`: positive return times near a point where the field
  is nonzero are bounded away from zero.
* `TauCeti.exists_mem_Ioc_flowOf_eq_and_forall_mem_Ioo_flowOf_ne`: a point of nonzero velocity
  that returns to itself at a positive time has a least positive return time.
* `TauCeti.eventually_flowOf_notMem`: escape from compact sets at a finite right endpoint.
* `TauCeti.mem_flowDomain_of_isCompact_of_mapsTo`: a trajectory that stays in a compact set on
  `[0, t)` is defined at time `t`, and `TauCeti.mem_flowDomain_of_mapsTo` the same on `[0, t]`.
* `IsMIntegralCurveOn.mem_flowDomain_and_flowOf_eq`: on a Hausdorff boundaryless manifold with
  complete model space, an integral curve of a `C¹` field on a closed time segment is a trajectory
  of the maximal flow, which is therefore defined at its endpoint.
* `TauCeti.isClosed_setOf_mapsTo`: the pairs `(t, x)` whose trajectory stays in a compact set on
  `[0, t]`, `t ≥ 0`, form a closed set, and `TauCeti.isClosed_setOf_mapsTo_flowOf_eq` so do those
  among them with `φₜ x = x` and velocity at `x` in a closed set. The pairs `(0, x)` are included.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 9.
-/

public section

noncomputable section

open Function Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Adapter definitions and unconditional properties -/

/-- The domain of the maximal flow in `(time, point)` order.  This is
`maximalIntegralCurveFlowDomain` transported by `Prod.swap`. -/
def flowDomain (v : (x : M) → TangentSpace I x) : Set (ℝ × M) :=
  Prod.swap ⁻¹' maximalIntegralCurveFlowDomain v

/-- The maximal flow of a vector field, total with the same junk values as
`maximalIntegralCurve`. -/
def flowOf (v : (x : M) → TangentSpace I x) (t : ℝ) (x : M) : M :=
  maximalIntegralCurve v x t

/-- The maximal-flow adapter evaluates to the existing maximal integral curve. -/
@[simp]
theorem flowOf_apply (v : (x : M) → TangentSpace I x) (t : ℝ) (x : M) :
    flowOf v t x = maximalIntegralCurve v x t :=
  (rfl)

/-- Membership in the maximal-flow domain is membership in the maximal interval through the
initial point. -/
@[simp]
theorem mem_flowDomain {v : (x : M) → TangentSpace I x} {t : ℝ} {x : M} :
    (t, x) ∈ flowDomain v ↔ t ∈ maximalIntegralCurveInterval v x := by
  simp only [flowDomain, mem_preimage, Prod.swap_prod_mk,
    mem_maximalIntegralCurveFlowDomain]

/-- Time zero belongs to the maximal-flow domain of `x` as soon as some time does. -/
theorem mem_flowDomain_zero_of_mem {v : (x : M) → TangentSpace I x} {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain v) : ((0 : ℝ), x) ∈ flowDomain v :=
  mem_flowDomain.mpr (zero_mem_maximalIntegralCurveInterval_of_mem (mem_flowDomain.mp ht))

/-- The maximal flow fixes every point at time zero. -/
theorem flowOf_zero (v : (x : M) → TangentSpace I x) (x : M) : flowOf v 0 x = x := by
  rw [flowOf_apply, maximalIntegralCurve_zero]

/-- Outside the maximal-flow domain, the maximal flow takes the junk value `x`. -/
theorem flowOf_of_notMem {v : (x : M) → TangentSpace I x} {t : ℝ} {x : M}
    (ht : (t, x) ∉ flowDomain v) : flowOf v t x = x := by
  rw [flowOf_apply, maximalIntegralCurve_eq_of_not_mem (mem_flowDomain.not.mp ht)]

/-- **The flow is defined at a rest point for all time.** -/
theorem mem_flowDomain_of_eq_zero {v : (x : M) → TangentSpace I x} {p : M}
    (hp : v p = 0) (t : ℝ) : (t, p) ∈ flowDomain v :=
  mem_flowDomain.2 ((isMIntegralCurve_const hp).maximalIntegralCurveInterval_eq_univ rfl ▸
    mem_univ t)

/-- The zero field has full flow domain. -/
@[simp] theorem flowDomain_zero_field :
    flowDomain (0 : (y : M) → TangentSpace I y) = univ :=
  eq_univ_of_forall fun (t, x) ↦ mem_flowDomain_of_eq_zero (Pi.zero_apply x) t

-- Rescale the witness chosen at the requested time. The intermediate flow values need
-- not come from the same solution. Taking a preimage works for either sign of c.
private theorem mem_flowDomain_smul_and_exists_isMIntegralCurveOn
    {v : (x : M) → TangentSpace I x} {c t : ℝ} {x : M}
    (ht : c = 0 ∨ (t * c, x) ∈ flowDomain v) :
    (t, x) ∈ flowDomain (c • v) ∧ ∃ γ : ℝ → M,
      IsMIntegralCurveOn γ (c • v) (uIcc 0 t) ∧ γ 0 = x ∧ γ t = flowOf v (t * c) x := by
  rcases ht with rfl | ht
  · rw [zero_smul, mul_zero, flowOf_zero]
    have hx : (0 : (y : M) → TangentSpace I y) x = 0 := Pi.zero_apply x
    exact ⟨mem_flowDomain_of_eq_zero hx t, _, (isMIntegralCurve_const hx).isMIntegralCurveOn _,
      rfl, rfl⟩
  obtain ⟨γ, a, b, hγ, hx, h0, htc, heq⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq (mem_flowDomain.mp ht)
  have hset : {r | r * c ∈ Ioo a b} = (· * c) ⁻¹' Ioo a b :=
    Set.ext fun _ ↦ by rw [mem_ofPred_eq, mem_preimage]
  -- Mathlib's `IsMIntegralCurveOn.comp_mul` gives the rescaled integral curve.
  have hδ := hγ.comp_mul c
  rw [hset] at hδ
  have hopen : IsOpen ((· * c) ⁻¹' Ioo a b) := isOpen_Ioo.preimage (by fun_prop)
  have h : uIcc 0 t ⊆ (· * c) ⁻¹' Ioo a b := by
    rw [← image_subset_iff, image_mul_const_uIcc, zero_mul]
    exact ordConnected_Ioo.uIcc_subset h0 htc
  refine ⟨?_, _, hδ.mono h, by simp [hx], ?_⟩
  · rw [← hopen.interior_eq] at h
    simpa only [mem_flowDomain, comp_apply, zero_mul, hx, sub_zero] using
      hδ.sub_mem_maximalIntegralCurveInterval h
  · simpa only [comp_apply, flowOf_apply] using heq.symm

/-- Scaling a vector field rescales its time domain. For `c ≠ 0`, the flow of `c • v` is defined
at time `t` exactly when the flow of `v` is defined at time `t * c`. The zero multiple always has
full domain, even if the original field admits no solution through the given point. This rests on
Mathlib's `IsMIntegralCurveOn.comp_mul`. -/
@[simp high] theorem mem_flowDomain_smul_iff {v : (x : M) → TangentSpace I x} {c t : ℝ} {x : M} :
    (t, x) ∈ flowDomain (c • v) ↔ c = 0 ∨ (t * c, x) ∈ flowDomain v := by
  refine ⟨fun ht ↦ or_iff_not_imp_left.mpr fun hc ↦ ?_, fun ht ↦
    (mem_flowDomain_smul_and_exists_isMIntegralCurveOn ht).1⟩
  have h : (t * c * c⁻¹, x) ∈ flowDomain (c • v) := by rwa [mul_inv_cancel_right₀ hc]
  simpa only [inv_smul_smul₀ hc] using
    (mem_flowDomain_smul_and_exists_isMIntegralCurveOn (Or.inr h)).1

/-- Negating the field reverses its time domain. -/
@[simp high] theorem mem_flowDomain_neg_iff {v : (x : M) → TangentSpace I x} {t : ℝ} {x : M} :
    (t, x) ∈ flowDomain (-v) ↔ (-t, x) ∈ flowDomain v := by
  simpa only [neg_one_smul, mul_neg_one, or_iff_right (by norm_num : (-1 : ℝ) ≠ 0)] using
    (mem_flowDomain_smul_iff (v := v) (c := -1) (t := t) (x := x))

/-- Scaling the field scales time in its flow if solutions of the scaled equation from
`x` agree at time `t`. Outside the domain the two sides both return the initial point. -/
theorem flowOf_smul_apply_of_unique {v : (x : M) → TangentSpace I x} {c t : ℝ} {x : M}
    (huniq : (t, x) ∈ flowDomain (c • v) → ∀ γ δ : ℝ → M,
      IsMIntegralCurveOn γ (c • v) (uIcc 0 t) → γ 0 = x →
      IsMIntegralCurveOn δ (c • v) (uIcc 0 t) → δ 0 = x → γ t = δ t) :
    flowOf (c • v) t x = flowOf v (t * c) x := by
  by_cases ht : (t, x) ∈ flowDomain (c • v)
  · obtain ⟨γ, a, b, hγ, hx, h0, ht', heq⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq (mem_flowDomain.mp ht)
    rw [flowOf_apply, heq]
    obtain ⟨δ, hδ, hy, hval⟩ :=
      (mem_flowDomain_smul_and_exists_isMIntegralCurveOn (mem_flowDomain_smul_iff.mp ht)).2
    exact (huniq ht γ δ (hγ.mono (ordConnected_Ioo.uIcc_subset h0 ht')) hx hδ hy).trans hval
  rw [flowOf_of_notMem ht, flowOf_of_notMem (fun h ↦ ht (mem_flowDomain_smul_iff.mpr (.inr h)))]

/-- Each value of the totalized trajectory is attained at a time in the flow domain,
provided the trajectory is defined at some time. -/
theorem exists_mem_flowDomain_of_flowOf_eq {v : (x : M) → TangentSpace I x} {T₀ T : ℝ} {p q : M}
    (hP : (T₀, p) ∈ flowDomain v)
    (hq : flowOf v T p = q) : ∃ t, (t, p) ∈ flowDomain v ∧ flowOf v t p = q := by
  by_cases hT : (T, p) ∈ flowDomain v
  · exact ⟨T, hT, hq⟩
  rw [flowOf_of_notMem hT] at hq
  exact ⟨0, mem_flowDomain_zero_of_mem hP, (flowOf_zero v p).trans hq⟩

/-- The differential of the time-`0` local flow map `flowOf v 0` acts as the identity on every
tangent vector. -/
theorem mfderiv_flowOf_zero_apply_eq_self (v : (x : M) → TangentSpace I x) (x : M)
    (w : TangentSpace I x) :
    -- The tangent spaces at `flowOf v 0 x` and `x` are both the model space `E`.
    @Eq E (mfderiv I I (flowOf v 0) x w) w := by
  have h0 : flowOf v 0 = id := funext (flowOf_zero v)
  rw [h0, mfderiv_id]
  exact ContinuousLinearMap.id_apply w

/-- The differential of the time-`0` local flow map `flowOf v 0` at `x`, read as an endomorphism of
the model space, is the identity. -/
theorem mfderiv_flowOf_zero_eq_one (v : (x : M) → TangentSpace I x) (x : M) :
    -- The tangent spaces at `flowOf v 0 x` and `x` are both the model space `E`.
    (mfderiv I I (flowOf v 0) x : E →L[ℝ] E) = (1 : E →L[ℝ] E) :=
  ContinuousLinearMap.ext (mfderiv_flowOf_zero_apply_eq_self v x)

/-- The times at which the flow through `x` is defined form an interval. -/
theorem ordConnected_setOf_mem_flowDomain (v : (x : M) → TangentSpace I x) (x : M) :
    {t | (t, x) ∈ flowDomain v}.OrdConnected := by
  simpa only [mem_flowDomain, ofPred_mem_eq] using
    (ordConnected_maximalIntegralCurveInterval (v := v) (x := x))

/-- The times between `0` and a time at which the flow through `x` is defined are times at which
it is defined. -/
theorem uIcc_subset_setOf_mem_flowDomain {v : (x : M) → TangentSpace I x} {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain v) : uIcc 0 t ⊆ {s | (s, x) ∈ flowDomain v} :=
  (ordConnected_setOf_mem_flowDomain v x).uIcc_subset (mem_flowDomain_zero_of_mem ht) ht

/-- If the flow through `x` is defined at time `t`, it is defined at time `-t` through the
selected endpoint. Restarting a solution that realizes this endpoint needs no uniqueness. -/
theorem neg_mem_flowDomain_flowOf {v : (x : M) → TangentSpace I x} {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain v) : (-t, flowOf v t x) ∈ flowDomain v := by
  obtain ⟨γ, a, b, hγ, -, h0, ht', heq⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq (mem_flowDomain.mp ht)
  rw [mem_flowDomain, flowOf_apply, heq, ← zero_sub]
  apply hγ.sub_mem_maximalIntegralCurveInterval
  rw [isOpen_Ioo.interior_eq]
  exact ordConnected_Ioo.uIcc_subset ht' h0

/-- The maximal flow keeps every point in its connected component. At a time of the flow domain,
the point and its image lie on a common integral curve; at any other time the flow takes the junk
value `x`. No hypothesis on `M` or `v` is needed. -/
theorem flowOf_mem_connectedComponent (v : (x : M) → TangentSpace I x) (t : ℝ) (x : M) :
    flowOf v t x ∈ connectedComponent x := by
  by_cases ht : (t, x) ∈ flowDomain v
  · obtain ⟨γ, a, b, hγ, rfl, h0, htab, hγt⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq (mem_flowDomain.1 ht)
    rw [flowOf_apply, hγt]
    exact (isPreconnected_uIcc.image γ (hγ.continuousOn.mono
      (ordConnected_Ioo.uIcc_subset h0 htab))).subset_connectedComponent
      ⟨0, left_mem_uIcc, rfl⟩ ⟨t, right_mem_uIcc, rfl⟩
  · rw [flowOf_of_notMem ht]
    exact mem_connectedComponent

/-- **The maximal flow preserves first integrals.** If the derivative of `g` vanishes on `v`,
then `g` takes the same value at `x` and at `flowOf v t x`. In the flow domain this follows along
an integral curve through `x`. Outside the domain the flow returns `x` by definition. -/
theorem _root_.MDifferentiable.apply_flowOf_of_mfderiv_apply_eq_zero {F H' N : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {g : M → N}
    {v : (x : M) → TangentSpace I x} (hg : MDifferentiable I J g)
    (hvg : ∀ y, mfderiv I J g y (v y) = 0) (t : ℝ) (x : M) :
    g (flowOf v t x) = g x := by
  by_cases ht : (t, x) ∈ flowDomain v
  · obtain ⟨γ, a, b, hγ, rfl, h0, ht', heq⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq (mem_flowDomain.mp ht)
    rw [flowOf_apply, heq]
    exact hγ.apply_eq_of_mfderiv_apply_eq_zero isPreconnected_Ioo
      (fun _ _ ↦ hg _) (fun _ _ ↦ hvg _) h0 ht'
  rw [flowOf_of_notMem ht]

/-- The flow of the zero field on a C¹ manifold fixes every point. No separation hypothesis is
needed: the identity map is a first integral of the zero field. -/
@[simp high] theorem flowOf_zero_field [IsManifold I 1 M] (t : ℝ) (x : M) :
    flowOf (0 : (y : M) → TangentSpace I y) t x = x := by
  simpa only [id_eq] using mdifferentiable_id.apply_flowOf_of_mfderiv_apply_eq_zero
    (fun y ↦ by rw [Pi.zero_apply, map_zero]) t x

/-- If a trajectory is defined on `(0, b)` with `0 < b` but not at `b`, then `b` is the least
upper bound of its flow-domain times. -/
theorem isLUB_setOf_mem_flowDomain_of_notMem {v : (x : M) → TangentSpace I x} {b : ℝ} {x : M}
    (hb₀ : 0 < b) (hIoo : ∀ t ∈ Ioo 0 b, (t, x) ∈ flowDomain v)
    (hb : (b, x) ∉ flowDomain v) :
    IsLUB {t | (t, x) ∈ flowDomain v} b := by
  refine ⟨fun t ht ↦ le_of_not_gt fun hlt ↦ hb ?_, fun c hc ↦ le_of_not_gt fun hlt ↦ ?_⟩
  · exact uIcc_subset_setOf_mem_flowDomain ht (Icc_subset_uIcc ⟨hb₀.le, hlt.le⟩)
  · obtain ⟨t, ht₁, ht₂⟩ := exists_between (max_lt hb₀ hlt)
    exact (hc (hIoo t ⟨(le_max_left 0 c).trans_lt ht₁, ht₂⟩)).not_gt
      ((le_max_right 0 c).trans_lt ht₁)

/-- If the trajectory through `x` is an integral curve near zero and a differentiable
function satisfies `F(φ_s x) = e^(a s) F(x)` there, then `dF(v) = a F` at `x`. -/
theorem _root_.IsMIntegralCurveAt.mvfderiv_apply_eq_of_comp_flowOf_eventuallyEq
    {v : (y : M) → TangentSpace I y} {F : M → ℝ} {x : M} {a : ℝ}
    (hγ : IsMIntegralCurveAt (fun s ↦ flowOf v s x) v 0)
    (hF : MDifferentiableAt I 𝓘(ℝ) F x)
    (heq : (F ∘ fun s ↦ flowOf v s x) =ᶠ[𝓝 0] fun s ↦ Real.exp (a * s) * F x) :
    mvfderiv I F x (v x) = a * F x := by
  have h := hγ.mvfderiv_apply_eq_smul_of_eventuallyEq_exp_smul (g := F) (a := a)
  simp only [flowOf_zero, sub_zero, smul_eq_mul] at h
  exact (congrArg (fun y ↦ mvfderiv I F y (v y)) (flowOf_zero v x)).symm.trans (h hF heq)

/-! ### Trajectories, group law, and periodicity without completeness -/

section FlowLaw

variable [T2Space M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x}

/-- The trajectory `t ↦ flowOf v t x` is an integral curve on its maximal interval of
existence. -/
theorem isMIntegralCurveOn_flowOf
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (x : M) :
    IsMIntegralCurveOn (fun t ↦ flowOf v t x) v {t | (t, x) ∈ flowDomain v} := by
  have hcurve : (fun t ↦ flowOf v t x) = maximalIntegralCurve v x :=
    funext fun t ↦ flowOf_apply v t x
  have hdomain : {t | (t, x) ∈ flowDomain v} = maximalIntegralCurveInterval v x :=
    Set.ext fun _ ↦ mem_flowDomain
  rw [hcurve, hdomain]
  exact isMIntegralCurveOn_maximalIntegralCurve hv

/-- The trajectory `t ↦ flowOf v t x` is an integral curve near every time in its domain. -/
theorem isMIntegralCurveAt_flowOf
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain v) :
    IsMIntegralCurveAt (fun s ↦ flowOf v s x) v t := by
  have hdom : {s | (s, x) ∈ flowDomain v} ∈ 𝓝 t := by
    simpa only [mem_flowDomain, ofPred_mem_eq] using
      isOpen_maximalIntegralCurveInterval.mem_nhds (mem_flowDomain.mp ht)
  exact (isMIntegralCurveOn_flowOf hv x).isMIntegralCurveAt hdom

/-- A global integral curve is the maximal flow through its initial value if the field is C¹ at
each point of the curve. No boundary or completeness hypothesis is needed. -/
theorem _root_.IsMIntegralCurve.flowOf_eq {γ : ℝ → M} (hγ : IsMIntegralCurve γ v)
    (hv : ∀ u, CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) (γ u)) (t : ℝ) :
    flowOf v t (γ 0) = γ t := by
  rw [flowOf_apply]
  exact hγ.maximalIntegralCurve_eq hv t

/-- For a C¹ vector field on a Hausdorff C¹ manifold, multiplying the field by a real scalar
`c` gives the time-`t * c` map at time `t`. This includes zero, negative and undefined times. -/
@[simp high] theorem _root_.ContMDiff.flowOf_smul
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (c t : ℝ) :
    flowOf (c • v) t = flowOf v (t * c) := by
  funext x
  apply flowOf_smul_apply_of_unique
  intro _ γ δ hγ hx hδ hy
  exact hγ.eqOn_of_isPreconnected hδ isPreconnected_uIcc left_mem_uIcc
    (fun _ _ ↦ hv.contMDiffAt.const_smul_section) (hx.trans hy.symm) right_mem_uIcc

/-- For a C¹ vector field on a Hausdorff C¹ manifold, the time-`t` map of the opposite field is
the time-`(-t)` map of the field, also at undefined times. -/
@[simp high] theorem _root_.ContMDiff.flowOf_neg
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (t : ℝ) :
    flowOf (-v) t = flowOf v (-t) := by
  simpa only [neg_one_smul, mul_neg_one] using hv.flowOf_smul (-1) t

/-- The velocity of a maximal-flow trajectory is the vector field at the current point,
whenever the trajectory is in its domain. -/
theorem curveVelocity_flowOf
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain v) :
    Manifold.curveVelocity I (fun s ↦ flowOf v s x) t = v (flowOf v t x) := by
  simpa only [Manifold.curveVelocityWithin_univ] using
    Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
      (isMIntegralCurveAt_flowOf hv ht).hasMFDerivAt.hasMFDerivWithinAt uniqueDiffWithinAt_univ

/-- A maximal-flow trajectory is differentiable at every time in its domain. -/
theorem mdifferentiableAt_flowOf
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain v) :
    MDifferentiableAt 𝓘(ℝ) I (fun s ↦ flowOf v s x) t :=
  (isMIntegralCurveAt_flowOf hv ht).hasMFDerivAt.mdifferentiableAt

/-- **The derivative of a trajectory.** At every time in its domain, the derivative of
`s ↦ flowOf v s x` sends `a` to `a • v (flowOf v t x)`. -/
theorem mfderiv_flowOf_trajectory_apply
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain v) (a : ℝ) :
    mfderiv 𝓘(ℝ) I (fun s ↦ flowOf v s x) t a = a • v (flowOf v t x) := by
  rw [Manifold.mfderiv_apply_eq_smul_curveVelocity, curveVelocity_flowOf hv ht]

/-- **Derivative along a flow line.** The derivative in time of a function `g` along the
trajectory of `v` through `x` is the derivative of `g` in the direction of `v`. -/
theorem hasDerivAt_comp_flowOf
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : M → F} {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain v) (hg : MDifferentiableAt I 𝓘(ℝ, F) g (flowOf v t x)) :
    HasDerivAt (fun s ↦ g (flowOf v s x)) (mvfderiv I g (flowOf v t x) (v (flowOf v t x))) t :=
  Manifold.hasDerivAt_comp_curve hg (isMIntegralCurveAt_flowOf hv hx).hasMFDerivAt

/-- **Trajectories cross a level only upwards.** Let `f` be continuous, differentiable with
`df(v) > 0` at every point of the level `f⁻¹(c)`, and let `v` be `C¹`. If `c ≤ f x`, then
`c < f (φₜ x)` at every positive time `t` at which the trajectory of `x` is defined. -/
theorem lt_apply_flowOf_of_le_apply
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {f : M → ℝ} {c : ℝ}
    (hf : Continuous f)
    (hfc : ∀ y, f y = c → MDifferentiableAt I 𝓘(ℝ) f y ∧ 0 < mvfderiv I f y (v y)) {x : M}
    (hx : c ≤ f x) {t : ℝ} (ht : 0 < t) (htx : (t, x) ∈ flowDomain v) :
    c < f (flowOf v t x) := by
  -- The trajectory is an integral curve on its open interval of existence, which contains
  -- `[0, t]`.
  have hdom : {τ | (τ, x) ∈ flowDomain v} = maximalIntegralCurveInterval v x :=
    ext fun _ ↦ mem_flowDomain
  have hs : IsOpen {τ | (τ, x) ∈ flowDomain v} := hdom ▸ isOpen_maximalIntegralCurveInterval
  have hIcc : Icc 0 t ⊆ {τ | (τ, x) ∈ flowDomain v} := hdom ▸
    ordConnected_maximalIntegralCurveInterval.out
      (mem_flowDomain.1 (mem_flowDomain_zero_of_mem htx)) (mem_flowDomain.1 htx)
  exact (isMIntegralCurveOn_flowOf hv x).lt_apply_of_le_apply hs hIcc
    (hf.comp_continuousOn ((isMIntegralCurveOn_flowOf hv x).continuousOn.mono hIcc))
    (fun τ _ hτ ↦ hfc _ hτ) (by rwa [flowOf_zero v]) ⟨ht, le_rfl⟩

/-- **Trajectories cross a level only downwards when the field decreases the function.** Let `f`
be continuous, differentiable with `df(v) < 0` at every point of the level `f⁻¹(c)`, and let `v`
be `C¹`. If `f x ≤ c`, then `f (φₜ x) < c` at every positive time `t` at which the trajectory of
`x` is defined: the forward flow carries `{f ≤ c}` into `{f < c}`. -/
theorem apply_flowOf_lt_of_apply_le
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {f : M → ℝ} {c : ℝ}
    (hf : Continuous f)
    (hfc : ∀ y, f y = c → MDifferentiableAt I 𝓘(ℝ) f y ∧ mvfderiv I f y (v y) < 0) {x : M}
    (hx : f x ≤ c) {t : ℝ} (ht : 0 < t) (htx : (t, x) ∈ flowDomain v) :
    f (flowOf v t x) < c := by
  have hlt := lt_apply_flowOf_of_le_apply (f := -f) (c := -c) hv hf.neg
    (fun y hy ↦ by
      have hy' : f y = c := by simpa using hy
      refine ⟨(hfc y hy').1.neg, ?_⟩
      rw [mvfderiv_neg, neg_apply]
      exact neg_pos.2 (hfc y hy').2)
    (by simpa using hx) ht htx
  simpa using hlt

/-- The domain-aware group law for the maximal flow.  If time `s` is defined at `x` and time `t`
is defined after flowing for `s`, then time `s + t` is defined at `x` and gives the same value. -/
theorem flowOf_add
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {s t : ℝ} {x : M}
    (hs : (s, x) ∈ flowDomain v) (ht : (t, flowOf v s x) ∈ flowDomain v) :
    (s + t, x) ∈ flowDomain v ∧ flowOf v t (flowOf v s x) = flowOf v (s + t) x := by
  have hs' : s ∈ maximalIntegralCurveInterval v x := mem_flowDomain.mp hs
  have ht' : t ∈ maximalIntegralCurveInterval v (maximalIntegralCurve v x s) := by
    simpa only [flowOf_apply] using mem_flowDomain.mp ht
  have hst : s + t ∈ maximalIntegralCurveInterval v x :=
    (mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff hv hs').mp ht'
  refine ⟨mem_flowDomain.mpr hst, ?_⟩
  simpa only [flowOf_apply] using (maximalIntegralCurve_add hv hs' hst).symm

/-- The times of the flow through a point of a trajectory are those of the trajectory shifted: if
time `s` is defined at `x`, then time `t` is defined at `flowOf v s x` exactly when time `s + t`
is defined at `x`. -/
theorem mem_flowDomain_flowOf_iff
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {s t : ℝ} {x : M}
    (hs : (s, x) ∈ flowDomain v) :
    (t, flowOf v s x) ∈ flowDomain v ↔ (s + t, x) ∈ flowDomain v := by
  rw [mem_flowDomain, flowOf_apply,
    mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff hv (mem_flowDomain.mp hs),
    ← mem_flowDomain]

/-- **Restarting a trajectory.** Suppose the flow from `x` is defined at times `σ` and `T`.
From `flowOf v σ x`, the trajectory is defined for every `s` between `0` and `T - σ`, where
it agrees with the original trajectory at time `σ + s`. The times can have either order. -/
theorem mem_flowDomain_flowOf_and_flowOf_eq_add
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {T σ s : ℝ} {x : M}
    (hT : (T, x) ∈ flowDomain v) (hσdom : (σ, x) ∈ flowDomain v)
    (hs : s ∈ uIcc 0 (T - σ)) :
    (s, flowOf v σ x) ∈ flowDomain v ∧ flowOf v s (flowOf v σ x) = flowOf v (σ + s) x := by
  have hleg : (T - σ, flowOf v σ x) ∈ flowDomain v := by
    rwa [mem_flowDomain_flowOf_iff hv hσdom, add_sub_cancel]
  have hd := uIcc_subset_setOf_mem_flowDomain hleg hs
  exact ⟨hd, (flowOf_add hv hσdom hd).2⟩

/-- **A flow sweeping out the levels of a function translates it.** Let `B` be a set of times and
suppose that the maximal flow `φ` of `v` sweeps the band `f ∈ B` out of a map `ι`: for `t ∈ B`,
`φₜ(ι s)` is defined with `f(φₜ(ι s)) = t`, and every point `x` with `f x ∈ B` is `φ_{f x}(ι s)`
for some `s`. Then whenever `f x` and `f x + t` lie in `B`, `φₜ x` is defined and
`f(φₜ x) = f x + t`. -/
theorem mem_flowDomain_and_apply_flowOf_eq_add
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {S : Type*} {ι : S → M}
    {f : M → ℝ} {B : Set ℝ} (hfι : ∀ s, ∀ t ∈ B, (t, ι s) ∈ flowDomain v ∧ f (flowOf v t (ι s)) = t)
    (hflev : ∀ x, f x ∈ B → ∃ s, flowOf v (f x) (ι s) = x) {x : M} {t : ℝ} (hx : f x ∈ B)
    (hxt : f x + t ∈ B) :
    (t, x) ∈ flowDomain v ∧ f (flowOf v t x) = f x + t := by
  obtain ⟨s, hs⟩ := hflev x hx
  have ha := (hfι s _ hx).1
  have hd : (t, flowOf v (f x) (ι s)) ∈ flowDomain v :=
    (mem_flowDomain_flowOf_iff hv ha).2 (hfι s _ hxt).1
  have hadd := (flowOf_add hv ha hd).2
  rw [hs] at hd hadd
  exact ⟨hd, by rw [hadd, (hfι s _ hxt).2]⟩

/-- Flowing for time `-t` undoes flowing for time `t`. -/
theorem flowOf_neg_flowOf
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain v) : flowOf v (-t) (flowOf v t x) = x :=
  maximalIntegralCurve_maximalIntegralCurve_neg hv (mem_flowDomain.mp ht)

/-- If `x` returns to itself at time `t`, it does so at every natural multiple of `t`. -/
theorem flowOf_natCast_mul_of_flowOf_eq
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain v) (hx : flowOf v t x = x) (k : ℕ) :
    ((k : ℝ) * t, x) ∈ flowDomain v ∧ flowOf v ((k : ℝ) * t) x = x := by
  induction k with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul] using ⟨mem_flowDomain_zero_of_mem ht, flowOf_zero v x⟩
  | succ k ih =>
    obtain ⟨hk, hkx⟩ := ih
    obtain ⟨hmem, heq⟩ := flowOf_add hv hk (t := t) (by rwa [hkx])
    rw [hkx, hx] at heq
    simpa only [Nat.cast_succ, add_one_mul] using ⟨hmem, heq.symm⟩

/-- If `x` returns to itself at a nonzero time `s` in its flow domain, then its trajectory is
defined for all real time. -/
theorem mem_flowDomain_of_flowOf_eq_of_ne_zero
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {s : ℝ} {x : M}
    (hs : (s, x) ∈ flowDomain v) (hx : flowOf v s x = x) (hs0 : s ≠ 0) (t : ℝ) :
    (t, x) ∈ flowDomain v := by
  have hneg_dom : (-s, x) ∈ flowDomain v := hx ▸ neg_mem_flowDomain_flowOf hs
  have hneg_eq : flowOf v (-s) x = x := by
    have h := flowOf_neg_flowOf hv hs
    rwa [hx] at h
  obtain ⟨k, hk⟩ := exists_nat_gt (|t| / |s|)
  have hkt : |t| < (k : ℝ) * |s| := (div_lt_iff₀ (abs_pos.mpr hs0)).mp hk
  have hpos := (flowOf_natCast_mul_of_flowOf_eq hv hs hx k).1
  have hneg := (flowOf_natCast_mul_of_flowOf_eq hv hneg_dom hneg_eq k).1
  refine (ordConnected_setOf_mem_flowDomain v x).uIcc_subset hneg hpos ?_
  rw [mem_uIcc]
  rcases le_or_gt 0 s with hle | hlt
  · rw [abs_of_nonneg hle, abs_lt] at hkt
    exact Or.inl ⟨by linarith, hkt.2.le⟩
  · rw [abs_of_neg hlt, abs_lt] at hkt
    exact Or.inr ⟨by linarith, by linarith⟩

/-- If `x` returns to itself at a time `s` in its flow domain, then so does `flowOf v t x` for
every time `t`. When `s ≠ 0`, the trajectory through `x` is defined for all real time; when
`s = 0` and `(t, x) ∉ flowDomain v`, the junk value is `x`. -/
theorem flowOf_flowOf_of_flowOf_eq
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {s t : ℝ} {x : M}
    (hs : (s, x) ∈ flowDomain v) (hx : flowOf v s x = x) :
    (s, flowOf v t x) ∈ flowDomain v ∧ flowOf v s (flowOf v t x) = flowOf v t x := by
  by_cases ht : (t, x) ∈ flowDomain v
  · obtain ⟨hst, heq⟩ := flowOf_add hv hs (hx.symm ▸ ht)
    have hs' : (s, flowOf v t x) ∈ flowDomain v :=
      (mem_flowDomain_flowOf_iff hv ht).2 (by rwa [add_comm])
    refine ⟨hs', ?_⟩
    rw [(flowOf_add hv ht hs').2, add_comm, ← heq, hx]
  · rcases eq_or_ne s 0 with rfl | hs0
    · rw [flowOf_of_notMem ht]
      exact ⟨hs, flowOf_zero v x⟩
    · exact absurd (mem_flowDomain_of_flowOf_eq_of_ne_zero hv hs hx hs0 t) ht

/-- If `x` returns to itself at a time `s` in its flow domain, its trajectory is `s`-periodic. -/
theorem periodic_flowOf_of_flowOf_eq
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {s : ℝ} {x : M}
    (hs : (s, x) ∈ flowDomain v) (hx : flowOf v s x = x) :
    Periodic (fun t ↦ flowOf v t x) s := fun t ↦ by
  dsimp only
  by_cases ht : (t, x) ∈ flowDomain v
  · obtain ⟨hs', heq⟩ := flowOf_flowOf_of_flowOf_eq (t := t) hv hs hx
    rw [← (flowOf_add hv ht hs').2, heq]
  · rcases eq_or_ne s 0 with rfl | hs0
    · rw [add_zero]
    · exact absurd (mem_flowDomain_of_flowOf_eq_of_ne_zero hv hs hx hs0 t) ht

/-- A closed orbit that stays in a set `K` up to a positive return time stays in `K` at all
times. -/
theorem mapsTo_flowOf_univ
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {K : Set M} {t : ℝ} {x : M}
    (ht : 0 < t) (hD : (t, x) ∈ flowDomain v) (hper : flowOf v t x = x)
    (hmaps : MapsTo (fun s ↦ flowOf v s x) (Icc 0 t) K) :
    MapsTo (fun s ↦ flowOf v s x) univ K := fun s _ ↦ by
  obtain ⟨r, hr, hsr⟩ := (periodic_flowOf_of_flowOf_eq hv hD hper).exists_mem_Ico₀ ht s
  simpa only [hsr] using hmaps (Ico_subset_Icc_self hr)

/-- **Return times of a point of least period.** If `x` returns to itself at time `T₀ > 0` and not
at any time in `(0, T₀)`, then its returns to itself at positive times are at the multiples
`k * T₀` with `k ≠ 0`. -/
theorem exists_natCast_mul_eq_of_flowOf_eq
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {T₀ t : ℝ} {x : M}
    (hT₀ : 0 < T₀) (hP : (T₀, x) ∈ flowDomain v) (hx : flowOf v T₀ x = x)
    (hmin : ∀ r ∈ Ioo 0 T₀, flowOf v r x ≠ x) (ht : 0 < t) (htx : flowOf v t x = x) :
    ∃ k : ℕ, k ≠ 0 ∧ t = k * T₀ := by
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico hT₀ t 0
  rw [zero_add, zsmul_eq_mul] at hk
  -- The remainder `t - k * T₀ ∈ [0, T₀)` is a return time of `x`, hence `0`.
  have hr : flowOf v (t - k * T₀) x = x :=
    ((periodic_flowOf_of_flowOf_eq hv hP hx).sub_int_mul_eq k).trans htx
  have hr0 : t - k * T₀ = 0 := by
    by_contra hne
    exact hmin _ ⟨lt_of_le_of_ne hk.1 (Ne.symm hne), hk.2⟩ hr
  have hk0 : 0 < k := by
    by_contra hk0
    have : (k : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hk0
    nlinarith
  refine ⟨k.toNat, by omega, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hk0.le]
  linarith

/-- **A trajectory without early returns has no self-intersections.** If `flowOf v r x ≠ x` for
every `r ∈ (0, T₀)`, then for `0 < s < t ≤ T₀` the points `flowOf v s x` and `flowOf v t x` are
distinct. -/
theorem flowOf_ne_flowOf_of_lt
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {T₀ s t : ℝ} {x : M}
    (hmin : ∀ r ∈ Ioo 0 T₀, flowOf v r x ≠ x) (hs : 0 < s) (hst : s < t) (ht : t ≤ T₀) :
    flowOf v s x ≠ flowOf v t x := by
  intro h
  have hs_mem : s ∈ Ioo 0 T₀ := ⟨hs, hst.trans_le ht⟩
  have hs_dom : (s, x) ∈ flowDomain v := by
    by_contra hdom
    exact hmin s hs_mem (flowOf_of_notMem hdom)
  by_cases ht_dom : (t, x) ∈ flowDomain v
  · -- Flowing back by `-s` turns `flowOf v s x = flowOf v t x` into a return at `t - s ∈ (0, T₀)`.
    have hneg : (-s, flowOf v t x) ∈ flowDomain v := h ▸ neg_mem_flowDomain_flowOf hs_dom
    have hadd := (flowOf_add hv ht_dom hneg).2
    rw [← h, flowOf_neg_flowOf hv hs_dom] at hadd
    exact hmin (t + -s) ⟨by linarith, by linarith⟩ hadd.symm
  · exact hmin s hs_mem (h.trans (flowOf_of_notMem ht_dom))

end FlowLaw

/-! ### Local existence at time zero -/

section LocalExistence

variable [BoundarylessManifold I M] [CompleteSpace E] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x}

/-- Time zero belongs to the maximal-flow domain whenever the vector field is `C¹` at `x`. -/
theorem mem_flowDomain_zero {x : M}
    (hv : CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) x) :
    ((0 : ℝ), x) ∈ flowDomain v :=
  mem_flowDomain.mpr (zero_mem_maximalIntegralCurveInterval hv)

end LocalExistence

/-! ### Openness, regularity, differentials, return times, and escape -/

section CompleteModel

variable [T2Space M] [BoundarylessManifold I M] [CompleteSpace E]

/-- On a boundaryless Banach manifold the maximal flow of a `C¹` field has domain jointly open
in time and initial point. -/
theorem isOpen_flowDomain [IsManifold I 1 M]
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) :
    IsOpen (flowDomain v) := by
  simpa only [flowDomain] using
    (isOpen_maximalIntegralCurveFlowDomain hv).preimage continuous_swap

/-- On a boundaryless `C^n` Banach manifold with `n ≥ 1`, a `C^n` vector field has a jointly
`C^n` maximal flow on its domain. -/
theorem contMDiffOn_flowOf {n : ℕ∞} (hn : 1 ≤ n)
    [IsManifold I 1 M] [IsManifold I n M] {v : (x : M) → TangentSpace I x}
    (hv : CMDiff n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I n (fun p : ℝ × M ↦ flowOf v p.1 p.2)
      (flowDomain v) := by
  have h := (contMDiffOn_maximalIntegralCurve hn hv).comp
    (contMDiff_snd.prodMk contMDiff_fst).contMDiffOn fun _ hp ↦ hp
  have hfun : ((fun p : M × ℝ ↦ maximalIntegralCurve v p.1 p.2) ∘
      fun p : ℝ × M ↦ (p.2, p.1)) =
    fun p : ℝ × M ↦ flowOf v p.1 p.2 :=
    funext fun p ↦ (flowOf_apply v p.1 p.2).symm
  have hdomain : (fun p : ℝ × M ↦ (p.2, p.1)) ⁻¹'
      maximalIntegralCurveFlowDomain v = flowDomain v :=
    Set.ext fun _ ↦ Iff.rfl
  rw [hfun, hdomain] at h
  exact h

/-- On a complete normed model space, flowing a `C^n` family of initial points for a `C^n` family
of times is `C^n`, wherever the flow is defined. -/
theorem contMDiffAt_flowOf_comp {n : ℕ∞} (hn : 1 ≤ n)
    [IsManifold I 1 M] [IsManifold I n M] {v : (x : M) → TangentSpace I x}
    (hv : CMDiff n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {τ : N → ℝ} {f : N → M} {z : N} (hτ : ContMDiffAt J 𝓘(ℝ) n τ z)
    (hf : ContMDiffAt J I n f z) (hz : (τ z, f z) ∈ flowDomain v) :
    ContMDiffAt J I n (fun y ↦ flowOf v (τ y) (f y)) z :=
  ((contMDiffOn_flowOf hn hv).contMDiffAt
    ((isOpen_flowDomain (hv.of_le (by exact_mod_cast hn))).mem_nhds hz)).comp z (hτ.prodMk hf)

section C1

variable [IsManifold I 1 M] {v : (x : M) → TangentSpace I x}

/-- On a complete normed model space, the set of parameters `y` at which the flow of a continuous
family of initial points `f y` for a continuous family of times `τ y` is defined is open. -/
theorem isOpen_setOf_mem_flowDomain
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {N : Type*} [TopologicalSpace N]
    {τ : N → ℝ} {f : N → M} (hτ : Continuous τ) (hf : Continuous f) :
    IsOpen {y | (τ y, f y) ∈ flowDomain v} :=
  (isOpen_flowDomain hv).preimage (hτ.prodMk hf)

/-- On a complete normed model space, the pairs `(t, y)` such that the trajectory through `y` is
defined at time `t` and is then in an open set `U` form an open set. -/
theorem isOpen_setOf_mem_flowDomain_and_flowOf_mem
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {U : Set M} (hU : IsOpen U) :
    IsOpen {q : ℝ × M | q ∈ flowDomain v ∧ flowOf v q.1 q.2 ∈ U} :=
  (contMDiffOn_flowOf le_rfl hv).continuousOn.isOpen_inter_preimage (isOpen_flowDomain hv) hU

/-- A neighbourhood of `p` is a neighbourhood of the points `Φ_t(p)` for all small times `t`. -/
theorem _root_.ContMDiff.eventually_mem_nhds_flowOf
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {p : M} {N : Set M} (hN : N ∈ 𝓝 p) :
    ∀ᶠ t in 𝓝 0, N ∈ 𝓝 (flowOf v t p) := by
  have h : ContinuousAt (fun t ↦ flowOf v t p) 0 :=
    (contMDiffAt_flowOf_comp (n := 1) le_rfl hv contMDiffAt_id contMDiffAt_const
      (mem_flowDomain_zero (hv p))).continuousAt
  exact h.eventually (eventually_mem_nhds_iff.2 (by simpa only [flowOf_zero] using hN))

/-- **Flowing a nullhomotopic map.** On a complete normed model space, let `g : X → W` be
nullhomotopic in `W`, and let the maximal flow of a `C¹` field `v` be defined at time `t` and stay
in `W` at the times `u t`, `u ∈ [0, 1]`, from every point of `g`. Then `x ↦ φₜ(g x)` is
nullhomotopic in `W`: the times `u t` move `g` to it inside `W`. -/
theorem exists_nullhomotopic_flowOf_comp
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {X : Type*} [TopologicalSpace X]
    {W : Set M} {g : C(X, W)} (hg : g.Nullhomotopic) {t : ℝ}
    (hdom : ∀ x, (t, (g x : M)) ∈ flowDomain v)
    (hmem : ∀ x, ∀ u ∈ Icc (0 : ℝ) 1, flowOf v (u * t) (g x) ∈ W) :
    ∃ g' : C(X, W), g'.Nullhomotopic ∧ ∀ x, (g' x : M) = flowOf v t (g x) := by
  have hcont : ContinuousOn (fun p : ℝ × M ↦ flowOf v p.1 p.2) (flowDomain v) :=
    (contMDiffOn_flowOf le_rfl hv).continuousOn
  let H : C(unitInterval × X, W) :=
    { toFun := fun p : unitInterval × X ↦
        ⟨flowOf v ((p.1 : ℝ) * t) (g p.2), hmem p.2 p.1 p.1.property⟩
      continuous_toFun := (hcont.comp_continuous
        (f := fun p : unitInterval × X ↦ ((p.1 : ℝ) * t, (g p.2 : M))) (by fun_prop)
        fun p ↦ uIcc_subset_setOf_mem_flowDomain (hdom p.2)
          ((convex_uIcc 0 t).smul_mem_of_zero_mem left_mem_uIcc right_mem_uIcc
            p.1.property)).subtype_mk _ }
  let g' : C(X, W) := ⟨fun x ↦ H (1, x), by fun_prop⟩
  let hH : ContinuousMap.Homotopy g g' :=
    { toContinuousMap := H
      map_zero_left := fun x ↦ Subtype.ext <| by simp [H]
      map_one_left := fun _ ↦ rfl }
  obtain ⟨y, hy⟩ := hg
  exact ⟨g', ⟨y, (ContinuousMap.Homotopic.symm ⟨hH⟩).trans hy⟩, fun x ↦ by simp [g', H]⟩

/-- On a complete normed model space, the maximal flow `(t, x) ↦ flowOf v t x` is jointly
differentiable at every point of its domain. -/
theorem mdifferentiableAt_flowOf_prod
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {p : ℝ × M}
    (hp : p ∈ flowDomain v) :
    MDifferentiableAt (𝓘(ℝ).prod I) I (fun q : ℝ × M ↦ flowOf v q.1 q.2) p :=
  ((contMDiffOn_flowOf le_rfl hv).contMDiffAt
    ((isOpen_flowDomain hv).mem_nhds hp)).mdifferentiableAt one_ne_zero

/-- On a complete normed model space, the time-`t` map `y ↦ flowOf v t y` is differentiable at
every point `x` with `(t, x) ∈ flowDomain v`. -/
theorem mdifferentiableAt_flowOf_apply
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain v) :
    MDifferentiableAt I I (flowOf v t) x :=
  (mdifferentiableAt_flowOf_prod hv ht).comp x
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)

/-- **The derivative of a trajectory at time zero.** The derivative of `s ↦ flowOf v s x` at
`s = 0` sends `a` to `a • v x`. -/
theorem mfderiv_flowOf_trajectory_zero_apply
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (x : M) (a : ℝ) :
    mfderiv 𝓘(ℝ) I (fun s ↦ flowOf v s x) 0 a = a • v x := by
  rw [mfderiv_flowOf_trajectory_apply hv (mem_flowDomain_zero (hv x))]
  -- The tangent spaces at `flowOf v 0 x` and at `x` are both the model space `E`, so `v` may be
  -- treated as a non-dependent function here.
  exact congrArg (a • v ·) (flowOf_zero v x)

/-- **The derivative of the flow at time zero.** At `(0, x)`, the derivative of
`(t, y) ↦ flowOf v t y` sends the time direction to the field at `x` and is the identity in the
space direction. -/
theorem mfderiv_flowOf_zero_apply
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (x : M) (a : ℝ)
    (w : TangentSpace I x) :
    -- The two sides live in tangent spaces at different points, both equal to `E` by definition,
    -- so the equation is stated in `E`.
    @Eq E (mfderiv (𝓘(ℝ).prod I) I (fun y : ℝ × M ↦ flowOf v y.1 y.2) (0, x) ((a, w) : ℝ × E))
      (a • v x + w) := by
  have hG := mdifferentiableAt_flowOf_prod hv (mem_flowDomain_zero (hv x))
  have h1 : @Eq E (mfderiv 𝓘(ℝ) I (fun t : ℝ ↦ flowOf v t x) 0 a) (a • v x) :=
    mfderiv_flowOf_trajectory_zero_apply hv x a
  have h2 : @Eq E (mfderiv I I (fun z : M ↦ flowOf v 0 z) x w) w :=
    mfderiv_flowOf_zero_apply_eq_self v x w
  -- The splitting of the derivative into its time and space parts is an equation in the tangent
  -- space at `flowOf v 0 x`, which is `E` by definition, so it composes with `h1` and `h2`.
  exact (mfderiv_prod_eq_add_apply hG).trans (congrArg₂ (· + ·) h1 h2)

/-- **Flowing for a time that vanishes at a point.** If `τ x = 0`, the map
`z ↦ flowOf v (τ z) z` has derivative `w ↦ w + dτ_x(w) • v x` at `x`. -/
theorem hasMFDerivAt_flowOf_comp_of_eq_zero
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {x : M} {τ : M → ℝ}
    {dτ : TangentSpace I x →L[ℝ] ℝ} (hτ : HasMFDerivAt I 𝓘(ℝ) τ x dτ) (hτx : τ x = 0) :
    HasMFDerivAt I I (fun z ↦ flowOf v (τ z) z) x
      (ContinuousLinearMap.id ℝ (TangentSpace I x) + dτ.smulRight (v x)) := by
  have hG := mdifferentiableAt_flowOf_prod hv (hτx ▸ mem_flowDomain_zero (hv x))
  refine (hG.hasMFDerivAt.comp (f := fun z ↦ (τ z, id z)) x
    (hτ.prodMk (hasMFDerivAt_id x))).congr_mfderiv ?_
  refine ContinuousLinearMap.ext fun w ↦ ?_
  -- Evaluate the composite with the pairing `z ↦ (τ z, z)` at `w`, as an equation in `E`.
  change @Eq E (mfderiv (𝓘(ℝ).prod I) I (fun y : ℝ × M ↦ flowOf v y.1 y.2) (τ x, x)
    ((dτ w, w) : ℝ × E)) (w + dτ w • v x)
  rw [hτx, mfderiv_flowOf_zero_apply hv, add_comm]

/-- **The differential of a flow out of a map.** On a complete normed model space, at a point
`(t, s)` where `φₜ(f s)` is defined and `f` is differentiable at `s`, the differential of
`(t, s) ↦ φₜ(f s)` sends a tangent vector `(r, w)` to `r v + dφₜ(df w)`. -/
theorem mfderiv_flowOf_comp_apply
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {f : N → M}
    {p : ℝ × N} (hf : MDifferentiableAt J I f p.2) (hp : (p.1, f p.2) ∈ flowDomain v)
    (w : TangentSpace (𝓘(ℝ).prod J) p) :
    mfderiv (𝓘(ℝ).prod J) I (fun q : ℝ × N ↦ flowOf v q.1 (f q.2)) p w =
      w.1 • v (flowOf v p.1 (f p.2)) +
        mfderiv I I (flowOf v p.1) (f p.2) (mfderiv J I f p.2 w.2) := by
  have hcomp : mfderiv J I (flowOf v p.1 ∘ f) p.2 =
      (mfderiv I I (flowOf v p.1) (f p.2)).comp (mfderiv J I f p.2) :=
    mfderiv_comp p.2 (mdifferentiableAt_flowOf_apply hv hp) hf
  have hΦ : MDifferentiableAt (𝓘(ℝ).prod J) I (fun q : ℝ × N ↦ flowOf v q.1 (f q.2)) p :=
    (mdifferentiableAt_flowOf_prod hv hp).comp p
      (mdifferentiableAt_fst.prodMk (hf.comp p mdifferentiableAt_snd))
  refine (mfderiv_prod_eq_add_apply hΦ).trans ?_
  -- The trajectory through `f s` has velocity `v` at time `t`.
  rw [mfderiv_flowOf_trajectory_apply hv hp]
  exact congrArg₂ (· + ·) rfl (DFunLike.congr_fun hcomp w.2)

/-- **The differential of flowing a family of points for a family of times.** On a complete normed
model space, at a point `z` where `φ_{τ z}(f z)` is defined, the differential of
`y ↦ φ_{τ y}(f y)` sends a tangent vector `w` to `dτ(w) v + dφ_{τ z}(df w)`. This is
`TauCeti.mfderiv_flowOf_comp_apply` composed with the differential of `y ↦ (τ y, f y)`. -/
theorem mfderiv_flowOf_comp_prodMk_apply
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {τ : N → ℝ}
    {f : N → M} {z : N} (hτ : MDifferentiableAt J 𝓘(ℝ) τ z) (hf : MDifferentiableAt J I f z)
    (hz : (τ z, f z) ∈ flowDomain v) (w : TangentSpace J z) :
    mfderiv J I (fun y ↦ flowOf v (τ y) (f y)) z w =
      mvfderiv J τ z w • v (flowOf v (τ z) (f z)) +
        mfderiv I I (flowOf v (τ z)) (f z) (mfderiv J I f z w) := by
  have hΦ := mdifferentiableAt_flowOf_prod hv hz
  rw [show (fun y ↦ flowOf v (τ y) (f y)) =
      (fun q : ℝ × M ↦ flowOf v q.1 q.2) ∘ fun y ↦ (τ y, f y) from rfl,
    mfderiv_comp z hΦ (hτ.prodMk hf), ContinuousLinearMap.comp_apply, mfderiv_prodMk hτ hf]
  -- Apply the differential of `(t, x) ↦ φₜ(x)` to the vector `(dτ w, df w)`.
  have h := mfderiv_flowOf_comp_apply (f := id) (p := (τ z, f z)) hv mdifferentiableAt_id hz
    ((mfderiv J 𝓘(ℝ) τ z).prod (mfderiv J I f z) w)
  rw [mfderiv_id, ContinuousLinearMap.id_apply] at h
  exact h

/-- **A function translated by a flow has unit derivative along the field.** If `F` is
differentiable at `x` and `F(φ_s x) = F(x) + s` for `s` near `0`, then `dF(v) = 1` at `x`. -/
theorem mvfderiv_apply_eq_one_of_eventually_apply_flowOf_eq_add
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {F : M → ℝ} {x : M} (hF : MDifferentiableAt I 𝓘(ℝ) F x)
    (heq : ∀ᶠ s in 𝓝 0, F (flowOf v s x) = F x + s) :
    mvfderiv I F x (v x) = 1 := by
  have hcurve := hasDerivAt_comp_flowOf hv (mem_flowDomain_zero (hv x))
    (by rwa [flowOf_zero v])
  rw [flowOf_zero v] at hcurve
  exact ((((hasDerivAt_id' (0 : ℝ)).const_add (F x)).congr_of_eventuallyEq heq).unique
    hcurve).symm

/-- **Values swept by a local flow are regular.** If `f` is differentiable on the band
`a < f < b` and the maximal flow `φ` of `v` translates `f` at unit speed there,
`f (φ_t x) = f x + t` whenever `f x` and `f x + t` lie in `(a, b)`, then every value in `(a, b)`
is a regular value of `f`. No completeness of `v` is needed: only the times near `0`, at which the
flow is defined, enter. -/
theorem isRegularValue_of_apply_flowOf_eq_add
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {f : M → ℝ} {a b : ℝ} (hf : ∀ x, f x ∈ Ioo a b → MDifferentiableAt I 𝓘(ℝ) f x)
    (hfv : ∀ x t, f x ∈ Ioo a b → f x + t ∈ Ioo a b → f (flowOf v t x) = f x + t)
    {c : ℝ} (hc : c ∈ Ioo a b) : IsRegularValue I 𝓘(ℝ) f c := by
  rw [isRegularValue_iff]
  rintro x rfl
  rw [isRegularPoint_iff_mvfderiv_ne_zero]
  intro h0
  have h1 := mvfderiv_apply_eq_one_of_eventually_apply_flowOf_eq_add hv (hf x hc) <| by
    filter_upwards [(isOpen_Ioo.preimage (by fun_prop : Continuous fun s ↦ f x + s)).mem_nhds
      (by simpa using hc)] with s hs
    exact hfv x s hc hs
  rw [h0] at h1
  exact zero_ne_one h1

/-- **A hypersurface swept out by a flow is cut out by `df` and transverse to the flow.**
Suppose that for some `ε > 0` the maximal flow `φ` of `v` sweeps the band `|f| < ε` of a function
`f`, differentiable on that band, out of a map `ι : S → M` with injective differentials, from a
manifold of one dimension less: for `|t| < ε`, `φₜ(ι s)` is defined with `f(φₜ(ι s)) = t`, and
every point `x` with `|f x| < ε` is `φ_{f x}(ι s)` for some `s`. Then the tangent images of `ι`
are the kernels of `df`, and `v` is transverse to them: `df(v) = 1` along `ι`. -/
theorem range_mfderiv_eq_ker_and_mvfderiv_apply_eq_one [FiniteDimensional ℝ E]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {E' H' S : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace S] [ChartedSpace H' S] {ι : S → M}
    (hιs : ∀ s, Injective (mfderiv J I ι s)) (hdim : Module.finrank ℝ E' + 1 = Module.finrank ℝ E)
    {f : M → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hfι : ∀ s, ∀ t ∈ Ioo (-ε) ε, (t, ι s) ∈ flowDomain v ∧ f (flowOf v t (ι s)) = t)
    (hflev : ∀ x, f x ∈ Ioo (-ε) ε → ∃ s, flowOf v (f x) (ι s) = x)
    (hf : ∀ x, f x ∈ Ioo (-ε) ε → MDifferentiableAt I 𝓘(ℝ) f x) (s : S) :
    (mfderiv J I ι s).range = (mvfderiv I f (ι s)).ker ∧ mvfderiv I f (ι s) (v (ι s)) = 1 := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.2 hε, hε⟩
  have hfι0 (s : S) : f (ι s) = 0 := by simpa [flowOf_zero] using (hfι s 0 h0).2
  have hreg : IsRegularValue I 𝓘(ℝ) f 0 :=
    isRegularValue_of_apply_flowOf_eq_add hv (a := -ε) (b := ε)
      hf (fun x t hx hxt ↦ (mem_flowDomain_and_apply_flowOf_eq_add hv hfι hflev hx hxt).2) h0
  refine ⟨?_, mvfderiv_apply_eq_one_of_eventually_apply_flowOf_eq_add hv
    (hf _ (hfι0 s ▸ h0)) ?_⟩
  · rw [ker_mvfderiv]
    exact (hreg.isRegularPoint (hfι0 s)).range_mfderiv_eq_ker_mfderiv
      (Eventually.of_forall hfι0) (hιs s) (by simpa using hdim)
  · filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hε) hε] with t ht
    rw [hfι0, zero_add]
    exact (hfι s t ht).2

/-- **The flow preserves its generating field.** If time `t` is defined at `x`, the derivative of
the time-`t` map of the flow carries `v x` to `v (flowOf v t x)`. -/
theorem mfderiv_flowOf_apply_self
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain v) :
    mfderiv I I (flowOf v t) x (v x) = v (flowOf v t x) := by
  -- The velocity at time `0` of the trajectory through `y` is `v y`.
  have hvel : ∀ y, mfderiv 𝓘(ℝ) I (fun s ↦ flowOf v s y) 0 (1 : ℝ) = v y := fun y ↦
    (mfderiv_flowOf_trajectory_zero_apply hv y 1).trans (one_smul ℝ (v y))
  have hcurve : ContinuousAt (fun s ↦ flowOf v s x) 0 :=
    (mdifferentiableAt_flowOf hv (mem_flowDomain_zero (hv x))).continuousAt
  -- Near `s = 0`, flowing for time `s` and then `t` is flowing for time `t` and then `s`.
  have hcomm : (flowOf v t ∘ fun s ↦ flowOf v s x) =ᶠ[𝓝 0]
      fun s ↦ flowOf v s (flowOf v t x) := by
    have h₁ : ∀ᶠ s in 𝓝 (0 : ℝ), (s, x) ∈ flowDomain v :=
      (isOpen_setOf_mem_flowDomain hv continuous_id continuous_const).mem_nhds
        (mem_flowDomain_zero (hv x))
    have h₂ : ∀ᶠ s in 𝓝 (0 : ℝ), (t, flowOf v s x) ∈ flowDomain v :=
      (continuousAt_const.prodMk hcurve).preimage_mem_nhds
        ((isOpen_flowDomain hv).mem_nhds (by simpa only [flowOf_zero v x] using ht))
    have h₃ : ∀ᶠ s in 𝓝 (0 : ℝ), (s, flowOf v t x) ∈ flowDomain v :=
      (isOpen_setOf_mem_flowDomain hv continuous_id continuous_const).mem_nhds
        (mem_flowDomain_zero (hv _))
    filter_upwards [h₁, h₂, h₃] with s hs hts hst
    rw [comp_apply, (flowOf_add hv hs hts).2, (flowOf_add hv ht hst).2, add_comm]
  have key := mfderiv_comp_apply_of_eq (0 : ℝ) (mdifferentiableAt_flowOf_apply hv ht)
    (mdifferentiableAt_flowOf hv (mem_flowDomain_zero (hv x))) (flowOf_zero v x) (1 : ℝ)
  have hvel' : mfderiv 𝓘(ℝ) I (flowOf v t ∘ fun s ↦ flowOf v s x) 0 (1 : ℝ) =
      v (flowOf v t x) := by
    rw [hcomm.mfderiv_eq]
    -- `tangentSpaceCast` is the identity of the model space.
    exact hvel _
  rw [hvel] at key
  exact key.symm.trans hvel'

/-- **The monodromy fixes the field.** At a periodic point `p` with `flowOf v T₀ p = p`, the
monodromy `DΦ_{T₀}` fixes `v p`. -/
theorem mfderiv_flowOf_apply_self_of_flowOf_eq
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {T₀ : ℝ} {p : M}
    (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p) :
    mfderiv I I (flowOf v T₀) p (v p) = v p :=
  -- The tangent spaces at `flowOf v T₀ p` and at `p` are both the model space `E`, so
  -- `congrArg v hp` is a well-typed equation of vectors in `E`.
  (mfderiv_flowOf_apply_self hv hP).trans (congrArg v hp)

/-- Fixed-time flow maps compose as germs along any pair of defined trajectory legs. -/
theorem flowOf_comp_eventuallyEq
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {s t : ℝ} {p q : M}
    (hs : (s, p) ∈ flowDomain v) (hq : flowOf v s p = q) (ht : (t, q) ∈ flowDomain v) :
    (flowOf v t ∘ flowOf v s) =ᶠ[𝓝 p] flowOf v (s + t) := by
  have h₁ : ∀ᶠ z in 𝓝 p, (s, z) ∈ flowDomain v :=
    (isOpen_setOf_mem_flowDomain hv continuous_const continuous_id).mem_nhds hs
  have h₂ : ∀ᶠ z in 𝓝 p, (t, flowOf v s z) ∈ flowDomain v :=
    (mdifferentiableAt_flowOf_apply hv hs).continuousAt.preimage_mem_nhds
      ((isOpen_setOf_mem_flowDomain hv continuous_const continuous_id).mem_nhds (hq ▸ ht))
  filter_upwards [h₁, h₂] with z hsz htz
  exact (flowOf_add hv hsz htz).2

/-- **Differential of the composition of two local flow maps.** Along a trajectory of a `C¹`
vector field, applying the differential of the time-`s` map at `p` and then the differential of
the time-`t` map at `q = flowOf v s p` equals the differential of the time-`(s + t)` map at
`p`. -/
theorem mfderiv_flowOf_add_apply
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {s t : ℝ} {p q : M}
    (hs : (s, p) ∈ flowDomain v) (hq : flowOf v s p = q) (ht : (t, q) ∈ flowDomain v)
    (w : TangentSpace I p) :
    -- The tangent spaces at `flowOf v t q` and `flowOf v (s + t) p` are both the model space `E`.
    @Eq E (mfderiv I I (flowOf v t) q (mfderiv I I (flowOf v s) p w))
      (mfderiv I I (flowOf v (s + t)) p w) := by
  have hΦs := mdifferentiableAt_flowOf_apply hv hs
  have hΦt := mdifferentiableAt_flowOf_apply hv ht
  have hev := flowOf_comp_eventuallyEq hv hs hq ht
  exact (mfderiv_comp_apply_of_eq p hΦt hΦs hq w).symm.trans (DFunLike.congr_fun hev.mfderiv_eq w)

/-- Flowing back for time `-t` undoes the differential of the time-`t` map of a local flow:
`dφ₋ₜ (dφₜ w) = w` for every tangent vector `w` at `x`, wherever `φₜ x` is defined. -/
theorem mfderiv_flowOf_neg_mfderiv_flowOf_apply
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {t : ℝ} {x : M} (ht : (t, x) ∈ flowDomain v) (w : TangentSpace I x) :
    -- The two sides are tangent vectors at `flowOf v (-t) (flowOf v t x)` and at `x`, which are
    -- equal but not definitionally; all tangent spaces are the model space `E`.
    @Eq E (mfderiv I I (flowOf v (-t)) (flowOf v t x) (mfderiv I I (flowOf v t) x w)) w :=
  (mfderiv_flowOf_add_apply hv ht rfl (neg_mem_flowDomain_flowOf ht) w).trans <| by
    rw [add_neg_cancel]
    exact mfderiv_flowOf_zero_apply_eq_self v x w

/-- The differential of the time-`t` map of a local flow undoes flowing back for time `-t`:
`dφₜ (dφ₋ₜ u) = u` for every tangent vector `u` at `φₜ x`, wherever `φₜ x` is defined. -/
theorem mfderiv_flowOf_mfderiv_flowOf_neg_apply
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {t : ℝ} {x : M} (ht : (t, x) ∈ flowDomain v) (u : TangentSpace I (flowOf v t x)) :
    -- `dφ₋ₜ u` is a tangent vector at `flowOf v (-t) (flowOf v t x)`, which equals `x` but not
    -- definitionally; all tangent spaces are the model space, so the equation is stated in `E`.
    @Eq E (mfderiv I I (flowOf v t) x (mfderiv I I (flowOf v (-t)) (flowOf v t x) u)) u :=
  (mfderiv_flowOf_add_apply hv (neg_mem_flowDomain_flowOf ht) (flowOf_neg_flowOf hv ht) ht
    u).trans <| by
    rw [neg_add_cancel]
    exact mfderiv_flowOf_zero_apply_eq_self v _ u

/-- **The differential of a local flow map is bijective.** For a `C¹` vector field `v`, the
differential at `x` of the time-`t` map of its maximal flow is a bijection
`T_x M → T_(φₜ x) M` wherever `φₜ x` is defined, with inverse the differential at `φₜ x` of the
time-`(-t)` map. The field need not be complete. -/
theorem bijective_mfderiv_flowOf
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain v) : Function.Bijective (mfderiv I I (flowOf v t) x) :=
  ⟨Function.LeftInverse.injective (g := mfderiv I I (flowOf v (-t)) (flowOf v t x))
      (mfderiv_flowOf_neg_mfderiv_flowOf_apply hv ht),
    Function.RightInverse.surjective (mfderiv_flowOf_mfderiv_flowOf_neg_apply hv ht)⟩

/-- The differential of the time-`t` map of a local flow at a point where it is defined is an
invertible continuous linear map, with inverse the differential of the time-`(-t)` map. -/
theorem isInvertible_mfderiv_flowOf
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain v) : (mfderiv I I (flowOf v t) x).IsInvertible :=
  .of_inverse (g := mfderiv I I (flowOf v (-t)) (flowOf v t x))
    (ContinuousLinearMap.ext (mfderiv_flowOf_mfderiv_flowOf_neg_apply hv ht))
    (ContinuousLinearMap.ext (mfderiv_flowOf_neg_mfderiv_flowOf_apply hv ht))

private def flowOfPeriods
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (x : M) : AddSubgroup ℝ where
  carrier := {t | (t, x) ∈ flowDomain v ∧ flowOf v t x = x}
  zero_mem' := ⟨mem_flowDomain_zero (hv x), flowOf_zero v x⟩
  add_mem' := by
    rintro s t ⟨hs, hsfix⟩ ⟨ht, htfix⟩
    obtain ⟨hst, heq⟩ := flowOf_add hv hs (hsfix.symm ▸ ht)
    rw [hsfix, htfix] at heq
    exact ⟨hst, heq.symm⟩
  neg_mem' := by
    rintro t ⟨ht, htfix⟩
    refine ⟨htfix ▸ neg_mem_flowDomain_flowOf ht, ?_⟩
    have hneg := flowOf_neg_flowOf hv ht
    rwa [htfix] at hneg

/-- Near a point where a `C¹` field does not vanish, positive return times in its maximal
flow domain are uniformly bounded away from zero. The bound also covers the totalized flow,
since the flow domain contains a product neighbourhood of `(0, x)`. -/
theorem exists_pos_period_le_nhds_flowOf
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {x : M} (hx : v x ≠ 0) :
    ∃ ε > 0, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ T > 0,
      flowOf v T y = y → ε ≤ T := by
  have hex : ∃ s, flowOf v s x ≠ x := by
    by_contra! h
    have hconst : (fun s ↦ flowOf v s x) = (fun _ : ℝ ↦ x) := funext h
    have hd : @Eq E (Manifold.curveVelocity I (fun s ↦ flowOf v s x) 0) (v x) :=
      (curveVelocity_flowOf hv (mem_flowDomain_zero (hv x))).trans
        (congrArg (fun y : M ↦ (v y : E)) (flowOf_zero v x))
    rw [hconst, Manifold.curveVelocity_const] at hd
    exact hx hd.symm
  obtain ⟨s, hs⟩ := hex
  have hsdom : (s, x) ∈ flowDomain v := by
    by_contra hdom
    exact hs (flowOf_of_notMem hdom)
  have hflow := (mdifferentiableAt_flowOf_prod hv hsdom).continuousAt
  have hne : ∀ᶠ p : ℝ × M in 𝓝 (s, x), flowOf v p.1 p.2 ≠ p.2 :=
    (hflow.prodMk continuousAt_snd).preimage_mem_nhds
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hs)
  have hnotMem : ∀ᶠ p : ℝ × M in 𝓝 (s, x), p.1 ∉ flowOfPeriods hv p.2 :=
    hne.mono fun _ hp hreturn ↦ hp hreturn.2
  obtain ⟨ε, hε, U, hU, hbound⟩ := exists_pos_period_le_nhds_of_eventually_not_mem hnotMem
  obtain ⟨W, hW, V, hV, hdom⟩ := mem_nhds_prod_iff.1
    ((isOpen_flowDomain hv).mem_nhds (mem_flowDomain_zero (hv x)))
  obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hW
  refine ⟨min ε b, lt_min hε hb, U ∩ V, inter_mem hU hV, fun y hy T hT hfix ↦ ?_⟩
  rcases lt_or_ge T b with h | h
  · exact min_le_of_left_le (hbound y hy.1 T hT ⟨hdom ⟨hsub ⟨ha.trans hT, h⟩, hy.2⟩, hfix⟩)
  exact min_le_of_right_le h

/-- **Least periods.** A point of nonzero velocity that returns to itself at a positive time `t`
has a least positive return time `τ ≤ t`. -/
theorem exists_mem_Ioc_flowOf_eq_and_forall_mem_Ioo_flowOf_ne
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {t : ℝ} {x : M} (ht : 0 < t)
    (hx : (t, x) ∈ flowDomain v) (hper : flowOf v t x = x) (hvx : v x ≠ 0) :
    ∃ τ ∈ Ioc 0 t, flowOf v τ x = x ∧ ∀ s ∈ Ioo 0 τ, flowOf v s x ≠ x := by
  obtain ⟨ε, hε, U, hU, hbound⟩ := exists_pos_period_le_nhds_flowOf hv hvx
  have hbx := hbound x (mem_of_mem_nhds hU)
  -- The trajectory through `x` is defined for all time, so it is continuous.
  have hdom (s : ℝ) : (s, x) ∈ flowDomain v :=
    mem_flowDomain_of_flowOf_eq_of_ne_zero hv hx hper ht.ne' s
  have hcont : Continuous fun s : ℝ ↦ flowOf v s x := continuous_iff_continuousAt.2 fun s ↦
    (isMIntegralCurveAt_flowOf hv (hdom s)).continuousAt
  -- The least return time is the least element of the closed set of returns in `[ε, t]`.
  set R := Icc ε t ∩ {s | flowOf v s x = x}
  have hR : IsClosed R := isClosed_Icc.inter (isClosed_eq hcont continuous_const)
  have htR : t ∈ R := ⟨⟨hbx t ht hper, le_rfl⟩, hper⟩
  have hbdd : BddBelow R := ⟨ε, fun s hs ↦ hs.1.1⟩
  have hτ := hR.csInf_mem ⟨t, htR⟩ hbdd
  refine ⟨sInf R, ⟨hε.trans_le hτ.1.1, csInf_le hbdd htR⟩, hτ.2, fun s hs hsx ↦ ?_⟩
  have hsR : s ∈ R := ⟨⟨hbx s hs.1 hsx, hs.2.le.trans hτ.1.2⟩, hsx⟩
  exact (csInf_le hbdd hsR).not_gt hs.2

/-- At a finite right endpoint of a maximal interval, the trajectory eventually leaves every
compact set. -/
theorem eventually_flowOf_notMem
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {x : M} {b : ℝ}
    (hb : IsLUB {t | (t, x) ∈ flowDomain v} b) {K : Set M} (hK : IsCompact K) :
    ∀ᶠ t in 𝓝[<] b, flowOf v t x ∉ K := by
  have hdomain : {t | (t, x) ∈ flowDomain v} = maximalIntegralCurveInterval v x :=
    Set.ext fun _ ↦ mem_flowDomain
  simpa only [flowOf_apply] using
    eventually_notMem_nhdsLT_maximalIntegralCurve hv (hdomain ▸ hb) hK

/-- **The escape criterion for the flow, forwards in time.** If the trajectory through `x` lies in
a compact set `K` at every time of `[0, t)` at which it is defined, with `0 ≤ t`, then it is defined
at time `t`. -/
theorem mem_flowDomain_of_isCompact_of_mapsTo
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {K : Set M} (hK : IsCompact K)
    {t : ℝ} {x : M} (ht : 0 ≤ t)
    (hmem : MapsTo (fun s ↦ flowOf v s x) ({s | (s, x) ∈ flowDomain v} ∩ Ico 0 t) K) :
    (t, x) ∈ flowDomain v :=
  mem_flowDomain.2 (mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ico hv hK ht
    fun _ hs ↦ hmem ⟨mem_flowDomain.2 hs.1, hs.2⟩)

/-- A trajectory that stays in the compact set `K` up to time `t ≥ 0` is defined up to time `t`. -/
theorem mem_flowDomain_of_mapsTo
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {K : Set M} (hK : IsCompact K)
    {t : ℝ} {x : M} (ht : 0 ≤ t) (hmaps : MapsTo (fun s ↦ flowOf v s x) (Icc 0 t) K) :
    (t, x) ∈ flowDomain v :=
  mem_flowDomain_of_isCompact_of_mapsTo hv hK ht fun _ hs ↦ hmaps (Ico_subset_Icc_self hs.2)

/-- **An integral curve on a closed time segment is a trajectory of the maximal flow.** Let `v` be
a `C¹` field on a Hausdorff boundaryless manifold modelled on a complete space, with maximal flow
`ψ`. If `γ` is an integral curve of `v` on `[[0, t]]` with `γ 0 = y`, then `ψₜ y` is defined and
equals `γ t`. -/
theorem _root_.IsMIntegralCurveOn.mem_flowDomain_and_flowOf_eq {γ : ℝ → M} {t : ℝ} {y : M}
    (hγ : IsMIntegralCurveOn γ v (uIcc 0 t))
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (h0 : γ 0 = y) :
    (t, y) ∈ flowDomain v ∧ flowOf v t y = γ t := by
  -- By uniqueness, the trajectory of `v` through `y` agrees with `γ` wherever it is defined.
  have heq : EqOn (fun τ ↦ flowOf v τ y) γ ({τ | (τ, y) ∈ flowDomain v} ∩ uIcc 0 t) :=
    ((isMIntegralCurveOn_flowOf hv y).mono inter_subset_left).eqOn_of_isPreconnected
      (hγ.mono inter_subset_right)
      ((ordConnected_setOf_mem_flowDomain v y).inter ordConnected_uIcc).isPreconnected
      ⟨mem_flowDomain_zero (hv y), left_mem_uIcc⟩ (fun _ _ ↦ hv _) (by rw [flowOf_zero, h0])
  -- So it stays in the compact set `γ [[0, t]]` and cannot escape before time `t`.
  have hmaps : MapsTo (maximalIntegralCurve v y) (maximalIntegralCurveInterval v y ∩ uIcc 0 t)
      (γ '' uIcc 0 t) := fun τ hτ ↦
    ⟨τ, hτ.2, (heq ⟨mem_flowDomain.2 hτ.1, hτ.2⟩).symm.trans (flowOf_apply v τ y)⟩
  have hK := isCompact_uIcc.image_of_continuousOn hγ.continuousOn
  have ht : (t, y) ∈ flowDomain v := by
    rw [mem_flowDomain]
    rcases le_total 0 t with h | h
    · exact mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ico hv hK h
        (hmaps.mono_left (inter_subset_inter_right _ fun τ hτ ↦ Icc_subset_uIcc ⟨hτ.1, hτ.2.le⟩))
    · exact mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ioc hv hK h
        (hmaps.mono_left (inter_subset_inter_right _ fun τ hτ ↦ Icc_subset_uIcc' ⟨hτ.1.le, hτ.2⟩))
  exact ⟨ht, heq ⟨ht, right_mem_uIcc⟩⟩

/-- The pairs `(t, x)`, `t ≥ 0`, whose trajectory stays in the compact set `K` up to time `t` form
a closed set. -/
theorem isClosed_setOf_mapsTo
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {K : Set M} (hK : IsCompact K) :
    IsClosed {y : ℝ × M | 0 ≤ y.1 ∧ MapsTo (fun s ↦ flowOf v s y.2) (Icc 0 y.1) K} := by
  set R := {y : ℝ × M | 0 ≤ y.1 ∧ MapsTo (fun s ↦ flowOf v s y.2) (Icc 0 y.1) K}
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  have : (𝓝[R] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
  have hy0 : 0 ≤ y.1 := (isClosed_le continuous_const continuous_fst).closure_subset
    (closure_mono (s := R) (t := {z : ℝ × M | 0 ≤ z.1}) (fun _ hz ↦ hz.1) hy)
  -- A defined time `s ∈ [0, y.1]` is the limit of the times `min s z.1 ∈ [0, z.1]`, `z ∈ R`.
  have hmem : ∀ s ∈ Icc 0 y.1, (s, y.2) ∈ flowDomain v → flowOf v s y.2 ∈ K := by
    intro s hs hsD
    have hcont : ContinuousAt (fun z : ℝ × M ↦ flowOf v z.1 z.2) (s, y.2) :=
      (contMDiffOn_flowOf le_rfl hv).continuousOn.continuousAt
        ((isOpen_flowDomain hv).mem_nhds hsD)
    have hmin : Tendsto (fun z : ℝ × M ↦ (min s z.1, z.2)) (𝓝[R] y) (𝓝 (s, y.2)) := by
      have h := (((continuous_const (y := s)).min continuous_fst).prodMk continuous_snd).tendsto y
      rw [min_eq_left hs.2] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact hK.isClosed.mem_of_tendsto (hcont.tendsto.comp hmin)
      (eventually_nhdsWithin_of_forall (s := R) fun z hz ↦
        hz.2 ⟨le_min hs.1 hz.1, min_le_right _ _⟩)
  have hD : y ∈ flowDomain v :=
    mem_flowDomain_of_isCompact_of_mapsTo hv hK hy0 fun s hs ↦
      hmem s (Ico_subset_Icc_self hs.2) hs.1
  exact ⟨hy0, fun s hs ↦ hmem s hs (uIcc_subset_setOf_mem_flowDomain hD (Icc_subset_uIcc hs))⟩

/-- **The trajectories in a compact set that return to their initial point form a closed set.** The
pairs `(t, x)`, `t ≥ 0`, whose trajectory stays in the compact set `K` up to time `t`, which satisfy
`φₜ x = x`, and whose velocity at `x` lies in the closed set `L`, form a closed set. For `t > 0`
these are the closed orbits contained in `K`, rest points included, with a return time `t` and a
base point `x` of velocity in `L`. For `t = 0` they are all the pairs `(0, x)` with `x ∈ K` and
velocity in `L`, whether or not `x` returns to itself later. -/
theorem isClosed_setOf_mapsTo_flowOf_eq
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {K : Set M} (hK : IsCompact K)
    {L : Set (TangentBundle I M)} (hL : IsClosed L) :
    IsClosed {y : ℝ × M | 0 ≤ y.1 ∧ MapsTo (fun s ↦ flowOf v s y.2) (Icc 0 y.1) K ∧
      flowOf v y.1 y.2 = y.2 ∧ (⟨y.2, v y.2⟩ : TangentBundle I M) ∈ L} := by
  set R := {y : ℝ × M | 0 ≤ y.1 ∧ MapsTo (fun s ↦ flowOf v s y.2) (Icc 0 y.1) K}
  have hcont : ContinuousOn (fun y : ℝ × M ↦ (flowOf v y.1 y.2, y.2)) R :=
    ((contMDiffOn_flowOf le_rfl hv).continuousOn.mono (t := R)
      fun y hy ↦ mem_flowDomain_of_mapsTo hv hK hy.1 hy.2).prodMk continuous_snd.continuousOn
  have h := (hcont.preimage_isClosed_of_isClosed (isClosed_setOf_mapsTo hv hK)
    isClosed_diagonal).inter (hL.preimage (hv.continuous.comp continuous_snd))
  convert h using 1
  ext y
  simp only [R, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_diagonal_iff, Function.comp_apply,
    and_assoc]

end C1

end CompleteModel

end TauCeti
