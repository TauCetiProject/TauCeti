/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Integral
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.MFDeriv.Translation
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Time-dependent flows on manifolds

A time-dependent vector field on a manifold `M` is a family `X t` of vector fields on `M`, indexed
by the time `t : ℝ`. Its integral curves are the curves `γ` with `γ' u = X u (γ u)`. Adjoining the
clock equation `t' = 1` turns `X` into the autonomous vector field `(t, x) ↦ (1, X t x)` on
`ℝ × M`, its *suspension* (`TauCeti.timeDependentSuspensionField`), and the maximal flow of the
suspension yields the maximal time-dependent flow of `X`:
`TauCeti.timeDependentFlowOf X s t x` is the value at time `t` of a solution through `x` at time `s`
when the triple `((s, t), x)` belongs to `TauCeti.timeDependentFlowDomain X`. It takes the
value `x` outside the domain. Without uniqueness, the choice of solution can depend on `t`.

For a jointly `C^n` field on a boundaryless Hausdorff manifold modelled on a complete normed space,
`1 ≤ n`, the fundamental theorem on time-dependent flows says that the domain is open and
contains every triple `((s, s), x)`, the flow is jointly `C^n` on it, its curves
`t ↦ timeDependentFlowOf X s t x` solve the equation and are the unique solutions through `x` at
time `s`, and the two-time composition and inverse laws hold wherever their terms are defined.

The escape criterion, completeness of suspensions, and global diffeomorphisms live in
`TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete`; the partial and local diffeomorphism
properties of time maps live in `TauCeti.Geometry.Manifold.Flow.TimeDependent.LocalDiffeomorph`;
and the chain rule, invariant-subspace propagation, and regularity of the linearized flow live in
`TauCeti.Geometry.Manifold.Flow.TimeDependent.MFDeriv`.

## Main definitions

* `TauCeti.timeDependentSuspensionField X`: the autonomous field `(t, x) ↦ (1, X t x)` on
  `ℝ × M`.
* `TauCeti.timeDependentFlowDomain X`: the domain of the maximal time-dependent flow.
* `TauCeti.timeDependentFlowOf X s t x`: the maximal time-dependent flow from time `s` to time `t`.

## Main results

* `TauCeti.mem_timeDependentFlowDomain_sub_iff` and
  `TauCeti.timeDependentFlowOf_eq_timeDependentFlowOf_sub`: reversing time about `θ` identifies
  the domains without regularity, and the values for a jointly C¹ field on a Hausdorff manifold.
* `TauCeti.timeDependentFlowOf_const_smul`: the flow of an autonomous field `c • v` is the
  time-`(t - s) * c` map of `v` for a C¹ field on a Hausdorff manifold. The domain is described
  by `TauCeti.mem_timeDependentFlowDomain_const_iff` and `TauCeti.mem_flowDomain_smul_iff`.
* `TauCeti.timeDependentFlowOf_mem_insert`: for a jointly C¹ field supported in a fixed set on
  a Hausdorff manifold, each point remains in the union of that set and its initial position.
* `TauCeti.flowOf_timeDependentSuspensionField`: the flow of the suspension advances the clock at
  unit speed and moves the point along the time-dependent flow.
* `TauCeti.mem_timeDependentFlowDomain_of_mem_maximalIntegralCurveInterval` and
  `TauCeti.maximalIntegralCurve_timeDependentSuspensionField`: at every time `τ` of its interval,
  the maximal integral curve of the suspension through `(s, x)` is at `(s + τ, φ_{s, s + τ}(x))`,
  where the time-dependent flow is defined.
* `TauCeti.isOpen_timeDependentFlowDomain` and `TauCeti.contMDiffOn_timeDependentFlowOf`: the
  domain is open and the flow is jointly `C^n` on it.
* `TauCeti.isOpen_setOf_forall_timeDependentFlowOf_mem`: the points whose trajectory passes
  through an open subset of `ℝ × M` at every time of a compact set form an open set.
* `TauCeti.hasMFDerivAt_timeDependentFlowOf`: the curves of the flow solve `γ' u = X u (γ u)`;
  `TauCeti.curveVelocity_timeDependentFlowOf` states this for their velocity.
* `TauCeti.isMIntegralCurveOn_timeDependentFlowOf`: on any parameters in the domain where
  the field agrees with an autonomous field along the trajectory, it solves that equation.
* `TauCeti.mem_timeDependentFlowDomain_of_forall_hasMFDerivAt` and
  `TauCeti.timeDependentFlowOf_eq_of_hasMFDerivAt`: every global solution stays in the domain, and
  every solution on an open interval is a curve of the flow.
* `TauCeti.isMIntegralCurve_timeDependentSuspensionField`: a global solution, lifted through its
  clock, is an integral curve of the suspension.
* `TauCeti.contMDiffOn_of_contMDiff_of_hasMFDerivAt_timeDependent`: solutions of the equation on an
  open interval for a `C^n` field are `C^n` there.
* `TauCeti.mem_timeDependentFlowDomain_of_forall_mem_uIcc_eq_zero` and
  `TauCeti.timeDependentFlowOf_eq_self_of_forall_mem_uIcc_eq_zero`: a point where the field vanishes
  between two times stays in the domain and is fixed by the time map between them.
* `TauCeti.timeDependentFlowOf_trans_of_mem` and `TauCeti.timeDependentFlowOf_symm_of_mem`: the
  two-time composition and inverse laws wherever their terms are defined.
* `TauCeti.timeDependentFlowOf_eq_timeDependentFlowOf_of_eventuallyEq`: on a Hausdorff manifold,
  trajectories of jointly `C¹` fields that meet once on a preconnected set of common times
  agree throughout it if the fields agree near each meeting point.
* `TauCeti.timeDependentFlowOf_comp_add_right` and
  `TauCeti.mem_timeDependentFlowDomain_comp_add_right_iff`: the flow of the shifted field
  `t ↦ X (t + θ)` from `s` to `t` is the flow of `X` from `s + θ` to `t + θ`.
* `TauCeti.mem_timeDependentFlowDomain_const_iff`: for any autonomous field, the flow
  domain from `s` to `t` is the domain of the autonomous flow at time `t - s`.
  For a `C¹` field on a Hausdorff manifold the maps agree everywhere, including outside
  their domain (`TauCeti.timeDependentFlowOf_const_eq_flowOf`).
* `TauCeti.contMDiffAt_timeDependentFlowOf`: the time map is `C^n` at every point where it is
  defined, and `TauCeti.contMDiffAt_timeDependentFlowOf_comp` its composite with `C^n` initial
  times, final times and initial points.
* `TauCeti.curveVelocity_timeDependentFlowOf_comp`: the transverse velocity of the trajectories
  through a curve of initial points is the derivative of the time map applied to its velocity.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Theorem 9.48
  (the fundamental theorem on time-dependent flows).

The formalization adapts the time-dependent flow construction of the Tau Ceti contributors
(https://github.com/TauCetiProject/TauCeti/pull/20364).

The suspension construction is the manifold counterpart of `TauCeti.timeDependentSuspension` in
`TauCeti.Dynamics.Flow.TimeDependent`; the maximal flow is Tau Ceti's `TauCeti.flowOf`.
-/

public section

noncomputable section

open Set
open TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The suspension of a time-dependent vector field -/

/-- The **suspension** of a time-dependent vector field `X` on `M`: the autonomous vector field
`(t, x) ↦ (1, X t x)` on `ℝ × M`, whose first component advances the clock at unit speed. -/
def timeDependentSuspensionField (X : ℝ → (x : M) → TangentSpace I x) :
    (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) p :=
  fun p ↦ (1, X p.1 p.2)

/-- The clock component of the suspension is `1`. -/
@[simp]
theorem timeDependentSuspensionField_fst (X : ℝ → (x : M) → TangentSpace I x) (p : ℝ × M) :
    (timeDependentSuspensionField X p).1 = 1 :=
  (rfl)

/-- The spatial component of the suspension at `(t, x)` is `X t x`. -/
@[simp]
theorem timeDependentSuspensionField_snd (X : ℝ → (x : M) → TangentSpace I x) (p : ℝ × M) :
    (timeDependentSuspensionField X p).2 = X p.1 p.2 :=
  (rfl)

/-- For a family `X` of time-dependent vector fields on `M`, indexed by the points `a` of a
manifold `N` and jointly `C^n` in the parameter, the time and the point, and a real number `c`,
the fields `(c, X a)` form a jointly `C^n` family of vector fields on `ℝ × M` indexed by `N`. -/
theorem contMDiff_const_prod_field_param [IsManifold I 1 M] {n : ℕ∞ω} {F G N : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace N] [ChartedSpace G N] {X : N → ℝ → (x : M) → TangentSpace I x} (c : ℝ)
    (hX : ContMDiff (J.prod (𝓘(ℝ, ℝ).prod I)) I.tangent n
      (fun z : N × ℝ × M ↦ (⟨z.2.2, X z.1 z.2.1 z.2.2⟩ : TangentBundle I M))) :
    ContMDiff (J.prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod I).tangent n
      (fun z : N × ℝ × M ↦
        (⟨z.2, (c, X z.1 z.2.1 z.2.2)⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) := by
  have hclock : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent n
      (fun s : ℝ ↦ (⟨s, c⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I) (M' := M)).comp
    ((hclock.comp (contMDiff_fst.comp contMDiff_snd)).prodMk hX)

/-- For a jointly `C^n` time-dependent vector field `X` and a real number `c`, the field `(c, X)`
on `ℝ × M` is a `C^n` vector field. For `c = 1` it is the suspension of `X`, for `c = 0` it is the
vertical field of `X`, and for `X = 0` and `c = 1` it is the unit field `∂_t` of the time
coordinate. -/
theorem contMDiff_const_prod_field [IsManifold I 1 M] {n : ℕ∞ω}
    {X : ℝ → (x : M) → TangentSpace I x} (c : ℝ)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent n
      (fun p : ℝ × M ↦ (⟨p, (c, X p.1 p.2)⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
  -- The constant family at `X`, indexed by `ℝ`, read at the parameter `0`.
  (contMDiff_const_prod_field_param (J := 𝓘(ℝ, ℝ)) (X := fun _ ↦ X) c
    (hX.comp contMDiff_snd)).comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

/-- The unit field `∂_t = (1, 0)` of the time coordinate is a smooth vector field on `ℝ × M`. -/
theorem contMDiff_unitTimeField [IsManifold I 1 M] {n : ℕ∞ω} :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent n
      (fun p : ℝ × M ↦ (⟨p, ((1 : ℝ), (0 : E))⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
  contMDiff_const_prod_field (X := fun _ _ ↦ 0) 1
    ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_snd)

/-- The suspension of a jointly `C^n` time-dependent vector field is a `C^n` vector field on
`ℝ × M`. -/
theorem contMDiff_timeDependentSuspensionField [IsManifold I 1 M] {n : ℕ∞ω}
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent n
      (fun p : ℝ × M ↦ (⟨p, timeDependentSuspensionField X p⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
  contMDiff_const_prod_field 1 hX

/-! ### The maximal time-dependent flow -/

/-- The **domain of the maximal time-dependent flow** of `X`: the triples `((s, t), x)` such that
the maximal integral curve of `X` through `x` at time `s` is defined at time `t`. -/
def timeDependentFlowDomain (X : ℝ → (x : M) → TangentSpace I x) : Set ((ℝ × ℝ) × M) :=
  {p | (p.1.2 - p.1.1, (p.1.1, p.2)) ∈ flowDomain (timeDependentSuspensionField X)}

/-- The **maximal time-dependent flow** of `X`: `timeDependentFlowOf X s t x` is the value at
time `t` of the maximal integral curve of `X` passing through `x` at time `s`. It is read off the
maximal flow of the suspension of `X`, and has junk values outside
`timeDependentFlowDomain X`. -/
def timeDependentFlowOf (X : ℝ → (x : M) → TangentSpace I x) (s t : ℝ) (x : M) : M :=
  (flowOf (timeDependentSuspensionField X) (t - s) (s, x)).2

variable {X : ℝ → (x : M) → TangentSpace I x} {s t : ℝ} {x : M}

/-- Membership in the domain of the time-dependent flow is membership of `(t - s, (s, x))` in
the domain of the maximal flow of the suspension. -/
theorem mem_timeDependentFlowDomain :
    ((s, t), x) ∈ timeDependentFlowDomain X ↔
      (t - s, (s, x)) ∈ flowDomain (timeDependentSuspensionField X) :=
  Iff.rfl

/-- The time-dependent flow is the spatial component of the flow of the suspension. -/
theorem timeDependentFlowOf_def :
    timeDependentFlowOf X s t x = (flowOf (timeDependentSuspensionField X) (t - s) (s, x)).2 :=
  (rfl)

/-- Outside the domain of the time-dependent flow, the flow takes the junk value `x`. -/
theorem timeDependentFlowOf_of_notMem (h : ((s, t), x) ∉ timeDependentFlowDomain X) :
    timeDependentFlowOf X s t x = x := by
  rw [mem_timeDependentFlowDomain] at h
  rw [timeDependentFlowOf_def, flowOf_of_notMem h]

/-! ### Solutions of the time-dependent equation -/

/-- A curve of `M` solving the time-dependent equation lifts, through its clock, to an integral
curve of the suspension. -/
private theorem hasMFDerivAt_lift {γ : ℝ → M} {τ : ℝ}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I γ (s + τ) ((1 : ℝ →L[ℝ] ℝ).smulRight (X (s + τ) (γ (s + τ))))) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun r ↦ (s + r, γ (s + r))) τ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (timeDependentSuspensionField X (s + τ, γ (s + τ)))) := by
  have hadd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ ↦ s + r) τ (ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id τ).const_add s)
  -- Both derivatives send `r` to `(r, r • X (s + τ) (γ (s + τ)))`, read in `ℝ × E`; the clock
  -- component on the right is `r • 1 = r * 1`.
  exact (hadd.prodMk (hγ.comp τ hadd)).congr_mfderiv
    (ContinuousLinearMap.ext fun r ↦ Prod.ext (mul_one (M := ℝ) r).symm rfl)

/-- A solution of the time-dependent equation on an open interval, lifted through its clock, is an
integral curve of the suspension. -/
private theorem isMIntegralCurveOn_lift {γ : ℝ → M} {a b : ℝ}
    (hγ : ∀ u ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u)))) :
    IsMIntegralCurveOn (fun r ↦ (s + r, γ (s + r))) (timeDependentSuspensionField X)
      (Ioo (a - s) (b - s)) := fun r hr ↦
  (hasMFDerivAt_lift (hγ _ ⟨by linarith [hr.1], by linarith [hr.2]⟩)).hasMFDerivWithinAt

/-- A curve `γ` solving the time-dependent equation `γ' t = X t (γ t)` at all times lifts, through
its clock, to the integral curve `t ↦ (t, γ t)` of the suspension of `X`. -/
theorem isMIntegralCurve_timeDependentSuspensionField {γ : ℝ → M}
    (hγ : ∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t)))) :
    IsMIntegralCurve (fun t ↦ (t, γ t)) (timeDependentSuspensionField X) := fun t ↦ by
  have h := hasMFDerivAt_lift (s := 0) (τ := t) (by rw [zero_add]; exact hγ t)
  -- `simp` cannot remove the clock shift `0 + r` inside `h`: the derivative's type is the tangent
  -- space at the curve's value, so rewriting under the binder is ill-typed. Rewrite the whole
  -- curve at once instead.
  rwa [zero_add, show (fun r : ℝ ↦ (0 + r, γ (0 + r))) = fun r ↦ (r, γ r) from
    funext fun r ↦ by rw [zero_add]] at h

/-- A solution `γ` of the time-dependent equation on an open interval containing `s` and `t` stays
in the domain of the time-dependent flow: `((s, t), γ s)` lies in it. -/
theorem mem_timeDependentFlowDomain_of_hasMFDerivAt {γ : ℝ → M} {a b : ℝ}
    (hγ : ∀ u ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u))))
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    ((s, t), γ s) ∈ timeDependentFlowDomain X := by
  rw [mem_timeDependentFlowDomain, mem_flowDomain]
  refine (isMIntegralCurveOn_lift (s := s) hγ).subset_maximalIntegralCurveInterval
    (x := (s, γ s)) ?_ (by simp) ?_ <;> constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

/-- A global solution `γ` of the time-dependent equation stays in the domain of the time-dependent
flow between any two times `s` and `t`: `((s, t), γ s)` lies in it. -/
theorem mem_timeDependentFlowDomain_of_forall_hasMFDerivAt {γ : ℝ → M}
    (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u)))) (s t : ℝ) :
    ((s, t), γ s) ∈ timeDependentFlowDomain X :=
  mem_timeDependentFlowDomain_of_hasMFDerivAt (a := min s t - 1) (b := max s t + 1)
    (fun u _ ↦ hγ u)
    ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
    ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩

/-- The constant curve at a point where `X` vanishes at all times solves the time-dependent
equation. -/
private theorem hasMFDerivAt_const_of_forall_eq_zero (hx : ∀ u, X u x = 0) (u : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun _ : ℝ ↦ x) u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u x)) := by
  rw [hx u, ContinuousLinearMap.smulRight_zero]
  exact hasMFDerivAt_const x u

/-- A point at which `X` vanishes at all times stays in the domain of the time-dependent flow. -/
theorem mem_timeDependentFlowDomain_of_forall_eq_zero (hx : ∀ u, X u x = 0) (s t : ℝ) :
    ((s, t), x) ∈ timeDependentFlowDomain X :=
  mem_timeDependentFlowDomain_of_forall_hasMFDerivAt (γ := fun _ ↦ x)
    (hasMFDerivAt_const_of_forall_eq_zero hx) s t

/-- The times at which the flow from `(s, x)` is defined form an interval. -/
theorem ordConnected_setOf_mem_timeDependentFlowDomain (s : ℝ) (x : M) :
    {u | ((s, u), x) ∈ timeDependentFlowDomain X}.OrdConnected := by
  refine ⟨fun p hp q hq u hu ↦ ?_⟩
  simp only [mem_ofPred_eq, mem_timeDependentFlowDomain, mem_flowDomain] at hp hq ⊢
  exact ordConnected_maximalIntegralCurveInterval.out hp hq
    ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- Two times at which the flow from `(s, x)` is defined, `s` and `t`, lie in a common open
interval of times at which it is defined. -/
theorem exists_Ioo_of_mem_timeDependentFlowDomain (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    ∃ a b, s ∈ Ioo a b ∧ t ∈ Ioo a b ∧
      ∀ u ∈ Ioo a b, ((s, u), x) ∈ timeDependentFlowDomain X := by
  rw [mem_timeDependentFlowDomain, mem_flowDomain] at h
  obtain ⟨γ, a, b, hγ, hγ0, h0, ht, -⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq h
  refine ⟨a + s, b + s, ⟨by linarith [h0.1], by linarith [h0.2]⟩,
    ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun u hu ↦ ?_⟩
  rw [mem_timeDependentFlowDomain, mem_flowDomain]
  exact hγ.subset_maximalIntegralCurveInterval h0 hγ0 ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- **The clock of the suspension runs at unit speed.** Along the maximal integral curve of the
suspension through `(s, x)`, the time coordinate at flow time `τ` is `s + τ`. -/
theorem fst_flowOf_timeDependentSuspensionField {τ : ℝ}
    (hτ : (τ, (s, x)) ∈ flowDomain (timeDependentSuspensionField X)) :
    (flowOf (timeDependentSuspensionField X) τ (s, x)).1 = s + τ := by
  obtain ⟨γ, a, b, hγ, hγ0, h0, hτab, heq⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq (mem_flowDomain.1 hτ)
  -- On the open interval `Ioo a b`, the clock coordinate minus the flow time has derivative zero.
  have hderiv (u : ℝ) (hu : u ∈ Ioo a b) : HasDerivAt (fun r ↦ (γ r).1 - r) 0 u := by
    have hc := (hγ.isMIntegralCurveAt (Ioo_mem_nhds hu.1 hu.2)).hasMFDerivAt
    -- A `HasDerivAt` statement is by definition a `HasFDerivAt` statement with derivative
    -- `smulRight 1`, and the clock velocity lies in `TangentSpace 𝓘(ℝ, ℝ) _`, which is `ℝ`.
    have hfst : HasDerivAt (fun r ↦ (γ r).1) (timeDependentSuspensionField X (γ u)).1 u :=
      hasMFDerivAt_iff_hasFDerivAt.1 hc.fst_curve
    rw [timeDependentSuspensionField_fst] at hfst
    have h := hfst.sub (hasDerivAt_id' u)
    rwa [sub_self] at h
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hderiv u hu).deriv) hτab h0
  rw [hγ0] at hconst
  rw [flowOf_apply, heq]
  linarith

/-- **The flow of the suspension** through `(s, x)` reaches the point
`(t, timeDependentFlowOf X s t x)` after time `t - s`. -/
theorem flowOf_timeDependentSuspensionField (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    flowOf (timeDependentSuspensionField X) (t - s) (s, x) = (t, timeDependentFlowOf X s t x) :=
  Prod.ext (by rw [fst_flowOf_timeDependentSuspensionField h]; ring) (rfl)

/-- At every time `τ` of the maximal interval of the suspension through `(s, x)`, the flow from
`(s, x)` is defined at time `s + τ`. -/
theorem mem_timeDependentFlowDomain_of_mem_maximalIntegralCurveInterval {τ : ℝ}
    (hτ : τ ∈ maximalIntegralCurveInterval (timeDependentSuspensionField X) (s, x)) :
    ((s, s + τ), x) ∈ timeDependentFlowDomain X := by
  rw [mem_timeDependentFlowDomain, add_sub_cancel_left]
  exact mem_flowDomain.2 hτ

/-- At every time `τ` of its maximal interval, the maximal integral curve of the suspension through
`(s, x)` is at `(s + τ, φ_{s, s + τ}(x))`. -/
theorem maximalIntegralCurve_timeDependentSuspensionField {τ : ℝ}
    (hτ : τ ∈ maximalIntegralCurveInterval (timeDependentSuspensionField X) (s, x)) :
    maximalIntegralCurve (timeDependentSuspensionField X) (s, x) τ =
      (s + τ, timeDependentFlowOf X s (s + τ) x) := by
  have hpt := flowOf_timeDependentSuspensionField
    (mem_timeDependentFlowDomain_of_mem_maximalIntegralCurveInterval hτ)
  rwa [add_sub_cancel_left, flowOf_apply] at hpt

/-- The time-dependent flow from time `s` to time `s` is the identity. -/
@[simp]
theorem timeDependentFlowOf_self (X : ℝ → (x : M) → TangentSpace I x) (s : ℝ) (x : M) :
    timeDependentFlowOf X s s x = x := by
  rw [timeDependentFlowOf_def, sub_self, flowOf_zero]

/-- The linearized time-dependent flow from time `s` to time `s` is the identity. -/
@[simp]
theorem mfderiv_timeDependentFlowOf_self (X : ℝ → (x : M) → TangentSpace I x) (s : ℝ) (x : M) :
    mfderiv I I (timeDependentFlowOf X s s) x = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  have hid : timeDependentFlowOf X s s = id := funext (timeDependentFlowOf_self X s)
  rw [hid, mfderiv_id]

/-- If a triple `((s, t), x)` lies in the domain of the time-dependent flow, so does
`((s, s), x)`. -/
theorem mem_timeDependentFlowDomain_self_of_mem {X : ℝ → (x : M) → TangentSpace I x} {s t : ℝ}
    {x : M} (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    ((s, s), x) ∈ timeDependentFlowDomain X := by
  rw [mem_timeDependentFlowDomain, sub_self]
  exact mem_flowDomain_zero_of_mem (mem_timeDependentFlowDomain.1 h)

/-- If the flow from `(s, x)` is defined up to time `t`, it is defined at every time between `s`
and `t`. -/
theorem uIcc_subset_setOf_mem_timeDependentFlowDomain
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    uIcc s t ⊆ {u | ((s, u), x) ∈ timeDependentFlowDomain X} :=
  (ordConnected_setOf_mem_timeDependentFlowDomain s x).uIcc_subset
    (mem_timeDependentFlowDomain_self_of_mem h) h

/-- Translation identifies the shifted suspension with the original one. -/
private theorem mfderiv_clockShift (X : ℝ → (x : M) → TangentSpace I x) (θ : ℝ) (p : ℝ × M) :
    mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (Diffeomorph.addRightProd I M 1 θ) p
      (timeDependentSuspensionField (fun u ↦ X (u + θ)) p) =
        timeDependentSuspensionField X (Diffeomorph.addRightProd I M 1 θ p) := by
  rw [Diffeomorph.mfderiv_addRightProd, Diffeomorph.addRightProd_apply]
  rfl

/-- Translation of the time coordinate preserves joint regularity of any order. -/
theorem contMDiff_comp_add_right_timeDependentField [IsManifold I 1 M] {n : ℕ∞ω}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) (θ : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X (p.1 + θ) p.2⟩ : TangentBundle I M)) := by
  refine (hX.comp (Diffeomorph.addRightProd I M n θ).contMDiff).congr fun p ↦ ?_
  rw [Function.comp_apply, Diffeomorph.addRightProd_apply]

/-- **Shifting time**, for the domain: the flow of the shifted field `u ↦ X (u + θ)` from `s` to
`t` is defined at `x` exactly when the flow of `X` from `s + θ` to `t + θ` is. -/
theorem mem_timeDependentFlowDomain_comp_add_right_iff (θ : ℝ) :
    ((s, t), x) ∈ timeDependentFlowDomain (fun u ↦ X (u + θ)) ↔
      ((s + θ, t + θ), x) ∈ timeDependentFlowDomain X := by
  rw [mem_timeDependentFlowDomain, mem_timeDependentFlowDomain, add_sub_add_right_eq_sub]
  simpa only [Diffeomorph.addRightProd_apply] using
    ((Diffeomorph.addRightProd I M 1 θ).mem_flowDomain_apply_iff one_ne_zero
      (mfderiv_clockShift X θ) (t := t - s) (x := (s, x))).symm

section Flow

variable [T2Space M] [IsManifold I 1 M]
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
include hX

/-- **The curves of the time-dependent flow solve the equation.** At every time `t` at which it is
defined, the curve `u ↦ timeDependentFlowOf X s u x` has velocity
`X t (timeDependentFlowOf X s t x)`. -/
theorem hasMFDerivAt_timeDependentFlowOf (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ timeDependentFlowOf X s u x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (timeDependentFlowOf X s t x))) := by
  have hW := contMDiff_timeDependentSuspensionField hX
  set c : ℝ → ℝ × M := fun τ ↦ flowOf (timeDependentSuspensionField X) τ (s, x)
  have hc : IsMIntegralCurveAt c (timeDependentSuspensionField X) (t - s) :=
    isMIntegralCurveAt_flowOf hW h
  have hshift := (isMIntegralCurveAt_comp_sub (dt := s)).2 hc
  rw [sub_add_cancel] at hshift
  have hsnd := hshift.hasMFDerivAt.snd_curve
  have hpt : c (t - s) = (t, timeDependentFlowOf X s t x) :=
    flowOf_timeDependentSuspensionField h
  simp only [Function.comp_apply, timeDependentSuspensionField_snd, hpt] at hsnd
  -- `Prod.snd ∘ c ∘ (· - s)` is `fun u ↦ timeDependentFlowOf X s u x` by definition.
  exact hsnd

/-- On any set of times where the trajectory is defined and the time-dependent field agrees
with an autonomous field `v` along it, the trajectory is an integral curve of `v`. -/
theorem isMIntegralCurveOn_timeDependentFlowOf {v : (x : M) → TangentSpace I x} {T : Set ℝ}
    (hdom : ∀ u ∈ T, ((s, u), x) ∈ timeDependentFlowDomain X)
    (hT : ∀ u ∈ T, X u (timeDependentFlowOf X s u x) = v (timeDependentFlowOf X s u x)) :
    IsMIntegralCurveOn (fun u ↦ timeDependentFlowOf X s u x) v T := fun u hu ↦ by
  have h := hasMFDerivAt_timeDependentFlowOf hX (hdom u hu)
  rw [hT u hu] at h
  exact h.hasMFDerivWithinAt

/-- The velocity of a curve of the time-dependent flow at every time `t` at which it is defined
is the field at time `t` at the current point. -/
theorem curveVelocity_timeDependentFlowOf (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    curveVelocity I (fun u ↦ timeDependentFlowOf X s u x) t =
      X t (timeDependentFlowOf X s t x) := by
  simpa only [curveVelocityWithin_univ] using curveVelocityWithin_eq_of_hasMFDerivWithinAt
    (hasMFDerivAt_timeDependentFlowOf hX h).hasMFDerivWithinAt uniqueDiffWithinAt_univ

/-- **Uniqueness of solutions.** A solution `γ` of the time-dependent equation on an open interval
containing `s` and `t` is the curve of the time-dependent flow through `γ s` at time `s`. -/
theorem timeDependentFlowOf_eq_of_hasMFDerivAt {γ : ℝ → M} {a b : ℝ}
    (hγ : ∀ u ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u))))
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    timeDependentFlowOf X s t (γ s) = γ t := by
  have h0 : (0 : ℝ) ∈ Ioo (a - s) (b - s) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hts : t - s ∈ Ioo (a - s) (b - s) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have heq := (isMIntegralCurveOn_lift (s := s) hγ).eqOn_maximalIntegralCurve (x := (s, γ s))
    (contMDiff_timeDependentSuspensionField hX) h0 (by simp) hts
  rw [timeDependentFlowOf_def, flowOf_apply, heq]
  simp only [add_sub_cancel]

/-- **Uniqueness of global solutions.** A solution `γ` of the time-dependent equation defined for
all time is, between any two times `s` and `t`, the curve of the time-dependent flow through `γ s`
at time `s`. -/
theorem timeDependentFlowOf_eq_of_forall_hasMFDerivAt {γ : ℝ → M}
    (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u)))) (s t : ℝ) :
    timeDependentFlowOf X s t (γ s) = γ t :=
  timeDependentFlowOf_eq_of_hasMFDerivAt hX (a := min s t - 1) (b := max s t + 1)
    (fun u _ ↦ hγ u)
    ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
    ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩

/-- On a Hausdorff manifold two global solutions of a jointly `C¹` time-dependent field
coincide if they have the same value at a single time. -/
theorem eq_of_forall_hasMFDerivAt_timeDependent_of_apply_eq {γ δ : ℝ → M}
    (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u))))
    (hδ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I δ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (δ u))))
    (hs : γ s = δ s) : γ = δ := by
  funext t
  rw [← timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX hγ s t,
    ← timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX hδ s t, hs]

/-- A point at which `X` vanishes at all times is fixed by the time-dependent flow. -/
theorem timeDependentFlowOf_eq_self_of_forall_eq_zero (hx : ∀ u, X u x = 0) (s t : ℝ) :
    timeDependentFlowOf X s t x = x :=
  timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX (γ := fun _ ↦ x)
    (hasMFDerivAt_const_of_forall_eq_zero hx) s t

/-- **The two-time composition law.** Flowing from time `r` to time `s` and then from `s` to `t`
is flowing from `r` to `t`, provided both steps are defined; the composite is then defined. -/
theorem timeDependentFlowOf_trans_of_mem {r : ℝ} (hrs : ((r, s), x) ∈ timeDependentFlowDomain X)
    (hst : ((s, t), timeDependentFlowOf X r s x) ∈ timeDependentFlowDomain X) :
    ((r, t), x) ∈ timeDependentFlowDomain X ∧
      timeDependentFlowOf X s t (timeDependentFlowOf X r s x) = timeDependentFlowOf X r t x := by
  have hpt := flowOf_timeDependentSuspensionField hrs
  have hst' : (t - s, flowOf (timeDependentSuspensionField X) (s - r) (r, x)) ∈
      flowDomain (timeDependentSuspensionField X) := by
    rw [hpt]
    exact hst
  obtain ⟨hmem, heq⟩ := flowOf_add (contMDiff_timeDependentSuspensionField hX) hrs hst'
  have htime : s - r + (t - s) = t - r := by ring
  rw [htime] at hmem heq
  refine ⟨hmem, ?_⟩
  rw [timeDependentFlowOf_def (s := r) (t := t), ← heq, hpt, timeDependentFlowOf_def]

/-- **Flowing back undoes the flow.** If the flow from time `s` to time `t` is defined at `x`, then
the flow from `t` back to `s` is defined at its endpoint and returns it to `x`. -/
theorem timeDependentFlowOf_symm_of_mem (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    ((t, s), timeDependentFlowOf X s t x) ∈ timeDependentFlowDomain X ∧
      timeDependentFlowOf X t s (timeDependentFlowOf X s t x) = x := by
  obtain ⟨a, b, hs, ht, hab⟩ := exists_Ioo_of_mem_timeDependentFlowDomain h
  have hγ (u : ℝ) (hu : u ∈ Ioo a b) := hasMFDerivAt_timeDependentFlowOf hX (hab u hu)
  refine ⟨mem_timeDependentFlowDomain_of_hasMFDerivAt hγ ht hs, ?_⟩
  rw [timeDependentFlowOf_eq_of_hasMFDerivAt hX hγ ht hs, timeDependentFlowOf_self]

/-- Under a time-dependent field vanishing outside `K` at all times, the time-dependent flow keeps
each point `x` in `insert x K`, including at times outside its domain. -/
theorem timeDependentFlowOf_mem_insert {K : Set M} (hXK : ∀ u, ∀ y ∉ K, X u y = 0)
    (s t : ℝ) (x : M) :
    timeDependentFlowOf X s t x ∈ insert x K := by
  by_cases h : ((s, t), x) ∈ timeDependentFlowDomain X
  · by_contra hy
    rw [mem_insert_iff, not_or] at hy
    have hfix := fun u ↦ hXK u _ hy.2
    have hback := (timeDependentFlowOf_trans_of_mem hX h
      (mem_timeDependentFlowDomain_of_forall_eq_zero hfix t s)).2
    rw [timeDependentFlowOf_eq_self_of_forall_eq_zero hX hfix, timeDependentFlowOf_self] at hback
    exact hy.1 hback
  · rw [timeDependentFlowOf_of_notMem h]
    exact mem_insert _ _

/-- **Shifting time.** The flow of the shifted field `u ↦ X (u + θ)` from time `s` to time `t` is
the flow of `X` from `s + θ` to `t + θ`. Both sides take the junk value `x` outside the domains of
the flows, which correspond by `TauCeti.mem_timeDependentFlowDomain_comp_add_right_iff`. -/
theorem timeDependentFlowOf_comp_add_right (θ s t : ℝ) (x : M) :
    timeDependentFlowOf (fun u ↦ X (u + θ)) s t x = timeDependentFlowOf X (s + θ) (t + θ) x := by
  rw [timeDependentFlowOf_def, timeDependentFlowOf_def, add_sub_add_right_eq_sub]
  have heq := (Diffeomorph.addRightProd I M 1 θ).apply_flowOf one_ne_zero
    (contMDiff_timeDependentSuspensionField hX) (mfderiv_clockShift X θ) (t - s) (s, x)
  simpa only [Diffeomorph.addRightProd_apply] using congrArg Prod.snd heq

/-- On a boundaryless manifold with complete model space, the time-dependent flow of a
`C¹` field has open domain. -/
theorem isOpen_timeDependentFlowDomain [BoundarylessManifold I M] [CompleteSpace E] :
    IsOpen (timeDependentFlowDomain X) :=
  (isOpen_flowDomain (contMDiff_timeDependentSuspensionField hX)).preimage (by fun_prop)

/-- **Trajectories of two fields which agree where the trajectories meet.**
On a Hausdorff manifold let `X` and `Y` be jointly `C¹` fields and `J` a preconnected set of
times at all of which the flow of `X` from `(s, x)` and the flow of `Y` from `(s', y)` are defined.
Suppose that whenever the two trajectories meet at a time `u ∈ J`, the fields `X` and `Y` agree near
that time and point. If the trajectories meet at one time of `J`, they agree at every time of `J`.
The two initial times may be different. -/
theorem timeDependentFlowOf_eq_timeDependentFlowOf_of_eventuallyEq
    {Y : ℝ → (x : M) → TangentSpace I x}
    (hY : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M)))
    {J : Set ℝ} (hJ : IsPreconnected J) {s' : ℝ} {y : M}
    (hx : ∀ u ∈ J, ((s, u), x) ∈ timeDependentFlowDomain X)
    (hy : ∀ u ∈ J, ((s', u), y) ∈ timeDependentFlowDomain Y)
    (hXY : ∀ u ∈ J, timeDependentFlowOf X s u x = timeDependentFlowOf Y s' u y →
      ∀ᶠ q : ℝ × M in 𝓝 (u, timeDependentFlowOf X s u x), X q.1 q.2 = Y q.1 q.2)
    {u₀ : ℝ} (hu₀ : u₀ ∈ J) (h₀ : timeDependentFlowOf X s u₀ x = timeDependentFlowOf Y s' u₀ y) :
    ∀ u ∈ J, timeDependentFlowOf X s u x = timeDependentFlowOf Y s' u y := by
  -- Where the trajectories meet at a time of `J`, they agree near that time: both solve the
  -- equation of `X` there, since `Y = X` along the trajectory of `Y` near the meeting point.
  have hloc (u : ℝ) (hu : u ∈ J)
      (hfg : timeDependentFlowOf X s u x = timeDependentFlowOf Y s' u y) :
      (fun v ↦ timeDependentFlowOf X s v x) =ᶠ[𝓝 u] fun v ↦ timeDependentFlowOf Y s' v y := by
    have hfd : ∀ᶠ v in 𝓝 u, ((s, v), x) ∈ timeDependentFlowDomain X :=
      let ⟨_, _, _, ht, hdom⟩ := exists_Ioo_of_mem_timeDependentFlowDomain (hx u hu)
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun _ ↦ hdom _
    have hgd : ∀ᶠ v in 𝓝 u, ((s', v), y) ∈ timeDependentFlowDomain Y :=
      let ⟨_, _, _, ht, hdom⟩ := exists_Ioo_of_mem_timeDependentFlowDomain (hy u hu)
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun _ ↦ hdom _
    have hgXY : ∀ᶠ v in 𝓝 u, X v (timeDependentFlowOf Y s' v y) =
        Y v (timeDependentFlowOf Y s' v y) := by
      have hc : ContinuousAt (fun v ↦ (v, timeDependentFlowOf Y s' v y)) u :=
        continuousAt_id.prodMk (hasMFDerivAt_timeDependentFlowOf hY (hy u hu)).continuousAt
      have h := hXY u hu hfg
      rw [hfg] at h
      exact hc.preimage_mem_nhds h
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hfd.and (hgd.and hgXY))
    have hball' (v : ℝ) (hv : v ∈ Ioo (u - ε) (u + ε)) := hball v (by
      rw [Real.ball_eq_Ioo]
      exact hv)
    have hf' (v : ℝ) (hv : v ∈ Ioo (u - ε) (u + ε)) :=
      hasMFDerivAt_timeDependentFlowOf hX (hball' v hv).1
    have hg' (v : ℝ) (hv : v ∈ Ioo (u - ε) (u + ε)) :
        HasMFDerivAt 𝓘(ℝ, ℝ) I (fun w ↦ timeDependentFlowOf Y s' w y) v
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X v (timeDependentFlowOf Y s' v y))) := by
      rw [(hball' v hv).2.2]
      exact hasMFDerivAt_timeDependentFlowOf hY (hball' v hv).2.1
    have hu' : u ∈ Ioo (u - ε) (u + ε) := ⟨by linarith, by linarith⟩
    filter_upwards [Ioo_mem_nhds (by linarith : u - ε < u) (by linarith : u < u + ε)] with v hv
    rw [← timeDependentFlowOf_eq_of_hasMFDerivAt hX hf' hu' hv,
      ← timeDependentFlowOf_eq_of_hasMFDerivAt hX hg' hu' hv, hfg]
  -- The times near which the trajectories agree form an open set meeting `J`, and closed in `J`
  -- by continuity, so it contains the preconnected set `J`.
  have hJS : J ⊆ {u | (fun v ↦ timeDependentFlowOf X s v x) =ᶠ[𝓝 u]
      fun v ↦ timeDependentFlowOf Y s' v y} := by
    refine hJ.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨u₀, hu₀, hloc u₀ hu₀ h₀⟩ fun u ⟨hu, huJ⟩ ↦ hloc u huJ ?_
    exact tendsto_nhds_unique_of_frequently_eq
      (hasMFDerivAt_timeDependentFlowOf hX (hx u huJ)).continuousAt
      (hasMFDerivAt_timeDependentFlowOf hY (hy u huJ)).continuousAt
      ((mem_closure_iff_frequently.1 hu).mono fun _ hv ↦ hv.self_of_nhds)
  exact fun u hu ↦ (hJS hu).self_of_nhds

end Flow

/-- The suspension of an autonomous field adjoins the integral of the constant function one. -/
theorem timeDependentSuspensionField_const (v : (x : M) → TangentSpace I x) :
    timeDependentSuspensionField (fun _ ↦ v) = integralField v (fun _ ↦ (1 : ℝ)) := by
  funext p
  rw [integralField_apply]
  rfl

/-- An autonomous field has a solution from `s` to `t` exactly when it has one for the elapsed
time `t - s`. No regularity or uniqueness is needed. -/
@[simp] theorem mem_timeDependentFlowDomain_const_iff {v : (x : M) → TangentSpace I x} :
    ((s, t), x) ∈ timeDependentFlowDomain (fun _ ↦ v) ↔ (t - s, x) ∈ flowDomain v := by
  rw [mem_timeDependentFlowDomain, timeDependentSuspensionField_const,
    mem_flowDomain_integralField_iff continuous_const]

/-- On a Hausdorff manifold, the time-dependent flow of an autonomous `C¹` field agrees
with its maximal flow at the elapsed time. Both maps fix points outside the domain. -/
theorem timeDependentFlowOf_const_eq_flowOf [T2Space M] [IsManifold I 1 M]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (s t : ℝ) :
    timeDependentFlowOf (fun _ ↦ v) s t = flowOf v (t - s) := by
  funext x
  by_cases h : (t - s, x) ∈ flowDomain v
  · rw [timeDependentFlowOf_def, timeDependentSuspensionField_const]
    exact congrArg Prod.snd (flowOf_integralField hv (continuous_const (y := (1 : ℝ))) h s)
  · rw [timeDependentFlowOf_of_notMem (mt mem_timeDependentFlowDomain_const_iff.mp h),
      flowOf_of_notMem h]

/-- Starting an autonomous field at time zero recovers its entire flow.
This form allows rewriting under derivatives in time or in the initial value. -/
theorem timeDependentFlowOf_const_zero_eq_flowOf [T2Space M] [IsManifold I 1 M]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    timeDependentFlowOf (fun _ ↦ v) 0 = flowOf v := by
  funext t
  rw [timeDependentFlowOf_const_eq_flowOf hv, sub_zero]

/-- For an autonomous C¹ field `v` on a Hausdorff manifold, flowing the field `c • v` from
time `s` to time `t` gives the time-`(t - s) * c` map of `v`, including when `c = 0` and outside
the domains of definition. -/
theorem timeDependentFlowOf_const_smul [T2Space M] [IsManifold I 1 M]
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (c s t : ℝ) :
    timeDependentFlowOf (fun _ ↦ c • v) s t = flowOf v ((t - s) * c) := by
  rw [timeDependentFlowOf_const_eq_flowOf (ContMDiff.const_smul_section (a := c) hv),
    flowOf_smul hv]

section Reversal

variable {X' : ℝ → (x : M) → TangentSpace I x} {θ : ℝ}

private theorem coe_clockReflection (θ : ℝ) :
    ⇑((Diffeomorph.subLeft ℝ 1 θ).prodCongr (Diffeomorph.refl I M 1)) =
      Prod.map (fun u : ℝ ↦ θ - u) (id : M → M) := by
  funext p
  exact Prod.ext (Diffeomorph.subLeft_apply _ _) rfl

/-- Clock reflection sends the suspension of the reversed field to minus the original
suspension. -/
private theorem mfderiv_clockReflection (hX'X : ∀ u y, X' u y = -X (θ - u) y) (p : ℝ × M) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I)
      ((Diffeomorph.subLeft ℝ 1 θ).prodCongr (Diffeomorph.refl I M 1)) p
      (timeDependentSuspensionField X' p) =
        ((-1 : ℝ) • timeDependentSuspensionField X)
          (((Diffeomorph.subLeft ℝ 1 θ).prodCongr (Diffeomorph.refl I M 1)) p) := by
  have hd : MDifferentiable 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ ↦ θ - u) :=
    (contDiff_const.sub contDiff_id).contMDiff.mdifferentiable one_ne_zero
  rw [coe_clockReflection, mfderiv_prodMap (hd p.1) mdifferentiableAt_id, mfderiv_id,
    mfderiv_eq_fderiv, fderiv_const_sub, fderiv_fun_id]
  change (- (1 : ℝ), X' p.1 p.2) = _
  rw [hX'X, neg_one_smul]
  rfl

/-- **Time reversal preserves the domain.** If `X' u = -X (θ - u)`, the flow of `X'` from
`s` to `t` is defined at `x` exactly when the flow of `X` from `θ - s` to `θ - t` is. -/
theorem mem_timeDependentFlowDomain_sub_iff (hX'X : ∀ u y, X' u y = -X (θ - u) y) :
    ((s, t), x) ∈ timeDependentFlowDomain X' ↔
      ((θ - s, θ - t), x) ∈ timeDependentFlowDomain X := by
  rw [mem_timeDependentFlowDomain, mem_timeDependentFlowDomain]
  have h := ((Diffeomorph.subLeft ℝ 1 θ).prodCongr
    (Diffeomorph.refl I M 1)).mem_flowDomain_apply_iff one_ne_zero
    (mfderiv_clockReflection hX'X) (t := t - s) (x := (s, x))
  rw [← h, mem_flowDomain_smul_iff, mul_neg_one, neg_sub, sub_sub_sub_cancel_left,
    coe_clockReflection, or_iff_right (by norm_num : (-1 : ℝ) ≠ 0)]
  rfl

/-- **Reversing time.** For a jointly C¹ field `X` on a Hausdorff manifold, flowing the
reversed field `X' u = -X (θ - u)` from `s` to `t` gives the flow of `X` from `θ - s` to `θ - t`.
The equality holds also outside the corresponding domains. -/
theorem timeDependentFlowOf_eq_timeDependentFlowOf_sub [T2Space M] [IsManifold I 1 M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hX'X : ∀ u y, X' u y = -X (θ - u) y) (s t : ℝ) :
    timeDependentFlowOf X' s t = timeDependentFlowOf X (θ - s) (θ - t) := by
  funext x
  rw [timeDependentFlowOf_def, timeDependentFlowOf_def, sub_sub_sub_cancel_left]
  have hv := contMDiff_timeDependentSuspensionField hX
  have h := ((Diffeomorph.subLeft ℝ 1 θ).prodCongr (Diffeomorph.refl I M 1)).apply_flowOf
    one_ne_zero (ContMDiff.const_smul_section (a := (-1 : ℝ)) hv)
    (mfderiv_clockReflection hX'X) (t - s) (s, x)
  rw [flowOf_smul hv, mul_neg_one, neg_sub, coe_clockReflection] at h
  have hpt := congrArg Prod.snd h
  exact hpt

end Reversal

/-- On a complete normed model space, the time-dependent flow of a `C^n` field, `1 ≤ n`, is
jointly `C^n` in
the initial time, the final time and the initial point on its domain. -/
theorem contMDiffOn_timeDependentFlowOf [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I 1 M] {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I n
      (fun p : (ℝ × ℝ) × M ↦ timeDependentFlowOf X p.1.1 p.1.2 p.2)
      (timeDependentFlowDomain X) := by
  have hflow := contMDiffOn_flowOf hn (contMDiff_timeDependentSuspensionField hX)
  have hs : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) n
      (fun p : (ℝ × ℝ) × M ↦ p.1.1) :=
    contMDiff_fst.comp contMDiff_fst
  have ht : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) n
      (fun p : (ℝ × ℝ) × M ↦ p.1.2) :=
    contMDiff_snd.comp contMDiff_fst
  have hg : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) n
      (fun p : (ℝ × ℝ) × M ↦ (p.1.2 - p.1.1, (p.1.1, p.2))) :=
    (ht.sub hs).prodMk (hs.prodMk contMDiff_snd)
  exact contMDiff_snd.comp_contMDiffOn (hflow.comp hg.contMDiffOn fun _ hp ↦ hp)

/-- On a complete normed model space, let `X` be a jointly `C^n` field, `1 ≤ n`, and let `σ`, `τ`
and `c` be `C^n` at `z`, with the flow from `(σ z, c z)` defined at time `τ z`. Then
`y ↦ timeDependentFlowOf X (σ y) (τ y) (c y)` is `C^n` at `z`. -/
theorem contMDiffAt_timeDependentFlowOf_comp [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I 1 M] {n : ℕ∞} (hn : 1 ≤ n)
    [IsManifold I n M] {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {σ τ : N → ℝ} {c : N → M} {z : N} (hσ : ContMDiffAt J 𝓘(ℝ, ℝ) n σ z)
    (hτ : ContMDiffAt J 𝓘(ℝ, ℝ) n τ z) (hc : ContMDiffAt J I n c z)
    (h : ((σ z, τ z), c z) ∈ timeDependentFlowDomain X) :
    ContMDiffAt J I n (fun y ↦ timeDependentFlowOf X (σ y) (τ y) (c y)) z := by
  have hflow : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I n
      (fun p : (ℝ × ℝ) × M ↦ timeDependentFlowOf X p.1.1 p.1.2 p.2) ((σ z, τ z), c z) :=
    (contMDiffOn_timeDependentFlowOf hn hX).contMDiffAt
      ((isOpen_timeDependentFlowDomain (hX.of_le (by exact_mod_cast hn))).mem_nhds h)
  exact hflow.comp (f := fun y ↦ ((σ y, τ y), c y)) z ((hσ.prodMk hτ).prodMk hc)

/-- On a complete normed model space, the time map of the time-dependent flow of a jointly `C^n`
field, `1 ≤ n`, is `C^n` at every point at which it is defined. -/
theorem contMDiffAt_timeDependentFlowOf [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I 1 M] {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    ContMDiffAt I I n (timeDependentFlowOf X s t) x :=
  contMDiffAt_timeDependentFlowOf_comp hn hX contMDiffAt_const contMDiffAt_const contMDiffAt_id h

/-- On a complete normed model space, the maps of the time-dependent flow of a `C^n` field,
`1 ≤ n`, from a fixed initial time `s` form a family which is jointly `C^n` in the final time and
the point at every point of the domain. -/
theorem contMDiffAt_uncurry_timeDependentFlowOf [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I 1 M] {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I n (Function.uncurry (timeDependentFlowOf X s)) (t, x) :=
  contMDiffAt_timeDependentFlowOf_comp hn hX contMDiffAt_const contMDiffAt_fst contMDiffAt_snd h

/-- **Solutions of a `C^n` time-dependent equation are `C^n`.** On a complete normed model space, a
curve `γ` with `γ' u = X u (γ u)` on an open interval is `C^n` there when the time-dependent field
`X` is jointly `C^n`, `1 ≤ n`: on the interval it is the curve of the time-dependent flow through
any of its points. -/
theorem contMDiffOn_of_contMDiff_of_hasMFDerivAt_timeDependent [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I 1 M] {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {γ : ℝ → M} {a b : ℝ}
    (hγ : ∀ u ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u)))) :
    ContMDiffOn 𝓘(ℝ, ℝ) I n γ (Ioo a b) := by
  have hX₁ := hX.of_le (m := 1) (by exact_mod_cast hn)
  intro t ht
  have hflow : ContMDiffOn 𝓘(ℝ, ℝ) I n (fun u ↦ timeDependentFlowOf X t u (γ t)) (Ioo a b) :=
    (contMDiffOn_timeDependentFlowOf hn hX).comp
      ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const).contMDiffOn
      fun u hu ↦ mem_timeDependentFlowDomain_of_hasMFDerivAt hγ ht hu
  exact (hflow.congr fun u hu ↦ (timeDependentFlowOf_eq_of_hasMFDerivAt hX₁ hγ ht hu).symm) t ht

/-- In finite dimensions, for a jointly `C¹` time-dependent field, a compact set `T` of times and
an open set `U ⊆ ℝ × M`, the points `x` whose trajectory from time `s` is defined at every time
`u ∈ T` and passes through `U` at that time, `(u, φ_{s,u} x) ∈ U`, form an open set. -/
theorem isOpen_setOf_forall_timeDependentFlowOf_mem [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I 1 M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {T : Set ℝ} (hT : IsCompact T) {U : Set (ℝ × M)} (hU : IsOpen U) (s : ℝ) :
    IsOpen {x | ∀ u ∈ T, ((s, u), x) ∈ timeDependentFlowDomain X ∧
      (u, timeDependentFlowOf X s u x) ∈ U} := by
  -- The pairs `(x, u)` whose trajectory from time `s` reaches time `u` inside `U` form an open set.
  have hD : IsOpen ((fun p : M × ℝ ↦ ((s, p.2), p.1)) ⁻¹' timeDependentFlowDomain X) :=
    (isOpen_timeDependentFlowDomain hX).preimage (by fun_prop)
  have hF : ContinuousOn (fun p : M × ℝ ↦ (p.2, timeDependentFlowOf X s p.2 p.1))
      ((fun p : M × ℝ ↦ ((s, p.2), p.1)) ⁻¹' timeDependentFlowDomain X) :=
    continuousOn_snd.prodMk ((contMDiffOn_timeDependentFlowOf le_rfl hX).continuousOn.comp
      (by fun_prop : Continuous fun p : M × ℝ ↦ ((s, p.2), p.1)).continuousOn fun _ hp ↦ hp)
  have hA := hF.isOpen_inter_preimage hD hU
  -- By compactness of `T`, the condition at all times of `T` is open in `x`.
  exact isOpen_iff_mem_nhds.2 fun x hx ↦ hT.eventually_forall_of_forall_eventually
    fun u hu ↦ hA.mem_nhds ⟨(hx u hu).1, (hx u hu).2⟩

/-- Every triple `((s, s), x)` lies in the domain of the time-dependent flow. -/
theorem mem_timeDependentFlowDomain_self [CompleteSpace E] [IsManifold I 1 M]
    [BoundarylessManifold I M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) (s : ℝ) (x : M) :
    ((s, s), x) ∈ timeDependentFlowDomain X := by
  rw [mem_timeDependentFlowDomain, sub_self]
  exact mem_flowDomain_zero (contMDiff_timeDependentSuspensionField hX (s, x))

/-- On a complete normed model space, each map of the time-dependent flow of a `C¹` field is
differentiable at every point at which it is defined. -/
theorem mdifferentiableAt_timeDependentFlowOf [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I 1 M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    MDifferentiableAt I I (timeDependentFlowOf X s t) x :=
  (contMDiffAt_timeDependentFlowOf le_rfl hX h).mdifferentiableAt one_ne_zero

/-- Near a point of the domain of the flow from time `s`, the trajectories through the points of
a continuous family of initial points solve the field equation at time `t`. -/
theorem eventually_curveVelocity_timeDependentFlowOf_eq [CompleteSpace E] [T2Space M]
    [IsManifold I 1 M] [BoundarylessManifold I M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {α : Type*} [TopologicalSpace α] {c : α → M} {q : α} (hc : ContinuousAt c q)
    (h : ((s, t), c q) ∈ timeDependentFlowDomain X) :
    ∀ᶠ r in 𝓝 q, curveVelocity I (fun u ↦ timeDependentFlowOf X s u (c r)) t =
      X t (timeDependentFlowOf X s t (c r)) := by
  filter_upwards [(continuousAt_const.prodMk hc).preimage_mem_nhds
    ((isOpen_timeDependentFlowDomain hX).mem_nhds h)] with r hr
  exact curveVelocity_timeDependentFlowOf hX hr

/-- The transverse velocity of the trajectories through a curve `c` of initial points is the
derivative of the flow applied to the velocity of the curve, at a parameter `q` where `c` is
differentiable and the flow from `(s, c q)` is defined at time `t`. -/
theorem curveVelocity_timeDependentFlowOf_comp [CompleteSpace E] [T2Space M] [IsManifold I 1 M]
    [BoundarylessManifold I M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {c : ℝ → M} {q : ℝ} (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c q)
    (h : ((s, t), c q) ∈ timeDependentFlowDomain X) :
    curveVelocity I (fun a ↦ timeDependentFlowOf X s t (c a)) q =
      mfderiv I I (timeDependentFlowOf X s t) (c q) (curveVelocity I c q) := by
  simpa only [curveVelocityWithin_univ, Function.comp_def] using
    curveVelocityWithin_map (mdifferentiableAt_timeDependentFlowOf hX h) uniqueDiffWithinAt_univ
      hc.mdifferentiableWithinAt

/-- A jointly `C¹` time-dependent field on a finite-dimensional boundaryless manifold has a
local flow through every time and point. The solution through `(s, x)` starts at `x` at time `s`
and solves the nonautonomous equation for all times sufficiently close to `s`. -/
theorem exists_timeDependentFlow [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I 1 M] [BoundarylessManifold I M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) (s : ℝ) (x : M) :
    ∃ (U : Set (ℝ × M)) (Ψ : ℝ → ℝ × M → M), IsOpen U ∧ (s, x) ∈ U ∧
      (∀ p ∈ U, Ψ p.1 p = p.2) ∧
      ∀ p ∈ U, ∀ᶠ t in 𝓝 p.1, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ Ψ u p) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Ψ t p))) := by
  refine ⟨univ, fun t p ↦ timeDependentFlowOf X p.1 t p.2, isOpen_univ, mem_univ _,
    fun p _ ↦ timeDependentFlowOf_self X p.1 p.2, fun p _ ↦ ?_⟩
  have hdom : ∀ᶠ t in 𝓝 p.1, ((p.1, t), p.2) ∈ timeDependentFlowDomain X :=
    (by fun_prop : Continuous (fun t : ℝ ↦ ((p.1, t), p.2))).continuousAt.preimage_mem_nhds
      ((isOpen_timeDependentFlowDomain hX).mem_nhds (mem_timeDependentFlowDomain_self hX _ _))
  exact hdom.mono fun _ ht ↦ hasMFDerivAt_timeDependentFlowOf hX ht

/-- Extend the suspended constant solution on a closed interval by local solutions at its
endpoints. This construction uses only local existence, so it does not require separation. -/
private theorem exists_isMIntegralCurveOn_eq_clock_const_on_uIcc [CompleteSpace E]
    [IsManifold I 1 M] [BoundarylessManifold I M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {x : M} (s t : ℝ) (hx : ∀ u ∈ uIcc s t, X u x = 0) :
    ∃ (γ : ℝ → ℝ × M) (l r : ℝ), (0 : ℝ) ∈ Ioo l r ∧ t - s ∈ Ioo l r ∧
      γ 0 = (s, x) ∧ γ (t - s) = (t, x) ∧
      IsMIntegralCurveOn γ (timeDependentSuspensionField X) (Ioo l r) := by
  let a := min s t
  let b := max s t
  have hab : a ≤ b := min_le_max
  -- Normalize the initial time once, shared by domain membership and stationarity.
  suffices ∃ (γ : ℝ → ℝ × M) (l r : ℝ), l < a ∧ b < r ∧
      (∀ u ∈ Icc a b, γ u = (u, x)) ∧
      IsMIntegralCurveOn γ (timeDependentSuspensionField X) (Ioo l r) by
    obtain ⟨γ, l, r, hl, hr, hγx, hγ⟩ := this
    refine ⟨fun u ↦ γ (u + s), l - s, r - s,
      ⟨by dsimp [a] at hl; linarith [min_le_left s t],
        by dsimp [b] at hr; linarith [le_max_left s t]⟩,
      ⟨by dsimp [a] at hl; linarith [min_le_right s t],
        by dsimp [b] at hr; linarith [le_max_right s t]⟩,
      by simpa using hγx s left_mem_uIcc,
      by simpa using hγx t right_mem_uIcc, ?_⟩
    exact (hγ.comp_add s).mono fun u hu ↦
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
  -- Glue local suspension solutions onto the lifted constant segment at both endpoints.
  have hW := contMDiff_timeDependentSuspensionField hX
  obtain ⟨w, hw, ε, hε, hf⟩ := exists_mem_nhds_forall_exists_isMIntegralCurveOn_Ioo
    (x₀ := (a, x)) hW.contMDiffAt
  obtain ⟨f, hfa, hf⟩ := hf a (a, x) (mem_of_mem_nhds hw)
  obtain ⟨w, hw, η, hη, hg⟩ := exists_mem_nhds_forall_exists_isMIntegralCurveOn_Ioo
    (x₀ := (b, x)) hW.contMDiffAt
  obtain ⟨g, hgb, hg⟩ := hg b (b, x) (mem_of_mem_nhds hw)
  let γ : ℝ → ℝ × M := fun u ↦ if u ≤ a then f u else if u ≤ b then (u, x) else g u
  refine ⟨γ, a - ε, b + η, by linarith, by linarith, ?_, ?_⟩
  · intro u hu
    dsimp only [γ]
    split_ifs with hua hub
    · rw [le_antisymm hua hu.1, hfa]
    · rfl
    · exact (hub hu.2).elim
  · intro u hu
    apply HasMFDerivAt.hasMFDerivWithinAt
    apply Manifold.hasMFDerivAt_if_le (c := a)
      (L := fun _ p ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (timeDependentSuspensionField X p))
    · rw [hfa, ite_eq_left hab]
    · intro hua
      exact (hf.isMIntegralCurveAt (Ioo_mem_nhds hu.1 (by linarith))).hasMFDerivAt
    · intro hau
      apply Manifold.hasMFDerivAt_if_le (c := b)
        (L := fun _ p ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (timeDependentSuspensionField X p))
      · exact hgb.symm
      · intro hub
        have hconst := (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) u).prodMk
          (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) x u)
        exact hconst.congr_mfderiv (by
          simp only [timeDependentSuspensionField, hx u ⟨hau, hub⟩]
          apply ContinuousLinearMap.ext
          intro v
          apply Prod.ext
          · exact (mul_one (M := ℝ) v).symm
          -- Evaluate the scalar map before acting on the spatial tangent fibre.
          · change (0 : TangentSpace I x) =
              ((1 : ℝ →L[ℝ] ℝ) v) • (0 : TangentSpace I x)
            exact (smul_zero _).symm)
      · intro hbu
        exact (hg.isMIntegralCurveAt (Ioo_mem_nhds (by linarith) hu.2)).hasMFDerivAt

/-- A point where the field vanishes throughout the closed interval between `s` and `t` belongs
to the domain of the time-dependent flow from `s` to `t`. No stationarity outside that interval
is required. -/
theorem mem_timeDependentFlowDomain_of_forall_mem_uIcc_eq_zero [CompleteSpace E]
    [IsManifold I 1 M] [BoundarylessManifold I M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {x : M} (s t : ℝ) (hx : ∀ u ∈ uIcc s t, X u x = 0) :
    ((s, t), x) ∈ timeDependentFlowDomain X := by
  obtain ⟨γ, l, r, h0, ht, hγ0, -, hγ⟩ :=
    exists_isMIntegralCurveOn_eq_clock_const_on_uIcc hX s t hx
  rw [mem_timeDependentFlowDomain, mem_flowDomain]
  exact hγ.subset_maximalIntegralCurveInterval h0 hγ0 ht

/-- The time-dependent flow from `s` to `t` fixes a point where the field vanishes throughout
the closed interval between those times. -/
theorem timeDependentFlowOf_eq_self_of_forall_mem_uIcc_eq_zero [CompleteSpace E] [T2Space M]
    [IsManifold I 1 M] [BoundarylessManifold I M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {x : M} (s t : ℝ) (hx : ∀ u ∈ uIcc s t, X u x = 0) :
    timeDependentFlowOf X s t x = x := by
  obtain ⟨γ, l, r, h0, ht, hγ0, hγt, hγ⟩ :=
    exists_isMIntegralCurveOn_eq_clock_const_on_uIcc hX s t hx
  have heq := hγ.eqOn_maximalIntegralCurve (contMDiff_timeDependentSuspensionField hX)
    h0 hγ0 ht
  rw [timeDependentFlowOf_def, flowOf_apply, heq, hγt]

end TauCeti
