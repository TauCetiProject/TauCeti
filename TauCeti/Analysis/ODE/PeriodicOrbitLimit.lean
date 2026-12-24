/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.ODE.Regularity
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Topology.MetricSpace.Pseudo.Basic
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# The defect of the loops of a map on a cylinder

Let `X : ℝ → V → V` be a continuous time-dependent vector field on a real normed space, and let
`u : ℝ × ℝ → V` be a `C¹` map on the half-cylinder `s > a`. Measure how far the loop at `s` is from
solving `x' = X(t, x)` by the *defect* `∂_t u(s, t) - X(t, u(s, t))` (`TauCeti.sliceDefect`).
Along each loop, `u(s, t₂) - u(s, t₁)` is the integral of `X(t, u(s, t))` plus the integral of the
defect (`TauCeti.sub_eq_integral_add_integral_sliceDefect`). The defect only involves the
`t`-derivative of `u`, so the reflected map `(s, t) ↦ u(-s, t)` has the same loops and the same
squared defect integral (`TauCeti.setLIntegral_norm_sq_sliceDefect_comp_neg_fst`), and a bound on
the derivative of `u` holds for it as well (`TauCeti.norm_fderiv_comp_neg_fst_le`).

If the distance of each loop to a fixed loop `x` is at most a constant times the `L¹` norm of its
defect, then `u - x` is square integrable wherever the defect is
(`TauCeti.integrableOn_norm_sub_sq_of_forall_norm_sub_le_mul_integral`).

This file contains the defect, its basic API and its asymptotics along an end. The accumulation
of loops with square-integrable defect at periodic orbits (at both ends) is in
`TauCeti.Analysis.ODE.PeriodicOrbitLimit.Accumulation`, and their convergence along a whole end
(positive or negative) and the estimates along necks are in
`TauCeti.Analysis.ODE.PeriodicOrbitLimit.Convergence`.

At an end along which the loops of `u` converge uniformly to a continuous loop `x`
and the defect tends uniformly to zero, the slice velocity `∂_t u` converges uniformly to
`t ↦ X(t, x(t))` (`TauCeti.tendstoUniformlyOn_fderiv_apply_of_sliceDefect`), so `u` and `∂_t u`
are bounded on the strip when this holds at both ends
(`TauCeti.exists_forall_norm_le_and_norm_fderiv_apply_le_of_sliceDefect`). Both conditions pass
from two `C¹` maps to every point `u + μ (u' - u)` of the segment between them
(`TauCeti.tendstoUniformlyOn_add_smul_sub_and_sliceDefect`), and the defect condition passes to
every continuous vector field that agrees with `X` along `x`
(`TauCeti.tendstoUniformlyOn_sliceDefect_of_apply_eq`). The defect also tends to zero when the loops
of `u` converge uniformly to a solution `x` and the derivatives of `u` to the derivative of the map
`(s, t) ↦ x(t)` (`TauCeti.tendstoUniformlyOn_sliceDefect_of_fderiv`), in particular when both
converge at a rate, such as an exponential one
(`TauCeti.tendstoUniformlyOn_and_sliceDefect_of_norm_sub_le`), and it vanishes far along
an end where `u` agrees near every point with the map `(s, t) ↦ x(t)`
(`TauCeti.tendstoUniformly_and_sliceDefect_of_eventuallyEq`; in particular where `u` is that map
beyond a height, `TauCeti.tendstoUniformly_and_sliceDefect_of_forall_le_eq`), as the interpolating
cylinder `TauCeti.loopInterpolation x x'` between two solutions does at both ends
(`TauCeti.tendstoUniformlyOn_loopInterpolation`). These are the asymptotics
along which the linearized Floer operator is deformed. The defect at a point only depends on the
germ of the map there (`Filter.EventuallyEq.sliceDefect_eq`), so the defect condition read through
a continuous chart also passes to every map that agrees with `u` near the far part of the end
(`TauCeti.tendstoUniformlyOn_sliceDefect_comp_of_eventuallyEq`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, the convergence of finite-energy Floer trajectories to periodic
  orbits.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, the chapter on Floer
  homology.
-/

public section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal UniformConvergence

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : ℝ → V → V} {u : ℝ × ℝ → V} {a : ℝ}


/-- If a map is continuous on a set `U` containing the line `{s} × ℝ`, its loop `t ↦ f(s, t)` is
continuous. -/
theorem continuous_slice_of_continuousOn {Y : Type*} [TopologicalSpace Y] {f : ℝ × ℝ → Y}
    {U : Set (ℝ × ℝ)} (hf : ContinuousOn f U) {s : ℝ} (hsU : ∀ t, (s, t) ∈ U) :
    Continuous fun t ↦ f (s, t) :=
  hf.comp_continuous (continuous_const.prodMk continuous_id) hsU

/-- The defect `∂_t u(z) - X(t, u(z))` of a map `u` from solving the time-dependent equation
`x' = X(t, x)` along its `t`-slices, at `z = (s, t)`. -/
noncomputable def sliceDefect (X : ℝ → V → V) (u : ℝ × ℝ → V) (z : ℝ × ℝ) : V :=
  fderiv ℝ u z (0, 1) - X z.2 (u z)

theorem sliceDefect_def (X : ℝ → V → V) (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    sliceDefect X u z = fderiv ℝ u z (0, 1) - X z.2 (u z) :=
  (rfl)

/-- The slice defect of the translate `y ↦ v (y - (a, 0))` of a map `v` in `s` at `z` is the slice
defect of `v` at `z - (a, 0)`. -/
@[simp]
theorem sliceDefect_comp_sub_fst (X : ℝ → V → V) (v : ℝ × ℝ → V) (a : ℝ) (z : ℝ × ℝ) :
    sliceDefect X (fun y ↦ v (y - (a, 0))) z = sliceDefect X v (z - (a, 0)) := by
  simp only [sliceDefect_def, sub_eq_add_neg, fderiv_comp_add_right, Prod.neg_mk, neg_zero,
    Prod.snd_add, add_zero]

/-- A map which agrees near `z` with the map `(s, t) ↦ x(t)` constant in `s`, where `x` solves
`x' = X(t, x)` at `t = z.2`, has vanishing defect at `z`. -/
theorem sliceDefect_eq_zero_of_eventuallyEq {x : ℝ → V} {z : ℝ × ℝ}
    (hx : HasDerivAt x (X z.2 (x z.2)) z.2) (hu : u =ᶠ[𝓝 z] fun w ↦ x w.2) :
    sliceDefect X u z = 0 := by
  have h : HasFDerivAt (fun w : ℝ × ℝ ↦ x w.2) _ z :=
    hx.hasFDerivAt.comp z (hasFDerivAt_snd (p := z))
  simp [sliceDefect_def, hu.fderiv_eq, hu.eq_of_nhds, h.fderiv]

/-- The slice defect of a map at `z` only depends on the germ of the map at `z`. -/
theorem _root_.Filter.EventuallyEq.sliceDefect_eq {v : ℝ × ℝ → V} {z : ℝ × ℝ}
    (h : u =ᶠ[𝓝 z] v) : sliceDefect X u z = sliceDefect X v z := by
  rw [sliceDefect_def, sliceDefect_def, h.fderiv_eq, h.eq_of_nhds]

/-- The map `(s, t) ↦ x(t)` constant in `s` along a solution of `x' = X(t, x)` has vanishing
defect. -/
theorem sliceDefect_comp_snd_eq_zero {x : ℝ → V} (hx : ∀ t, HasDerivAt x (X t (x t)) t) :
    sliceDefect X (fun w : ℝ × ℝ ↦ x w.2) = 0 :=
  funext fun z ↦ sliceDefect_eq_zero_of_eventuallyEq (hx z.2) EventuallyEq.rfl

/-- A map which, eventually along a filter `l` in `s`, agrees near every point `(s, t)` with the
map `(s, t) ↦ x(t)` constant in `s`, along a solution of `x' = X(t, x)`, has loops converging
uniformly to `x` along `l`, with slice defects tending uniformly to zero. -/
theorem tendstoUniformly_and_sliceDefect_of_eventuallyEq {l : Filter ℝ} {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (X t (x t)) t) (hu : ∀ᶠ s in l, ∀ t, u =ᶠ[𝓝 (s, t)] fun w ↦ x w.2) :
    TendstoUniformly (fun s t ↦ u (s, t)) x l ∧
      TendstoUniformly (fun s t ↦ sliceDefect X u (s, t)) 0 l :=
  ⟨tendstoUniformlyOn_univ.1 <| (tendstoUniformlyOn_const x l univ).congr
      (hu.mono fun _ hs t _ ↦ (hs t).eq_of_nhds.symm),
    tendstoUniformlyOn_univ.1 <| (tendstoUniformlyOn_const 0 l univ).congr
      (hu.mono fun _ hs t _ ↦ (sliceDefect_eq_zero_of_eventuallyEq (hx t) (hs t)).symm)⟩

/-- A map which beyond the height `T` is the map `(s, t) ↦ x(t)` constant in `s`, along a solution
of `x' = X(t, x)`, has loops converging uniformly to `x` as `s → ∞`, with slice defects tending
uniformly to zero. -/
theorem tendstoUniformly_and_sliceDefect_of_forall_le_eq {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (X t (x t)) t) {T : ℝ} (hu : ∀ z : ℝ × ℝ, T ≤ z.1 → u z = x z.2) :
    TendstoUniformly (fun s t ↦ u (s, t)) x atTop ∧
      TendstoUniformly (fun s t ↦ sliceDefect X u (s, t)) 0 atTop :=
  tendstoUniformly_and_sliceDefect_of_eventuallyEq hx
    ((eventually_gt_atTop T).mono fun s hs t ↦ by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (x := (s, t)) hs]
        with w hw
      exact hu w hw.le)

/-- The interpolating cylinder from `x` to `x'` has loops converging uniformly to `x` at `-∞` and
to `x'` at `+∞`, with slice defects for the vector fields of `x` and `x'` tending uniformly to
zero there. -/
theorem tendstoUniformlyOn_loopInterpolation {X' : ℝ → V → V} {x x' : ℝ → V}
    (hx : ∀ t, HasDerivAt x (X t (x t)) t) (hx' : ∀ t, HasDerivAt x' (X' t (x' t)) t) :
    (TendstoUniformlyOn (fun s t ↦ loopInterpolation x x' (s, t)) x atBot (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ sliceDefect X (loopInterpolation x x') (s, t)) 0 atBot
        (Icc 0 1)) ∧
    (TendstoUniformlyOn (fun s t ↦ loopInterpolation x x' (s, t)) x' atTop (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ sliceDefect X' (loopInterpolation x x') (s, t)) 0 atTop
        (Icc 0 1)) :=
  have hbot := tendstoUniformly_and_sliceDefect_of_eventuallyEq (u := loopInterpolation x x') hx
    ((eventually_lt_atBot 0).mono fun s hs t ↦
      eventuallyEq_loopInterpolation_of_fst_neg x x' (z := (s, t)) hs)
  have htop := tendstoUniformly_and_sliceDefect_of_eventuallyEq (u := loopInterpolation x x') hx'
    ((eventually_gt_atTop 1).mono fun s hs t ↦
      eventuallyEq_loopInterpolation_of_one_lt_fst x x' (z := (s, t)) hs)
  ⟨⟨hbot.1.tendstoUniformlyOn, hbot.2.tendstoUniformlyOn⟩,
    ⟨htop.1.tendstoUniformlyOn, htop.2.tendstoUniformlyOn⟩⟩

/-- If a map `v` agrees with `u` near the image under a continuous map `φ` of every point
`(s, t)` with `s > a`, then the slice defects of `v ∘ φ` tend uniformly to zero on a set of times as
`s → ∞` when those of `u ∘ φ` do: beyond `s = a` they are equal. -/
theorem tendstoUniformlyOn_sliceDefect_comp_of_eventuallyEq {φ : ℝ × ℝ → ℝ × ℝ}
    (hφ : Continuous φ) {v : ℝ × ℝ → V} {T : Set ℝ}
    (hvu : ∀ ζ : ℝ × ℝ, a < ζ.1 → v =ᶠ[𝓝 (φ ζ)] u)
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect X (u ∘ φ) (s, t)) 0 atTop T) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect X (v ∘ φ) (s, t)) 0 atTop T :=
  hδ.congr ((eventually_gt_atTop a).mono fun s hs t _ ↦
    have h : v ∘ φ =ᶠ[𝓝 (s, t)] u ∘ φ := (hvu (s, t) hs).comp_tendsto hφ.continuousAt
    h.sliceDefect_eq.symm)

/-- A map that is constant `x` near the image under a continuous map `φ` of every point `(s, t)`
with `s > a`, where the constant `x` solves `x' = X(t, x)`, has loops `t ↦ u(φ(s, t))` converging
uniformly to `x` as `s → ∞`, with the slice defects of `u ∘ φ` tending uniformly to zero. -/
theorem tendstoUniformly_and_sliceDefect_comp_of_eventuallyEq_const {x : V}
    (hx : ∀ t, HasDerivAt (fun _ ↦ x) (X t x) t) {φ : ℝ × ℝ → ℝ × ℝ} (hφ : Continuous φ)
    (hu : ∀ ζ : ℝ × ℝ, a < ζ.1 → u =ᶠ[𝓝 (φ ζ)] fun _ ↦ x) :
    TendstoUniformly (fun s t ↦ u (φ (s, t))) (fun _ ↦ x) atTop ∧
      TendstoUniformly (fun s t ↦ sliceDefect X (u ∘ φ) (s, t)) 0 atTop :=
  tendstoUniformly_and_sliceDefect_of_eventuallyEq (u := u ∘ φ) hx
    ((eventually_gt_atTop a).mono fun s hs t ↦ (hu (s, t) hs).comp_tendsto hφ.continuousAt)

/-- The defect of a map that is `C¹` on an open set `U` is continuous on `U`, for a continuous
vector field. -/
theorem continuousOn_sliceDefect {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hX : Continuous (uncurry X)) : ContinuousOn (sliceDefect X u) U :=
  ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).sub <|
    hX.comp_continuousOn (continuousOn_snd.prodMk hu.continuousOn)

/-- The defect along the loop at `s` of a map that is `C¹` on an open set containing the line
`{s} × ℝ` is continuous in `t`. -/
theorem continuous_sliceDefect_slice {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hX : Continuous (uncurry X)) {s : ℝ} (hsU : ∀ t, (s, t) ∈ U) :
    Continuous fun t ↦ sliceDefect X u (s, t) :=
  continuous_slice_of_continuousOn (continuousOn_sliceDefect hU hu hX) hsU

/-- The squared norm of the defect along the loop at `s` of a map that is `C¹` on an open set
containing the line `{s} × ℝ` is continuous in `t`. -/
theorem continuous_norm_sliceDefect_sq {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 1 u U) (hX : Continuous (uncurry X)) {s : ℝ} (hsU : ∀ t, (s, t) ∈ U) :
    Continuous fun t ↦ ‖sliceDefect X u (s, t)‖ ^ 2 :=
  (continuous_sliceDefect_slice hU hu hX hsU).norm.pow 2

/-- Along the loop at `s > a`, a map differentiable on the half-cylinder has `t`-derivative
`X(t, u(s, t))` plus the defect. -/
theorem hasDerivAt_slice_add_sliceDefect (hu : DifferentiableOn ℝ u (Ioi a ×ˢ univ)) {s : ℝ}
    (hs : a < s) (t : ℝ) :
    HasDerivAt (fun t ↦ u (s, t)) (X t (u (s, t)) + sliceDefect X u (s, t)) t := by
  rw [sliceDefect_def, add_sub_cancel]
  have hmem : (s, t) ∈ Ioi a ×ˢ (univ : Set ℝ) := ⟨hs, mem_univ t⟩
  exact hasDerivAt_slice_right (hu.differentiableAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem))

/-- Where `u` is differentiable, the defect is the derivative of the loop `t ↦ u(s, t)` minus the
vector field along it. -/
theorem sliceDefect_eq_deriv_sub {s t : ℝ} (hu : DifferentiableAt ℝ u (s, t)) :
    sliceDefect X u (s, t) = deriv (fun t ↦ u (s, t)) t - X t (u (s, t)) := by
  rw [sliceDefect_def, (hasDerivAt_slice_right hu).deriv]

/-- **The loops solve the integral equation up to the defect.** Along the loop at `s > a` of a
`C¹` map, `u(s, t₂) - u(s, t₁) = ∫_{t₁}^{t₂} X(t, u(s, t)) dt + ∫_{t₁}^{t₂} (∂_t u - X(t, u))`
after applying a continuous linear map `L` into a Banach space. When `V` is complete, `L` can be
the identity; in general, take the embedding of `V` into its completion. -/
theorem sub_eq_integral_add_integral_sliceDefect_map {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] (L : V →L[ℝ] W) (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ))
    (hX : Continuous (uncurry X)) {s : ℝ} (hs : a < s) (t₁ t₂ : ℝ) :
    L (u (s, t₂)) - L (u (s, t₁)) =
      (∫ t in t₁..t₂, L (X t (u (s, t)))) + ∫ t in t₁..t₂, L (sliceDefect X u (s, t)) := by
  have hXc : Continuous fun t ↦ L (X t (u (s, t))) :=
    L.continuous.comp
      (hX.comp (continuous_id.prodMk
        (continuous_slice_of_continuousOn hu.continuousOn fun t ↦ ⟨hs, mem_univ t⟩)))
  have hd : Continuous fun t ↦ L (sliceDefect X u (s, t)) :=
    L.continuous.comp (continuous_sliceDefect_slice (isOpen_Ioi.prod isOpen_univ) hu hX
      fun t ↦ ⟨hs, mem_univ t⟩)
  rw [← intervalIntegral.integral_add (hXc.intervalIntegrable _ _) (hd.intervalIntegrable _ _)]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ L (u (s, t)))
    (fun t _ ↦ ?_) ((hXc.add hd).intervalIntegrable _ _)).symm
  simpa only [Pi.add_apply, map_add, Function.comp_def] using L.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_slice_add_sliceDefect (hu.differentiableOn one_ne_zero) hs t)

/-- **The loops solve the integral equation up to the defect.** Along the loop at `s > a` of a
`C¹` map into a Banach space, `u(s, t₂) - u(s, t₁) = ∫_{t₁}^{t₂} X(t, u(s, t)) dt +
∫_{t₁}^{t₂} (∂_t u - X(t, u))`. -/
theorem sub_eq_integral_add_integral_sliceDefect [CompleteSpace V]
    (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ)) (hX : Continuous (uncurry X)) {s : ℝ} (hs : a < s)
    (t₁ t₂ : ℝ) :
    u (s, t₂) - u (s, t₁) =
      (∫ t in t₁..t₂, X t (u (s, t))) + ∫ t in t₁..t₂, sliceDefect X u (s, t) := by
  simpa using
    sub_eq_integral_add_integral_sliceDefect_map (ContinuousLinearMap.id ℝ V) hu hX hs t₁ t₂

section Reflection

open LinearIsometryEquiv (negFst)

/-- A map `C^n` on the half-cylinder `(-∞, a) × T` reflects to a map `C^n` on
`(-a, ∞) × T`. -/
theorem contDiffOn_comp_neg_fst {n : WithTop ℕ∞} {T : Set ℝ} (hu : ContDiffOn ℝ n u (Iio a ×ˢ T)) :
    ContDiffOn ℝ n (fun w ↦ u (-w.1, w.2)) (Ioi (-a) ×ˢ T) :=
  hu.comp ((negFst ℝ ℝ ℝ).contDiff.contDiffOn.congr fun w _ ↦
    (LinearIsometryEquiv.negFst_apply ℝ ℝ ℝ w).symm) fun _ hw ↦ ⟨neg_lt.1 hw.1, hw.2⟩

/-- A bound on the derivative of a map on the half-cylinder `(-∞, a) × T` holds for the reflected
map `(s, t) ↦ u(-s, t)` on `(-a, ∞) × T`: the reflection is an isometry of `ℝ × ℝ`. -/
theorem norm_fderiv_comp_neg_fst_le {C : ℝ} {T : Set ℝ}
    (hC : ∀ z ∈ Iio a ×ˢ T, ‖fderiv ℝ u z‖ ≤ C) :
    ∀ z ∈ Ioi (-a) ×ˢ T, ‖fderiv ℝ (fun w ↦ u (-w.1, w.2)) z‖ ≤ C := fun z hz ↦ by
  rw [fderiv_comp_neg_fst]
  exact (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ (negFst ℝ ℝ ℝ)).trans_le
    (hC _ ⟨neg_lt.1 hz.1, hz.2⟩)

/-- Reflecting the `s`-coordinate does not change the `t`-slices: the defect of
`(s, t) ↦ u(-s, t)` at `z` is the defect of `u` at `(-z.1, z.2)`. -/
@[simp]
theorem sliceDefect_comp_neg_fst {z : ℝ × ℝ} :
    sliceDefect X (fun w ↦ u (-w.1, w.2)) z = sliceDefect X u (-z.1, z.2) := by
  simp [sliceDefect_def, fderiv_comp_neg_fst]

/-- **The defect at the negative end.** Reflecting the `s`-coordinate turns the half-cylinder
`(-∞, a) × [0, 1]` into `(-a, ∞) × [0, 1]` and preserves the squared defect integral, so the
results on the half-cylinder `s > a` apply at the negative end of `u` through the reflected map
`(s, t) ↦ u(-s, t)`. -/
theorem setLIntegral_norm_sq_sliceDefect_comp_neg_fst :
    ∫⁻ z in Ioi (-a) ×ˢ Icc 0 1,
        ENNReal.ofReal (‖sliceDefect X (fun w ↦ u (-w.1, w.2)) z‖ ^ 2) =
      ∫⁻ z in Iio a ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) := by
  -- The reflection preserves Lebesgue measure and carries `(-a, ∞) × [0, 1]` onto
  -- `(-∞, a) × [0, 1]`.
  have hpre : negFst ℝ ℝ ℝ ⁻¹' (Iio a ×ˢ Icc 0 1) = Ioi (-a) ×ˢ Icc 0 1 := by
    ext z
    simp [neg_lt]
  simp_rw [sliceDefect_comp_neg_fst, ← LinearIsometryEquiv.negFst_apply ℝ]
  rw [← hpre]
  exact (LinearIsometryEquiv.measurePreserving_negFst volume volume).setLIntegral_comp_preimage_emb
    (negFst ℝ ℝ ℝ).toHomeomorph.measurableEmbedding
    (fun z ↦ ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2)) _

end Reflection

section SquareIntegrable

/-- **Square integrability from a slicewise estimate.** Let `S × [0, 1]` be a part of the cylinder
on which the defect `∂t u - X_t(u)` is square integrable, and suppose that each loop `u(s, ·)` with
`s ∈ S` is at distance at most `C ∫₀¹ ‖∂t u - X_t(u)‖ dt` from the loop `x`. Then `u - x` is square
integrable on `S × [0, 1]`. -/
theorem integrableOn_norm_sub_sq_of_forall_norm_sub_le_mul_integral
    {X : ℝ → V → V} (hX : Continuous (uncurry X)) (hu : ContDiff ℝ 1 u) {x : ℝ → V}
    (hx : Continuous x) {S : Set ℝ} (hS : MeasurableSet S) {C : ℝ}
    (h : ∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (s, t) - x t‖ ≤ C * ∫ τ in (0 : ℝ)..1, ‖sliceDefect X u (s, τ)‖)
    (hD : ∫⁻ z in S ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤) :
    IntegrableOn (fun z ↦ ‖u z - x z.2‖ ^ 2) (S ×ˢ Icc 0 1) := by
  have hDc : Continuous (sliceDefect X u) :=
    continuousOn_univ.1 (continuousOn_sliceDefect isOpen_univ hu.contDiffOn hX)
  have hc : Continuous fun z : ℝ × ℝ ↦ ‖u z - x z.2‖ ^ 2 :=
    ((hu.continuous.sub (hx.comp continuous_snd)).norm).pow 2
  have hmD : Measurable fun z ↦ ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) :=
    (hDc.norm.pow 2).measurable.ennreal_ofReal
  refine ⟨hc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (.of_forall fun z ↦ sq_nonneg _)).2 (lt_of_le_of_lt ?_
      (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C ^ 2)) hD.lt_top))⟩
  -- On each slice, the Cauchy–Schwarz inequality bounds `‖u - x‖²` by `C² ∫₀¹ ‖∂t u - X(u)‖²`.
  have hslice (s : ℝ) (hs : s ∈ S) : ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (‖u (s, t) - x t‖ ^ 2) ≤
      ENNReal.ofReal (C ^ 2) *
        ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (‖sliceDefect X u (s, t)‖ ^ 2) := by
    have hDs : Continuous fun t ↦ ‖sliceDefect X u (s, t)‖ :=
      (hDc.comp (Continuous.prodMk_right s)).norm
    have hint : IntegrableOn (fun t ↦ ‖sliceDefect X u (s, t)‖ ^ 2) (Icc 0 1) :=
      (hDs.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    have hCS := sq_setIntegral_le_measureReal_mul_setIntegral_sq (μ := volume)
      (fun t ↦ ‖sliceDefect X u (s, t)‖) (Icc 0 1) (by simp) hint
    rw [Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one] at hCS
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun t ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg C)]
    refine (setLIntegral_mono measurable_const fun t ht ↦ ENNReal.ofReal_le_ofReal
      (((pow_le_pow_left₀ (norm_nonneg _) (h s hs t ht) 2).trans_eq (mul_pow _ _ 2)).trans
        (mul_le_mul_of_nonneg_left hCS (sq_nonneg C)))).trans ?_
    simp
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hc.measurable.ennreal_ofReal.aemeasurable,
    setLIntegral_prod _ hmD.aemeasurable,
    ← lintegral_const_mul _ (hmD.lintegral_prod_right' (ν := volume.restrict (Icc 0 1)))]
  exact setLIntegral_mono' hS hslice

end SquareIntegrable

section Segment

/-! ### Uniform asymptotics at an end, along a segment of maps -/

variable {x : ℝ → V} {l : Filter ℝ}

/-- If the loops of `u` converge uniformly to a continuous loop `x` and the slice defect
`∂t u - X_t(u)` tends uniformly to zero, then `∂t u` converges uniformly to `t ↦ X_t(x t)`. -/
theorem tendstoUniformlyOn_fderiv_apply_of_sliceDefect (hX : Continuous (uncurry X))
    (hx : Continuous x) (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect X u (s, t)) 0 l (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t) (0, 1)) (fun t ↦ X t (x t)) l (Icc 0 1) := by
  refine ((hδ.fun_add (isCompact_Icc.tendstoUniformlyOn_comp_prodMk_of_continuous hX
    hx.continuousOn hux)).congr (.of_forall fun s t _ ↦ ?_)).congr_right fun t _ ↦ ?_
  · simp only [sliceDefect_def, uncurry_apply_pair, sub_add_cancel]
  · simp only [Pi.zero_apply, uncurry_apply_pair, zero_add]

/-- If the loops of `u` converge uniformly to a continuous loop `x` and the slice defect
`∂t u - X_t(u)` tends uniformly to zero, then so does the slice defect `∂t u - Y_t(u)` for every
continuous time-dependent vector field `Y` that agrees with `X` along `x`. -/
theorem tendstoUniformlyOn_sliceDefect_of_apply_eq {Y : ℝ → V → V}
    (hX : Continuous (uncurry X)) (hY : Continuous (uncurry Y)) (hx : Continuous x)
    (hXY : ∀ t, Y t (x t) = X t (x t))
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect X u (s, t)) 0 l (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect Y u (s, t)) 0 l (Icc 0 1) := by
  refine ((tendstoUniformlyOn_fderiv_apply_of_sliceDefect hX hx hux hδ).fun_sub
    (isCompact_Icc.tendstoUniformlyOn_comp_prodMk_of_continuous hY hx.continuousOn hux)).congr
      (.of_forall fun s t _ ↦ ?_) |>.congr_right fun t _ ↦ ?_
  · simp only [sliceDefect_def, uncurry_apply_pair]
  · simp only [Pi.zero_apply, uncurry_apply_pair, hXY, sub_self]

/-- If the loops of `u` converge uniformly to a solution `x` of `x' = X(t, x)` and the derivatives
of `u` converge uniformly to the derivative `(a, b) ↦ b x'(t)` of the map `(s, t) ↦ x(t)` constant
in `s`, then the slice defects `∂t u - X_t(u)` tend uniformly to zero. -/
theorem tendstoUniformlyOn_sliceDefect_of_fderiv (hX : Continuous (uncurry X))
    (hx : ∀ t, HasDerivAt x (X t (x t)) t)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hdux : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (fderiv ℝ x t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) l (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect X u (s, t)) 0 l (Icc 0 1) := by
  have hx₁ : ContDiff ℝ 1 x := contDiff_one_of_hasDerivAt hX hx
  have hxc : Continuous x := hx₁.continuous
  have h := isCompact_Icc.tendstoUniformlyOn_comp_prodMk_of_continuous
    (P := fun q : ℝ × V × (ℝ × ℝ →L[ℝ] V) ↦ q.2.2 (0, 1) - X q.1 q.2.1)
    ((continuous_snd.snd.clm_apply continuous_const).sub
      (hX.comp (continuous_fst.prodMk continuous_snd.fst)))
    (hxc.prodMk ((hx₁.continuous_fderiv one_ne_zero).clm_comp
      continuous_const)).continuousOn (hux.prodMk_same hdux)
  -- At the map constant in `s` along the solution the slice defect vanishes.
  have hzero (t : ℝ) :
      (fderiv ℝ x t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) - X t (x t) = 0 := by
    simp [(hx t).deriv]
  simp only [hzero] at h
  exact h.congr (.of_forall fun s t _ ↦ by simp [sliceDefect_def])

/-- If, eventually along `l`, the loops of `u` are within `b s` of a solution `x` of
`x' = X(t, x)` and the derivatives of `u` within `b s` of the derivative `(σ, τ) ↦ τ X(t, x(t))` of
the map `(s, t) ↦ x(t)` constant in `s`, on `t ∈ [0, 1]`, for a bound `b` tending to zero along
`l`, such as an exponential bound `C e^{-κ s}` along an end, then the loops converge uniformly to
`x` and the slice defects `∂t u - X_t(u)` tend uniformly to zero. -/
theorem tendstoUniformlyOn_and_sliceDefect_of_norm_sub_le (hX : Continuous (uncurry X))
    (hx : ∀ t, HasDerivAt x (X t (x t)) t) {b : ℝ → ℝ} (hb : Tendsto b l (𝓝 0))
    (hux : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ b s)
    (hdux : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X t (x t))‖ ≤ b s) :
    TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1) ∧
    TendstoUniformlyOn (fun s t ↦ sliceDefect X u (s, t)) 0 l (Icc 0 1) := by
  have hU : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1) :=
    tendstoUniformlyOn_of_dist_le hb (hux.mono fun s hs t ht ↦ by
      rw [dist_eq_norm]
      exact hs t ht)
  refine ⟨hU, tendstoUniformlyOn_sliceDefect_of_fderiv hX hx hU
    ((tendstoUniformlyOn_of_dist_le hb (hdux.mono fun s hs t ht ↦ by
      rw [dist_eq_norm]
      exact hs t ht)).congr_right fun t _ ↦ ContinuousLinearMap.ext fun p ↦ ?_)⟩
  simp [(hx t).hasFDerivAt.fderiv]

/-- If the loops of `u` converge uniformly to a solution `x` of `x' = X(t, x)`, and `∂s u` and the
slice defects `∂t u - X_t(u)` tend uniformly to zero, then the derivatives of `u` converge
uniformly to the derivative `(a, b) ↦ b x'(t)` of the map `(s, t) ↦ x(t)` constant in `s`. This is
the converse of `tendstoUniformlyOn_sliceDefect_of_fderiv`. -/
theorem tendstoUniformlyOn_fderiv_of_sliceDefect (hX : Continuous (uncurry X))
    (hx : ∀ t, HasDerivAt x (X t (x t)) t)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hus : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t) (1, 0)) 0 l (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect X u (s, t)) 0 l (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (fderiv ℝ x t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) l (Icc 0 1) := by
  have ht := tendstoUniformlyOn_fderiv_apply_of_sliceDefect hX
    (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) hux hδ
  rw [Metric.tendstoUniformlyOn_iff] at hus ht ⊢
  intro ε hε
  filter_upwards [hus (ε / 2) (half_pos hε), ht (ε / 2) (half_pos hε)] with s hs ht' t htI
  -- A map on `ℝ × ℝ` is controlled by its values at `(1, 0)` and `(0, 1)`.
  have h1 := hs t htI
  have h2 := ht' t htI
  rw [dist_eq_norm'] at h1 h2 ⊢
  refine (ContinuousLinearMap.opNorm_le_norm_apply_one_zero_add_norm_apply_zero_one _).trans_lt ?_
  simp only [Pi.zero_apply, sub_zero] at h1
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', map_zero,
    sub_zero, (hx t).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  linarith

/-- A `C¹` map of the cylinder and its derivative in `t` are bounded on the strip `ℝ × [0, 1]`
when its loops converge uniformly to continuous loops at both ends and its slice defects for
continuous vector fields tend uniformly to zero there. -/
theorem exists_forall_norm_le_and_norm_fderiv_apply_le_of_sliceDefect
    {Y : ℝ → V → V} (hX : Continuous (uncurry X)) (hY : Continuous (uncurry Y))
    (hu : ContDiff ℝ 1 u) {xm xp : ℝ → V} (hxm : Continuous xm) (hxp : Continuous xp)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn (fun s t ↦ sliceDefect X u (s, t)) 0 atBot (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn (fun s t ↦ sliceDefect Y u (s, t)) 0 atTop (Icc 0 1)) :
    ∃ C, ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t)‖ ≤ C ∧ ‖fderiv ℝ u (s, t) (0, 1)‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := exists_forall_norm_le_of_tendstoUniformlyOn isCompact_Icc
    hu.continuous.continuousOn huxm huxp
  obtain ⟨C₂, hC₂⟩ := exists_forall_norm_le_of_tendstoUniformlyOn isCompact_Icc
    (f := fun z ↦ fderiv ℝ u z (0, 1))
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
    (tendstoUniformlyOn_fderiv_apply_of_sliceDefect hX hxm huxm hδm)
    (tendstoUniformlyOn_fderiv_apply_of_sliceDefect hY hxp huxp hδp)
  exact ⟨max C₁ C₂, fun s t ht ↦
    ⟨(hC₁ s t ht).trans (le_max_left _ _), (hC₂ s t ht).trans (le_max_right _ _)⟩⟩

/-- If two differentiable maps have loops converging uniformly to the same continuous loop `x` at
an end, with slice defects tending uniformly to zero there, then so does every point
`u + μ (u' - u)` of the segment between them. -/
theorem tendstoUniformlyOn_add_smul_sub_and_sliceDefect (hX : Continuous (uncurry X))
    {u' : ℝ × ℝ → V} (hu : Differentiable ℝ u) (hu' : Differentiable ℝ u') (hx : Continuous x)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect X u (s, t)) 0 l (Icc 0 1))
    (hu'x : TendstoUniformlyOn (fun s t ↦ u' (s, t)) x l (Icc 0 1))
    (hδ' : TendstoUniformlyOn (fun s t ↦ sliceDefect X u' (s, t)) 0 l (Icc 0 1)) (μ : ℝ) :
    TendstoUniformlyOn (fun s t ↦ (u + μ • (u' - u)) (s, t)) x l (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ sliceDefect X (u + μ • (u' - u)) (s, t)) 0 l
        (Icc 0 1) := by
  have hv : TendstoUniformlyOn (fun s t ↦ (u + μ • (u' - u)) (s, t)) x l (Icc 0 1) :=
    (hux.fun_add ((hu'x.fun_sub hux).const_smul μ)).congr_right fun t _ ↦ by simp
  refine ⟨hv, ?_⟩
  have hd := tendstoUniformlyOn_fderiv_apply_of_sliceDefect hX hx hux hδ
  have hd' := tendstoUniformlyOn_fderiv_apply_of_sliceDefect hX hx hu'x hδ'
  refine (((hd.fun_add ((hd'.fun_sub hd).const_smul μ)).fun_sub
    (isCompact_Icc.tendstoUniformlyOn_comp_prodMk_of_continuous hX hx.continuousOn hv)).congr
      (.of_forall fun s t _ ↦ ?_)).congr_right fun t _ ↦ ?_
  · simp [sliceDefect_def, fderiv_add_smul_sub_apply (hu _) (hu' _)]
  · simp

end Segment

end TauCeti
