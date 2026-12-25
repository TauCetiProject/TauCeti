/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Dynamics.Flow.Basic
public import TauCeti.Dynamics.Flow.OfLipschitz
public import TauCeti.Dynamics.Flow.TimeDependent
-- Private: the cutoff of a locally `C¹` field to a globally Lipschitz one, and uniqueness of
-- solutions, are used only inside the proof of the local variational equation.
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
-- Private: the variational equation of a nonautonomous equation is specialized inside proofs.
import TauCeti.Analysis.ODE.VariationalEquation
-- Private: the fundamental theorem of calculus and the local-inverse derivative are used only
-- inside proofs.
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The variational equation of a flow

Let `v` be a globally Lipschitz, continuously differentiable vector field on a Banach space and
`φ` its flow (`TauCeti.flowOfLipschitz`). The derivative `Dφₜ(x)` of the time-`t` map at `x`
describes how a perturbation of the initial condition `x` evolves along the orbit of `x`. It is
the solution of the linear equation

`Dφₜ(x) = id + ∫₀ᵗ Dv(φ_τ x) ∘ Dφ_τ(x) dτ`,

equivalently `d/dt Dφₜ(x) = Dv(φₜ x) ∘ Dφₜ(x)`, with `Dφ₀(x) = id`. This is the equation used to
compute the first-order dependence of the flow on parameters of the vector field.

## Main results

* `TauCeti.differentiable_flowOfLipschitz_apply`: the time-`t` map is differentiable.
* `TauCeti.fderiv_flowOfLipschitz_eq_id_add_integral`: the integral form.
* `TauCeti.hasDerivAt_fderiv_flowOfLipschitz`: the differential form.
* `TauCeti.hasDerivAt_fderiv_flowOfLipschitz_apply`: the differential form applied to a vector.
* `Flow.fderiv_add`, `Flow.fderiv_neg_comp`, `Flow.fderiv_comp_neg`,
  `Flow.fderivUnit`, `Flow.ringInverse_fderiv`: for a flow whose time maps are
  differentiable at the relevant points, `Dϕ_{s+t}(x) = Dϕ_s(ϕ_t x) ∘ Dϕ_t(x)`, and `Dϕ_t(x)` is
  invertible with inverse `Dϕ_{-t}(ϕ_t x)`.
* `Flow.fderiv_apply_of_hasDerivAt`: the derivative of a flow carries its velocity field
  along.
* `TauCeti.continuous_fderiv_flowOfLipschitz`, `TauCeti.continuous_fderiv_flowOfLipschitz_neg`:
  for a `C¹` field, `τ ↦ Dφ_τ(x)` and its inverse `σ ↦ Dφ_{-σ}(φ_σ x)` are continuous.
* `TauCeti.contDiff_succ_timeDependentFlow` and `TauCeti.hasDerivAt_fderiv_timeDependentFlow`: the
  time-dependent flow `φ(s, t)` of a jointly `C^(n+1)` field (`TauCeti.timeDependentFlow`) is
  `C^(n+1)` in `(s, t, x)`, and `∂ₜ Dφ(s, t)(x) = Dvₜ(φ(s, t) x) ∘ Dφ(s, t)(x)`.
* `TauCeti.contDiff_timeDependentFlow`, `TauCeti.contDiff_timeDependentFlow_apply`: the
  time-dependent flow of a jointly `C^r` field is `C^r` in `(s, t, x)`, and so are its time maps,
  for every `r : ℕ∞`.
* `TauCeti.differentiable_timeDependentFlow` and
  `TauCeti.fderiv_timeDependentFlow_eq_dysonSeriesLeft`: consequently `Dφ(s, t)(x)` exists and is
  the propagator `TauCeti.dysonSeriesLeft` of the linearized equation `ξ' = Dv_r(φ(s, r) x) ξ`
  along the orbit of `x`, from time `s` to time `t`.
* `TauCeti.contDiff_fderiv_timeDependentFlow_uncurry`: for a jointly `C^(n+1)` field,
  `(t, x) ↦ Dφ(s, t)(x)` is jointly `C^n`.
* `TauCeti.exists_forall_norm_fderiv_fderiv_timeDependentFlow_le`: for a jointly `C²` field the
  second derivatives of the time maps are bounded on compact sets of times and points.
* `TauCeti.fderiv_timeDependentFlow_comp_fderiv_timeDependentFlow`,
  `TauCeti.surjective_fderiv_timeDependentFlow`: `Dφ(s, t)(φ(t, s) x) ∘ Dφ(t, s)(x)` is the
  identity, so every `Dφ(s, t)(x)` is onto.
* `ContDiffAt.hasDerivAt_fderiv_of_eventually_hasDerivAt`: the variational equation at the initial
  time holds for any family of maps of a finite-dimensional space whose curves solve the equation
  of a field which is `C¹` near the initial point, not only for a global flow. This is the form in
  which it applies to a maximal flow on a manifold read in a chart.
-/

public section

open Set Filter Topology intervalIntegral MeasureTheory
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : E → E} {K : ℝ≥0}

section Smooth

variable (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
include hv hvs

private theorem contDiff_uncurry_flowOfLipschitz :
    ContDiff ℝ 1 (Function.uncurry (flowOfLipschitz v hv)) := by
  exact_mod_cast contDiff_flowOfLipschitz 1 v hv (by exact_mod_cast hvs)

/-- The time-`t` map of the flow of a Lipschitz `C¹` vector field is differentiable. -/
theorem differentiable_flowOfLipschitz_apply (t : ℝ) :
    Differentiable ℝ (flowOfLipschitz v hv t) :=
  (contDiff_flowOfLipschitz_apply 1 v hv (by exact_mod_cast hvs) t).differentiable
    (by norm_num)

/-- The derivative of the time-`τ` map at a fixed point is continuous in `τ`. -/
theorem continuous_fderiv_flowOfLipschitz (x : E) :
    Continuous fun τ : ℝ ↦ fderiv ℝ (flowOfLipschitz v hv τ) x :=
  Continuous.fderiv_one (contDiff_uncurry_flowOfLipschitz hv hvs) continuous_const

/-- The integrand of the variational equation is continuous in time. -/
private theorem continuous_variational_integrand (x : E) :
    Continuous fun τ : ℝ ↦
      (fderiv ℝ v (flowOfLipschitz v hv τ x)).comp (fderiv ℝ (flowOfLipschitz v hv τ) x) := by
  exact ((hvs.continuous_fderiv one_ne_zero).comp
    ((flowOfLipschitz v hv).continuous continuous_id continuous_const)).clm_comp
    (continuous_fderiv_flowOfLipschitz hv hvs x)

/-- **The variational equation, differential form.** For a globally Lipschitz `C¹` vector field,
`t ↦ Dφₜ(x)` is differentiable with derivative `Dv(φₜ x) ∘ Dφₜ(x)`. -/
theorem hasDerivAt_fderiv_flowOfLipschitz (x : E) (t : ℝ) :
    HasDerivAt (fun τ ↦ fderiv ℝ (flowOfLipschitz v hv τ) x)
      ((fderiv ℝ v (flowOfLipschitz v hv t x)).comp (fderiv ℝ (flowOfLipschitz v hv t) x)) t := by
  have h (τ : ℝ) : (flowOfLipschitz v hv τ : E → E) = fun y ↦
      ODE.nonautonomousSolution (fun _ ↦ v) (fun _ ↦ continuous_const) (fun _ ↦ hv) 0 y τ := by
    funext y
    simpa using congrFun (ODE.eq_nonautonomousSolution (fun _ ↦ v) (fun _ ↦ continuous_const)
      (fun _ ↦ hv) (ODE.hasDerivAt_globalSolution v hv y) 0) τ
  simp only [h]
  exact ODE.hasDerivAt_fderiv_nonautonomousSolution _ _ (fun _ ↦ hvs.differentiable one_ne_zero)
    ((hvs.continuous_fderiv one_ne_zero).comp continuous_snd) 0 x t

/-- **The variational equation, integral form.** For a globally Lipschitz `C¹` vector field, the
derivative of the time-`t` map of its flow at `x` is
`id + ∫₀ᵗ Dv(φ_τ x) ∘ Dφ_τ(x) dτ`. -/
theorem fderiv_flowOfLipschitz_eq_id_add_integral (x : E) (t : ℝ) :
    fderiv ℝ (flowOfLipschitz v hv t) x = ContinuousLinearMap.id ℝ E +
      ∫ τ in (0 : ℝ)..t,
        (fderiv ℝ v (flowOfLipschitz v hv τ x)).comp (fderiv ℝ (flowOfLipschitz v hv τ) x) := by
  rw [integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hasDerivAt_fderiv_flowOfLipschitz hv hvs x τ)
    ((continuous_variational_integrand hv hvs x).intervalIntegrable 0 t)]
  simp

/-- **The variational equation applied to a vector**: the derivative of the orbit of the
variation `Dφₜ(x) w` is `Dv(φₜ x) (Dφₜ(x) w)`. -/
theorem hasDerivAt_fderiv_flowOfLipschitz_apply (x w : E) (t : ℝ) :
    HasDerivAt (fun τ ↦ fderiv ℝ (flowOfLipschitz v hv τ) x w)
      (fderiv ℝ v (flowOfLipschitz v hv t x) (fderiv ℝ (flowOfLipschitz v hv t) x w)) t :=
  (hasDerivAt_fderiv_flowOfLipschitz hv hvs x t).clm_apply (hasDerivAt_const t w)
    |>.congr_deriv (by simp)

end Smooth


end TauCeti

namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ϕ : Flow ℝ E} {s t : ℝ} {x : E}

/-- **The chain rule for the group law of a flow**: `Dϕ_{s+t}(x) = Dϕ_s(ϕ_t x) ∘ Dϕ_t(x)`. -/
theorem fderiv_add (hs : DifferentiableAt ℝ (ϕ s) (ϕ t x))
    (ht : DifferentiableAt ℝ (ϕ t) x) :
    fderiv ℝ (ϕ (s + t)) x = (fderiv ℝ (ϕ s) (ϕ t x)).comp (fderiv ℝ (ϕ t) x) := by
  have e : ϕ (s + t) = ϕ s ∘ ϕ t := funext (ϕ.map_add s t)
  rw [e]
  exact fderiv_comp x hs ht

/-- The derivative of the time-`(-t)` map at `ϕ t x` is a left inverse of `Dϕ_t(x)`. -/
@[simp]
theorem fderiv_neg_comp (hs : DifferentiableAt ℝ (ϕ (-t)) (ϕ t x))
    (ht : DifferentiableAt ℝ (ϕ t) x) :
    (fderiv ℝ (ϕ (-t)) (ϕ t x)).comp (fderiv ℝ (ϕ t) x) = ContinuousLinearMap.id ℝ E := by
  rw [← Flow.fderiv_add hs ht, neg_add_cancel, Flow.map_zero, fderiv_id]

/-- The derivative of the time-`(-t)` map at `ϕ t x` is a right inverse of `Dϕ_t(x)`. -/
@[simp]
theorem fderiv_comp_neg (hs : DifferentiableAt ℝ (ϕ (-t)) (ϕ t x))
    (ht : DifferentiableAt ℝ (ϕ t) x) :
    (fderiv ℝ (ϕ t) x).comp (fderiv ℝ (ϕ (-t)) (ϕ t x)) = ContinuousLinearMap.id ℝ E := by
  have hx : ϕ (-t) (ϕ t x) = x := ϕ.map_neg_apply_map t x
  have := Flow.fderiv_add (s := t) (t := -t) (x := ϕ t x) (by rw [hx]; exact ht) hs
  rw [add_neg_cancel, Flow.map_zero, fderiv_id, hx] at this
  exact this.symm

/-- The derivative of a differentiable time map is invertible when the reverse time map is
differentiable at the image point. No completeness of the model space is needed. -/
theorem isInvertible_fderiv (ϕ : Flow ℝ E)
    (hs : DifferentiableAt ℝ (ϕ (-t)) (ϕ t x)) (ht : DifferentiableAt ℝ (ϕ t) x) :
    (fderiv ℝ (ϕ t) x).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse (ϕ.fderiv_comp_neg hs ht) (ϕ.fderiv_neg_comp hs ht)

/-- **The derivative of a flow as a unit.** When the time-`t` map is differentiable at `x` and the
time-`(-t)` map at `ϕ t x`, the derivative `Dϕ_t(x)` is invertible, with inverse
`Dϕ_{-t}(ϕ_t x)`. -/
noncomputable def fderivUnit (hs : DifferentiableAt ℝ (ϕ (-t)) (ϕ t x))
    (ht : DifferentiableAt ℝ (ϕ t) x) : (E →L[ℝ] E)ˣ :=
  ⟨_, _, Flow.fderiv_comp_neg hs ht, Flow.fderiv_neg_comp hs ht⟩

/-- The unit `fderivUnit` is the derivative `Dϕ_t(x)`. -/
@[simp]
theorem coe_fderivUnit (hs : DifferentiableAt ℝ (ϕ (-t)) (ϕ t x))
    (ht : DifferentiableAt ℝ (ϕ t) x) :
    (Flow.fderivUnit hs ht : E →L[ℝ] E) = fderiv ℝ (ϕ t) x :=
  (rfl)

/-- The inverse of the unit `fderivUnit` is the derivative `Dϕ_{-t}(ϕ_t x)` of the reverse time
map. -/
@[simp]
theorem coe_inv_fderivUnit (hs : DifferentiableAt ℝ (ϕ (-t)) (ϕ t x))
    (ht : DifferentiableAt ℝ (ϕ t) x) :
    ((Flow.fderivUnit hs ht)⁻¹ : (E →L[ℝ] E)ˣ) = fderiv ℝ (ϕ (-t)) (ϕ t x) :=
  (rfl)

/-- **The inverse of the derivative of a flow** is the derivative of the reverse time map. No
differentiability of the reverse time map is assumed: when `Dϕ_t(x)` is not invertible, the reverse
time map is not differentiable at `ϕ t x`, and both sides are `0`. -/
@[simp]
theorem ringInverse_fderiv (ht : DifferentiableAt ℝ (ϕ t) x) :
    Ring.inverse (fderiv ℝ (ϕ t) x) = fderiv ℝ (ϕ (-t)) (ϕ t x) := by
  by_cases hs : DifferentiableAt ℝ (ϕ (-t)) (ϕ t x)
  · exact Ring.inverse_unit (Flow.fderivUnit hs ht)
  · -- If the reverse time map were not differentiable, `Dϕ_t(x)` cannot be a unit.
    rw [fderiv_zero_of_not_differentiableAt hs, Ring.inverse_non_unit]
    rintro ⟨u, hu⟩
    have hcoe : ((ContinuousLinearEquiv.unitsEquiv ℝ E u : E ≃L[ℝ] E) : E →L[ℝ] E) =
        fderiv ℝ (ϕ t) x := by
      rw [← hu]
      ext v
      simp
    refine hs (HasFDerivAt.of_local_left_inverse (f := ϕ t)
      (f' := ContinuousLinearEquiv.unitsEquiv ℝ E u) ?_ ?_ ?_).differentiableAt
    · exact (ϕ.continuous continuous_const continuous_id).continuousAt
    · rw [ϕ.map_neg_apply_map, hcoe]
      exact ht.hasFDerivAt
    · exact Filter.Eventually.of_forall fun y ↦ ϕ.map_apply_map_neg t y

/-- **The derivative of a flow carries its velocity field along**: if the orbits of `x` and of
`ϕ t x` have velocities `a` and `b` at time `0`, then `Dϕ_t(x) a = b`. -/
theorem fderiv_apply_of_hasDerivAt {a b : E} (hx : HasDerivAt (fun s ↦ ϕ s x) a 0)
    (hy : HasDerivAt (fun s ↦ ϕ s (ϕ t x)) b 0) (ht : DifferentiableAt ℝ (ϕ t) x) :
    fderiv ℝ (ϕ t) x a = b := by
  have h1 : HasDerivAt (fun s ↦ ϕ t (ϕ s x)) (fderiv ℝ (ϕ t) x a) 0 :=
    ht.hasFDerivAt.comp_hasDerivAt_of_eq 0 hx (Flow.map_zero_apply ϕ x).symm
  have h2 : (fun s ↦ ϕ t (ϕ s x)) = fun s ↦ ϕ s (ϕ t x) :=
    funext fun s ↦ by rw [← ϕ.map_add, ← ϕ.map_add, add_comm]
  rw [h2] at h1
  exact h1.unique hy

end Flow

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : E → E} {K : ℝ≥0}

section Inverse

variable (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)

include hvs

/-- **The inverse derivative along an orbit is continuous**: for a globally Lipschitz `C¹` field,
`σ ↦ Dφ_{-σ}(φ_σ x)`, the inverse of `Dφ_σ(x)`, is continuous. -/
theorem continuous_fderiv_flowOfLipschitz_neg (x : E) :
    Continuous fun σ ↦ fderiv ℝ (flowOfLipschitz v hv (-σ)) (flowOfLipschitz v hv σ x) :=
  Continuous.fderiv_one (f := fun σ ↦ flowOfLipschitz v hv (-σ))
    ((contDiff_uncurry_flowOfLipschitz hv hvs).comp (contDiff_neg.prodMap contDiff_id))
    ((flowOfLipschitz v hv).continuous continuous_id continuous_const)

end Inverse

end TauCeti

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : ℝ≥0}

/-! ### Time-dependent flows

The time-dependent flow is the space component of the flow of the suspended autonomous field
`(t, x) ↦ (1, v t x)`, so its smoothness follows from that of autonomous flows. It is also a
solution of a nonautonomous equation, which gives its variational equation. -/

section TimeDependent

variable {v : ℝ → E → E} (hv : LipschitzWith K (timeDependentSuspension v))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
private theorem timeDependentSuspension_eq (v : ℝ → E → E) :
    timeDependentSuspension v = fun p ↦ (1, v p.1 p.2) :=
  funext fun p ↦ timeDependentSuspension_apply v p.1 p.2

/-- A time-dependent field which is jointly `C^(n+1)` has a `C^(n+1)` time-dependent flow,
jointly in the initial time, the final time and the initial point. -/
theorem contDiff_succ_timeDependentFlow (n : ℕ)
    (hvs : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ v p.1 p.2) :
    ContDiff ℝ (n + 1) fun p : (ℝ × ℝ) × E ↦ timeDependentFlow v hv p.1.1 p.1.2 p.2 := by
  have hS : ContDiff ℝ (n + 1) (timeDependentSuspension v) := by
    rw [timeDependentSuspension_eq]; exact contDiff_const.prodMk hvs
  have hφ : ContDiff ℝ (n + 1) (Function.uncurry (flowOfLipschitz _ hv)) := by
    exact_mod_cast contDiff_flowOfLipschitz (n + 1) _ hv (by exact_mod_cast hS)
  have h := hφ.comp
    (by fun_prop : ContDiff ℝ (n + 1) fun p : (ℝ × ℝ) × E ↦ (p.1.2 - p.1.1, (p.1.1, p.2)))
  convert contDiff_snd.comp h using 1
  funext p
  simp [globalSolution_timeDependentSuspension]

/-- A time-dependent field which is jointly `C^r` has a time-dependent flow which is `C^r` jointly
in the initial time, the final time and the initial point, for every `r : ℕ∞`. -/
theorem contDiff_timeDependentFlow {r : ℕ∞}
    (hvs : ContDiff ℝ r fun p : ℝ × E ↦ v p.1 p.2) :
    ContDiff ℝ r fun p : (ℝ × ℝ) × E ↦ timeDependentFlow v hv p.1.1 p.1.2 p.2 := by
  refine contDiff_iff_forall_nat_le.2 fun m hm ↦ ?_
  cases m with
  | zero => exact contDiff_zero.2 (continuous_timeDependentFlow v hv)
  | succ m => exact contDiff_succ_timeDependentFlow hv m (hvs.of_le (by exact_mod_cast hm))

/-- A time-dependent field which is jointly `C^r` has `C^r` time maps, for every `r : ℕ∞`. -/
theorem contDiff_timeDependentFlow_apply {r : ℕ∞} (hvs : ContDiff ℝ r fun p : ℝ × E ↦ v p.1 p.2)
    (s t : ℝ) : ContDiff ℝ r (timeDependentFlow v hv s t) :=
  (contDiff_timeDependentFlow hv hvs).comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ r fun x : E ↦ ((s, t), x))

/-- For a jointly `C^(n+1)` field and an initial time `s`, the derivative `Dφ(s, t)(x)` of the
time maps is jointly `C^n` in the final time `t` and the point `x`. -/
theorem contDiff_fderiv_timeDependentFlow_uncurry (n : ℕ)
    (hvs : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ v p.1 p.2) (s : ℝ) :
    ContDiff ℝ n fun p : ℝ × E ↦ fderiv ℝ (timeDependentFlow v hv s p.1) p.2 :=
  ContDiff.fderiv (f := fun (p : ℝ × E) (x : E) ↦ timeDependentFlow v hv s p.1 x)
    ((contDiff_succ_timeDependentFlow hv n hvs).comp
      (by fun_prop : ContDiff ℝ (n + 1) fun q : (ℝ × E) × E ↦ ((s, q.1.1), q.2)))
    contDiff_snd le_rfl

/-- **The second derivative of the time maps is bounded on compact sets.** For a jointly `C²`
field, an initial time `s`, a compact set `T` of final times and a compact set `B` of points, the
second derivatives `D²φ(s, t)(x)` with `t ∈ T` and `x ∈ B` are bounded, since they depend
continuously on `(t, x)`. -/
theorem exists_forall_norm_fderiv_fderiv_timeDependentFlow_le
    (hvs : ContDiff ℝ 2 fun p : ℝ × E ↦ v p.1 p.2) (s : ℝ) {T : Set ℝ} (hT : IsCompact T)
    {B : Set E} (hB : IsCompact B) :
    ∃ M, ∀ t ∈ T, ∀ x ∈ B, ‖fderiv ℝ (fderiv ℝ (timeDependentFlow v hv s t)) x‖ ≤ M := by
  -- `Dφ(s, t)(x)` is jointly `C¹` in `(t, x)`, so its derivative in `x` is jointly continuous.
  have hD : ContDiff ℝ 1 fun p : ℝ × E ↦ fderiv ℝ (timeDependentFlow v hv s p.1) p.2 :=
    contDiff_fderiv_timeDependentFlow_uncurry hv 1 (hvs.of_le (by norm_num)) s
  have hDD : Continuous fun p : ℝ × E ↦
      fderiv ℝ (fun x ↦ fderiv ℝ (timeDependentFlow v hv s p.1) x) p.2 :=
    (ContDiff.fderiv (m := 1) (n := 0)
      (f := fun (p : ℝ × E) (x : E) ↦ fderiv ℝ (timeDependentFlow v hv s p.1) x)
      (hD.comp (by fun_prop : ContDiff ℝ 1 fun q : (ℝ × E) × E ↦ (q.1.1, q.2))) contDiff_snd
      (by norm_num)).continuous
  obtain ⟨M, hM⟩ := (hT.prod hB).exists_bound_of_continuousOn hDD.continuousOn
  exact ⟨M, fun t ht x hx ↦ hM (t, x) ⟨ht, hx⟩⟩

variable (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2)
include hvs

omit [CompleteSpace E] in
private theorem continuous_fderiv_field :
    Continuous fun p : ℝ × E ↦ fderiv ℝ (v p.1) p.2 :=
  Continuous.fderiv_one (f := fun (p : ℝ × E) ↦ v p.1)
    (hvs.comp (contDiff_fst.fst.prodMk contDiff_snd)) continuous_snd

/-- The time-dependent flow of a jointly `C¹` field, as a solution of a nonautonomous equation. -/
private theorem timeDependentFlow_eq :
    timeDependentFlow v hv = fun s t x ↦ ODE.nonautonomousSolution v
      (fun _ ↦ hvs.continuous.comp (continuous_id.prodMk continuous_const))
      (lipschitzWith_of_lipschitzWith_timeDependentSuspension v hv) s x t := by
  funext s t x
  exact timeDependentFlow_eq_nonautonomousSolution v hv _ _ s t x

/-- **The variational equation of a time-dependent flow.** For a jointly `C¹` time-dependent
field whose suspension is globally Lipschitz, `u ↦ Dφ(s, u)(x)` is differentiable with derivative
`D(v t)(φ(s, t) x) ∘ Dφ(s, t)(x)` at `t`. -/
theorem hasDerivAt_fderiv_timeDependentFlow (s t : ℝ) (x : E) :
    HasDerivAt (fun u ↦ fderiv ℝ (timeDependentFlow v hv s u) x)
      ((fderiv ℝ (v t) (timeDependentFlow v hv s t x)).comp
        (fderiv ℝ (timeDependentFlow v hv s t) x)) t := by
  rw [timeDependentFlow_eq hv hvs]
  exact ODE.hasDerivAt_fderiv_nonautonomousSolution _ _
    (fun r ↦ (hvs.comp (contDiff_prodMk_right r)).differentiable one_ne_zero)
    (continuous_fderiv_field hvs) s x t

/-- Each time map of the time-dependent flow of a jointly `C¹` field is differentiable. -/
theorem differentiable_timeDependentFlow (s t : ℝ) :
    Differentiable ℝ (timeDependentFlow v hv s t) :=
  (contDiff_timeDependentFlow_apply hv (r := 1) (by simpa using hvs) s t).differentiable
    one_ne_zero

/-- **The derivatives of the evolutions from `s` to `t` and back are inverse.** For a jointly `C¹`
field, `Dφ(s, t)(φ(t, s) x) ∘ Dφ(t, s)(x)` is the identity, since `φ(s, t) ∘ φ(t, s)` is. -/
theorem fderiv_timeDependentFlow_comp_fderiv_timeDependentFlow (s t : ℝ) (x : E) :
    (fderiv ℝ (timeDependentFlow v hv s t) (timeDependentFlow v hv t s x)).comp
      (fderiv ℝ (timeDependentFlow v hv t s) x) = ContinuousLinearMap.id ℝ E := by
  rw [← fderiv_comp x (differentiable_timeDependentFlow hv hvs s t _)
    (differentiable_timeDependentFlow hv hvs t s x)]
  have h : timeDependentFlow v hv s t ∘ timeDependentFlow v hv t s = id := funext fun y ↦ by simp
  rw [h, fderiv_id]

/-- The derivative of each time map of the time-dependent flow of a jointly `C¹` field is onto. -/
theorem surjective_fderiv_timeDependentFlow (s t : ℝ) (x : E) :
    Function.Surjective (fderiv ℝ (timeDependentFlow v hv s t) x) := fun w ↦ by
  refine ⟨fderiv ℝ (timeDependentFlow v hv t s) (timeDependentFlow v hv s t x) w, ?_⟩
  have h := DFunLike.congr_fun
    (fderiv_timeDependentFlow_comp_fderiv_timeDependentFlow hv hvs s t
      (timeDependentFlow v hv s t x)) w
  simpa using h

/-- **The derivative of a time-dependent flow is the propagator of the linearized equation.**
For a jointly `C¹` time-dependent field whose suspension is globally Lipschitz, the derivative
`Dφ(s, t)(x)` of the evolution from time `s` to time `t` is the propagator from `0` to `t - s`
of the linear equation `ξ' = M r ξ` with `M r = Dv_{s + r}(φ(s, s + r) x)`, the linearization of
the field along the orbit of `x`. -/
theorem fderiv_timeDependentFlow_eq_dysonSeriesLeft (s t : ℝ) (x : E) :
    fderiv ℝ (timeDependentFlow v hv s t) x =
      dysonSeriesLeft (fun r ↦ fderiv ℝ (v (s + r)) (timeDependentFlow v hv s (s + r) x))
        (t - s) := by
  have hM : Continuous fun r ↦ fderiv ℝ (v r) (timeDependentFlow v hv s r x) :=
    (hvs.fderiv (contDiff_zero.2 ((continuous_timeDependentFlow v hv).comp
      (by fun_prop : Continuous fun r : ℝ ↦ ((s, r), x)))) le_rfl).continuous
  have hf (r : ℝ) := (hasDerivAt_fderiv_timeDependentFlow hv hvs s (s + r) x).comp_const_add s r
  have h := eq_dysonSeriesLeft_mul (hM.comp (continuous_const.add continuous_id)) hf (t - s)
  have hself : timeDependentFlow v hv s s = id := funext (timeDependentFlow_self v hv s)
  simpa [hself, Function.comp_def, ContinuousLinearMap.mul_def] using h

end TimeDependent

/-! ### Local flows

A maximal flow on a manifold, read in a chart, is defined only near a point and solves the
equation of a field which is `C¹` only on the chart. Cutting the field off away from the point
makes it globally Lipschitz without changing it nearby, and by uniqueness of solutions the curves
of the family near the point are then curves of the global flow of the cut-off field. -/

section Local

variable [FiniteDimensional ℝ E]

/-- **The variational equation of a local flow at its initial time.** Let `ψ u` be maps of a
finite-dimensional space which are the identity near `z₀` at time `t₀`, depend jointly
continuously on `(u, z)` at `(t₀, z₀)`, and whose curves `u ↦ ψ u z` solve near `(t₀, z₀)` the
equation `y' = Y u y` of a time-dependent field `Y` which is jointly `C¹` at `(t₀, z₀)`. Then
`u ↦ Dψ_u(z₀)` has derivative `DY_{t₀}(z₀)` at `t₀`: only the spatial derivative of the field
enters. A maximal flow on a manifold read in a chart is such a family. -/
theorem _root_.ContDiffAt.hasDerivAt_fderiv_of_eventually_hasDerivAt {Y ψ : ℝ → E → E} {t₀ : ℝ}
    {z₀ : E}
    (hY : ContDiffAt ℝ 1 (fun p : ℝ × E ↦ Y p.1 p.2) (t₀, z₀))
    (hψc : ContinuousAt (fun p : ℝ × E ↦ ψ p.1 p.2) (t₀, z₀))
    (hψ₀ : ∀ᶠ z in 𝓝 z₀, ψ t₀ z = z)
    (hψ : ∀ᶠ p in 𝓝 (t₀, z₀), HasDerivAt (fun u ↦ ψ u p.2) (Y p.1 (ψ p.1 p.2)) p.1) :
    HasDerivAt (fun u ↦ fderiv ℝ (ψ u) z₀) (fderiv ℝ (Y t₀) z₀) t₀ := by
  -- A globally Lipschitz `C¹` field `g` agreeing with `Y` near `(t₀, z₀)`.
  obtain ⟨U, hU, hYU⟩ := hY.contDiffOn le_rfl (by simp)
  -- The cutoff lemma states its order as `n + 1`, so the order `1` is recast as `0 + 1`.
  obtain ⟨g, K, hg, hgK, hgY⟩ :=
    (show ContDiffOn ℝ ((0 : ℕ∞) + 1) (fun p : ℝ × E ↦ Y p.1 p.2) U by simpa using hYU)
      |>.exists_lipschitzWith_contDiff_eventuallyEq_of_finiteDimensional hU
  set w : ℝ → E → E := fun u z ↦ g (u, z)
  have hw : LipschitzWith K (timeDependentSuspension w) :=
    lipschitzWith_timeDependentSuspension hgK
  have hws : ContDiff ℝ 1 fun p : ℝ × E ↦ w p.1 p.2 := by simpa [w] using hg
  have hwK (u : ℝ) : LipschitzOnWith (K * 1) (w u) univ :=
    (hgK.comp (LipschitzWith.prodMk_left u)).lipschitzOnWith
  -- Near `(t₀, z₀)` the curves of `ψ` solve the equation of `w`, since they stay where `g = Y`.
  have hψz₀ : ψ t₀ z₀ = z₀ := hψ₀.self_of_nhds
  have hgY' : ∀ᶠ p in 𝓝 (t₀, z₀), g (p.1, ψ p.1 p.2) = Y p.1 (ψ p.1 p.2) := by
    have hgY₀ : ∀ᶠ q in 𝓝 (t₀, ψ t₀ z₀), g q = Y q.1 q.2 := by rw [hψz₀]; exact hgY
    exact (continuousAt_fst.prodMk hψc).tendsto.eventually hgY₀
  rw [nhds_prod_eq] at hψ hgY'
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := eventually_prod_iff.1 (hψ.and hgY')
  obtain ⟨ε, hε, hεpa⟩ := Metric.eventually_nhds_iff_ball.1 hpa
  -- So they are the curves of the global flow of `w` from time `t₀`.
  have heq : ∀ u ∈ Ioo (t₀ - ε) (t₀ + ε),
      ψ u =ᶠ[𝓝 z₀] timeDependentFlow w hw t₀ u := fun u hu ↦ by
    filter_upwards [hpb, hψ₀] with z hz hz₀
    have hball : Metric.ball t₀ ε = Ioo (t₀ - ε) (t₀ + ε) := Real.ball_eq_Ioo t₀ ε
    refine ODE_solution_unique_of_mem_Ioo (a := t₀ - ε) (b := t₀ + ε) (t₀ := t₀)
      (f := fun u ↦ ψ u z) (g := fun u ↦ timeDependentFlow w hw t₀ u z) (s := fun _ ↦ univ)
      (fun r _ ↦ hwK r)
      ⟨by linarith, by linarith⟩ (fun r hr ↦ ⟨?_, mem_univ _⟩)
      (fun r _ ↦ ⟨hasDerivAt_timeDependentFlow w hw t₀ r z, mem_univ _⟩)
      (by rw [hz₀, timeDependentFlow_self]) hu
    obtain ⟨hd, hgr⟩ := hP (hεpa r (hball ▸ hr)) hz
    simpa only [w, hgr] using hd
  -- The variational equation of the global flow at its initial time.
  have hflow := hasDerivAt_fderiv_timeDependentFlow hw hws t₀ t₀ z₀
  have hself : timeDependentFlow w hw t₀ t₀ = id := funext (timeDependentFlow_self w hw t₀)
  have hslice : w t₀ =ᶠ[𝓝 z₀] Y t₀ :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually
      (p := fun q : ℝ × E ↦ g q = Y q.1 q.2) hgY
  rw [hself, fderiv_id, ContinuousLinearMap.comp_id, id_eq, hslice.fderiv_eq] at hflow
  refine hflow.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by linarith : t₀ - ε < t₀) (by linarith : t₀ < t₀ + ε)]
    with u hu
  exact (heq u hu).fderiv_eq

end Local

end TauCeti
