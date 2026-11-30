/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialIntegrator.EvolutionFamily
public import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# The one-sided growth bound on real inner product spaces

For a linear evolution equation `x' = A(t) x` on a real inner product space `H`, an upper bound
`⟪A(r) v, v⟫ ≤ ω ‖v‖²` (the *one-sided Lipschitz* or *field-of-values* condition) bounds the
exponential growth rate of solutions by `ω` independently of the operator norms `‖A(r)‖` and
without assuming continuity of `A`. Differentiating `r ↦ ‖x r‖²` along a solution gives
`(‖x r‖²)' = 2 ⟪A r (x r), x r⟫ ≤ 2 ω ‖x r‖²`, so `r ↦ exp (-2 ω (r - s)) ‖x r‖²` is nonincreasing
on `[s, t₁]`.

On a complete inner product space `H`, this yields the growth bound `(1, ω)` for the propagator
`TauCeti.propagator P` of a continuous operator family satisfying `⟪P r v, v⟫ ≤ ω ‖v‖²`, and for the
semigroup `(t, s) ↦ exp ((t - s) • A)` of a constant operator satisfying `⟪A v, v⟫ ≤ ω ‖v‖²`. For
constant `A` and `ω = 0`, the condition `⟪A v, v⟫ ≤ 0` is equivalent to dissipativity in the sense
of `TauCeti.Semigroups.IsDissipative`.

## Main results

* `TauCeti.norm_le_exp_mul_norm_of_inner_le`: solutions of `x' = A(r) x` on `[s, t₁]` satisfy
  `‖x t‖ ≤ exp (ω (t - s)) ‖x s‖` whenever `⟪A r v, v⟫ ≤ ω ‖v‖²` on `[s, t₁]`.
* `TauCeti.norm_propagator_le_of_inner_le` and `TauCeti.hasGrowthBound_propagator_of_inner_le`:
  the propagator of a continuous family satisfying the one-sided bound has growth bound `(1, ω)`.
* `TauCeti.norm_exp_smul_le_of_inner_le` and `TauCeti.hasGrowthBound_exp_smul_of_inner_le`:
  constant operators satisfying `⟪A v, v⟫ ≤ ω ‖v‖²` satisfy `‖exp (t • A)‖ ≤ exp (ω t)` for
  `0 ≤ t`.
* `TauCeti.Semigroups.isDissipative_toPMap_iff_real_inner_nonpos` and
  `TauCeti.hasGrowthBound_exp_smul_zero_of_isDissipative`: comparison with Tau Ceti dissipativity
  for `ω = 0`.
-/

public section

open MeasureTheory NormedSpace Set
open scoped InnerProductSpace Topology

noncomputable section

namespace TauCeti

section Solutions

/-- **The one-sided growth bound (classical regularity).** Variant of
`TauCeti.norm_le_exp_mul_norm_of_inner_le` assuming continuity of `x` on `[s, t₁]` and
differentiability on the open interval `(s, t₁)`. -/
theorem norm_le_exp_mul_norm_of_inner_le_of_continuousOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : ℝ → H →L[ℝ] H} {x : ℝ → H} {s t₁ ω : ℝ}
    (hA : ∀ r ∈ Ioo s t₁, ∀ v, ⟪A r v, v⟫_ℝ ≤ ω * ‖v‖ ^ 2)
    (hxc : ContinuousOn x (Icc s t₁))
    (hx : ∀ r ∈ Ioo s t₁, HasDerivWithinAt x (A r (x r)) (Ioo s t₁) r) :
    ∀ t ∈ Icc s t₁, ‖x t‖ ≤ Real.exp (ω * (t - s)) * ‖x s‖ := by
  intro t ht
  have hs_mem : s ∈ Icc s t₁ := ⟨le_rfl, ht.1.trans ht.2⟩
  let f : ℝ → ℝ := fun r ↦ Real.exp (-2 * ω * (r - s)) * ‖x r‖ ^ 2
  have hf_cont : ContinuousOn f (Icc s t₁) :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).rexp.continuousOn).mul
      (hxc.norm.pow 2)
  let f' : ℝ → ℝ := fun r ↦
    (-2 * ω * Real.exp (-2 * ω * (r - s))) * ‖x r‖ ^ 2 +
      Real.exp (-2 * ω * (r - s)) * (2 * ⟪A r (x r), x r⟫_ℝ)
  have hf_deriv : ∀ r ∈ interior (Icc s t₁),
      HasDerivWithinAt f (f' r) (interior (Icc s t₁)) r := by
    intro r hr
    rw [interior_Icc] at hr ⊢
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (-2 * ω * (u - s)))
        (-2 * ω * Real.exp (-2 * ω * (r - s))) (Ioo s t₁) r := by
      have hlin : HasDerivWithinAt (fun u ↦ -2 * ω * (u - s)) (-2 * ω) (Ioo s t₁) r := by
        simpa using ((hasDerivWithinAt_id r (Ioo s t₁)).sub_const s).const_mul (-2 * ω)
      simpa [mul_comm] using hlin.exp
    have hnorm : HasDerivWithinAt (fun u ↦ ‖x u‖ ^ 2)
        (2 * ⟪A r (x r), x r⟫_ℝ) (Ioo s t₁) r := by
      have hinner := (hx r hr).inner ℝ (hx r hr)
      simp_rw [real_inner_self_eq_norm_sq] at hinner
      simpa [real_inner_comm (x r) (A r (x r)), two_mul] using hinner
    exact hexp.mul hnorm
  have hf_nonpos : ∀ r ∈ interior (Icc s t₁), f' r ≤ 0 := by
    intro r hr
    rw [interior_Icc] at hr
    have hinner : ⟪A r (x r), x r⟫_ℝ ≤ ω * ‖x r‖ ^ 2 := hA r hr (x r)
    have hfac : f' r =
        2 * Real.exp (-2 * ω * (r - s)) * (⟪A r (x r), x r⟫_ℝ - ω * ‖x r‖ ^ 2) := by
      dsimp [f']
      ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg two_pos.le (Real.exp_pos _).le) (sub_nonpos.mpr hinner)
  have hanti : AntitoneOn f (Icc s t₁) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t₁) hf_cont hf_deriv hf_nonpos
  have hle : f t ≤ f s := hanti hs_mem ht ht.1
  dsimp [f] at hle
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hle
  have hsq : ‖x t‖ ^ 2 ≤ (Real.exp (ω * (t - s)) * ‖x s‖) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (2 * ω * (t - s))).le
    have hcancel : Real.exp (2 * ω * (t - s)) * Real.exp (-2 * ω * (t - s)) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    have hexp_sq : Real.exp (2 * ω * (t - s)) = Real.exp (ω * (t - s)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      ring_nf
    calc ‖x t‖ ^ 2
        = (Real.exp (2 * ω * (t - s)) * Real.exp (-2 * ω * (t - s))) * ‖x t‖ ^ 2 := by
            rw [hcancel, one_mul]
      _ = Real.exp (2 * ω * (t - s)) * (Real.exp (-2 * ω * (t - s)) * ‖x t‖ ^ 2) := mul_assoc _ _ _
      _ ≤ Real.exp (2 * ω * (t - s)) * ‖x s‖ ^ 2 := hmul
      _ = (Real.exp (ω * (t - s)) * ‖x s‖) ^ 2 := by rw [mul_pow, hexp_sq]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hsq

/-- **The one-sided growth bound.** On a real inner product space `H`, if
`⟪A r v, v⟫ ≤ ω * ‖v‖ ^ 2` for all `r ∈ [s, t₁]` and `v : H`, then any solution of `x' = A(r) x`
on `[s, t₁]` satisfies `‖x t‖ ≤ exp (ω * (t - s)) * ‖x s‖` for all `t ∈ [s, t₁]`. No bound on
`‖A r‖` and no continuity of `A` is assumed. -/
theorem norm_le_exp_mul_norm_of_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : ℝ → H →L[ℝ] H} {x : ℝ → H} {s t₁ ω : ℝ}
    (hA : ∀ r ∈ Icc s t₁, ∀ v, ⟪A r v, v⟫_ℝ ≤ ω * ‖v‖ ^ 2)
    (hx : ∀ r ∈ Icc s t₁, HasDerivWithinAt x (A r (x r)) (Icc s t₁) r) :
    ∀ t ∈ Icc s t₁, ‖x t‖ ≤ Real.exp (ω * (t - s)) * ‖x s‖ :=
  norm_le_exp_mul_norm_of_inner_le_of_continuousOn
    (fun r hr v ↦ hA r (Ioo_subset_Icc_self hr) v)
    (fun r hr ↦ (hx r hr).continuousWithinAt)
    (fun r hr ↦ (hx r (Ioo_subset_Icc_self hr)).mono Ioo_subset_Icc_self)

end Solutions

section Propagator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **One-sided norm bound for propagators.** If `P : ℝ → H →L[ℝ] H` is continuous on `[s, t]`
(`s ≤ t`) and satisfies `⟪P r v, v⟫ ≤ ω * ‖v‖ ^ 2` on `[s, t]`, then
`‖TauCeti.propagator P t s‖ ≤ exp (ω * (t - s))`. -/
theorem norm_propagator_le_of_inner_le {P : ℝ → H →L[ℝ] H} {s t ω : ℝ} (hst : s ≤ t)
    (hP : ContinuousOn P (Icc s t)) (hω : ∀ r ∈ Icc s t, ∀ v, ⟪P r v, v⟫_ℝ ≤ ω * ‖v‖ ^ 2) :
    ‖propagator P t s‖ ≤ Real.exp (ω * (t - s)) := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp only [propagator_self, sub_self, mul_zero, Real.exp_zero]
    rw [ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v ↦ ?_
    let x : ℝ → H := fun r ↦ propagator P r s v
    have hPI : IntegrableOn P (Icc s t) := hP.integrableOn_Icc
    have hxc : ContinuousOn x (Icc s t) :=
      (continuousOn_propagator_left hPI (left_mem_Icc.mpr hlt.le)).clm_apply continuousOn_const
    have hg : ContinuousOn (fun u ↦ P u (x u)) (Icc s t) := hP.clm_apply hxc
    have hx_deriv : ∀ r ∈ Ioo s t, HasDerivWithinAt x (P r (x r)) (Ioo s t) r := by
      intro r hr
      have hnhds : Icc s t ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
      have heq : ∀ u ∈ Icc s t, x u = v + ∫ z in s..u, P z (x z) := fun u hu ↦
        propagator_apply_eq_add_integral hPI (left_mem_Icc.mpr hlt.le) hu v
      have hi_deriv : HasDerivAt (fun u ↦ v + ∫ z in s..u, P z (x z)) (P r (x r)) r := by
        have hint : IntervalIntegrable (fun z ↦ P z (x z)) volume s r :=
          (hg.mono (uIcc_subset_Icc (left_mem_Icc.mpr hlt.le)
            (Ioo_subset_Icc_self hr))).intervalIntegrable
        have hmeas : StronglyMeasurableAtFilter (fun z ↦ P z (x z)) (𝓝 r) :=
          ⟨Icc s t, hnhds, hg.aestronglyMeasurable measurableSet_Icc⟩
        have hcont_at : ContinuousAt (fun z ↦ P z (x z)) r := hg.continuousAt hnhds
        simpa using (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at).const_add v
      exact (hi_deriv.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds heq)).hasDerivWithinAt
    have hbound := norm_le_exp_mul_norm_of_inner_le_of_continuousOn
      (fun r hr w ↦ hω r (Ioo_subset_Icc_self hr) w) hxc hx_deriv t (right_mem_Icc.mpr hlt.le)
    simpa [x, propagator_self, ContinuousLinearMap.one_def] using hbound

/-- **One-sided growth bound for propagators.** If `P : ℝ → H →L[ℝ] H` is continuous and
satisfies `⟪P r v, v⟫ ≤ ω * ‖v‖ ^ 2` for all `r` and `v`, then `TauCeti.propagator P` has growth
bound `(1, ω)`. -/
theorem hasGrowthBound_propagator_of_inner_le {P : ℝ → H →L[ℝ] H} (hP : Continuous P) {ω : ℝ}
    (hω : ∀ r v, ⟪P r v, v⟫_ℝ ≤ ω * ‖v‖ ^ 2) :
    HasGrowthBound (propagator P) 1 ω := hasGrowthBound_iff.2 fun s t hst ↦ by
  simpa only [one_mul] using norm_propagator_le_of_inner_le hst hP.continuousOn fun r _ v ↦ hω r v

end Propagator

section Constant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **One-sided norm bound for operator exponentials.** If `A : H →L[ℝ] H` satisfies
`⟪A v, v⟫ ≤ ω * ‖v‖ ^ 2` for all `v : H`, then `‖exp (t • A)‖ ≤ exp (ω * t)` for all `0 ≤ t`. -/
theorem norm_exp_smul_le_of_inner_le {A : H →L[ℝ] H} {ω t : ℝ}
    (hA : ∀ v, ⟪A v, v⟫_ℝ ≤ ω * ‖v‖ ^ 2) (ht : 0 ≤ t) :
    ‖exp (t • A)‖ ≤ Real.exp (ω * t) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v ↦ ?_
  let x : ℝ → H := fun r ↦ exp (r • A) v
  have hx : ∀ r ∈ Icc (0 : ℝ) t, HasDerivWithinAt x (A (x r)) (Icc 0 t) r := by
    intro r _
    dsimp [x]
    rw [ContinuousLinearMap.apply_exp_smul_apply]
    exact (ContinuousLinearMap.hasDerivAt_exp_smul_apply A r v).hasDerivWithinAt
  have hbound := norm_le_exp_mul_norm_of_inner_le (fun _ _ w ↦ hA w) hx t (right_mem_Icc.mpr ht)
  simpa [x, zero_smul, exp_zero, ContinuousLinearMap.one_def] using hbound

/-- **One-sided growth bound for constant operators.** If `A : H →L[ℝ] H` satisfies
`⟪A v, v⟫ ≤ ω * ‖v‖ ^ 2` for all `v : H`, then `(t, s) ↦ exp ((t - s) • A)` has growth bound
`(1, ω)`. -/
theorem hasGrowthBound_exp_smul_of_inner_le {A : H →L[ℝ] H} {ω : ℝ}
    (hA : ∀ v, ⟪A v, v⟫_ℝ ≤ ω * ‖v‖ ^ 2) :
    HasGrowthBound (fun t s ↦ exp ((t - s) • A)) 1 ω := hasGrowthBound_iff.2 fun s t hst ↦ by
  simpa only [one_mul] using norm_exp_smul_le_of_inner_le hA (sub_nonneg.mpr hst)

end Constant

section Dissipative

/-- A bounded operator `A : H →L[ℝ] H` on a real inner product space is dissipative (as a total
unbounded operator) if and only if `⟪A v, v⟫ ≤ 0` for all `v : H`. -/
theorem _root_.TauCeti.Semigroups.isDissipative_toPMap_iff_real_inner_nonpos {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (A : H →L[ℝ] H) :
    TauCeti.Semigroups.IsDissipative ((A : H →ₗ[ℝ] H).toPMap ⊤) ↔
      ∀ v : H, ⟪A v, v⟫_ℝ ≤ 0 := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
  exact ⟨fun h v ↦ h ⟨v, trivial⟩, fun h v ↦ h v.val⟩

/-- A dissipative bounded operator `A : H →L[ℝ] H` on a real Hilbert space generates a contraction
evolution family `(t, s) ↦ exp ((t - s) • A)` with growth bound `(1, 0)`. -/
theorem hasGrowthBound_exp_smul_zero_of_isDissipative {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H}
    (hA : TauCeti.Semigroups.IsDissipative ((A : H →ₗ[ℝ] H).toPMap ⊤)) :
    HasGrowthBound (fun t s ↦ exp ((t - s) • A)) 1 0 :=
  hasGrowthBound_exp_smul_of_inner_le fun v ↦ by
    simpa only [zero_mul] using
      (TauCeti.Semigroups.isDissipative_toPMap_iff_real_inner_nonpos A).mp hA v

end Dissipative

end TauCeti
