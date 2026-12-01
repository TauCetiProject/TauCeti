/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Existence
import TauCeti.Analysis.Calculus.ContinuousMap.FixedPoint
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Analysis.PDE.Parabolic.EnergyEstimate.Basic
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Semilinear parabolic equations

Let `ι : V →L[ℝ] H` be a continuous linear map with dense range from a separable real Hilbert space
`V` into a real Hilbert space `H`, inducing `H → V*` (`ContinuousLinearMap.gelfandDual`). This file
solves the abstract semilinear parabolic problem

`u' + A(t) u = f + N(ι u)`, `u(a) = u₀`

on a bounded time interval `(a, b)`, for every `u₀ ∈ H` and `f ∈ L²(a, b; V*)`. The operators
`A(t) : V →L[ℝ] V*` are bounded and satisfy Gårding's inequality
`α ‖v‖² - β ‖ι v‖² ≤ A(t) v v` with `α > 0`, as in the linear theory. The nonlinearity `N : H → V*`
is of lower order, in the sense that it is defined on `H`. Its values may be as singular as those of
`A(t)`, so it may contain derivatives of `u`.

* If `N` is Lipschitz, then there is a weak solution on the whole interval
  (`TauCeti.exists_hasWeakLineDerivOn_gelfandDual_of_lipschitzWith`). Neither the interval nor the
  Lipschitz constant has to be small.
* If `N` is only Lipschitz on bounded sets, then weak solutions are still unique
  (`TauCeti.HasWeakLineDerivOn.eqOn_and_ae_eq_of_gelfandDual_of_lipschitzOnWith`). In general they
  may blow up in finite time. If moreover `N` is **dissipative**, which means that
  `N(ι v) v ≤ 0` for every `v ∈ V`, then they exist on the whole interval
  (`TauCeti.exists_hasWeakLineDerivOn_gelfandDual_of_apply_nonpos`).

The main example of a dissipative nonlinearity is the advection term of an incompressible fluid
whose advecting velocity has been smoothed. There `N(h)` is the divergence of `-(h ⊗ R h)` for a
smoothing operator `R` that maps into divergence-free fields. It is quadratic in `h`, so it is
Lipschitz on bounded sets but not Lipschitz. Integration by parts gives `N(ι v) v = 0`.
With Leray's mollification as `R`, this is his regularization of the Navier–Stokes equations.

## Main declarations

* `TauCeti.HasWeakLineDerivOn.norm_sq_le_of_gelfandDual_of_apply_le`: the energy bound for `‖w t‖`
  needs the equation only as an inequality, and only when it is tested with the solution. A
  dissipative nonlinearity can therefore be left out of it.
* `TauCeti.exists_hasWeakLineDerivOn_gelfandDual_of_lipschitzWith`: **existence** for a Lipschitz
  nonlinearity.
* `TauCeti.HasWeakLineDerivOn.eqOn_and_ae_eq_of_gelfandDual_of_lipschitzOnWith`: **uniqueness** for
  a nonlinearity that is Lipschitz on bounded sets.
* `TauCeti.exists_hasWeakLineDerivOn_gelfandDual_of_apply_nonpos`: **existence** for a dissipative
  nonlinearity that is Lipschitz on bounded sets.

## The argument

For a path `y ∈ C([a, b]; H)`, let `Φ y ∈ C([a, b]; H)` be the solution of the linear equation with
the right-hand side `f + N(y)`. The energy estimate for the difference of two solutions
(`TauCeti.HasWeakLineDerivOn.norm_sub_sq_add_mul_integral_le_of_gelfandDual`) bounds
`‖Φ y t - Φ z t‖²` by a multiple of `∫ₐᵗ ‖y - z‖²`, so `Φ` has a fixed point
(`ContinuousMap.existsUnique_isFixedPt_of_dist_pow_le_integral`), which is a solution. The same
estimate and Grönwall's inequality give uniqueness.

For a dissipative `N`, let `M > 0` be larger than the energy bound, and compose `N` with the radial
retraction onto the ball of radius `M`. This makes `N` Lipschitz, so there is a solution. The
retraction multiplies `ι v` by a scalar `c > 0`, and `N(ι (c v)) v = c⁻¹ N(ι (c v)) (c v) ≤ 0`, so
the truncated nonlinearity is still dissipative. Hence the solution obeys the energy bound and never
leaves the ball, where the truncation has no effect.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §9.2.1 (reaction–diffusion systems with a
  Lipschitz nonlinearity, by Banach's fixed point theorem).
* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001, Chapter III
  (evolution equations in a Gelfand triple, and the Navier–Stokes nonlinearity).
-/

public section

open MeasureTheory Filter Set Metric Real
open scoped NNReal

namespace TauCeti

section Energy

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {A : ℝ → V →L[ℝ] StrongDual ℝ V}
  {a b α β : ℝ}

/-- The difference of two weak solutions with the same initial value is controlled by the difference
of the right-hand sides, with a constant that does not depend on `t`. -/
private theorem norm_sub_sq_le_of_gelfandDual {u₁ u₂ : ℝ → V}
    {u₁' u₂' f₁ f₂ : ℝ → StrongDual ℝ V} {w₁ w₂ : ℝ → H}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u₁ t))) u₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo a b))) (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo a b)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo a b))) (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo a b)))
    (hf : MemLp (f₁ - f₂) 2 (volume.restrict (Ioo a b))) (hα : 0 < α) (hβ : 0 ≤ β)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₁' t + A t (u₁ t) = f₁ t)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₂' t + A t (u₂ t) = f₂ t)
    (hw₁ : ContinuousOn w₁ (Icc a b)) (hae₁ : (fun t ↦ ι (u₁ t)) =ᵐ[volume.restrict (Ioo a b)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc a b)) (hae₂ : (fun t ↦ ι (u₂ t)) =ᵐ[volume.restrict (Ioo a b)] w₂)
    (h₀ : w₁ a = w₂ a) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w₁ t - w₂ t‖ ^ 2 ≤ exp (2 * β * (b - a)) * α⁻¹ * ∫ s in a..t, ‖f₁ s - f₂ s‖ ^ 2 := by
  have key := h₁.norm_sub_sq_add_mul_integral_le_of_gelfandDual h₂ hu₁ hu₁' hu₂ hu₂' hf hα hβ hA
    heq₁ heq₂ hw₁ hae₁ hw₂ hae₂ ht
  rw [h₀, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at key
  have hu : 0 ≤ α * ∫ s in a..t, ‖u₁ s - u₂ s‖ ^ 2 :=
    mul_nonneg hα.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ by positivity)
  have hI : 0 ≤ ∫ s in a..t, ‖f₁ s - f₂ s‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ by positivity
  rw [mul_assoc]
  refine (le_add_of_nonneg_right hu).trans (key.trans ?_)
  gcongr
  exact ht.2

/-- **The energy bound from the tested inequality.** Let `A(t)` satisfy Gårding's inequality, and
let `u ∈ L²(a, b; V)` have the weak derivative `u' ∈ L²(a, b; V*)`. If
`u'(u) + A(t) u u ≤ f(u)` almost everywhere on `(a, b)`, then
`‖w t‖² ≤ exp (2 β (t - a)) (‖w a‖² + α⁻¹ ∫ₐᵗ ‖f‖²)` for every `t ∈ [a, b]`. -/
theorem HasWeakLineDerivOn.norm_sq_le_of_gelfandDual_of_apply_le {u : ℝ → V}
    {u' f : ℝ → StrongDual ℝ V} {w : ℝ → H}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hu' : MemLp u' 2 (volume.restrict (Ioo a b)))
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hα : 0 < α) (hβ : 0 ≤ β)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (hle : ∀ᵐ t ∂volume.restrict (Ioo a b), u' t (u t) + A t (u t) (u t) ≤ f t (u t))
    (hw : ContinuousOn w (Icc a b)) (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 ≤ exp (2 * β * (t - a)) * (‖w a‖ ^ 2 + α⁻¹ * ∫ s in a..t, ‖f s‖ ^ 2) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 (ht.1.trans ht.2)
  have htb : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hp : IntegrableOn (fun r ↦ u' r (u r)) (Ioo a b) :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).memLp_of_bilin 1 hu' hu)
  have hf2 : IntegrableOn (fun r ↦ ‖f r‖ ^ 2) (Ioo a b) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hw2 : ContinuousOn (fun r ↦ ‖w r‖ ^ 2) (Icc a b) := hw.norm.pow 2
  -- Pointwise, `2 u'(u) ≤ α⁻¹ ‖f‖² + 2 β ‖w‖²`, by the inequality, Gårding and Young.
  have hpt : ∀ᵐ r ∂volume.restrict (Ioo a b),
      2 * u' r (u r) ≤ α⁻¹ * ‖f r‖ ^ 2 + 2 * β * ‖w r‖ ^ 2 := by
    filter_upwards [hA, hle, hae] with r hAr hler haer
    have hfu : f r (u r) ≤ ‖f r‖ * ‖u r‖ := (le_norm_self _).trans ((f r).le_opNorm _)
    have hyoung : 2 * (‖f r‖ * ‖u r‖) ≤ α⁻¹ * ‖f r‖ ^ 2 + α * ‖u r‖ ^ 2 := by
      have h : 0 ≤ α⁻¹ * (‖f r‖ - α * ‖u r‖) ^ 2 := by positivity
      have hαα : α⁻¹ * (‖f r‖ - α * ‖u r‖) ^ 2 =
          α⁻¹ * ‖f r‖ ^ 2 + α * ‖u r‖ ^ 2 - 2 * (‖f r‖ * ‖u r‖) := by
        field_simp
        ring
      linarith
    rw [← haer]
    linarith [hAr (u r), mul_nonneg hα.le (sq_nonneg ‖u r‖)]
  have hbound : ∀ s ∈ Icc a t, ‖w s‖ ^ 2 ≤
      (‖w a‖ ^ 2 + α⁻¹ * ∫ r in a..t, ‖f r‖ ^ 2) + 2 * β * ∫ r in a..s, ‖w r‖ ^ 2 := by
    intro s hst
    have hs := htb hst
    have hid := h.norm_sq_sub_norm_sq_eq_of_gelfandDual hu hu' hw hae ha hs
    have hfs := (hf2.intervalIntegrable_of_mem_Icc ha hs).const_mul α⁻¹
    have hws := ((hw2.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc
      (μ := volume) hs.1).const_mul (2 * β)
    have hint : ∫ r in a..s, 2 * u' r (u r) ≤
        ∫ r in a..s, (α⁻¹ * ‖f r‖ ^ 2 + 2 * β * ‖w r‖ ^ 2) := by
      rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
      refine setIntegral_mono_ae_restrict
        ((hp.intervalIntegrable_of_mem_Icc ha hs).const_mul 2).1 (hfs.add hws).1 ?_
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hs.2) hpt
    have hfmono : ∫ r in a..s, ‖f r‖ ^ 2 ≤ ∫ r in a..t, ‖f r‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hst.1 hst.2
        (.of_forall fun _ ↦ by positivity) (hf2.intervalIntegrable_of_mem_Icc ha ht)
    rw [intervalIntegral.integral_add hfs hws, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
    linarith [mul_le_mul_of_nonneg_left hfmono (inv_nonneg.2 hα.le)]
  rw [mul_comm]
  exact le_mul_exp_of_le_add_mul_integral (hw2.mono htb).integrableOn_Icc (by positivity)
    (ae_restrict_of_forall_mem measurableSet_Icc hbound) (right_mem_Icc.2 ht.1)
    (hbound t (right_mem_Icc.2 ht.1))

/-- **Uniqueness for semilinear parabolic equations.** Let `A(t)` satisfy Gårding's inequality, and
let `N : H → V*` be Lipschitz on every ball about the origin. If `u₁` and `u₂` are weak solutions of
`u' + A(t) u = f + N(ι u)` on `(a, b)` whose continuous representatives agree at `a`, then these
agree on `[a, b]`, and `u₁ = u₂` almost everywhere on `(a, b)`. -/
theorem HasWeakLineDerivOn.eqOn_and_ae_eq_of_gelfandDual_of_lipschitzOnWith
    {N : H → StrongDual ℝ V} (hN : ∀ r, ∃ K : ℝ≥0, LipschitzOnWith K N (closedBall 0 r))
    {u₁ u₂ : ℝ → V} {u₁' u₂' f : ℝ → StrongDual ℝ V} {w₁ w₂ : ℝ → H}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u₁ t))) u₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo a b))) (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo a b)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo a b))) (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo a b)))
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₁' t + A t (u₁ t) = f t + N (w₁ t))
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₂' t + A t (u₂ t) = f t + N (w₂ t))
    (hw₁ : ContinuousOn w₁ (Icc a b)) (hae₁ : (fun t ↦ ι (u₁ t)) =ᵐ[volume.restrict (Ioo a b)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc a b)) (hae₂ : (fun t ↦ ι (u₂ t)) =ᵐ[volume.restrict (Ioo a b)] w₂)
    (h₀ : w₁ a = w₂ a) :
    EqOn w₁ w₂ (Icc a b) ∧ u₁ =ᵐ[volume.restrict (Ioo a b)] u₂ := by
  -- On a ball that contains both solutions, `N` is Lipschitz.
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hw₁
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hw₂
  obtain ⟨K, hK⟩ := hN (max M₁ M₂)
  have hmaps₁ : MapsTo w₁ (Icc a b) (closedBall 0 (max M₁ M₂)) := fun t ht ↦
    mem_closedBall_zero_iff.2 ((hM₁ t ht).trans (le_max_left _ _))
  have hmaps₂ : MapsTo w₂ (Icc a b) (closedBall 0 (max M₁ M₂)) := fun t ht ↦
    mem_closedBall_zero_iff.2 ((hM₂ t ht).trans (le_max_right _ _))
  have hNw : ContinuousOn (fun t ↦ N (w₁ t) - N (w₂ t)) (Icc a b) :=
    (hK.continuousOn.comp hw₁ hmaps₁).sub (hK.continuousOn.comp hw₂ hmaps₂)
  have hdiff : ContinuousOn (fun t ↦ ‖w₁ t - w₂ t‖ ^ 2) (Icc a b) := (hw₁.sub hw₂).norm.pow 2
  set C := exp (2 * β * (b - a)) * α⁻¹
  have hle : ∀ t ∈ Icc a b,
      ‖w₁ t - w₂ t‖ ^ 2 ≤ 0 + C * K ^ 2 * ∫ s in a..t, ‖w₁ s - w₂ s‖ ^ 2 := by
    intro t ht
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    refine (norm_sub_sq_le_of_gelfandDual h₁ h₂ hu₁ hu₁' hu₂ hu₂' (f₁ := fun t ↦ f t + N (w₁ t))
      (f₂ := fun t ↦ f t + N (w₂ t)) ?_ hα hβ hA heq₁ heq₂ hw₁ hae₁ hw₂ hae₂ h₀ ht).trans ?_
    · simpa only [Pi.sub_def, add_sub_add_left_eq_sub] using
        ContinuousOn.memLp_restrict_of_subset_isCompact hNw isCompact_Icc measurableSet_Ioo
          Ioo_subset_Icc_self 2
    simp only [add_sub_add_left_eq_sub]
    rw [zero_add, mul_assoc C, ← intervalIntegral.integral_const_mul ((K : ℝ) ^ 2)]
    gcongr
    refine intervalIntegral.integral_mono_on ht.1
      (((hNw.norm.pow 2).mono hsub).intervalIntegrable_of_Icc ht.1)
      (((hdiff.mono hsub).intervalIntegrable_of_Icc ht.1).const_mul _) fun s hs ↦ ?_
    rw [← mul_pow, ← dist_eq_norm, ← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg
      (hK.dist_le_mul _ (hmaps₁ (hsub hs)) _ (hmaps₂ (hsub hs))) 2
  have heq : EqOn w₁ w₂ (Icc a b) := fun t ht ↦ by
    have h := le_mul_exp_of_le_add_mul_integral hdiff.integrableOn_Icc (by positivity)
      (ae_restrict_of_forall_mem measurableSet_Icc hle) ht (hle t ht)
    rw [zero_mul] at h
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (h.antisymm (by positivity))))
  refine ⟨heq, h₁.ae_eq_of_gelfandDual h₂ hu₁ hu₁' hu₂ hu₂' hα hβ hA heq₁ ?_ hw₁ hae₁ hw₂ hae₂ h₀⟩
  filter_upwards [heq₂, ae_restrict_mem measurableSet_Ioo] with t e₂ ht
  rw [e₂, heq (Ioo_subset_Icc_self ht)]

end Energy

section Existence

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {ι : V →L[ℝ] H} {A : ℝ → V →L[ℝ] StrongDual ℝ V} {f : ℝ → StrongDual ℝ V}
  {N : H → StrongDual ℝ V} {a b α β Λ : ℝ}

omit [CompleteSpace V] [TopologicalSpace.SeparableSpace V] [CompleteSpace H] in
/-- Gårding's inequality remains true if `β` is replaced by `max β 0`. -/
private theorem ae_garding_max
    (hA : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - max β 0 * ‖ι v‖ ^ 2 ≤ A t v v := by
  filter_upwards [hA] with t ht v
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_left β 0) (sq_nonneg _)) _).trans
    (ht v)

/-- **Existence for semilinear parabolic equations with a Lipschitz nonlinearity.** Let `A(t)` be
bounded and satisfy Gårding's inequality, let `f ∈ L²(a, b; V*)`, and let `N : H → V*` be Lipschitz.
For every `u₀ ∈ H` there is `u ∈ L²(a, b; V)` with weak derivative
`f + N(w) - A(t) u ∈ L²(a, b; V*)`, where `w` is the continuous representative of `ι u` and
`w a = u₀`. Neither the interval nor the Lipschitz constant has to be small. -/
theorem exists_hasWeakLineDerivOn_gelfandDual_of_lipschitzWith (hι : DenseRange ι) (hab : a ≤ b)
    (hA : ∀ u v, AEStronglyMeasurable (fun t ↦ A t u v) (volume.restrict (Ioo a b)))
    (hA_bound : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖A t‖ ≤ Λ) (hα : 0 < α)
    (hA_garding : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) {K : ℝ≥0} (hN : LipschitzWith K N) (u₀ : H) :
    ∃ u : ℝ → V, ∃ w : ℝ → H, MemLp u 2 (volume.restrict (Ioo a b)) ∧
      MemLp (fun t ↦ f t + N (w t) - A t (u t)) 2 (volume.restrict (Ioo a b)) ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t)))
        (fun t ↦ f t + N (w t) - A t (u t)) 1 ∧
      ContinuousOn w (Icc a b) ∧ (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w ∧
      w a = u₀ := by
  have hA' := ae_garding_max hA_garding
  have hcont (y : C(Icc a b, H)) : Continuous (IccExtend hab y) := y.continuous.Icc_extend'
  have hNy (y z : C(Icc a b, H)) :
      Continuous fun t ↦ N (IccExtend hab y t) - N (IccExtend hab z t) :=
    (hN.continuous.comp (hcont y)).sub (hN.continuous.comp (hcont z))
  have hmem (y : C(Icc a b, H)) :
      MemLp (fun t ↦ f t + N (IccExtend hab y t)) 2 (volume.restrict (Ioo a b)) :=
    hf.add (ContinuousOn.memLp_restrict_of_subset_isCompact
      (hN.continuous.comp (hcont y)).continuousOn isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2)
  -- `Φ y` is the continuous representative of the solution with the right-hand side `f + N(y)`.
  choose U W hU hU' hd hW hae hW₀ using fun y ↦
    exists_hasWeakLineDerivOn_gelfandDual hι hab hA hA_bound hα hA_garding (hmem y) u₀
  let Φ : C(Icc a b, H) → C(Icc a b, H) := fun y ↦ ⟨(Icc a b).domRestrict (W y), (hW y).domRestrict⟩
  obtain ⟨y, hy, -⟩ := ContinuousMap.existsUnique_isFixedPt_of_dist_pow_le_integral (Φ := Φ)
    (hab := hab) (K := exp (2 * max β 0 * (b - a)) * α⁻¹ * K ^ 2) two_ne_zero fun y z t ↦ by
      rw [dist_eq_norm]
      refine (norm_sub_sq_le_of_gelfandDual (hd y) (hd z) (hU y) (hU' y) (hU z) (hU' z)
        ((hmem y).sub (hmem z)) hα (le_max_right β 0) hA'
        (.of_forall fun _ ↦ sub_add_cancel _ _) (.of_forall fun _ ↦ sub_add_cancel _ _) (hW y)
        (hae y) (hW z) (hae z) ((hW₀ y).trans (hW₀ z).symm) t.property).trans ?_
      simp only [add_sub_add_left_eq_sub]
      rw [mul_assoc _ ((K : ℝ) ^ 2), ← intervalIntegral.integral_const_mul ((K : ℝ) ^ 2)]
      gcongr
      refine intervalIntegral.integral_mono_on t.property.1
        (((hNy y z).norm.pow 2).intervalIntegrable _ _)
        ((continuous_const.mul (((hcont y).dist (hcont z)).pow 2)).intervalIntegrable _ _)
        fun s _ ↦ ?_
      rw [← mul_pow, ← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg (hN.dist_le_mul _ _) 2
  have hyW {t : ℝ} (ht : t ∈ Icc a b) : W y t = IccExtend hab y t := by
    rw [IccExtend_of_mem hab _ ht]
    exact congrArg (fun z : C(Icc a b, H) ↦ z ⟨t, ht⟩) hy.eq
  refine ⟨U y, IccExtend hab y, hU y, hU' y, hd y, (hcont y).continuousOn, ?_, ?_⟩
  · filter_upwards [hae y, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, hyW (Ioo_subset_Icc_self htI)]
  · rw [← hyW (left_mem_Icc.2 hab), hW₀]

/-- **Existence for semilinear parabolic equations with a dissipative nonlinearity.** Let `A(t)` be
bounded and satisfy Gårding's inequality, and let `f ∈ L²(a, b; V*)`. Let `N : H → V*` be Lipschitz
on every ball about the origin, with `N(ι v) v ≤ 0` for every `v ∈ V`. For every `u₀ ∈ H` there is
`u ∈ L²(a, b; V)` with weak derivative `f + N(w) - A(t) u ∈ L²(a, b; V*)`, where `w` is the
continuous representative of `ι u` and `w a = u₀`. Neither the data nor the interval has to be
small, although `N` may grow arbitrarily fast. The solution is unique by
`TauCeti.HasWeakLineDerivOn.eqOn_and_ae_eq_of_gelfandDual_of_lipschitzOnWith`. -/
theorem exists_hasWeakLineDerivOn_gelfandDual_of_apply_nonpos (hι : DenseRange ι) (hab : a ≤ b)
    (hA : ∀ u v, AEStronglyMeasurable (fun t ↦ A t u v) (volume.restrict (Ioo a b)))
    (hA_bound : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖A t‖ ≤ Λ) (hα : 0 < α)
    (hA_garding : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hN : ∀ r, ∃ K : ℝ≥0, LipschitzOnWith K N (closedBall 0 r)) (hN' : ∀ v, N (ι v) v ≤ 0)
    (u₀ : H) :
    ∃ u : ℝ → V, ∃ w : ℝ → H, MemLp u 2 (volume.restrict (Ioo a b)) ∧
      MemLp (fun t ↦ f t + N (w t) - A t (u t)) 2 (volume.restrict (Ioo a b)) ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t)))
        (fun t ↦ f t + N (w t) - A t (u t)) 1 ∧
      ContinuousOn w (Icc a b) ∧ (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w ∧
      w a = u₀ := by
  have hA' := ae_garding_max hA_garding
  -- Truncate `N` outside the ball of radius `M > 0`, where `M` is larger than the energy bound.
  set B := exp (2 * max β 0 * (b - a)) * (‖u₀‖ ^ 2 + α⁻¹ * ∫ s in a..b, ‖f s‖ ^ 2)
  set M := √B + 1
  have hM : 0 < M := by positivity
  obtain ⟨K, hK⟩ := hN M
  have hNM : LipschitzWith (K * 2) (N ∘ radialRetraction M) :=
    lipschitzOnWith_univ.1 <| hK.comp (lipschitzWith_radialRetraction hM.le).lipschitzOnWith
      fun x _ ↦ radialRetraction_mem_closedBall hM.le x
  obtain ⟨u, w, hu, hu', hd, hw, hae, hw₀⟩ :=
    exists_hasWeakLineDerivOn_gelfandDual_of_lipschitzWith hι hab hA hA_bound hα hA' hf hNM u₀
  -- The truncated nonlinearity is still dissipative, so `w` stays in the ball.
  have hdiss (v : V) : N (radialRetraction M (ι v)) v ≤ 0 := by
    rcases le_or_gt ‖ι v‖ M with hv | hv
    · rw [radialRetraction_of_norm_le hv]
      exact hN' v
    have hc : 0 < min 1 (M / ‖ι v‖) := lt_min one_pos (div_pos hM (hM.trans hv))
    have h := hN' (min 1 (M / ‖ι v‖) • v)
    rw [map_smul, map_smul, smul_eq_mul, ← radialRetraction_def] at h
    exact nonpos_of_mul_nonpos_right h hc
  have hbound : ∀ t ∈ Icc a b, radialRetraction M (w t) = w t := by
    intro t ht
    have h := hd.norm_sq_le_of_gelfandDual_of_apply_le hu hu' hf hα (le_max_right β 0) hA' (by
      filter_upwards [hae] with s hs
      have := hdiss (u s)
      simp only [Function.comp_apply, ← hs, sub_apply, add_apply]
      linarith) hw hae ht
    have hI : 0 ≤ ∫ s in a..t, ‖f s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ by positivity
    have hIt : ∫ s in a..t, ‖f s‖ ^ 2 ≤ ∫ s in a..b, ‖f s‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (.of_forall fun _ ↦ by positivity)
        (IntegrableOn.intervalIntegrable_of_mem_Icc
          ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf) (left_mem_Icc.2 hab)
          (right_mem_Icc.2 hab))
    have hB : ‖w t‖ ^ 2 ≤ B := by
      refine h.trans ?_
      simp only [hw₀, B]
      gcongr
      exact ht.2
    exact radialRetraction_of_norm_le
      ((le_sqrt_of_sq_le hB).trans (le_add_of_nonneg_right one_pos.le))
  have hcongr : (fun t ↦ f t + (N ∘ radialRetraction M) (w t) - A t (u t))
      =ᵐ[volume.restrict (Ioo a b)] fun t ↦ f t + N (w t) - A t (u t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Function.comp_apply, hbound t (Ioo_subset_Icc_self ht)]
  exact ⟨u, w, hu, hu'.ae_eq hcongr, hd.congr_ae_deriv hcongr, hw, hae, hw₀⟩

end Existence

end TauCeti
