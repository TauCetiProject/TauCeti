/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.Calculus.Morse.Basic
public import TauCeti.Analysis.Calculus.Morse.GradientFlow
public import TauCeti.Dynamics.Flow.Stable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Energy
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Calculus.Morse.Stable

/-!
# Connecting orbits depend continuously on their initial point in `L²`

Let `f` be a differentiable function on a real Hilbert space `E`, let `φ` be a negative gradient
flow of `f`, and let `p` and `q` be nondegenerate critical points of `f`. Two points `x` and `y`
of `W^u(p) ∩ W^s(q)` have orbits which differ by a square integrable path
(`IsIntegralCurve.memLp_two_sub`). This file shows that this path tends to `0` in `L²(ℝ, E)` as
`y` tends to `x` within `W^u(p) ∩ W^s(q)`
(`Flow.IsNegativeGradient.tendsto_integral_norm_sub_sq`). This is the estimate behind
the continuity of the inverse of the identification of the Sobolev moduli of connecting
trajectories with `W^u(p) ∩ W^s(q)`
(`IsIntegralCurve.sobolevModuliHomeomorph`).

On a compact time interval the integral is controlled by the continuity of the flow. The tails
are controlled by the energy. Near a nondegenerate critical point `q` the distance to `q` is at
most a multiple of the norm of the gradient
(`TauCeti.IsNondegenerateCriticalPoint.exists_mul_norm_sub_le_norm_gradient`), and the energy
barrier `IsIntegralCurve.dist_le_of_lt_add_mul` keeps a trajectory which tends to `q`, once it is
close to `q` at a value close to `f q`, in the region where this bound holds. After such a time
`a` the square integral of the distance to `q` is therefore at most a multiple of the remaining
energy `f (γ a) - f q`, and both the multiple and the neighbourhood of `q` in which `γ a` has to
lie are independent of the trajectory
(`TauCeti.IsNondegenerateCriticalPoint.exists_forall_setIntegral_Ioi_norm_sub_sq_le`). The same
holds before time `a` near the critical point `p` at `-∞`
(`TauCeti.IsNondegenerateCriticalPoint.exists_forall_setIntegral_Iic_norm_sub_sq_le`). Since the
remaining energy depends continuously on the initial point, the tails of the orbits of all
points of `W^u(p) ∩ W^s(q)` near `x` are uniformly small.

## Main results

* `TauCeti.IsNondegenerateCriticalPoint.exists_forall_setIntegral_Ioi_norm_sub_sq_le` and
  `TauCeti.IsNondegenerateCriticalPoint.exists_forall_setIntegral_Iic_norm_sub_sq_le`: the
  square integral of the distance to a nondegenerate critical point along a forward or backward
  tail of a trajectory tending to it is bounded by the energy of that tail.
* `Flow.IsNegativeGradient.tendsto_integral_norm_sub_sq`: the orbits of the points of
  `W^u(p) ∩ W^s(q)` depend continuously in `L²(ℝ, E)` on the initial point.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics **111**, Birkhäuser, 1993, Chapter 2
  (the trajectory spaces as subsets of Sobolev spaces of paths).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Section 6.5.a (the energy of trajectories).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {p q : E}

namespace TauCeti

/-- Near a nondegenerate critical point `q`, a negative gradient trajectory tending to `q` which
lies in a fixed neighbourhood of `q` at the time `a` stays, after `a`, where the norm of the
gradient bounds a fixed multiple of the distance to `q`. -/
private theorem IsNondegenerateCriticalPoint.exists_forall_mul_norm_sub_le_norm_gradient_of_le
    (hq : IsNondegenerateCriticalPoint f q) :
    ∃ c > 0, ∃ U ∈ 𝓝 q, ∀ γ : ℝ → E, IsIntegralCurve γ (fun _ x ↦ -∇ f x) →
      (∀ t, DifferentiableAt ℝ f (γ t)) → Tendsto γ atTop (𝓝 q) → ∀ a, γ a ∈ U →
      ∀ t, a ≤ t → c * ‖γ t - q‖ ≤ ‖∇ f (γ t)‖ := by
  obtain ⟨c, hc, hev⟩ := hq.exists_mul_norm_sub_le_norm_gradient
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hfq : ContinuousAt f q := hq.contDiffAt.continuousAt
  -- A trajectory starting in `U` cannot cross the annulus `ρ / 4 < dist w q < ρ / 2`, on which
  -- the norm of the gradient is at least `c * (ρ / 4)`.
  have hU : ∀ᶠ w in 𝓝 q, f w < f q + c * (ρ / 4) * (ρ / 2 - ρ / 4) :=
    hfq.eventually (gt_mem_nhds (by nlinarith [mul_pos hc hρ]))
  refine ⟨c, hc, Metric.closedBall q (ρ / 4) ∩ {w | f w < f q + c * (ρ / 4) * (ρ / 2 - ρ / 4)},
    inter_mem (Metric.closedBall_mem_nhds q (by positivity)) hU,
    fun γ hγ hfγ hγq a ha t hat ↦ hball ?_⟩
  have hm : ∀ τ, f q ≤ f (γ τ) :=
    (hγ.antitone_comp_neg_gradient hfγ).le_of_tendsto (hfq.tendsto.comp hγq)
  have hbar : ∀ w, ρ / 4 < dist w q → dist w q < ρ / 2 → c * (ρ / 4) ≤ ‖∇ f w‖ := by
    intro w h₁ h₂
    have hw := hball (show dist w q < ρ by linarith)
    rw [← dist_eq_norm] at hw
    nlinarith
  have hdist := hγ.dist_le_of_lt_add_mul hfγ (fun _ ↦ fderiv_apply_neg_gradient_nonpos _ _)
    (by positivity) (fun w h₁ h₂ ↦ mul_norm_neg_gradient_le_neg_fderiv (hbar w h₁ h₂)) hm
    ha.1 ha.2 hat
  linarith

/-- The backward counterpart of
`TauCeti.IsNondegenerateCriticalPoint.exists_forall_mul_norm_sub_le_norm_gradient_of_le`, by
reversing time. -/
private theorem IsNondegenerateCriticalPoint.exists_forall_mul_norm_sub_le_norm_gradient_of_ge
    (hp : IsNondegenerateCriticalPoint f p) :
    ∃ c > 0, ∃ U ∈ 𝓝 p, ∀ γ : ℝ → E, IsIntegralCurve γ (fun _ x ↦ -∇ f x) →
      (∀ t, DifferentiableAt ℝ f (γ t)) → Tendsto γ atBot (𝓝 p) → ∀ a, γ a ∈ U →
      ∀ t, t ≤ a → c * ‖γ t - p‖ ≤ ‖∇ f (γ t)‖ := by
  obtain ⟨c, hc, U, hU, h⟩ := hp.neg.exists_forall_mul_norm_sub_le_norm_gradient_of_le
  refine ⟨c, hc, U, hU, fun γ hγ hfγ hγp a ha t hta ↦ ?_⟩
  have := h (fun t ↦ γ (-t)) hγ.comp_neg_neg_gradient (fun t ↦ (hfγ (-t)).neg)
    (hγp.comp tendsto_neg_atTop_atBot) (-a) (by simpa using ha) (-t) (neg_le_neg hta)
  simpa [gradient_neg] using this

/-- Where the norm of the gradient bounds `c` times the distance to `q` along a curve, the
square integral of that distance is at most `c⁻²` times the energy. -/
private theorem integrableOn_and_setIntegral_le_of_mul_norm_sub_le {γ : ℝ → E}
    (hγ : Continuous γ) {s : Set ℝ} (hs : MeasurableSet s) {c : ℝ} (hc : 0 < c)
    (h : ∀ t ∈ s, c * ‖γ t - q‖ ≤ ‖∇ f (γ t)‖)
    (hint : IntegrableOn (fun t ↦ ‖∇ f (γ t)‖ ^ 2) s) :
    IntegrableOn (fun t ↦ ‖γ t - q‖ ^ 2) s ∧
      ∫ t in s, ‖γ t - q‖ ^ 2 ≤ (c ^ 2)⁻¹ * ∫ t in s, ‖∇ f (γ t)‖ ^ 2 := by
  have hle : ∀ t ∈ s, ‖γ t - q‖ ^ 2 ≤ (c ^ 2)⁻¹ * ‖∇ f (γ t)‖ ^ 2 := fun t ht ↦ by
    rw [le_inv_mul_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (h t ht) 2
  have hint' : IntegrableOn (fun t ↦ ‖γ t - q‖ ^ 2) s :=
    (hint.const_mul (c ^ 2)⁻¹).mono'
      ((hγ.sub continuous_const).norm.pow 2).aestronglyMeasurable
      ((ae_restrict_iff' hs).2 (ae_of_all _ fun t ht ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hle t ht))
  exact ⟨hint', (setIntegral_mono_on hint' (hint.const_mul _) hs hle).trans_eq
    (integral_const_mul _ _)⟩

/-- **The forward tail of a trajectory near a nondegenerate critical point is square integrable,
with the energy as bound.** For a nondegenerate critical point `q` there are a constant `C` and
a neighbourhood `U` of `q` such that for every negative gradient trajectory `γ` tending to `q`
and every time `a` with `γ a ∈ U`, the square integral of `‖γ t - q‖` over `t > a` is at most
`C (f (γ a) - f q)`. -/
theorem IsNondegenerateCriticalPoint.exists_forall_setIntegral_Ioi_norm_sub_sq_le
    (hq : IsNondegenerateCriticalPoint f q) :
    ∃ C ≥ 0, ∃ U ∈ 𝓝 q, ∀ γ : ℝ → E, IsIntegralCurve γ (fun _ x ↦ -∇ f x) →
      (∀ t, DifferentiableAt ℝ f (γ t)) → Tendsto γ atTop (𝓝 q) → ∀ a, γ a ∈ U →
      IntegrableOn (fun t ↦ ‖γ t - q‖ ^ 2) (Ioi a) ∧
        ∫ t in Ioi a, ‖γ t - q‖ ^ 2 ≤ C * (f (γ a) - f q) := by
  obtain ⟨c, hc, U, hU, h⟩ := hq.exists_forall_mul_norm_sub_le_norm_gradient_of_le
  refine ⟨(c ^ 2)⁻¹, by positivity, U, hU, fun γ hγ hfγ hγq a ha ↦ ?_⟩
  have hfq : Tendsto (f ∘ γ) atTop (𝓝 (f q)) := hq.contDiffAt.continuousAt.tendsto.comp hγq
  rw [← (hγ.isIntegralCurveOn _).integral_Ioi_norm_gradient_sq_eq_sub a (fun t _ ↦ hfγ t) hfq]
  exact integrableOn_and_setIntegral_le_of_mul_norm_sub_le hγ.continuous measurableSet_Ioi hc
    (fun t ht ↦ h γ hγ hfγ hγq a ha t ht.le)
    ((hγ.isIntegralCurveOn _).integrableOn_Ioi_norm_gradient_sq a (fun t _ ↦ hfγ t) hfq)

/-- **The backward tail of a trajectory near a nondegenerate critical point is square
integrable, with the energy as bound.** For a nondegenerate critical point `p` there are a
constant `C` and a neighbourhood `U` of `p` such that for every negative gradient trajectory `γ`
tending to `p` at `-∞` and every time `a` with `γ a ∈ U`, the square integral of `‖γ t - p‖`
over `t ≤ a` is at most `C (f p - f (γ a))`. -/
theorem IsNondegenerateCriticalPoint.exists_forall_setIntegral_Iic_norm_sub_sq_le
    (hp : IsNondegenerateCriticalPoint f p) :
    ∃ C ≥ 0, ∃ U ∈ 𝓝 p, ∀ γ : ℝ → E, IsIntegralCurve γ (fun _ x ↦ -∇ f x) →
      (∀ t, DifferentiableAt ℝ f (γ t)) → Tendsto γ atBot (𝓝 p) → ∀ a, γ a ∈ U →
      IntegrableOn (fun t ↦ ‖γ t - p‖ ^ 2) (Iic a) ∧
        ∫ t in Iic a, ‖γ t - p‖ ^ 2 ≤ C * (f p - f (γ a)) := by
  obtain ⟨c, hc, U, hU, h⟩ := hp.exists_forall_mul_norm_sub_le_norm_gradient_of_ge
  refine ⟨(c ^ 2)⁻¹, by positivity, U, hU, fun γ hγ hfγ hγp a ha ↦ ?_⟩
  have hfp : Tendsto (f ∘ γ) atBot (𝓝 (f p)) := hp.contDiffAt.continuousAt.tendsto.comp hγp
  rw [← (hγ.isIntegralCurveOn _).integral_Iic_norm_gradient_sq_eq_sub a (fun t _ ↦ hfγ t) hfp]
  exact integrableOn_and_setIntegral_le_of_mul_norm_sub_le hγ.continuous measurableSet_Iic hc
    (fun t ht ↦ h γ hγ hfγ hγp a ha t ht)
    ((hγ.isIntegralCurveOn _).integrableOn_Iic_norm_gradient_sq a (fun t _ ↦ hfγ t) hfp)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- The squared distance of two points is at most twice the sum of their squared distances to a
third point. -/
private theorem norm_sub_sq_le_two_mul (a b r : E) :
    ‖a - b‖ ^ 2 ≤ 2 * (‖a - r‖ ^ 2 + ‖b - r‖ ^ 2) := by
  have h : ‖a - b‖ ≤ ‖a - r‖ + ‖b - r‖ := by
    simpa [norm_sub_rev b r] using norm_sub_le_norm_sub_add_norm_sub a r b
  nlinarith [sq_nonneg (‖a - r‖ - ‖b - r‖), norm_nonneg (a - b)]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- The square integral of the difference of two curves is bounded by its value on the compact
interval `[-T, T]` and by the square integrals of their distances to `p` before `-T` and to `q`
after `T`. -/
private theorem integral_norm_sub_sq_le {γ δ : ℝ → E}
    (hint : Integrable fun t ↦ ‖γ t - δ t‖ ^ 2) {T κ : ℝ} (hT : 0 ≤ T)
    (hγp : IntegrableOn (fun t ↦ ‖γ t - p‖ ^ 2) (Iic (-T)))
    (hδp : IntegrableOn (fun t ↦ ‖δ t - p‖ ^ 2) (Iic (-T)))
    (hγq : IntegrableOn (fun t ↦ ‖γ t - q‖ ^ 2) (Ioi T))
    (hδq : IntegrableOn (fun t ↦ ‖δ t - q‖ ^ 2) (Ioi T))
    (hmid : ∀ t ∈ Ioc (-T) T, ‖γ t - δ t‖ ^ 2 ≤ κ) :
    ∫ t, ‖γ t - δ t‖ ^ 2 ≤
      2 * ((∫ t in Iic (-T), ‖γ t - p‖ ^ 2) + ∫ t in Iic (-T), ‖δ t - p‖ ^ 2) + 2 * T * κ +
        2 * ((∫ t in Ioi T, ‖γ t - q‖ ^ 2) + ∫ t in Ioi T, ‖δ t - q‖ ^ 2) := by
  have hsplit : ∫ t, ‖γ t - δ t‖ ^ 2 = (∫ t in Iic (-T), ‖γ t - δ t‖ ^ 2) +
      (∫ t in Ioc (-T) T, ‖γ t - δ t‖ ^ 2) + ∫ t in Ioi T, ‖γ t - δ t‖ ^ 2 := by
    rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint.integrableOn
      hint.integrableOn, Iic_union_Ioc_eq_Iic (by linarith),
      intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn]
  have hp : ∫ t in Iic (-T), ‖γ t - δ t‖ ^ 2 ≤
      2 * ((∫ t in Iic (-T), ‖γ t - p‖ ^ 2) + ∫ t in Iic (-T), ‖δ t - p‖ ^ 2) := by
    rw [← integral_add hγp hδp, ← integral_const_mul]
    exact setIntegral_mono_on hint.integrableOn ((hγp.add hδp).const_mul 2) measurableSet_Iic
      fun t _ ↦ norm_sub_sq_le_two_mul _ _ _
  have hq : ∫ t in Ioi T, ‖γ t - δ t‖ ^ 2 ≤
      2 * ((∫ t in Ioi T, ‖γ t - q‖ ^ 2) + ∫ t in Ioi T, ‖δ t - q‖ ^ 2) := by
    rw [← integral_add hγq hδq, ← integral_const_mul]
    exact setIntegral_mono_on hint.integrableOn ((hγq.add hδq).const_mul 2) measurableSet_Ioi
      fun t _ ↦ norm_sub_sq_le_two_mul _ _ _
  have hm : ∫ t in Ioc (-T) T, ‖γ t - δ t‖ ^ 2 ≤ 2 * T * κ := by
    refine (setIntegral_mono_on hint.integrableOn (integrableOn_const measure_Ioc_lt_top.ne)
      measurableSet_Ioc hmid).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring
  linarith

end TauCeti

namespace Flow

open TauCeti

variable {φ : _root_.Flow ℝ E} {x : E}

/-- For a point `x` of `W^u(p) ∩ W^s(q)` and `η > 0` there is a time `T ≥ 0` such that, for all
points `y` of `W^u(p) ∩ W^s(q)` near `x`, the square integrals of the distance of the orbit of `y`
to `p` before `-T` and to `q` after `T` are at most `η`. -/
private theorem IsNegativeGradient.exists_eventually_setIntegral_norm_sub_sq_le
    (hφ : IsNegativeGradient φ f) (hf : Differentiable ℝ f)
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hx : x ∈ unstableSet φ p ∩ stableSet φ q) {η : ℝ} (hη : 0 < η) :
    ∃ T ≥ 0, ∀ᶠ y in 𝓝[unstableSet φ p ∩ stableSet φ q] x,
      (IntegrableOn (fun t ↦ ‖φ t y - p‖ ^ 2) (Iic (-T)) ∧
        ∫ t in Iic (-T), ‖φ t y - p‖ ^ 2 ≤ η) ∧
      (IntegrableOn (fun t ↦ ‖φ t y - q‖ ^ 2) (Ioi T) ∧ ∫ t in Ioi T, ‖φ t y - q‖ ^ 2 ≤ η) := by
  obtain ⟨Cp, hCp, Up, hUp, hP⟩ := hp.exists_forall_setIntegral_Iic_norm_sub_sq_le
  obtain ⟨Cq, hCq, Uq, hUq, hQ⟩ := hq.exists_forall_setIntegral_Ioi_norm_sub_sq_le
  -- An energy margin `η'` with `Cp * η' ≤ η` and `Cq * η' ≤ η`.
  set η' := η / (Cp + Cq + 1) with hη'
  have hη'0 : 0 < η' := by positivity
  have hCpη : Cp * η' ≤ η := by
    rw [hη', mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hCqη : Cq * η' ≤ η := by
    rw [hη', mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hφc (t : ℝ) : Continuous fun y ↦ φ t y := φ.continuous continuous_const continuous_id
  have hxp : Tendsto (fun t ↦ φ t x) atBot (𝓝 p) := mem_unstableSet.1 hx.1
  have hxq : Tendsto (fun t ↦ φ t x) atTop (𝓝 q) := mem_stableSet.1 hx.2
  -- A time `T` at which the orbit of `x` is inside `Up` and `Uq` with less than `η'` energy left.
  obtain ⟨T, hT0, ⟨hTq, hTfq⟩, hTp, hTfp⟩ : ∃ T, 0 ≤ T ∧
      (φ T x ∈ interior Uq ∧ f (φ T x) < f q + η') ∧
        φ (-T) x ∈ interior Up ∧ f p - η' < f (φ (-T) x) := by
    have h1 : ∀ᶠ T in atTop, φ T x ∈ interior Uq ∧ f (φ T x) < f q + η' :=
      (hxq.eventually (interior_mem_nhds.2 hUq)).and
        (((hf.continuous.tendsto q).comp hxq).eventually (gt_mem_nhds (by linarith)))
    have h2 : ∀ᶠ T in atBot, φ T x ∈ interior Up ∧ f p - η' < f (φ T x) :=
      (hxp.eventually (interior_mem_nhds.2 hUp)).and
        (((hf.continuous.tendsto p).comp hxp).eventually (lt_mem_nhds (by linarith)))
    obtain ⟨T, hT⟩ :=
      ((eventually_ge_atTop 0).and (h1.and (tendsto_neg_atTop_atBot.eventually h2))).exists
    exact ⟨T, hT.1, hT.2.1, hT.2.2⟩
  -- These open conditions hold at the times `-T` and `T` for the orbits of points near `x`.
  have hnear : ∀ᶠ y in 𝓝 x, (φ T y ∈ Uq ∧ f (φ T y) < f q + η') ∧
      φ (-T) y ∈ Up ∧ f p - η' < f (φ (-T) y) :=
    ((((hφc T).tendsto x).eventually (isOpen_interior.mem_nhds hTq)).mono
        fun _ hy ↦ interior_subset hy).and
      (((hf.continuous.comp (hφc T)).tendsto x).eventually (gt_mem_nhds hTfq)) |>.and <|
      ((((hφc (-T)).tendsto x).eventually (isOpen_interior.mem_nhds hTp)).mono
        fun _ hy ↦ interior_subset hy).and
      (((hf.continuous.comp (hφc (-T))).tendsto x).eventually (lt_mem_nhds hTfp))
  refine ⟨T, hT0, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with y hy
    ⟨⟨hyq, hyfq⟩, hyp, hyfp⟩
  obtain ⟨hyPi, hyP⟩ :=
    hP _ (hφ.isIntegralCurve y) (fun _ ↦ hf _) (mem_unstableSet.1 hy.1) (-T) hyp
  obtain ⟨hyQi, hyQ⟩ :=
    hQ _ (hφ.isIntegralCurve y) (fun _ ↦ hf _) (mem_stableSet.1 hy.2) T hyq
  exact ⟨⟨hyPi, hyP.trans ((mul_le_mul_of_nonneg_left (by linarith) hCp).trans hCpη)⟩,
    hyQi, hyQ.trans ((mul_le_mul_of_nonneg_left (by linarith) hCq).trans hCqη)⟩

/-- **Connecting orbits depend continuously on their initial point in `L²`.** Let `φ` be a
negative gradient flow of a differentiable function `f`, and let `p` and `q` be nondegenerate
critical points of `f`. As `y` tends to `x` within `W^u(p) ∩ W^s(q)`, the square integral
`∫ ‖φ t y - φ t x‖²` of the difference of their orbits tends to `0`. -/
theorem IsNegativeGradient.tendsto_integral_norm_sub_sq (hφ : IsNegativeGradient φ f)
    (hf : Differentiable ℝ f) (hp : IsNondegenerateCriticalPoint f p)
    (hq : IsNondegenerateCriticalPoint f q) (hx : x ∈ unstableSet φ p ∩ stableSet φ q) :
    Tendsto (fun y ↦ ∫ t, ‖φ t y - φ t x‖ ^ 2) (𝓝[unstableSet φ p ∩ stableSet φ q] x)
      (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun y ↦
    ha.trans_le (integral_nonneg fun t ↦ by positivity), fun ε hε ↦ ?_⟩
  -- The tails before `-T` and after `T` contribute at most `ε / 2`.
  obtain ⟨T, hT0, hT⟩ :=
    hφ.exists_eventually_setIntegral_norm_sub_sq_le hf hp hq hx (η := ε / 16) (by positivity)
  obtain ⟨⟨hxPi, hxP⟩, hxQi, hxQ⟩ := hT.self_of_nhdsWithin hx
  -- On `[-T, T]` the orbits of points near `x` stay uniformly close to that of `x`.
  set κ := ε / (4 * (2 * T + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨V, hV, hVdist⟩ := isCompact_Icc.mem_uniformity_of_prod
    (f := fun y t ↦ φ t y) (k := Icc (-T) T) (s := univ)
    (φ.continuous continuous_snd continuous_fst).continuousOn (mem_univ x)
    (Metric.dist_mem_uniformity (Real.sqrt_pos.2 hκ0))
  replace hV : ∀ᶠ y in 𝓝 x, y ∈ V := by rwa [nhdsWithin_univ] at hV
  filter_upwards [hT, self_mem_nhdsWithin, nhdsWithin_le_nhds hV] with y
    ⟨⟨hyPi, hyP⟩, hyQi, hyQ⟩ hy hyV
  have hint : Integrable fun t ↦ ‖φ t y - φ t x‖ ^ 2 :=
    ((hφ.isIntegralCurve y).memLp_two_sub (hφ.isIntegralCurve x) (fun _ ↦ hf _) (fun _ ↦ hf _)
      hp hq (mem_unstableSet.1 hy.1) (mem_stableSet.1 hy.2) (mem_unstableSet.1 hx.1)
      (mem_stableSet.1 hx.2)).integrable_norm_pow two_ne_zero
  have hmid : ∀ t ∈ Ioc (-T) T, ‖φ t y - φ t x‖ ^ 2 ≤ κ := fun t ht ↦ by
    have h := hVdist y hyV t (Ioc_subset_Icc_self ht)
    rw [mem_ofPred_eq, dist_eq_norm] at h
    calc ‖φ t y - φ t x‖ ^ 2 ≤ √κ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h.le 2
      _ = κ := Real.sq_sqrt hκ0.le
  have hbound := integral_norm_sub_sq_le hint hT0 hyPi hxPi hyQi hxQi hmid
  -- The middle contributes less than `ε / 2`.
  have hTκ : 2 * T * κ < ε / 2 := by
    rw [hκ, mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

end Flow
