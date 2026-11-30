/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
public import TauCeti.Dynamics.Flow.Interval
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.AlongCurve
import TauCeti.Analysis.Calculus.ParametricIntegral.Segment
import TauCeti.MeasureTheory.Integral.CurveIntegral.Basic

/-!
# Weber's formula and Kelvin's circulation theorem

Let `u` be a velocity field and `p` a pressure on a time interval `[a, b]` which satisfy the
momentum equation of the Euler equations, `∂ₜu + (u·∇)u + ∇p = 0`. Let `X` be the flow of `u`,
with `X a = id`, so that `X t x` is the position at time `t` of the fluid particle which is at `x`
at time `a`. The momentum equation says that the acceleration of each particle is `-∇p`.

The velocity at time `t` pulls back under `X t` to the one-form `h ↦ ⟪u t (X t x), DX_t(x) h⟫` of
the initial position. **Weber's formula** states that this form differs from the initial velocity,
regarded as the one-form `h ↦ ⟪u a x, h⟫`, by an exact form:

`⟪u t (X t x), DX_t(x) h⟫ = ⟪u a x, h⟫ + DQ(x) h`,

where `Q` is the time integral of `‖u‖² / 2 - p` along the trajectories, normalized by subtracting
at each time the value on a fixed trajectory. The integral of an exact form around a loop vanishes,
which gives **Kelvin's circulation theorem**: the circulation of `u` around a loop moving with the
fluid is constant in time.

The velocity needs one continuous derivative in space and a time derivative at each point, and
it is Lipschitz in space uniformly in time. The pressure is differentiable in space, with a
jointly continuous gradient. At each time it is determined only up to a constant, and nothing is
assumed about the dependence of this constant on time. Incompressibility is not needed.

## Main results

* `TauCeti.IsFlowOn.hasDerivWithinAt_velocity`: the acceleration of a particle is `-∇p`.
* `TauCeti.IsFlowOn.exists_hasFDerivAt_innerSL_comp_fderiv_sub_innerSL`: Weber's formula.
* `TauCeti.IsFlowOn.curveIntegral_map_innerSL_eq`: Kelvin's circulation theorem.

## References

* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Section 1.6 (Kelvin's circulation theorem).
* H. Weber, *Ueber eine Transformation der hydrodynamischen Gleichungen*, J. Reine Angew. Math. 68
  (1868), 286–292.
-/

public section

open Function MeasureTheory Set
open scoped Gradient InnerProductSpace NNReal

namespace TauCeti.IsFlowOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {u X : ℝ → E → E} {p : ℝ → E → ℝ} {a b t : ℝ} {K : ℝ≥0}
  (hX : IsFlowOn u X a b) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (u s))
  (hu : ∀ s ∈ Icc a b, Differentiable ℝ (u s))
  (hu' : ContinuousOn (fun q : ℝ × E ↦ fderiv ℝ (u q.1) q.2) (Icc a b ×ˢ univ))
  (hp : ∀ s ∈ Icc a b, Differentiable ℝ (p s))
  (hp' : ContinuousOn (fun q : ℝ × E ↦ ∇ (p q.1) q.2) (Icc a b ×ˢ univ))
  (heq : ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (u · x)
    (-(fderiv ℝ (u s) x (u s x) + ∇ (p s) x)) (Icc a b) s)

include hX hu hu' heq in
/-- **The acceleration of a fluid particle is `-∇p`.** For a velocity `u` and a pressure `p` with
`∂ₜu + (u·∇)u + ∇p = 0` on `[a, b]`, and the flow `X` of `u`, the velocity `u t (X t x)` of the
particle starting at `x` has time derivative `-∇p t (X t x)`. -/
theorem hasDerivWithinAt_velocity (ht : t ∈ Icc a b) (x : E) :
    HasDerivWithinAt (fun s ↦ u s (X s x)) (-∇ (p t) (X t x)) (Icc a b) t := by
  refine (hasDerivWithinAt_comp_curve_of_continuousWithinAt (hX.isIntegralCurveOn x t ht)
    (heq t ht (X t x)) (f' := fun s ↦ fderiv ℝ (u s)) ?_
    (hu' (t, X t x) ⟨ht, mem_univ _⟩)).congr_deriv (by abel)
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin Filter.univ_mem] with q hq
  exact (hu q.1 hq.1 q.2).hasFDerivAt

/-- The time derivative of the one-form `h ↦ ⟪u s (X s x), DX_s(x) h⟫` in Weber's formula. It is
also the derivative in `x` of `‖u‖² / 2 - p` at the position `X s x`. -/
private noncomputable def weberForm (u X : ℝ → E → E) (p : ℝ → E → ℝ) (s : ℝ) (x : E) :
    E →L[ℝ] ℝ :=
  innerSL ℝ (-∇ (p s) (X s x)) ∘L fderiv ℝ (X s) x +
    innerSL ℝ (u s (X s x)) ∘L (fderiv ℝ (u s) (X s x) ∘L fderiv ℝ (X s) x)

include hX hLip hu hu' hp' heq in
private theorem continuousOn_weberForm :
    ContinuousOn (fun q : ℝ × E ↦ weberForm u X p q.1 q.2) (Icc a b ×ˢ univ) := by
  have hcont (x : E) : ContinuousOn (u · x) (Icc a b) := fun s hs ↦ (heq s hs x).continuousWithinAt
  have hXc' := hX.continuousOn_fderiv hcont hLip hu hu'
  have huc : ContinuousOn (fun q : ℝ × E ↦ u q.1 q.2) (Icc a b ×ˢ univ) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' (uncurry u) K
      (fun s hs ↦ (hLip s hs).lipschitzOnWith) fun x _ ↦ hcont x
  -- The flow carries `Icc a b ×ˢ univ` to itself.
  have hΦ : ContinuousOn (fun q : ℝ × E ↦ (q.1, X q.1 q.2)) (Icc a b ×ˢ univ) :=
    continuousOn_fst.prodMk (hX.continuousOn hLip)
  have hΦm : MapsTo (fun q : ℝ × E ↦ (q.1, X q.1 q.2)) (Icc a b ×ˢ univ) (Icc a b ×ˢ univ) :=
    fun q hq ↦ ⟨hq.1, mem_univ _⟩
  exact (((innerSL ℝ).continuous.comp_continuousOn (hp'.comp hΦ hΦm).neg).clm_comp hXc').add
    (((innerSL ℝ).continuous.comp_continuousOn (huc.comp hΦ hΦm)).clm_comp
      ((hu'.comp hΦ hΦm).clm_comp hXc'))

include hX hLip hu hu' hp hp' heq in
/-- **Weber's formula.** Let the velocity `u` and the pressure `p` satisfy
`∂ₜu + (u·∇)u + ∇p = 0` on `[a, b]`, and let `X` be the flow of `u`. At every time `t`, the pullback
`h ↦ ⟪u t (X t x), DX_t(x) h⟫` of the velocity to the initial positions differs from the initial
velocity `h ↦ ⟪u a x, h⟫` by the derivative of a function `Q` of the initial position. -/
theorem exists_hasFDerivAt_innerSL_comp_fderiv_sub_innerSL (ht : t ∈ Icc a b) :
    ∃ Q : E → ℝ, ∀ x, HasFDerivAt Q
      (innerSL ℝ (u t (X t x)) ∘L fderiv ℝ (X t) x - innerSL ℝ (u a x)) x := by
  have hcont (x : E) : ContinuousOn (u · x) (Icc a b) := fun s hs ↦ (heq s hs x).continuousWithinAt
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hW := hX.continuousOn_weberForm hLip hu hu' hp' heq
  have htime (x : E) (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (fun s ↦ innerSL ℝ (u s (X s x)) ∘L fderiv ℝ (X s) x)
        (weberForm u X p s x) (Icc a b) s :=
    HasDerivWithinAt.clm_comp ((innerSL ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hX.hasDerivWithinAt_velocity hu hu' heq hs x))
      (hX.hasDerivWithinAt_fderiv hcont hLip hu hu' hs x)
  have hspace (s : ℝ) (hs : s ∈ Icc a b) (x : E) :
      HasFDerivAt (fun x ↦ ‖u s (X s x)‖ ^ 2 / 2 - p s (X s x)) (weberForm u X p s x) x := by
    have hXd := (hX.differentiable hcont hLip hu hu' hs x).hasFDerivAt
    have hU := (hu s hs (X s x)).hasFDerivAt.comp x hXd
    have hP := (hp s hs (X s x)).hasGradientAt.hasFDerivAt.comp x hXd
    refine ((hU.norm_sq.mul_const (2⁻¹ : ℝ)).sub hP).congr_fderiv ?_
    ext h
    simp [weberForm]
    ring
  obtain ⟨Q, hQ⟩ := exists_hasFDerivAt_intervalIntegral (a := a) (b := t)
    (fun s hs x ↦ hspace s (hsub (uIcc_of_le ht.1 ▸ hs)) x)
    (hW.mono (prod_mono_left (uIcc_of_le ht.1 ▸ hsub)))
  refine ⟨Q, fun x ↦ (hQ x).congr_fderiv ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun s hs ↦ ((htime x s (hsub hs)).mono hsub).continuousWithinAt)
    (fun s hs ↦ (htime x s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))]
  · have hid : X a = id := funext hX.initial
    simp [hid]
  · exact (hW.comp (f := fun s : ℝ ↦ (s, x)) (by fun_prop)
      fun s hs ↦ ⟨hsub hs, mem_univ _⟩).intervalIntegrable_of_Icc ht.1

include hu hu' hp hp' heq in
/-- **Kelvin's circulation theorem.** Let the velocity `u` and the pressure `p` satisfy
`∂ₜu + (u·∇)u + ∇p = 0` on `[a, b]`, and let `X` be the flow of `u`. For a `C¹` loop `γ`, the
circulation of `u t` around the loop `X t ∘ γ` carried by the flow is the circulation of `u a`
around `γ`. -/
theorem curveIntegral_map_innerSL_eq (ht : t ∈ Icc a b) {x : E} (γ : Path x x)
    (hγ : ContDiffOn ℝ 1 γ.extend unitInterval) :
    ∫ᶜ y in γ.map (hX.lipschitzWith hLip ht).continuous, innerSL ℝ (u t y) =
      ∫ᶜ y in γ, innerSL ℝ (u a y) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 (ht.1.trans ht.2)
  have hcont (x : E) : ContinuousOn (u · x) (Icc a b) := fun s hs ↦ (heq s hs x).continuousWithinAt
  have hXd := hX.differentiable hcont hLip hu hu' ht
  have hXc' : Continuous (fderiv ℝ (X t)) :=
    (hX.continuousOn_fderiv hcont hLip hu hu').comp_continuous
      (f := fun x ↦ (t, x)) (by fun_prop) fun _ ↦ ⟨ht, mem_univ _⟩
  have hγd := hγ.differentiableOn one_ne_zero
  obtain ⟨Q, hQ⟩ := hX.exists_hasFDerivAt_innerSL_comp_fderiv_sub_innerSL hLip hu hu' hp hp' heq ht
  have h₁ : CurveIntegrable (fun y ↦ innerSL ℝ (u t (X t y)) ∘L fderiv ℝ (X t) y) γ :=
    ContinuousOn.curveIntegrable_of_contDiffOn (s := univ)
      (((innerSL ℝ).continuous.comp ((hu t ht).continuous.comp hXd.continuous)).clm_comp
        hXc').continuousOn hγ fun _ ↦ mem_univ _
  have h₂ : CurveIntegrable (fun y ↦ innerSL ℝ (u a y)) γ :=
    ContinuousOn.curveIntegrable_of_contDiffOn (s := univ)
      ((innerSL ℝ).continuous.comp (hu a ha).continuous).continuousOn hγ fun _ ↦ mem_univ _
  rw [curveIntegral_map _ (fun y _ ↦ (hXd y).hasFDerivAt) hγd, ← sub_eq_zero,
    ← curveIntegral_fun_sub h₁ h₂,
    curveIntegral_eq_sub_of_hasFDerivAt (fun y _ ↦ hQ y) hγd (h₁.sub h₂), sub_self]

end TauCeti.IsFlowOn
