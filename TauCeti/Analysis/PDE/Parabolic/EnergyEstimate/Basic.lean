/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive.Basic

/-!
# The energy estimate and uniqueness for linear parabolic equations

Let `V ↪ H ↪ V*` be a Gelfand triple, given by a continuous linear map `ι : V →L[ℝ] H` from a
Banach space into a real inner product space (`ContinuousLinearMap.gelfandDual`). An abstract
linear parabolic equation on a time interval `(a, b)` is

`u' + A(t) u = f`,

where `A(t) : V →L[ℝ] V*` is a family of bounded operators, `f ∈ L²(a, b; V*)`, and a weak
solution is a `u ∈ L²(a, b; V)` whose image `ι.gelfandDual ∘ ι ∘ u` in `V*` has a weak time
derivative `u' ∈ L²(a, b; V*)` satisfying the equation for almost every `t`. By
`TauCeti.HasWeakLineDerivOn.exists_continuousOn_ae_eq_of_gelfandDual`, `ι ∘ u` then has a
representative `w` continuous on `[a, b]`, which gives meaning to the initial value `w a`.

For `L = -∂ᵢ(aⁱʲ(x, t) ∂ⱼ ·) + …` on a domain `Ω`, the triple is `H¹₀(Ω) ↪ L²(Ω) ↪ H⁻¹(Ω)` and
`A(t)` is the energy form of `L` at time `t`.

Assume that `A(t)` satisfies **Gårding's inequality** `α ‖v‖² - β ‖ι v‖² ≤ A(t) v v` for some
`α > 0` and `β ≥ 0`. The energy identity `d/dt ‖w‖² = 2 u'(u) = 2 f(u) - 2 A(t) u u`, Young's
inequality `2 f(u) ≤ α⁻¹ ‖f‖² + α ‖u‖²` and Grönwall's inequality give the **energy estimate**

`‖w t‖² + α ∫ₐᵗ ‖u‖² ≤ exp (2 β (t - a)) (‖w a‖² + α⁻¹ ∫ₐᵗ ‖f‖²)`

for every `t ∈ [a, b]` (`TauCeti.HasWeakLineDerivOn.norm_sq_add_mul_integral_le_of_gelfandDual`).
The estimate needs the equation only as the inequality `u'(u) + A(t) u u ≤ f(u)`, tested with the
solution, so terms `g` with `g(u) ≤ 0` can be left out of the right-hand side.
Applied to the difference of two solutions, it shows that a weak solution is determined by its
initial value and the right-hand side: their continuous representatives agree on `[a, b]`
(`TauCeti.HasWeakLineDerivOn.eqOn_of_gelfandDual`), and the solutions themselves agree almost
everywhere on `(a, b)` (`TauCeti.HasWeakLineDerivOn.ae_eq_of_gelfandDual`), even when `ι` is not
injective.

No measurability of `t ↦ A(t)` is assumed: the equation and the integrability of `u'(u)` and
`f(u)` already make `t ↦ A(t) u(t) u(t)` integrable.

## Main declarations

* `TauCeti.two_mul_apply_le_of_garding`: the pointwise energy balance.
* `TauCeti.HasWeakLineDerivOn.norm_sq_add_two_mul_integral_eq_of_gelfandDual`: the energy
  identity `‖w t‖² + 2 ∫ₛᵗ A(r) u u = ‖w s‖² + 2 ∫ₛᵗ f(u)`, for the equation tested with `u`.
* `TauCeti.HasWeakLineDerivOn.norm_sq_add_mul_integral_le_of_gelfandDual`: the energy estimate.
* `TauCeti.HasWeakLineDerivOn.norm_sub_sq_add_mul_integral_le_of_gelfandDual`: the energy estimate
  for the difference of two weak solutions, which is continuous dependence on the data.
* `TauCeti.HasWeakLineDerivOn.norm_sub_sq_le_of_gelfandDual`: for two weak solutions with the same
  initial value, `‖w₁ t - w₂ t‖²` is bounded by `∫ₐᵗ ‖f₁ - f₂‖²` with a constant independent of `t`.
* `TauCeti.HasWeakLineDerivOn.eqOn_of_gelfandDual`: two weak solutions with the same initial
  value have the same continuous representative.
* `TauCeti.HasWeakLineDerivOn.ae_eq_of_gelfandDual`: two weak solutions with the same initial
  value agree almost everywhere.
* `TauCeti.HasWeakLineDerivOn.sq_mul_integral_norm_sub_sq_le_of_gelfandDual`: the energy
  estimate bounds the `L²` distance of a weak solution from an approximate solution.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §7.1.2, Theorem 2 and Theorem 4.
* E. Zeidler, *Nonlinear Functional Analysis and its Applications II/A*, Chapter 23.
-/

public section

open MeasureTheory Filter Set Real
open scoped Interval

namespace TauCeti

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {A : ℝ → V →L[ℝ] StrongDual ℝ V}
  {a b α β : ℝ} {u : ℝ → V} {u' f : ℝ → StrongDual ℝ V} {w : ℝ → H}

/-- The pointwise energy balance: if `B` satisfies Gårding's inequality and `d x + B x x ≤ g x`,
then `2 d x ≤ α⁻¹ ‖g‖² - α ‖x‖² + 2 β ‖ι x‖²`, by Young's inequality
`2 g x ≤ α⁻¹ ‖g‖² + α ‖x‖²`. -/
theorem two_mul_apply_le_of_garding {B : V →L[ℝ] StrongDual ℝ V} {x : V} {d g : StrongDual ℝ V}
    (hα : 0 < α) (hB : ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ B v v) (hle : d x + B x x ≤ g x) :
    2 * d x ≤ α⁻¹ * ‖g‖ ^ 2 - α * ‖x‖ ^ 2 + 2 * β * ‖ι x‖ ^ 2 := by
  have hgx : g x ≤ ‖g‖ * ‖x‖ := (le_abs_self _).trans <| by
    simpa only [Real.norm_eq_abs] using g.le_opNorm x
  have hyoung : 0 ≤ α⁻¹ * (‖g‖ - α * ‖x‖) ^ 2 := by positivity
  have hαα : α⁻¹ * α = 1 := inv_mul_cancel₀ hα.ne'
  nlinarith [hB x, hgx, hyoung, hαα, hle]

omit [InnerProductSpace ℝ H] in
/-- Integrating the pointwise energy balance `2 u'(u) ≤ α⁻¹ ‖f‖² - α ‖u‖² + 2 β ‖w‖²`, valid almost
everywhere on `(a, b)`, over `(a, s)` with `s ∈ [a, b]`. -/
private theorem integral_two_mul_apply_le_of_ae_le
    (hp : IntegrableOn (fun r ↦ 2 * u' r (u r)) (Ioo a b))
    (hu2 : IntegrableOn (fun r ↦ ‖u r‖ ^ 2) (Ioo a b))
    (hf2 : IntegrableOn (fun r ↦ ‖f r‖ ^ 2) (Ioo a b))
    (hφi : IntegrableOn (fun r ↦ ‖w r‖ ^ 2) (Ioo a b))
    (hpt : ∀ᵐ r ∂volume.restrict (Ioo a b),
      2 * u' r (u r) ≤ α⁻¹ * ‖f r‖ ^ 2 - α * ‖u r‖ ^ 2 + 2 * β * ‖w r‖ ^ 2)
    {s : ℝ} (hs : s ∈ Icc a b) :
    ∫ r in a..s, 2 * u' r (u r) ≤ α⁻¹ * (∫ r in a..s, ‖f r‖ ^ 2) -
      α * (∫ r in a..s, ‖u r‖ ^ 2) + 2 * β * ∫ r in a..s, ‖w r‖ ^ 2 := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hs.1.trans hs.2⟩
  have hsub : Ioo a s ⊆ Ioo a b := Ioo_subset_Ioo_right hs.2
  have hφs := hφi.intervalIntegrable_of_mem_Icc ha hs
  have hfs := hf2.intervalIntegrable_of_mem_Icc ha hs
  have hus := hu2.intervalIntegrable_of_mem_Icc ha hs
  have hint : ∫ r in a..s, 2 * u' r (u r) ≤
      ∫ r in a..s, (α⁻¹ * ‖f r‖ ^ 2 - α * ‖u r‖ ^ 2 + 2 * β * ‖w r‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_ae_restrict (hp.mono_set hsub)
      (IntegrableOn.mono_set (((hf2.const_mul α⁻¹).sub (hu2.const_mul α)).add
        (hφi.const_mul (2 * β))) hsub)
      (ae_restrict_of_ae_restrict_of_subset hsub hpt)
  refine hint.trans_eq ?_
  rw [intervalIntegral.integral_add ((hfs.const_mul α⁻¹).sub (hus.const_mul α))
    (hφs.const_mul (2 * β)), intervalIntegral.integral_sub (hfs.const_mul α⁻¹)
    (hus.const_mul α)]
  simp only [intervalIntegral.integral_const_mul]

variable [CompleteSpace V]

/-- **The energy identity for linear parabolic equations.** Let `ι : V →L[ℝ] H` define a Gelfand
triple, and let `u ∈ L²(a, b; V)` be such that `t ↦ ι.gelfandDual (ι (u t))` has weak derivative
`u' ∈ L²(a, b; V*)`, with `w` continuous on `[a, b]` and equal to `ι ∘ u` almost everywhere on
`(a, b)`. If `u'(t)(u(t)) + e(t) = g(t)` for almost every `t ∈ (a, b)`, with `g` integrable on
`(a, b)`, then for all `s, t ∈ [a, b]`,

`‖w t‖² + 2 ∫ₛᵗ e = ‖w s‖² + 2 ∫ₛᵗ g`.

For a weak solution of `u' + A(t) u = f` this is the equation tested with `u(t)`:
`e(t) = A(t) u(t) u(t)` and `g(t) = f(t)(u(t))`. No boundedness, measurability or Gårding
inequality is needed for `e`, which need not come from a family of bounded operators. -/
theorem HasWeakLineDerivOn.norm_sq_add_two_mul_integral_eq_of_gelfandDual {e g : ℝ → ℝ}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hu' : MemLp u' 2 (volume.restrict (Ioo a b)))
    (hg : IntegrableOn g (Ioo a b))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo a b), u' t (u t) + e t = g t)
    (hw : ContinuousOn w (Icc a b)) (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 + 2 * ∫ r in s..t, e r = ‖w s‖ ^ 2 + 2 * ∫ r in s..t, g r := by
  have hid := h.norm_sq_sub_norm_sq_eq_of_gelfandDual hu hu' hw hae hs ht
  have hp : IntegrableOn (fun r ↦ u' r (u r)) (Ioo a b) :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).memLp_of_bilin 1 hu' hu)
  -- On the interval between `s` and `t`, which lies in `(a, b]`, `e = g - u'(u)` almost everywhere.
  have hsub : Ι s t ⊆ Ioc a b := fun r hr ↦
    ⟨lt_of_le_of_lt (le_min hs.1 ht.1) hr.1, hr.2.trans (max_le hs.2 ht.2)⟩
  have he : ∀ᵐ r ∂volume, r ∈ Ι s t → e r = g r - u' r (u r) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioc] at heq
    filter_upwards [heq] with r hr hrst
    rw [← hr (hsub hrst)]
    ring
  rw [intervalIntegral.integral_congr_ae he, intervalIntegral.integral_sub
    (hg.intervalIntegrable_of_mem_Icc hs ht) (hp.intervalIntegrable_of_mem_Icc hs ht)]
  linarith

/-- **The energy estimate for linear parabolic equations.** Let `ι : V →L[ℝ] H` define a Gelfand
triple, and let `A(t)` satisfy Gårding's inequality `α ‖v‖² - β ‖ι v‖² ≤ A(t) v v` with `α > 0`
and `β ≥ 0` for almost every `t ∈ (a, b)`. Let `u ∈ L²(a, b; V)` be such that
`t ↦ ι.gelfandDual (ι (u t))` has weak derivative `u' ∈ L²(a, b; V*)` with
`u'(u) + A(t) u u ≤ f(u)` almost everywhere on `(a, b)`, for some `f ∈ L²(a, b; V*)`, and let `w`
be continuous on `[a, b]` and equal to `ι ∘ u` almost everywhere on `(a, b)`. Then for every
`t ∈ [a, b]`, `‖w t‖² + α ∫ₐᵗ ‖u‖² ≤ exp (2 β (t - a)) (‖w a‖² + α⁻¹ ∫ₐᵗ ‖f‖²)`.

The hypothesis holds for a weak solution of `u' + A(t) u = f`, which is the equation tested with
`u`, but also when terms with a sign, such as a dissipative nonlinearity, are left out of `f`. -/
theorem HasWeakLineDerivOn.norm_sq_add_mul_integral_le_of_gelfandDual
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hu' : MemLp u' 2 (volume.restrict (Ioo a b)))
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hα : 0 < α) (hβ : 0 ≤ β)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (hle : ∀ᵐ t ∂volume.restrict (Ioo a b), u' t (u t) + A t (u t) (u t) ≤ f t (u t))
    (hw : ContinuousOn w (Icc a b)) (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 + α * ∫ s in a..t, ‖u s‖ ^ 2 ≤
      exp (2 * β * (t - a)) * (‖w a‖ ^ 2 + α⁻¹ * ∫ s in a..t, ‖f s‖ ^ 2) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 (ht.1.trans ht.2)
  have hp : IntegrableOn (fun r ↦ 2 * u' r (u r)) (Ioo a b) :=
    (memLp_one_iff_integrable.1
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).memLp_of_bilin 1 hu' hu)).const_mul 2
  have hu2 : IntegrableOn (fun r ↦ ‖u r‖ ^ 2) (Ioo a b) :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hf2 : IntegrableOn (fun r ↦ ‖f r‖ ^ 2) (Ioo a b) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hφ : ContinuousOn (fun r ↦ ‖w r‖ ^ 2) (Icc a b) := hw.norm.pow 2
  have hφi : IntegrableOn (fun r ↦ ‖w r‖ ^ 2) (Ioo a b) :=
    hφ.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  -- Pointwise, `2 u'(u) ≤ α⁻¹ ‖f‖² - α ‖u‖² + 2 β ‖w‖²`, by the inequality, Gårding and Young.
  have hpt : ∀ᵐ r ∂volume.restrict (Ioo a b),
      2 * u' r (u r) ≤ α⁻¹ * ‖f r‖ ^ 2 - α * ‖u r‖ ^ 2 + 2 * β * ‖w r‖ ^ 2 := by
    filter_upwards [hA, hle, hae] with r hAr hler haer
    simpa only [haer] using two_mul_apply_le_of_garding hα hAr hler
  -- Integrating, `χ s = ‖w s‖² + α ∫ₐˢ ‖u‖²` satisfies `χ s ≤ ‖w a‖² + α⁻¹ ∫ₐᵗ ‖f‖² + 2 β ∫ₐˢ χ`
  -- on `[a, t]`.
  set χ : ℝ → ℝ := fun s ↦ ‖w s‖ ^ 2 + α * ∫ r in a..s, ‖u r‖ ^ 2 with hχ_def
  have hU : ContinuousOn (fun s ↦ ∫ r in a..s, ‖u r‖ ^ 2) (Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hu2 ha
  have hχ : ContinuousOn χ (Icc a b) := hφ.add (hU.const_smul α)
  have htb : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hbound : ∀ s ∈ Icc a t,
      χ s ≤ (‖w a‖ ^ 2 + α⁻¹ * ∫ r in a..t, ‖f r‖ ^ 2) + 2 * β * ∫ r in a..s, χ r := by
    intro s hs
    have hsb : s ∈ Icc a b := htb hs
    have hφs := hφi.intervalIntegrable_of_mem_Icc ha hsb
    -- the energy identity, then the pointwise bound integrated over `(a, s)`
    have hid : ‖w s‖ ^ 2 - ‖w a‖ ^ 2 = ∫ r in a..s, 2 * u' r (u r) := by
      rw [h.norm_sq_sub_norm_sq_eq_of_gelfandDual hu hu' hw hae ha hsb,
        intervalIntegral.integral_const_mul]
    have hsplit := integral_two_mul_apply_le_of_ae_le hp hu2 hf2 hφi hpt hsb
    -- `∫ₐˢ ‖f‖² ≤ ∫ₐᵗ ‖f‖²` and `∫ₐˢ ‖w‖² ≤ ∫ₐˢ χ`
    have hfmono : ∫ r in a..s, ‖f r‖ ^ 2 ≤ ∫ r in a..t, ‖f r‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Eventually.of_forall fun _ ↦ by positivity) (hf2.intervalIntegrable_of_mem_Icc ha ht)
    have hχmono : ∫ r in a..s, ‖w r‖ ^ 2 ≤ ∫ r in a..s, χ r :=
      intervalIntegral.integral_mono_on hs.1 hφs
        (ContinuousOn.intervalIntegrable_of_Icc hs.1 (hχ.mono (Icc_subset_Icc_right hsb.2)))
        fun r hr ↦ le_add_of_nonneg_right <| mul_nonneg hα.le <|
          intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ by positivity
    have hχs : χ s = ‖w s‖ ^ 2 + α * ∫ r in a..s, ‖u r‖ ^ 2 := rfl
    rw [hχs]
    nlinarith [mul_le_mul_of_nonneg_left hfmono (inv_nonneg.2 hα.le),
      mul_le_mul_of_nonneg_left hχmono (by positivity : 0 ≤ 2 * β)]
  have := le_mul_exp_of_le_add_mul_integral (hχ.mono htb).integrableOn_Icc (by positivity)
    (ae_restrict_of_forall_mem measurableSet_Icc hbound) (right_mem_Icc.2 ht.1)
    (hbound t (right_mem_Icc.2 ht.1))
  simpa only [hχ_def, mul_comm (exp _)] using this

/-- **Comparison of a weak solution with an approximate solution.** Let `u` be a weak solution
of `u' + A(t) u = ι* g`, `u(a) = v₀`, with `g ∈ L²(a, b; H)` and coercive `A(t)`,
`α ‖v‖² ≤ A(t) v v`. Let `uh`, continuous on `[a, b]` with `uh(a) = v₀` and weak derivative
`D ∈ L²(a, b; V)`, solve `ι* ι D + Ah(t) ub = ι* gh` for some `ub ∈ L²(a, b; V)`,
`gh ∈ L²(a, b; H)` and operators `Ah(t)` with `‖A(t)‖ ≤ Λ` and `‖A(t) - Ah(t)‖ ≤ ε₁`. Then the
energy estimate for `uh - u` gives
`α² ∫ ‖uh - u‖² ≤ 3 (‖ι‖² ∫ ‖gh - g‖² + Λ² ∫ ‖uh - ub‖² + ε₁² ∫ ‖ub‖²)`. -/
theorem HasWeakLineDerivOn.sq_mul_integral_norm_sub_sq_le_of_gelfandDual
    {Ah : ℝ → V →L[ℝ] StrongDual ℝ V} {Λ ε₁ : ℝ} (hα : 0 < α) (hab : a ≤ b)
    (hA : ∀ t ∈ Ioo a b, ∀ v, α * ‖v‖ ^ 2 ≤ A t v v)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ioo a b)))
    (hAhm : AEStronglyMeasurable Ah (volume.restrict (Ioo a b)))
    (hΛ : ∀ t ∈ Ioo a b, ‖A t‖ ≤ Λ) (hε : ∀ t ∈ Ioo a b, ‖A t - Ah t‖ ≤ ε₁)
    {g gh : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo a b)))
    (hgh : MemLp gh 2 (volume.restrict (Ioo a b)))
    {v₀ : V}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hu' : MemLp u' 2 (volume.restrict (Ioo a b)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo a b), u' t + A t (u t) = ι.gelfandDual (g t))
    (hw : ContinuousOn w (Icc a b)) (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (h₀ : w a = ι v₀)
    {uh ub D : ℝ → V} (hD : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ uh D 1)
    (huh : MemLp uh 2 (volume.restrict (Ioo a b))) (hDm : MemLp D 2 (volume.restrict (Ioo a b)))
    (hub : MemLp ub 2 (volume.restrict (Ioo a b))) (huhc : ContinuousOn uh (Icc a b))
    (huh₀ : uh a = v₀)
    (hscheme : ∀ t ∈ Ioo a b, ι.gelfandDual (ι (D t)) + Ah t (ub t) = ι.gelfandDual (gh t)) :
    α ^ 2 * ∫ t in Ioo a b, ‖uh t - u t‖ ^ 2 ≤
      3 * ((‖ι‖ ^ 2 * ∫ t in Ioo a b, ‖gh t - g t‖ ^ 2) +
        (Λ ^ 2 * ∫ t in Ioo a b, ‖uh t - ub t‖ ^ 2) + ε₁ ^ 2 * ∫ t in Ioo a b, ‖ub t‖ ^ 2) := by
  set μ := volume.restrict (Ioo a b)
  have hF₁ : MemLp (fun t ↦ ι.gelfandDual (gh t - g t)) 2 μ :=
    ι.gelfandDual.comp_memLp' (hgh.sub hg)
  obtain ⟨hF₂, h₂⟩ := memLp_clm_apply_and_integral_norm_sq_le hAm
    ((ae_restrict_mem measurableSet_Ioo).mono hΛ) (huh.sub hub)
  obtain ⟨hF₃, h₃⟩ := memLp_clm_apply_and_integral_norm_sq_le (hAm.sub hAhm)
    ((ae_restrict_mem measurableSet_Ioo).mono hε) hub
  simp only [Pi.sub_apply] at hF₂ h₂ hF₃ h₃
  -- The error `uh - u` solves `e' + A(t) e = F₁ + F₂ + F₃`.
  have he : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (uh t - u t))) (fun t ↦ ι.gelfandDual (ι (D t)) - u' t) 1 := by
    convert (hD.clm_comp (ι.gelfandDual ∘L ι)).sub h using 1 <;> ext t : 1 <;> simp
  have heq' : ∀ᵐ t ∂μ, (ι.gelfandDual (ι (D t)) - u' t) + A t (uh t - u t) =
      ι.gelfandDual (gh t - g t) + A t (uh t - ub t) + (A t - Ah t) (ub t) := by
    filter_upwards [heq, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    rw [eq_sub_of_add_eq (hscheme t ht'), eq_sub_of_add_eq ht]
    simp only [map_sub, sub_apply]
    abel
  have hest := he.norm_sq_add_mul_integral_le_of_gelfandDual (A := A) (β := 0) (huh.sub hu)
    ((ι.gelfandDual.comp_memLp' (ι.comp_memLp' hDm)).sub hu') ((hF₁.add hF₂).add hF₃) hα le_rfl
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht v; simpa using hA t ht v)
    (heq'.mono fun t ht ↦ by rw [← add_apply, ht, Pi.add_apply, Pi.add_apply])
    (w := fun t ↦ ι (uh t) - w t) ((ι.continuous.comp_continuousOn huhc).sub hw)
    (by filter_upwards [hae] with t ht; simp [← ht]) (right_mem_Icc.2 hab)
  simp only [huh₀, h₀, sub_self, norm_zero, mul_zero, zero_mul, Real.exp_zero, one_mul,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hest
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hest
  have hF := integral_norm_sq_le_three_mul (μ := μ) hF₁ hF₂ hF₃ (Eventually.of_forall fun _ ↦ rfl)
  have h₁ := integral_norm_sq_le_sq_mul_of_norm_le hF₁ (hgh.sub hg)
    (Eventually.of_forall fun t ↦ by
      simpa using ι.gelfandDual.le_opNorm (gh t - g t))
  simp only [Pi.add_apply] at hest
  simp only [Pi.sub_apply] at h₁
  have hnn : 0 ≤ ‖ι (uh b) - w b‖ ^ 2 := sq_nonneg _
  have key : α * ∫ t in Ioo a b, ‖uh t - u t‖ ^ 2 ≤
      α⁻¹ * ∫ t in Ioo a b, ‖ι.gelfandDual (gh t - g t) + A t (uh t - ub t) +
        (A t - Ah t) (ub t)‖ ^ 2 := by linarith
  linarith [(le_inv_mul_iff₀ hα).1 key]

/-- **Continuous dependence for linear parabolic equations.** Let `ι : V →L[ℝ] H` define a Gelfand
triple, and let `A(t)` satisfy Gårding's inequality `α ‖v‖² - β ‖ι v‖² ≤ A(t) v v` with `α > 0` and
`β ≥ 0` for almost every `t ∈ (a, b)`. If `u₁` and `u₂` are weak solutions in `L²(a, b; V)` of
`uᵢ' + A(t) uᵢ = fᵢ` on `(a, b)`, with continuous representatives `w₁` and `w₂` on `[a, b]`, then
`‖w₁ t - w₂ t‖² + α ∫ₐᵗ ‖u₁ - u₂‖² ≤
  exp (2 β (t - a)) (‖w₁ a - w₂ a‖² + α⁻¹ ∫ₐᵗ ‖f₁ - f₂‖²)`
for every `t ∈ [a, b]`. Only the difference `f₁ - f₂` has to be square integrable. -/
theorem HasWeakLineDerivOn.norm_sub_sq_add_mul_integral_le_of_gelfandDual {u₁ u₂ : ℝ → V}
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
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w₁ t - w₂ t‖ ^ 2 + α * ∫ s in a..t, ‖u₁ s - u₂ s‖ ^ 2 ≤
      exp (2 * β * (t - a)) * (‖w₁ a - w₂ a‖ ^ 2 + α⁻¹ * ∫ s in a..t, ‖f₁ s - f₂ s‖ ^ 2) := by
  -- `u₁ - u₂` solves the equation with the right-hand side `f₁ - f₂`.
  have hd : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι ((u₁ - u₂) t))) (u₁' - u₂') 1 :=
    (h₁.sub h₂).congr_ae (.of_forall fun t ↦ by simp only [Pi.sub_apply, map_sub])
  have heq : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (u₁' - u₂') t + A t ((u₁ - u₂) t) = (f₁ - f₂) t := by
    filter_upwards [heq₁, heq₂] with t e₁ e₂
    simp only [Pi.sub_apply, map_sub, ← e₁, ← e₂]
    abel
  have hae : (fun t ↦ ι ((u₁ - u₂) t)) =ᵐ[volume.restrict (Ioo a b)] w₁ - w₂ := by
    filter_upwards [hae₁, hae₂] with t e₁ e₂
    rw [Pi.sub_apply, map_sub, e₁, e₂, Pi.sub_apply]
  simpa only [Pi.sub_apply] using hd.norm_sq_add_mul_integral_le_of_gelfandDual (hu₁.sub hu₂)
    (hu₁'.sub hu₂') hf hα hβ hA (heq.mono fun t ht ↦ by rw [← add_apply, ht])
    (hw₁.sub hw₂) hae ht

/-- **Continuous dependence for linear parabolic equations with the same initial value.** Under the
hypotheses of `TauCeti.HasWeakLineDerivOn.norm_sub_sq_add_mul_integral_le_of_gelfandDual`, if the
continuous representatives agree at `a`, then
`‖w₁ t - w₂ t‖² ≤ exp (2 β (b - a)) α⁻¹ ∫ₐᵗ ‖f₁ - f₂‖²` for every `t ∈ [a, b]`. The constant does
not depend on `t`. -/
theorem HasWeakLineDerivOn.norm_sub_sq_le_of_gelfandDual {u₁ u₂ : ℝ → V}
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

/-- The energy estimate for the difference of two weak solutions with the same initial value and
right-hand side: `‖w₁ t - w₂ t‖² + α ∫ₐᵗ ‖u₁ - u₂‖² ≤ 0` on `[a, b]`. -/
private theorem norm_sq_add_mul_integral_sub_nonpos {u₁ u₂ : ℝ → V}
    {u₁' u₂' : ℝ → StrongDual ℝ V} {w₁ w₂ : ℝ → H}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u₁ t))) u₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo a b))) (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo a b)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo a b))) (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo a b)))
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₁' t + A t (u₁ t) = f t)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₂' t + A t (u₂ t) = f t)
    (hw₁ : ContinuousOn w₁ (Icc a b)) (hae₁ : (fun t ↦ ι (u₁ t)) =ᵐ[volume.restrict (Ioo a b)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc a b)) (hae₂ : (fun t ↦ ι (u₂ t)) =ᵐ[volume.restrict (Ioo a b)] w₂)
    (h₀ : w₁ a = w₂ a) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w₁ t - w₂ t‖ ^ 2 + α * ∫ s in a..t, ‖u₁ s - u₂ s‖ ^ 2 ≤ 0 := by
  have hf : MemLp (f - f) 2 (volume.restrict (Ioo a b)) := by
    rw [sub_self]
    exact MemLp.zero (ε := StrongDual ℝ V)
  simpa [h₀] using h₁.norm_sub_sq_add_mul_integral_le_of_gelfandDual h₂ hu₁ hu₁' hu₂ hu₂' hf hα hβ
    hA heq₁ heq₂ hw₁ hae₁ hw₂ hae₂ ht

/-- **Uniqueness for linear parabolic equations: continuous representatives.** Let `ι : V →L[ℝ] H`
define a Gelfand triple, and let `A(t)` satisfy Gårding's inequality
`α ‖v‖² - β ‖ι v‖² ≤ A(t) v v` with `α > 0` and `β ≥ 0` for almost every `t ∈ (a, b)`. If `u₁` and
`u₂` are weak solutions in `L²(a, b; V)` of `u' + A(t) u = f` on `(a, b)`, and their continuous
representatives `w₁`, `w₂` on `[a, b]` have the same initial value `w₁ a = w₂ a`, then `w₁ = w₂` on
`[a, b]`. -/
theorem HasWeakLineDerivOn.eqOn_of_gelfandDual {u₁ u₂ : ℝ → V} {u₁' u₂' : ℝ → StrongDual ℝ V}
    {w₁ w₂ : ℝ → H}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u₁ t))) u₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo a b))) (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo a b)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo a b))) (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo a b)))
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₁' t + A t (u₁ t) = f t)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₂' t + A t (u₂ t) = f t)
    (hw₁ : ContinuousOn w₁ (Icc a b)) (hae₁ : (fun t ↦ ι (u₁ t)) =ᵐ[volume.restrict (Ioo a b)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc a b)) (hae₂ : (fun t ↦ ι (u₂ t)) =ᵐ[volume.restrict (Ioo a b)] w₂)
    (h₀ : w₁ a = w₂ a) :
    EqOn w₁ w₂ (Icc a b) := by
  intro t ht
  have hle := norm_sq_add_mul_integral_sub_nonpos h₁ h₂ hu₁ hu₁' hu₂ hu₂' hα hβ hA heq₁ heq₂ hw₁
    hae₁ hw₂ hae₂ h₀ ht
  have hint : 0 ≤ α * ∫ s in a..t, ‖u₁ s - u₂ s‖ ^ 2 :=
    mul_nonneg hα.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ by positivity)
  have : ‖w₁ t - w₂ t‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
  simpa [sub_eq_zero] using this

/-- **Uniqueness for linear parabolic equations.** Let `ι : V →L[ℝ] H` define a Gelfand triple, and
let `A(t)` satisfy Gårding's inequality `α ‖v‖² - β ‖ι v‖² ≤ A(t) v v` with `α > 0` and `β ≥ 0` for
almost every `t ∈ (a, b)`. If `u₁` and `u₂` are weak solutions in `L²(a, b; V)` of
`u' + A(t) u = f` on `(a, b)`, and their continuous representatives `w₁`, `w₂` on `[a, b]` have the
same initial value `w₁ a = w₂ a`, then `u₁ = u₂` almost everywhere on `(a, b)`. This holds even when
`ι` is not injective. -/
theorem HasWeakLineDerivOn.ae_eq_of_gelfandDual {u₁ u₂ : ℝ → V} {u₁' u₂' : ℝ → StrongDual ℝ V}
    {w₁ w₂ : ℝ → H}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u₁ t))) u₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo a b))) (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo a b)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo a b))) (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo a b)))
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₁' t + A t (u₁ t) = f t)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₂' t + A t (u₂ t) = f t)
    (hw₁ : ContinuousOn w₁ (Icc a b)) (hae₁ : (fun t ↦ ι (u₁ t)) =ᵐ[volume.restrict (Ioo a b)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc a b)) (hae₂ : (fun t ↦ ι (u₂ t)) =ᵐ[volume.restrict (Ioo a b)] w₂)
    (h₀ : w₁ a = w₂ a) :
    u₁ =ᵐ[volume.restrict (Ioo a b)] u₂ := by
  rcases lt_or_ge b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba.le, EventuallyEq]
  have hle := norm_sq_add_mul_integral_sub_nonpos h₁ h₂ hu₁ hu₁' hu₂ hu₂' hα hβ hA heq₁ heq₂ hw₁
    hae₁ hw₂ hae₂ h₀ (right_mem_Icc.2 hab)
  -- `∫ₐᵇ ‖u₁ - u₂‖² = 0`, so `u₁ - u₂` vanishes almost everywhere on `(a, b)`.
  have hint : IntegrableOn (fun s ↦ ‖u₁ s - u₂ s‖ ^ 2) (Ioo a b) :=
    (memLp_two_iff_integrable_sq_norm (hu₁.sub hu₂).aestronglyMeasurable).1 (hu₁.sub hu₂)
  have hnn : 0 ≤ ∫ s in a..b, ‖u₁ s - u₂ s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ by positivity
  have hzero : ∫ s in Ioo a b, ‖u₁ s - u₂ s‖ ^ 2 = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
    nlinarith [sq_nonneg ‖w₁ b - w₂ b‖]
  filter_upwards [(setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ by positivity) hint).1 hzero] with s hs
  simpa [sub_eq_zero] using hs

end TauCeti
