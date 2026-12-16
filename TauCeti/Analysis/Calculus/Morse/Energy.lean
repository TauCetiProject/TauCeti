/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Basic
public import TauCeti.Analysis.Calculus.Morse.GradientFlow
public import TauCeti.Dynamics.Flow.Stable
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Finite energy of negative gradient trajectories

For a negative gradient trajectory whose function values converge at both ends, the squared
norm of the gradient is integrable on the whole real line, and its integral is the difference
of the limiting values. Integrability is a conclusion, not an assumption. No continuity of the
gradient or nondegeneracy of the limiting points is required: the nonnegative derivative of
`-f ∘ γ` is automatically integrable on compact intervals, and convergence of its primitive
controls the improper integrals. Equivalently, the gradient along such a trajectory, which is
minus its velocity, lies in `L²(ℝ, E)` (`IsIntegralCurve.memLp_two_gradient`).

When the limiting points are nondegenerate critical points, the energy also controls the
distance between two trajectories with the same ends. Near a nondegenerate critical point `q` the
distance to `q` is bounded by a multiple of the norm of the gradient
(`TauCeti.IsNondegenerateCriticalPoint.exists_mul_norm_sub_le_norm_gradient`), so two negative
gradient trajectories from `p` to `q` differ by a square integrable path
(`IsIntegralCurve.memLp_two_sub`). No Lipschitz bound on the gradient is used.

The half-line formulas identify the energy remaining before or after any time. Mathlib's
`MeasureTheory.tendsto_integral_Iic_zero` and `MeasureTheory.tendsto_integral_Ioi_zero` give the
vanishing of these tails. Together with
`IsIntegralCurveOn.exists_tendsto_comp_atTop` from `Morse.Convergence`, the forward
integrability theorem gives finite energy for a negative gradient trajectory confined to a
compact set. The forward and backward critical-point convergence theorems in that module
similarly supply the limits for the whole-line identity. For a connecting orbit from `p` to `q`,
the total energy is `f p - f q`; in particular it depends only on the endpoints. These energy
formulas apply to the trajectories themselves, without manifold structures on their stable
and unstable sets.

The trajectory lemmas live in Mathlib's `IsIntegralCurveOn` and `IsIntegralCurve` namespaces,
following the organization of `Morse.GradientFlow`, so they apply by dot notation on the curve
hypothesis. The connecting-orbit lemmas are in `TauCeti.Flow.IsNegativeGradient`. With
`open TauCeti`, use
`hφ.integrable_norm_gradient_sq_of_mem_unstableSet_inter_stableSet hf hfp hfq hx` for finite
energy, and `hφ.integral_norm_gradient_sq_eq_sub_of_mem_unstableSet_inter_stableSet hf hfp hfq hx`
for the endpoint energy identity.
The restricted-curve lemmas take the interval endpoints before the curve hypothesis; for example,
`hγ.integrableOn_Ioi_norm_gradient_sq a hf hplus` proves finite forward energy after time `a`.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 2 (gradient trajectories) and Section 6.5.a (their energy).

The improper-integral arguments use Mathlib's nonnegative-derivative FTC and
`MeasureTheory.integrableOn_Iic_of_intervalIntegral_norm_tendsto`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Set
open scoped Gradient Interval Topology

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {γ : ℝ → E} {cMinus cPlus : ℝ}

namespace IsIntegralCurveOn

/-- A finite forward limiting value implies finite energy on every forward half-line. -/
theorem integrableOn_Ioi_norm_gradient_sq
    (a : ℝ) (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ici a))
    (hf : ∀ t ∈ Ici a, DifferentiableAt ℝ f (γ t))
    (hplus : Tendsto (f ∘ γ) atTop (𝓝 cPlus)) :
    IntegrableOn (fun t ↦ ‖∇ f (γ t)‖ ^ 2) (Ioi a) := by
  apply integrableOn_Ioi_deriv_of_nonneg
    (g := fun t ↦ -f (γ t)) (l := -cPlus)
  · simpa only [Function.comp_def] using
      (hasDerivWithinAt_comp_neg_gradient hγ self_mem_Ici (hf a self_mem_Ici)).fun_neg
        |>.continuousWithinAt
  · intro t ht
    simpa only [neg_neg, Function.comp_def] using
      (hasDerivWithinAt_comp_neg_gradient hγ ht.le (hf t ht.le)).fun_neg
        |>.hasDerivAt (Ici_mem_nhds ht)
  · exact fun t _ ↦ sq_nonneg _
  · exact hplus.neg

/-- The energy after time `a` is the drop from the value at `a` to the forward limiting value. -/
theorem integral_Ioi_norm_gradient_sq_eq_sub
    (a : ℝ) (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ici a))
    (hf : ∀ t ∈ Ici a, DifferentiableAt ℝ f (γ t))
    (hplus : Tendsto (f ∘ γ) atTop (𝓝 cPlus)) :
    ∫ t in Ioi a, ‖∇ f (γ t)‖ ^ 2 = f (γ a) - cPlus := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg
    (g := fun t ↦ -f (γ t)) (g' := fun t ↦ ‖∇ f (γ t)‖ ^ 2)
    (a := a) (l := -cPlus)
    (by simpa only [Function.comp_def] using
      (hasDerivWithinAt_comp_neg_gradient hγ self_mem_Ici (hf a self_mem_Ici)).fun_neg
        |>.continuousWithinAt)
    (fun t ht ↦ by simpa only [neg_neg, Function.comp_def] using
      (hasDerivWithinAt_comp_neg_gradient hγ ht.le (hf t ht.le)).fun_neg
        |>.hasDerivAt (Ici_mem_nhds ht))
    (fun t _ ↦ sq_nonneg _) hplus.neg
  simpa only [neg_sub_neg] using h

/-- A finite backward limiting value implies finite energy on every backward half-line. -/
theorem integrableOn_Iic_norm_gradient_sq
    (a : ℝ) (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Iic a))
    (hf : ∀ t ∈ Iic a, DifferentiableAt ℝ f (γ t))
    (hminus : Tendsto (f ∘ γ) atBot (𝓝 cMinus)) :
    IntegrableOn (fun t ↦ ‖∇ f (γ t)‖ ^ 2) (Iic a) := by
  have hinterval (t : ℝ) (ht : t ≤ a) := intervalIntegrable_norm_gradient_sq t a
    (hγ.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Iic_self))
    (fun s hs ↦ hf s (by rw [uIcc_of_le ht] at hs; exact hs.2))
  refine integrableOn_Iic_of_intervalIntegral_norm_tendsto (cMinus - f (γ a)) a
    (fun t ↦ ?_) tendsto_id ?_
  · by_cases ht : t ≤ a
    · exact (hinterval t ht).1
    · simp [Ioc_eq_empty_of_le (le_of_not_ge ht)]
  · apply (hminus.sub_const _).congr'
    filter_upwards [Iic_mem_atBot a] with t ht
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hγ.integral_norm_gradient_sq_eq_sub
      (by rw [uIcc_of_le ht]; exact Icc_subset_Iic_self)
      (fun s hs ↦ hf s (by rw [uIcc_of_le ht] at hs; exact hs.2))).symm

/-- The energy before time `a` is the drop from the backward limiting value to the value at `a`. -/
theorem integral_Iic_norm_gradient_sq_eq_sub
    (a : ℝ) (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Iic a))
    (hf : ∀ t ∈ Iic a, DifferentiableAt ℝ f (γ t))
    (hminus : Tendsto (f ∘ γ) atBot (𝓝 cMinus)) :
    ∫ t in Iic a, ‖∇ f (γ t)‖ ^ 2 = cMinus - f (γ a) := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto
    (f := fun t ↦ -f (γ t)) (f' := fun t ↦ ‖∇ f (γ t)‖ ^ 2)
    (a := a) (m := -cMinus)
    (by simpa only [Function.comp_def] using
      (hasDerivWithinAt_comp_neg_gradient hγ self_mem_Iic (hf a self_mem_Iic)).fun_neg
        |>.continuousWithinAt)
    (fun t ht ↦ by simpa only [neg_neg, Function.comp_def] using
      (hasDerivWithinAt_comp_neg_gradient hγ ht.le (hf t ht.le)).fun_neg
        |>.hasDerivAt (Iic_mem_nhds ht))
    (integrableOn_Iic_norm_gradient_sq a hγ hf hminus) hminus.neg
  simpa only [neg_sub_neg] using h

end IsIntegralCurveOn

namespace IsIntegralCurve

/-- A negative gradient trajectory with finite limiting values at both ends has finite total
energy. Neither continuity of the gradient nor nondegeneracy of the endpoints is needed. -/
theorem integrable_norm_gradient_sq
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) (hf : ∀ t, DifferentiableAt ℝ f (γ t))
    (hminus : Tendsto (f ∘ γ) atBot (𝓝 cMinus))
    (hplus : Tendsto (f ∘ γ) atTop (𝓝 cPlus)) :
    Integrable (fun t ↦ ‖∇ f (γ t)‖ ^ 2) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨(hγ.isIntegralCurveOn (Iic 0)).integrableOn_Iic_norm_gradient_sq 0 (fun t _ ↦ hf t)
      hminus,
    (hγ.isIntegralCurveOn (Ici 0)).integrableOn_Ioi_norm_gradient_sq 0 (fun t _ ↦ hf t) hplus⟩

/-- **The gradient along a trajectory of finite energy is square integrable.** For a negative
gradient trajectory with finite limiting values of `f` at both ends, `t ↦ ∇f(γ t)`, which is minus
its velocity, lies in `L²(ℝ, E)`; this is the finite energy
`IsIntegralCurve.integrable_norm_gradient_sq`. -/
theorem memLp_two_gradient
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) (hf : ∀ t, DifferentiableAt ℝ f (γ t))
    (hminus : Tendsto (f ∘ γ) atBot (𝓝 cMinus))
    (hplus : Tendsto (f ∘ γ) atTop (𝓝 cPlus)) :
    MemLp (fun t ↦ ∇ f (γ t)) 2 := by
  -- The gradient along `γ` is minus its derivative, hence measurable.
  have hmeas : AEStronglyMeasurable (fun t ↦ ∇ f (γ t)) volume := by
    convert (aestronglyMeasurable_deriv γ volume).neg using 1
    funext t
    simp [(hγ t).deriv]
  exact (memLp_two_iff_integrable_sq_norm hmeas).2 (hγ.integrable_norm_gradient_sq hf hminus hplus)

/-- A negative gradient trajectory from `p` at `-∞` to `q` at `+∞`, for a function continuous at
`p` and `q`, has square integrable gradient: this is `IsIntegralCurve.memLp_two_gradient` with
the limiting values `f p` and `f q`. -/
theorem memLp_two_gradient_of_tendsto {p q : E}
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) (hf : ∀ t, DifferentiableAt ℝ f (γ t))
    (hfp : ContinuousAt f p) (hfq : ContinuousAt f q)
    (hγp : Tendsto γ atBot (𝓝 p)) (hγq : Tendsto γ atTop (𝓝 q)) :
    MemLp (fun t ↦ ∇ f (γ t)) 2 :=
  hγ.memLp_two_gradient hf (hfp.tendsto.comp hγp) (hfq.tendsto.comp hγq)

/-- **Total energy identity.** The energy of a negative gradient trajectory with finite limiting
values at both ends equals their difference. Integrability is proved from these limits. -/
theorem integral_norm_gradient_sq_eq_sub_of_tendsto
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) (hf : ∀ t, DifferentiableAt ℝ f (γ t))
    (hminus : Tendsto (f ∘ γ) atBot (𝓝 cMinus))
    (hplus : Tendsto (f ∘ γ) atTop (𝓝 cPlus)) :
    ∫ t, ‖∇ f (γ t)‖ ^ 2 = cMinus - cPlus := by
  have h := integral_of_hasDerivAt_of_tendsto
    (f := fun t ↦ -f (γ t)) (f' := fun t ↦ ‖∇ f (γ t)‖ ^ 2)
    (fun t ↦ by simpa only [neg_neg, Function.comp_def] using
      (hasDerivAt_comp_neg_gradient hγ (hf t)).fun_neg)
    (integrable_norm_gradient_sq hγ hf hminus hplus) hminus.neg hplus.neg
  simpa only [neg_sub_neg] using h

section Nondegenerate

open TauCeti

variable {δ : ℝ → E} {p : E} {q : E}

/-- Along two curves tending to a nondegenerate critical point, their distance is eventually
bounded by a multiple of the sum of the norms of the gradient along them. -/
private theorem exists_pos_eventually_mul_norm_sub_le {l : Filter ℝ}
    (hp : IsNondegenerateCriticalPoint f p) (hδ : Tendsto δ l (𝓝 p)) (hγ : Tendsto γ l (𝓝 p)) :
    ∃ c > 0, ∀ᶠ t in l, c * ‖δ t - γ t‖ ≤ ‖∇ f (δ t)‖ + ‖∇ f (γ t)‖ := by
  obtain ⟨c, hc, h⟩ := hp.exists_mul_norm_sub_le_norm_gradient
  refine ⟨c, hc, ?_⟩
  filter_upwards [hδ.eventually h, hγ.eventually h] with t hδt hγt
  have htri : ‖δ t - γ t‖ ≤ ‖δ t - p‖ + ‖γ t - p‖ := by
    simpa [norm_sub_rev p] using norm_sub_le_norm_sub_add_norm_sub (δ t) p (γ t)
  nlinarith

/-- **Two trajectories between nondegenerate critical points differ by a square integrable
path.** Let `δ` and `γ` be negative gradient trajectories of a function differentiable along
both, from a nondegenerate critical point `p` at `-∞` to a nondegenerate critical point `q` at
`+∞`. Then `δ - γ` lies in `L²(ℝ, E)`. The gradient need not be Lipschitz. -/
theorem memLp_two_sub (hδ : IsIntegralCurve δ fun _ x ↦ -∇ f x)
    (hγ : IsIntegralCurve γ fun _ x ↦ -∇ f x) (hδf : ∀ t, DifferentiableAt ℝ f (δ t))
    (hγf : ∀ t, DifferentiableAt ℝ f (γ t))
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hδp : Tendsto δ atBot (𝓝 p)) (hδq : Tendsto δ atTop (𝓝 q))
    (hγp : Tendsto γ atBot (𝓝 p)) (hγq : Tendsto γ atTop (𝓝 q)) :
    MemLp (δ - γ) 2 := by
  have hg : Integrable fun t ↦ ‖∇ f (δ t)‖ ^ 2 + ‖∇ f (γ t)‖ ^ 2 :=
    ((hδ.memLp_two_gradient_of_tendsto hδf hp.contDiffAt.continuousAt hq.contDiffAt.continuousAt
      hδp hδq).integrable_norm_pow two_ne_zero).add
      ((hγ.memLp_two_gradient_of_tendsto hγf hp.contDiffAt.continuousAt
        hq.contDiffAt.continuousAt hγp hγq).integrable_norm_pow two_ne_zero)
  -- Near each end the squared distance is dominated by the energy densities.
  have hO {l : Filter ℝ} {r : E} (hr : IsNondegenerateCriticalPoint f r)
      (hδr : Tendsto δ l (𝓝 r)) (hγr : Tendsto γ l (𝓝 r)) :
      (fun t ↦ ‖(δ - γ) t‖ ^ 2) =O[l] fun t ↦ ‖∇ f (δ t)‖ ^ 2 + ‖∇ f (γ t)‖ ^ 2 := by
    obtain ⟨c, hc, h⟩ := exists_pos_eventually_mul_norm_sub_le hr hδr hγr
    refine Asymptotics.IsBigO.of_bound (2 / c ^ 2) ?_
    filter_upwards [h] with t ht
    -- Square `c ‖δ - γ‖ ≤ a + b` and use `(a + b) ^ 2 ≤ 2 (a ^ 2 + b ^ 2)`.
    have hsq : c ^ 2 * ‖δ t - γ t‖ ^ 2 ≤ 2 * (‖∇ f (δ t)‖ ^ 2 + ‖∇ f (γ t)‖ ^ 2) := by
      nlinarith [mul_self_le_mul_self (by positivity) ht,
        sq_nonneg (‖∇ f (δ t)‖ - ‖∇ f (γ t)‖)]
    have hle : ‖δ t - γ t‖ ^ 2 ≤ 2 / c ^ 2 * (‖∇ f (δ t)‖ ^ 2 + ‖∇ f (γ t)‖ ^ 2) := by
      field_simp
      linarith
    simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖∇ f (δ t)‖ ^ 2 + ‖∇ f (γ t)‖ ^ 2)] using hle
  have hcont : Continuous (δ - γ) := hδ.continuous.sub hγ.continuous
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hloc : LocallyIntegrable (fun t ↦ ‖(δ - γ) t‖ ^ 2) volume :=
    (hcont.norm.pow 2).locallyIntegrable
  exact hloc.integrable_of_isBigO_atBot_atTop (hO hp hδp hγp) (hg.integrableAtFilter _)
    (hO hq hδq hγq) (hg.integrableAtFilter _)

end Nondegenerate

end IsIntegralCurve

end

namespace TauCeti.Flow

open _root_.Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {φ : _root_.Flow ℝ E} {f : E → ℝ} {p q x : E}

/-- Every orbit connecting `p` to `q` has integrable squared gradient. -/
theorem IsNegativeGradient.integrable_norm_gradient_sq_of_mem_unstableSet_inter_stableSet
    (hφ : IsNegativeGradient φ f) (hf : ∀ t, DifferentiableAt ℝ f (φ t x))
    (hfp : ContinuousAt f p) (hfq : ContinuousAt f q)
    (hx : x ∈ unstableSet φ p ∩ stableSet φ q) :
    Integrable (fun t ↦ ‖∇ f (φ t x)‖ ^ 2) :=
  (hφ.isIntegralCurve x).integrable_norm_gradient_sq hf
    (hfp.tendsto.comp (mem_unstableSet.mp hx.1))
    (hfq.tendsto.comp (mem_stableSet.mp hx.2))

/-- Every orbit connecting `p` to `q` has total energy `f p - f q`. -/
theorem IsNegativeGradient.integral_norm_gradient_sq_eq_sub_of_mem_unstableSet_inter_stableSet
    (hφ : IsNegativeGradient φ f) (hf : ∀ t, DifferentiableAt ℝ f (φ t x))
    (hfp : ContinuousAt f p) (hfq : ContinuousAt f q)
    (hx : x ∈ unstableSet φ p ∩ stableSet φ q) :
    ∫ t, ‖∇ f (φ t x)‖ ^ 2 = f p - f q :=
  (hφ.isIntegralCurve x).integral_norm_gradient_sq_eq_sub_of_tendsto hf
    (hfp.tendsto.comp (mem_unstableSet.mp hx.1))
    (hfq.tendsto.comp (mem_stableSet.mp hx.2))

end TauCeti.Flow
