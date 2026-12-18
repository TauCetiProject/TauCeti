/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.MonotoneConvergence
public import TauCeti.Analysis.Calculus.Morse.GradientFlow
public import TauCeti.Dynamics.Flow.Stable
-- Private: used only to recognize a differentiable curve with zero derivative as constant.
import Mathlib.Analysis.Calculus.MeanValue
-- Private: monotonicity from the derivative, the derivative of the norm and the gradient of `-f`
-- in the energy-barrier argument.
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
-- Private: time reversal of the integral curves of a vector field.
import Mathlib.Analysis.ODE.Transform
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# Stable and unstable sets of a negative gradient flow

This file specializes stable and unstable sets to a flow whose trajectories solve the negative
gradient equation.  Along such a flow the defining function is antitone.  Consequently, a point
in the stable set of `q` has value at least `f q`, while a point in the unstable set of `p` has
value at most `f p`.

The intersection `unstableSet φ p ∩ stableSet φ q` is the set underlying the parametrized Morse
trajectories from `p` to `q`.  It is empty unless `f q ≤ f p`; when `p ≠ q`, the inequality is
strict.  In particular a negative gradient flow has no nonconstant homoclinic trajectories.

Reversing time turns a negative gradient flow of `f` into one of `-f`, exchanging the stable and
unstable sets.  An energy barrier confines trajectories: if `‖∇ f‖ ≥ c` on an annulus about `x`,
a trajectory converging to `x` cannot cross the annulus unless it starts at least `c` times the
width of the annulus above `f x`.  This is what makes the stable set agree, near a nondegenerate
critical point, with the set of trajectories confined to a small ball, and hence what makes it an
embedded submanifold (`TauCeti.Analysis.Calculus.Morse.GlobalChart`).  The barrier uses that `f`
is nonincreasing along the whole orbit and decreases at a rate proportional to the speed on the
annulus, so it holds for the flow of any vector field `V` with `df(V) ≤ 0` along the orbit and
`c ‖V‖ ≤ -df(V)` on the annulus, such as the gradient of a variable metric
(`TauCeti.Analysis.Calculus.Morse.MetricGradient.GlobalChart`).
The same barrier confines a connecting trajectory from `p` to `q` to a ball about a point `x` near
`p` whenever its energy `f p - f q` is less than `c` times the width of an annulus about `x` on
which `‖∇ f‖ ≥ c`, whatever the gradient of `f` is outside that annulus.

## Main declarations

* `Flow.IsNegativeGradient.value_le_of_mem_stableSet`: stable-set points lie above the
  limiting critical value.
* `Flow.IsNegativeGradient.value_ge_of_mem_unstableSet`: unstable-set points lie below
  the limiting critical value.
* `Flow.IsNegativeGradient.value_le_of_mem_closure_stableSet` and
  `Flow.IsNegativeGradient.value_ge_of_mem_closure_unstableSet`: the same bounds on the closures,
  for a differentiable `f`.
* `Flow.IsNegativeGradient.value_le_of_mem_unstableSet_inter_stableSet`: a connecting
  trajectory goes from a weakly higher critical value to a lower one.
* `Flow.IsNegativeGradient.value_lt_of_mem_unstableSet_inter_stableSet`: the inequality is
  strict for distinct endpoints.
* `Flow.IsNegativeGradient.eq_of_mem_unstableSet_inter_stableSet`: there are no
  nonconstant homoclinic trajectories.
* `Flow.IsNegativeGradient.mem_unstableSet_inter_stableSet_self_iff`: the unstable and stable sets
  of a rest point meet only in that point.
* `Flow.IsNegativeGradient.reverse`: the reversed flow is a negative gradient flow of `-f`.
* `Flow.dist_le_of_mem_stableSet_of_isIntegralCurve` and
  `Flow.dist_le_of_mem_unstableSet_of_isIntegralCurve`: the energy barrier for the trajectories of
  a vector field along which `f` decreases at a rate proportional to the speed.
* `TauCeti.mul_sub_le_sub_of_dist_le_of_le_dist`: a curve solving `γ' = V(γ)` on a time interval,
  along which `f` decreases at rate at least `c ‖V‖` on an annulus, loses at least `c` times the
  width of the annulus in crossing it. Only the times of the interval matter, so it applies to a
  curve on a manifold read in a chart during the crossing.
* `IsIntegralCurve.dist_le_of_lt_add_mul`: the energy barrier for an integral curve along which
  `f` is bounded below, from any time at which it is close to the centre at a low enough value.
* `IsIntegralCurve.dist_le_of_sub_lt_mul`: the energy barrier for a negative gradient trajectory
  from `p` to `q` whose energy `f p - f q` is small.
* `Flow.IsNegativeGradient.dist_le_of_mem_stableSet` and
  `Flow.IsNegativeGradient.dist_le_of_mem_unstableSet`: the energy barrier confining stable and
  unstable trajectories that start low enough near their limit.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 2.
-/

public section

open Filter Function InnerProductSpace Set Topology
open scoped Gradient

namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {φ : _root_.Flow ℝ E} {f : E → ℝ} {p q x : E}

/-- A point in the stable set of `p` has value at least `f p`.  Only differentiability along the
chosen orbit and continuity at its limiting point are required. -/
theorem IsNegativeGradient.value_le_of_mem_stableSet (hφ : IsNegativeGradient φ f)
    (hx : x ∈ stableSet φ p) (hf : ∀ t, DifferentiableAt ℝ f (φ t x))
    (hfp : ContinuousAt f p) :
    f p ≤ f x := by
  have hlim : Tendsto (fun t ↦ f (φ t x)) atTop (𝓝 (f p)) :=
    hfp.tendsto.comp (mem_stableSet.mp hx)
  simpa only [_root_.Flow.map_zero_apply] using (hφ.orbit_antitone x hf).le_of_tendsto hlim 0

/-- A point in the unstable set of `p` has value at most `f p`.  Only differentiability along the
chosen orbit and continuity at its limiting point are required. -/
theorem IsNegativeGradient.value_ge_of_mem_unstableSet (hφ : IsNegativeGradient φ f)
    (hx : x ∈ unstableSet φ p) (hf : ∀ t, DifferentiableAt ℝ f (φ t x))
    (hfp : ContinuousAt f p) :
    f x ≤ f p := by
  have hlim : Tendsto (fun t ↦ f (φ t x)) atBot (𝓝 (f p)) :=
    hfp.tendsto.comp (mem_unstableSet.mp hx)
  simpa only [_root_.Flow.map_zero_apply] using (hφ.orbit_antitone x hf).ge_of_tendsto hlim 0

/-- A point in the closure of the unstable set of `p` has value at most `f p`, for a differentiable
`f`. -/
theorem IsNegativeGradient.value_ge_of_mem_closure_unstableSet (hφ : IsNegativeGradient φ f)
    (hf : Differentiable ℝ f) (hx : x ∈ closure (unstableSet φ p)) : f x ≤ f p :=
  le_of_mem_closure_unstableSet_of_antitone hf.continuous
    (fun z _ ↦ hφ.orbit_antitone z fun _ ↦ hf _) hx

/-- A point in the closure of the stable set of `p` has value at least `f p`, for a differentiable
`f`. -/
theorem IsNegativeGradient.value_le_of_mem_closure_stableSet (hφ : IsNegativeGradient φ f)
    (hf : Differentiable ℝ f) (hx : x ∈ closure (stableSet φ p)) : f p ≤ f x :=
  le_of_mem_closure_stableSet_of_antitone hf.continuous
    (fun z _ ↦ hφ.orbit_antitone z fun _ ↦ hf _) hx

/-- If an orbit converges to `p` in backward time and to `q` in forward time, then `f q ≤ f p`. -/
theorem IsNegativeGradient.value_le_of_mem_unstableSet_inter_stableSet
    (hφ : IsNegativeGradient φ f) (hf : ∀ t, DifferentiableAt ℝ f (φ t x))
    (hfp : ContinuousAt f p) (hfq : ContinuousAt f q)
    (hx : x ∈ unstableSet φ p ∩ stableSet φ q) :
    f q ≤ f p :=
  (hφ.value_le_of_mem_stableSet hx.2 hf hfq).trans
    (hφ.value_ge_of_mem_unstableSet hx.1 hf hfp)

/-- An orbit on which `f` is constant is constant: any two of its points coincide. -/
private theorem IsNegativeGradient.orbit_eq_of_const_value (hφ : IsNegativeGradient φ f)
    (hc : ∀ t, f (φ t x) = f x) (t u : ℝ) :
    φ t x = φ u x := by
  let γ : ℝ → E := fun v ↦ φ v x
  have hγ : IsIntegralCurve γ (fun _ y ↦ -∇ f y) := hφ.isIntegralCurve x
  apply is_const_of_deriv_eq_zero (fun v ↦ (hγ v).differentiableAt) _ t u
  intro v
  have hgrad : ∇ f (γ v) = 0 :=
    hγ.gradient_eq_zero_of_eventually_const_value (Eventually.of_forall hc)
  rw [(hγ v).deriv]
  simp only [hgrad, neg_zero]

/-- If an orbit's values converge to the same constant in both forward and backward time, then the
orbit is constant: every time map fixes its initial point. -/
private theorem IsNegativeGradient.orbit_eq_self_of_tendsto_const_value
    (hφ : IsNegativeGradient φ f) (hf : ∀ t, DifferentiableAt ℝ f (φ t x))
    {c : ℝ} (hbot : Tendsto (fun t ↦ f (φ t x)) atBot (𝓝 c))
    (htop : Tendsto (fun t ↦ f (φ t x)) atTop (𝓝 c)) :
    ∀ t, φ t x = x := by
  have hanti := hφ.orbit_antitone x hf
  have hvalue : ∀ t, f (φ t x) = f x := fun t ↦ by
    simpa only [_root_.Flow.map_zero_apply] using le_antisymm
      ((hanti.ge_of_tendsto hbot t).trans (hanti.le_of_tendsto htop 0))
      ((hanti.ge_of_tendsto hbot 0).trans (hanti.le_of_tendsto htop t))
  intro t
  simpa only [_root_.Flow.map_zero_apply] using
    hφ.orbit_eq_of_const_value hvalue t 0

/-- A connecting orbit whose two endpoint values agree lies on the constant orbit through the
shared endpoint: `x = p` and `p = q`. -/
theorem IsNegativeGradient.eq_of_mem_unstableSet_inter_stableSet_of_value_eq
    (hφ : IsNegativeGradient φ f) (hf : ∀ t, DifferentiableAt ℝ f (φ t x))
    (hfp : ContinuousAt f p) (hfq : ContinuousAt f q)
    (hx : x ∈ unstableSet φ p ∩ stableSet φ q) (hpq : f p = f q) :
    x = p ∧ p = q := by
  have horbit := hφ.orbit_eq_self_of_tendsto_const_value hf
    (hfp.tendsto.comp (mem_unstableSet.mp hx.1))
    (by simpa only [hpq, Function.comp_def] using
      hfq.tendsto.comp (mem_stableSet.mp hx.2))
  have hxbot : Tendsto (fun _ : ℝ ↦ x) atBot (𝓝 p) := by
    simpa only [horbit] using mem_unstableSet.mp hx.1
  have hxtop : Tendsto (fun _ : ℝ ↦ x) atTop (𝓝 q) := by
    simpa only [horbit] using mem_stableSet.mp hx.2
  have hpx : x = p := tendsto_nhds_unique tendsto_const_nhds hxbot
  have hxq : x = q := tendsto_nhds_unique tendsto_const_nhds hxtop
  exact ⟨hpx, hpx ▸ hxq⟩

/-- A negative gradient connecting orbit between distinct endpoints strictly lowers the defining
function. -/
theorem IsNegativeGradient.value_lt_of_mem_unstableSet_inter_stableSet
    (hφ : IsNegativeGradient φ f) (hf : ∀ t, DifferentiableAt ℝ f (φ t x))
    (hfp : ContinuousAt f p) (hfq : ContinuousAt f q) (hpq : p ≠ q)
    (hx : x ∈ unstableSet φ p ∩ stableSet φ q) :
    f q < f p := by
  refine lt_of_le_of_ne
    (hφ.value_le_of_mem_unstableSet_inter_stableSet hf hfp hfq hx) ?_
  intro hvalue
  exact hpq
    (hφ.eq_of_mem_unstableSet_inter_stableSet_of_value_eq hf hfp hfq hx
      hvalue.symm).2

/-- A point lying in both the stable and unstable set of the same endpoint lies on the constant
orbit of that endpoint.  Thus a negative gradient flow has no nonconstant homoclinic orbit. -/
theorem IsNegativeGradient.eq_of_mem_unstableSet_inter_stableSet
    (hφ : IsNegativeGradient φ f) (hf : ∀ t, DifferentiableAt ℝ f (φ t x))
    (hfp : ContinuousAt f p)
    (hx : x ∈ unstableSet φ p ∩ stableSet φ p) :
    x = p :=
  (hφ.eq_of_mem_unstableSet_inter_stableSet_of_value_eq hf hfp hfp hx rfl).1

/-- The unstable and stable sets of a rest point of a negative gradient flow meet exactly in that
point. -/
theorem IsNegativeGradient.mem_unstableSet_inter_stableSet_self_iff (hφ : IsNegativeGradient φ f)
    (hf : Differentiable ℝ f) (hp : ∀ t, φ t p = p) :
    x ∈ unstableSet φ p ∩ stableSet φ p ↔ x = p := by
  refine ⟨hφ.eq_of_mem_unstableSet_inter_stableSet (fun _ ↦ hf _) (hf p).continuousAt, ?_⟩
  rintro rfl
  exact ⟨self_mem_unstableSet_iff.2 hp, self_mem_stableSet_iff.2 hp⟩

variable {z : E}

/-- Reversing time turns a negative gradient flow of `f` into a negative gradient flow of `-f`. -/
theorem IsNegativeGradient.reverse (hφ : IsNegativeGradient φ f) :
    IsNegativeGradient φ.reverse (-f) :=
  isNegativeGradient_iff.2 fun z ↦ by
    simpa only [_root_.Flow.reverse_apply] using (hφ.isIntegralCurve z).comp_neg_neg_gradient

omit [CompleteSpace E] in
/-- Let `γ` be continuous on `[a, b]` and solve `γ' = V(γ)` on `(a, b)`, and let `f ∘ γ` be
continuous on `[a, b]`. If on `(a, b)` the curve avoids `x` and `f` decreases at rate at least `c`
times the speed `‖V‖`, then `f + c * dist (·) x` is antitone along `γ` on `[a, b]`: the value of
`f` drops at least `c` times as fast as the curve can move away from `x`. -/
private theorem antitoneOn_add_mul_dist {V : E → E} {γ : ℝ → E} {c a b : ℝ}
    (hγc : ContinuousOn γ (Icc a b)) (hfc : ContinuousOn (fun τ ↦ f (γ τ)) (Icc a b))
    (hγ : ∀ τ ∈ Ioo a b, HasDerivAt γ (V (γ τ)) τ)
    (hf : ∀ τ ∈ Ioo a b, DifferentiableAt ℝ f (γ τ)) (hc : 0 ≤ c)
    (hann : ∀ τ ∈ Ioo a b, γ τ ≠ x ∧ c * ‖V (γ τ)‖ ≤ -fderiv ℝ f (γ τ) (V (γ τ))) :
    AntitoneOn (fun τ ↦ f (γ τ) + c * dist (γ τ) x) (Icc a b) := by
  simp only [dist_eq_norm]
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (f' := fun τ ↦ fderiv ℝ f (γ τ) (V (γ τ)) + c * fderiv ℝ (‖·‖) (γ τ - x) (V (γ τ)))
  · exact hfc.add (continuousOn_const.mul ((hγc.sub continuousOn_const).norm))
  · intro τ hτ
    rw [interior_Icc] at hτ
    have hnorm : HasDerivAt (fun σ ↦ ‖γ σ - x‖)
        (fderiv ℝ (‖·‖) (γ τ - x) (V (γ τ))) τ :=
      ((contDiffAt_norm ℝ (sub_ne_zero.2 (hann τ hτ).1)).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt τ ((hγ τ hτ).sub_const x)
    exact (((hf τ hτ).hasFDerivAt.comp_hasDerivAt τ (hγ τ hτ)).add
      (hnorm.const_mul c)).hasDerivWithinAt
  · intro τ hτ
    rw [interior_Icc] at hτ
    -- The derivative of the norm has operator norm at most one.
    have hL : fderiv ℝ (‖·‖) (γ τ - x) (V (γ τ)) ≤ ‖V (γ τ)‖ :=
      calc fderiv ℝ (‖·‖) (γ τ - x) (V (γ τ))
          ≤ ‖fderiv ℝ (‖·‖) (γ τ - x)‖ * ‖V (γ τ)‖ :=
            (Real.le_norm_self _).trans (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ 1 * ‖V (γ τ)‖ := by
            gcongr
            simpa using norm_fderiv_le_of_lipschitz ℝ (f := fun v : E ↦ ‖v‖)
              (x₀ := γ τ - x) lipschitzWith_one_norm
        _ = ‖V (γ τ)‖ := one_mul _
    nlinarith [(hann τ hτ).2]

omit [CompleteSpace E] in
/-- **Crossing an annulus costs energy.** Let `γ` be continuous on `[a, b]` and solve `γ' = V(γ)` on
`(a, b)`, with `f ∘ γ` continuous and antitone on `[a, b]`. Suppose that `γ` starts within distance
`s` of `x`, stays within distance `r` of `x` before the time `b` and is at distance at least `r` at
`b`. If `f` decreases at rate at least `c` times the speed `‖V‖` on the annulus `s < dist w x < r`,
then `f` drops by at least `c * (r - s)` between the times `a` and `b`. -/
theorem _root_.TauCeti.mul_sub_le_sub_of_dist_le_of_le_dist {V : E → E} {γ : ℝ → E}
    {a b s r c : ℝ} (hab : a ≤ b) (hγc : ContinuousOn γ (Icc a b))
    (hfc : ContinuousOn (fun τ ↦ f (γ τ)) (Icc a b))
    (hanti : AntitoneOn (fun τ ↦ f (γ τ)) (Icc a b))
    (hγ : ∀ τ ∈ Ioo a b, HasDerivAt γ (V (γ τ)) τ)
    (hf : ∀ τ ∈ Ioo a b, DifferentiableAt ℝ f (γ τ)) (hc : 0 ≤ c)
    (hbar : ∀ w, s < dist w x → dist w x < r → c * ‖V w‖ ≤ -fderiv ℝ f w (V w))
    (has : dist (γ a) x ≤ s) (hlt : ∀ τ ∈ Ico a b, dist (γ τ) x < r)
    (hrb : r ≤ dist (γ b) x) :
    c * (r - s) ≤ f (γ a) - f (γ b) := by
  -- `a'` is the last time before `b` at which `γ` is within distance `s` of `x`.
  set B : Set ℝ := {τ ∈ Icc a b | dist (γ τ) x ≤ s}
  have hBc : IsClosed B := (continuous_dist.comp_continuousOn
    (hγc.prodMk continuousOn_const)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hBbdd : BddAbove B := ⟨b, fun τ hτ ↦ hτ.1.2⟩
  have haB : sSup B ∈ B := hBc.csSup_mem ⟨a, ⟨le_rfl, hab⟩, has⟩ hBbdd
  set a' := sSup B
  have hafter : ∀ τ, a' < τ → τ ≤ b → s < dist (γ τ) x := fun τ hτ hτb ↦ by
    by_contra! hh
    exact (not_le.2 hτ) (le_csSup hBbdd ⟨⟨haB.1.1.trans hτ.le, hτb⟩, hh⟩)
  -- Between `a'` and `b` the curve crosses the annulus, losing `c * (r - s)` of `f`.
  have hs0 : 0 ≤ s := dist_nonneg.trans has
  have hsub : Icc a' b ⊆ Icc a b := Icc_subset_Icc haB.1.1 le_rfl
  have hIoo {τ : ℝ} (hτ : τ ∈ Ioo a' b) : τ ∈ Ioo a b := ⟨haB.1.1.trans_lt hτ.1, hτ.2⟩
  have hF := antitoneOn_add_mul_dist (x := x) (hγc.mono hsub) (hfc.mono hsub)
    (fun τ hτ ↦ hγ τ (hIoo hτ)) (fun τ hτ ↦ hf τ (hIoo hτ)) hc (fun τ hτ ↦
    ⟨fun hEq ↦ by linarith [hafter τ hτ.1 hτ.2.le, dist_eq_zero.2 hEq],
      hbar _ (hafter τ hτ.1 hτ.2.le) (hlt τ ⟨(hIoo hτ).1.le, hτ.2⟩)⟩)
    ⟨le_rfl, haB.1.2⟩ ⟨haB.1.2, le_rfl⟩ haB.1.2
  have hfa' : f (γ a') ≤ f (γ a) := hanti ⟨le_rfl, hab⟩ haB.1 haB.1.1
  have hcb : c * r ≤ c * dist (γ b) x := mul_le_mul_of_nonneg_left hrb hc
  have hca : c * dist (γ a') x ≤ c * s := mul_le_mul_of_nonneg_left haB.2 hc
  linarith

omit [CompleteSpace E] in
/-- **An energy barrier confines the trajectories of a gradient-like field.** Let `γ` solve
`γ' = V(γ)`, and let `f` be nonincreasing along it, bounded below there by `m`, and decreasing at
the rate `c ‖V w‖ ≤ -df_w(V w)` on the open annulus `s < dist w x < r`. If `γ` is within distance
`s` of `x` at the time `a`, at a value below `m + c * (r - s)`, then it stays in the closed ball of
radius `r` about `x` at all later times: to cross the annulus it would have to lose at least
`c * (r - s)` of `f`, more than it has to spare above `m`. -/
theorem _root_.IsIntegralCurve.dist_le_of_lt_add_mul {V : E → E} {γ : ℝ → E}
    (hγ : IsIntegralCurve γ (fun _ w ↦ V w)) (hf : ∀ t, DifferentiableAt ℝ f (γ t))
    (hdec : ∀ t, fderiv ℝ f (γ t) (V (γ t)) ≤ 0) {s r c m a : ℝ} (hc : 0 ≤ c)
    (hbar : ∀ w, s < dist w x → dist w x < r → c * ‖V w‖ ≤ -fderiv ℝ f w (V w))
    (hm : ∀ t, m ≤ f (γ t)) (has : dist (γ a) x ≤ s) (hfa : f (γ a) < m + c * (r - s))
    {t : ℝ} (ht : a ≤ t) :
    dist (γ t) x ≤ r := by
  have hcontD : Continuous fun τ ↦ dist (γ τ) x := hγ.continuous.dist continuous_const
  have hanti : Antitone fun τ ↦ f (γ τ) :=
    antitone_of_hasDerivAt_nonpos (fun τ ↦ (hf τ).hasFDerivAt.comp_hasDerivAt τ (hγ τ)) hdec
  by_contra! hcon
  -- `b` is the first time after `a` at which the trajectory reaches distance `r`.
  set A : Set ℝ := {τ ∈ Icc a t | r ≤ dist (γ τ) x}
  have hAbdd : BddBelow A := ⟨a, fun τ hτ ↦ hτ.1.1⟩
  have hbA : sInf A ∈ A :=
    (isClosed_Icc.inter (isClosed_le continuous_const hcontD)).csInf_mem
      ⟨t, ⟨ht, le_rfl⟩, hcon.le⟩ hAbdd
  set b := sInf A
  have hbefore : ∀ τ, a ≤ τ → τ < b → dist (γ τ) x < r := fun τ h0 hτ ↦ by
    by_contra! hh
    exact (not_le.2 hτ) (csInf_le hAbdd ⟨⟨h0, hτ.le.trans hbA.1.2⟩, hh⟩)
  -- Between `a` and `b` the trajectory crosses the annulus, losing `c * (r - s)` of `f`.
  have hcross := TauCeti.mul_sub_le_sub_of_dist_le_of_le_dist hbA.1.1 hγ.continuous.continuousOn
    (continuous_iff_continuousAt.2 fun τ ↦
      (hf τ).continuousAt.comp hγ.continuous.continuousAt).continuousOn (hanti.antitoneOn _)
    (fun τ _ ↦ hγ τ) (fun τ _ ↦ hf τ) hc hbar has (fun τ hτ ↦ hbefore τ hτ.1 hτ.2) hbA.2
  linarith [hm b]

omit [CompleteSpace E] in
/-- **An energy barrier confines stable trajectories of a gradient-like field.** Let the orbit of
`z` under `φ` solve `γ' = V(γ)`, and let `f` be nonincreasing along it, decreasing at the rate
`c ‖V w‖ ≤ -df_w(V w)` on the open annulus `s < dist w x < r`. If the orbit converges to `x`,
starts within distance `s` of `x` and at a value below `f x + c * (r - s)`, then it never leaves
the closed ball of radius `r` about `x`: to cross the annulus it would have to lose at least
`c * (r - s)` of `f`, more than it has to spare above its limiting value. -/
theorem dist_le_of_mem_stableSet_of_isIntegralCurve {V : E → E}
    (hφ : IsIntegralCurve (fun t ↦ φ t z) (fun _ w ↦ V w)) (hz : z ∈ stableSet φ x)
    (hf : ∀ t, DifferentiableAt ℝ f (φ t z)) (hfx : ContinuousAt f x)
    (hdec : ∀ t, fderiv ℝ f (φ t z) (V (φ t z)) ≤ 0) {s r c : ℝ} (hc : 0 ≤ c)
    (hbar : ∀ w, s < dist w x → dist w x < r → c * ‖V w‖ ≤ -fderiv ℝ f w (V w))
    (hzs : dist z x ≤ s) (hfz : f z < f x + c * (r - s)) {t : ℝ} (ht : 0 ≤ t) :
    dist (φ t z) x ≤ r := by
  -- Along the orbit, `f` decreases towards its limiting value `f x`.
  have hanti : Antitone fun τ ↦ f (φ τ z) :=
    antitone_of_hasDerivAt_nonpos (fun τ ↦ (hf τ).hasFDerivAt.comp_hasDerivAt τ (hφ τ)) hdec
  refine hφ.dist_le_of_lt_add_mul hf hdec hc hbar
    (hanti.le_of_tendsto (hfx.tendsto.comp (mem_stableSet.1 hz))) ?_ ?_ ht <;>
    rwa [φ.map_zero_apply]

omit [CompleteSpace E] in
/-- **An energy barrier confines unstable trajectories of a gradient-like field.** The
backward-time counterpart of `Flow.dist_le_of_mem_stableSet_of_isIntegralCurve`: if `f` is
nonincreasing along the orbit of `z`, which solves `γ' = V(γ)`, and decreases at the rate
`c ‖V w‖ ≤ -df_w(V w)` on the open annulus `s < dist w x < r`, an orbit converging to `x` in
backward time that starts within distance `s` of `x` at a value above `f x - c * (r - s)` stays in
the closed ball of radius `r` about `x` at all nonpositive times. -/
theorem dist_le_of_mem_unstableSet_of_isIntegralCurve {V : E → E}
    (hφ : IsIntegralCurve (fun t ↦ φ t z) (fun _ w ↦ V w)) (hz : z ∈ unstableSet φ x)
    (hf : ∀ t, DifferentiableAt ℝ f (φ t z)) (hfx : ContinuousAt f x)
    (hdec : ∀ t, fderiv ℝ f (φ t z) (V (φ t z)) ≤ 0) {s r c : ℝ} (hc : 0 ≤ c)
    (hbar : ∀ w, s < dist w x → dist w x < r → c * ‖V w‖ ≤ -fderiv ℝ f w (V w))
    (hzs : dist z x ≤ s) (hfz : f x - c * (r - s) < f z) {t : ℝ} (ht : t ≤ 0) :
    dist (φ t z) x ≤ r := by
  have hneg (w : E) : fderiv ℝ (-f) w = -fderiv ℝ f w := fderiv_neg
  have hrev : IsIntegralCurve (fun t ↦ φ.reverse t z) (fun _ w ↦ -V w) := by
    convert IsIntegralCurve.comp_mul hφ (-1) using 1 <;> ext <;>
      simp [_root_.Flow.reverse_apply]
  simpa only [_root_.Flow.reverse_apply, neg_neg] using
    dist_le_of_mem_stableSet_of_isIntegralCurve (f := -f) hrev (by rwa [stableSet_reverse])
      (fun t ↦ by simpa only [_root_.Flow.reverse_apply] using (hf (-t)).neg) hfx.neg
      (fun t ↦ by
        rw [hneg, _root_.Flow.reverse_apply, neg_apply, map_neg, neg_neg]
        exact hdec (-t))
      hc (fun w h₁ h₂ ↦ by
        rw [hneg, norm_neg, neg_apply, map_neg, neg_neg]
        exact hbar w h₁ h₂)
      hzs (by simp only [Pi.neg_apply]; linarith) (neg_nonneg.2 ht)

/-- **An energy barrier confines stable trajectories.** Suppose that `‖∇ f‖ ≥ c` on the open
annulus `s < dist w x < r`. A trajectory of a negative gradient flow converging to `x` that
starts within distance `s` of `x` at a value below `f x + c * (r - s)` never leaves the closed
ball of radius `r` about `x`: to cross the annulus it would have to lose at least `c * (r - s)` of
`f`, more than it has to spare above its limiting value. -/
theorem IsNegativeGradient.dist_le_of_mem_stableSet (hφ : IsNegativeGradient φ f)
    (hz : z ∈ stableSet φ x) (hf : ∀ t, DifferentiableAt ℝ f (φ t z)) (hfx : ContinuousAt f x)
    {s r c : ℝ} (hc : 0 ≤ c) (hgrad : ∀ w, s < dist w x → dist w x < r → c ≤ ‖∇ f w‖)
    (hzs : dist z x ≤ s) (hfz : f z < f x + c * (r - s)) {t : ℝ} (ht : 0 ≤ t) :
    dist (φ t z) x ≤ r :=
  dist_le_of_mem_stableSet_of_isIntegralCurve (hφ.isIntegralCurve z) hz hf hfx
    (fun _ ↦ TauCeti.fderiv_apply_neg_gradient_nonpos _ _) hc
    (fun w h₁ h₂ ↦ TauCeti.mul_norm_neg_gradient_le_neg_fderiv (hgrad w h₁ h₂)) hzs hfz ht

/-- **An energy barrier confines unstable trajectories.** The backward-time counterpart of
`Flow.IsNegativeGradient.dist_le_of_mem_stableSet`: if `‖∇ f‖ ≥ c` on the open annulus
`s < dist w x < r`, a trajectory converging to `x` in backward time that starts within distance
`s` of `x` at a value above `f x - c * (r - s)` stays in the closed ball of radius `r` about `x`
at all nonpositive times. -/
theorem IsNegativeGradient.dist_le_of_mem_unstableSet (hφ : IsNegativeGradient φ f)
    (hz : z ∈ unstableSet φ x) (hf : ∀ t, DifferentiableAt ℝ f (φ t z)) (hfx : ContinuousAt f x)
    {s r c : ℝ} (hc : 0 ≤ c) (hgrad : ∀ w, s < dist w x → dist w x < r → c ≤ ‖∇ f w‖)
    (hzs : dist z x ≤ s) (hfz : f x - c * (r - s) < f z) {t : ℝ} (ht : t ≤ 0) :
    dist (φ t z) x ≤ r := by
  have hneg (w : E) : ∇ (-f) w = -∇ f w := TauCeti.gradient_neg
  simpa only [_root_.Flow.reverse_apply, neg_neg] using
    hφ.reverse.dist_le_of_mem_stableSet (by rwa [stableSet_reverse])
      (fun t ↦ by simpa only [_root_.Flow.reverse_apply] using (hf (-t)).neg) hfx.neg hc
      (fun w h₁ h₂ ↦ by simpa only [hneg, norm_neg] using hgrad w h₁ h₂) hzs
      (by simp only [Pi.neg_apply]; linarith) (neg_nonneg.2 ht)

/-- **An energy barrier confines connecting trajectories.** Let `γ` be a negative gradient
trajectory of `f` from `p` to `q`, along which `f` is differentiable, with `f` continuous at `p`
and `q`, and suppose that `‖∇ f‖ ≥ c` on the open annulus `s < dist w x < r`. If `p` lies within
distance `s` of `x` and the energy `f p - f q` of `γ` is less than `c * (r - s)`, then `γ` stays in
the closed ball of radius `r` about `x`: it starts in the ball of radius `s`, and leaving the ball
of radius `r` would cost more energy than it has. -/
theorem _root_.IsIntegralCurve.dist_le_of_sub_lt_mul {γ : ℝ → E}
    (hγ : IsIntegralCurve γ (fun _ w ↦ -∇ f w)) (hf : ∀ t, DifferentiableAt ℝ f (γ t))
    (hfp : ContinuousAt f p) (hfq : ContinuousAt f q) (hp : Tendsto γ atBot (𝓝 p))
    (hq : Tendsto γ atTop (𝓝 q)) {s r c : ℝ} (hc : 0 ≤ c)
    (hgrad : ∀ w, s < dist w x → dist w x < r → c ≤ ‖∇ f w‖) (hps : dist p x < s)
    (henergy : f p - f q < c * (r - s)) (t : ℝ) :
    dist (γ t) x ≤ r := by
  have hI := hγ.mem_Icc_comp_neg_gradient hf hfp hfq hp hq
  -- A time `a ≤ t` at which `γ` is within distance `s` of `x`, close to its start `p`.
  obtain ⟨a, has, hat⟩ := (((hp.dist tendsto_const_nhds).eventually (gt_mem_nhds hps)).and
    (eventually_le_atBot t)).exists
  exact hγ.dist_le_of_lt_add_mul hf (fun _ ↦ TauCeti.fderiv_apply_neg_gradient_nonpos _ _) hc
    (fun w h₁ h₂ ↦ TauCeti.mul_norm_neg_gradient_le_neg_fderiv (hgrad w h₁ h₂))
    (fun τ ↦ (hI τ).1) has.le (by linarith [(hI a).2]) hat

end Flow
