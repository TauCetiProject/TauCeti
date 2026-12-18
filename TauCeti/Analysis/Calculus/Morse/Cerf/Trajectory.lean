/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.OneDimensional
public import TauCeti.Analysis.Calculus.Morse.Prod
-- Private: used only inside proofs.
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.Morse.Stable
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.GradientFlow
import TauCeti.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.StrictTangent

/-!
# The trajectory joining the two critical points born at a birth

Let `g s : ℝ → ℝ` be a one-parameter family of functions of one variable, jointly `C³` near
`(t, x)`, where `x` is a critical point of `g t` with

`(g t)'(x) = 0`, `(g t)''(x) = 0`, `0 < (g t)'''(x)`.

This is the situation at a birth–death point after the splitting lemma: the reduced family of
`TauCeti.exists_normalized_splitting_chart_of_ker_eq_span_singleton` has these derivatives at
`(t, 0)`, up to the sign of the third derivative, which changes when the kernel vector is replaced
by its negative. Near `x`, the derivative `(g s)'` is strictly convex for `s` close to `t`, since
its second derivative `(g s)'''` is positive, and it is positive at the two ends of a fixed
interval `(x - r, x + r)`, since `(g t)'` vanishes to second order at `x` only. Therefore, for
every `s` close to `t` at which `(g s)'(x) < 0` (on one side of `t` when the family is
transverse, `∂ₛ (g s)'(x) ≠ 0`), the function `g s` has exactly two critical points `p < x < q`
in `(x - r, x + r)`: a nondegenerate local maximum `p`, with `(g s)''(p) < 0`, and a nondegenerate
local minimum `q`, with `0 < (g s)''(q)`, and `g s` decreases between them. They are the two
critical points born at the birth, as in Cerf's model `x³ / 3 - s x`, and they are joined by
exactly one unparametrized negative gradient trajectory of `g s`
(`TauCeti.exists_pos_eventually_setOf_deriv_eq_zero_eq_pair_and_isIntegralCurve`), by
`TauCeti.exists_isIntegralCurve_neg_gradient_of_deriv_neg`.

This is the local trajectory statement at a birth for an arbitrary family, not only for the
model `TauCeti.birthDeathPotential`, in which it is
`TauCeti.exists_eq_birthDeathOrbit_comp_add`.

**Transverse directions.** In the splitting chart of a birth–death point
(`TauCeti.exists_normalized_splitting_chart_of_ker_eq_span_singleton`) the family becomes
`(a, b) ↦ g s a + Q b`, where `g` is the reduced family of one variable and `Q` a nondegenerate
quadratic form in the transverse coordinates `b`; Cerf's normal form is the case
`g s a = a³ / 3 - s a`. For such separated sums, on the `L²` product of `ℝ` with a real Hilbert
space `F` and for any differentiable `Q`, the birth looks the same
(`TauCeti.exists_pos_eventually_setOf_fderiv_separatedSum_eq_zero_and_isIntegralCurve`): in the
slab `(x - r, x + r) × F` the critical points are the points `(p, b)` and `(q, b)` above the
critical points `b` of `Q`, and the negative gradient trajectories of the separated sum from
`(p, b)` to `(q, b)` are the time translates of `σ ↦ (γ σ, b)`. Their transverse component is
constant because a negative gradient trajectory of `Q` with the same limit at both ends is constant;
the first component of a trajectory of the separated sum is a trajectory of `g s` wherever it goes
(`IsIntegralCurve.fst_of_separatedSum`), so the uniqueness holds among all trajectories, not only
those in the slab. When `F` is finite-dimensional the two critical points above `b` have Morse
indices `ind_Q(b) + 1` and `ind_Q(b)`, as in Cerf's normal form; the same theorem states this for
the pair it joins, and `TauCeti.exists_pos_eventually_morseIndex_separatedSum_toLp` states it
without assuming `Q` differentiable away from `b`. These
statements use the product metric of the chart coordinates; the comparison with the trajectories
of another metric is not treated here.

**Normal form near the birth point only.** A normal-form chart describes a family only near the
birth point, while the trajectories of the whole family may a priori leave the chart and come
back. Let `f s` be differentiable functions on `ℝ × F` which, for `s` close to `t`, are the
separated sums `(a, y) ↦ g s a + Q y` on a fixed neighbourhood of `(x, b)`, where `b` is a
nondegenerate critical point of `Q`. Then the newborn pair `(p, b)`, `(q, b)` is still joined by
exactly one unparametrized negative gradient trajectory of `f s`
(`TauCeti.exists_pos_eventually_isIntegralCurve_of_eqOn_separatedSum`). Away from `(x, b)` the
gradient of the separated sum is bounded below on a fixed annulus around `(x, b)`, since `(g t)'`
vanishes only at `x` near `x` and `‖∇ Q y‖` grows linearly in `‖y - b‖`; crossing the annulus
therefore costs a fixed amount of energy. The energy `g s p - g s q` of a trajectory from `(p, b)`
to `(q, b)` tends to `0` with `s - t`, as `p` and `q` tend to `x`, so such a trajectory never
leaves the ball bounded by the annulus (`IsIntegralCurve.dist_le_of_sub_lt_mul`), on which `f s` is
the separated sum. The annulus, the lower bound of the gradient on it and the energy bound are
`TauCeti.exists_pos_eventually_le_norm_gradient_separatedSum_and_sub_lt_mul`; they do not depend on
`f s`, so the same barrier applies to a family on a manifold that is a separated sum in charts.

## Main results

* `TauCeti.exists_pos_eventually_setOf_deriv_eq_zero_eq_pair_and_isIntegralCurve`: the two critical
  points born at a birth in one variable and the trajectory joining them.
* `TauCeti.exists_pos_eventually_setOf_fderiv_separatedSum_eq_zero_and_isIntegralCurve`: the same
  with transverse directions: the critical points of `(a, b) ↦ g s a + Q b` near the birth and
  the trajectories joining the newborn pairs.
* `TauCeti.exists_pos_eventually_morseIndex_separatedSum_toLp`: their Morse indices, for `Q` only
  `C²` at `b`.
* `TauCeti.exists_pos_eventually_le_norm_gradient_separatedSum_and_sub_lt_mul`: the energy barrier
  around the newborn pair: an annulus about `(x, b)`, on which the gradient of the separated sum is
  bounded below, that the trajectories between the newborn pair cannot afford to cross.
* `TauCeti.exists_pos_eventually_isIntegralCurve_of_eqOn_separatedSum`: the newborn pair and the
  unique trajectory joining it, for a family that is a separated sum only near the birth point.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS **39** (1970), 5–173, Chapter III.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (births and deaths in generic one-parameter families).
-/

public section

open Filter Function Set
open scoped Topology Gradient

namespace TauCeti

/-! ### The pair born at a birth -/

section Birth

variable {g : ℝ → ℝ → ℝ} {t x : ℝ}

/-- Near `(t, x)`, where `(g t)'` vanishes to second order and `0 < (g t)'''`, there is `r > 0`
such that for `s` close to `t` the function `g s` is `C³` on `[x - r, x + r]` and its derivative is
strictly convex there. Moreover, for every `0 < ε ≤ r`, the derivative `(g s)'` is bounded below at
`x - ε` and at `x + ε` by a positive constant independent of `s`. -/
private theorem exists_pos_forall_exists_pos_eventually_strictConvexOn_deriv
    (hg : ContDiffAt ℝ 3 (uncurry g) (t, x)) (h1 : deriv (g t) x = 0)
    (h2 : deriv (deriv (g t)) x = 0) (h3 : 0 < deriv (deriv (deriv (g t))) x) :
    ∃ r > 0, ∀ ε ∈ Ioc 0 r, ∃ m > 0, ∀ᶠ s in 𝓝 t,
      (∀ y ∈ Icc (x - r) (x + r), ContDiffAt ℝ 3 (g s) y) ∧
      StrictConvexOn ℝ (Icc (x - r) (x + r)) (deriv (g s)) ∧
      m < deriv (g s) (x - ε) ∧ m < deriv (g s) (x + ε) := by
  -- A square around `(t, x)` on which the family is `C³`, with positive third derivative.
  have hD : ContinuousAt (uncurry fun s ↦ deriv (deriv (deriv (g s)))) (t, x) :=
    (((hg.contDiffAt_deriv_snd (m := 2) (by norm_num)).contDiffAt_deriv_snd (m := 1)
      (by norm_num)).contDiffAt_deriv_snd (m := 0) (by norm_num)).continuousAt
  obtain ⟨ρ, hρ, hbox⟩ := Metric.eventually_nhds_iff.1 ((hg.eventually (by simp)).and
    (hD.eventually (lt_mem_nhds h3)))
  have hρI : ∀ s, |s - t| < ρ → ∀ y ∈ Icc (x - ρ / 2) (x + ρ / 2), dist (s, y) (t, x) < ρ :=
    fun s hs y hy ↦ by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt (a := y - x)]
      exact ⟨hs, by linarith [hy.1], by linarith [hy.2]⟩
  -- On that square, `(g s)'` is strictly convex on `[x - r, x + r]`, since `0 < (g s)'''`.
  have hconv : ∀ s, |s - t| < ρ → StrictConvexOn ℝ (Icc (x - ρ / 2) (x + ρ / 2)) (deriv (g s)) :=
    fun s hs ↦ strictConvexOn_of_deriv2_pos' (convex_Icc _ _)
      (fun y hy ↦ (((hbox (hρI s hs y hy)).1.uncurry_left.derivWithin (m := 2)
        (by norm_num)).continuousAt).continuousWithinAt) fun y hy ↦ (hbox (hρI s hs y hy)).2
  -- `(g t)'` is positive away from `x`, so `(g s)'` is bounded below at `x ± ε` for `s` close to
  -- `t`.
  have hxI : x ∈ Icc (x - ρ / 2) (x + ρ / 2) := ⟨by linarith, by linarith⟩
  have ht : |t - t| < ρ := by simpa using hρ
  have hend : ∀ y ∈ Icc (x - ρ / 2) (x + ρ / 2), y ≠ x →
      ∃ m > 0, ∀ᶠ s in 𝓝 t, m < deriv (g s) y := by
    intro y hy hyx
    have hC : ContDiffAt ℝ 3 (g t) x := (hbox (hρI t ht x hxI)).1.uncurry_left
    have hd : HasDerivAt (deriv (g t)) 0 x :=
      h2 ▸ ((hC.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
    have hcont : ContinuousAt (fun s ↦ uncurry (fun s ↦ deriv (g s)) (s, y)) t :=
      ((hbox (hρI t ht y hy)).1.contDiffAt_deriv_snd (m := 0) (by norm_num)).continuousAt.comp
        (f := fun s ↦ (s, y)) (by fun_prop)
    have h := (hconv t ht).mul_sub_lt_sub_of_hasDerivWithinAt hxI hy hyx.symm hd.hasDerivWithinAt
    rw [zero_mul, h1, sub_zero] at h
    exact ⟨_, half_pos h, hcont.eventually (lt_mem_nhds (half_lt_self h))⟩
  have hts : ∀ᶠ s in 𝓝 t, |s - t| < ρ := by
    filter_upwards [Metric.ball_mem_nhds t hρ] with s hs
    rwa [Metric.mem_ball, Real.dist_eq] at hs
  refine ⟨ρ / 2, half_pos hρ, fun ε hε ↦ ?_⟩
  obtain ⟨m₁, hm₁, hl⟩ := hend (x - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩
    (by linarith [hε.1])
  obtain ⟨m₂, hm₂, hu⟩ := hend (x + ε) ⟨by linarith [hε.1], by linarith [hε.2]⟩
    (by linarith [hε.1])
  refine ⟨min m₁ m₂, lt_min hm₁ hm₂, ?_⟩
  filter_upwards [hts, hl, hu] with s hs hl hu
  exact ⟨fun y hy ↦ (hbox (hρI s hs y hy)).1.uncurry_left, hconv s hs,
    (min_le_left _ _).trans_lt hl, (min_le_right _ _).trans_lt hu⟩

/-- Near `(t, x)`, where `(g t)'` vanishes to second order and `0 < (g t)'''`, there is `r > 0`
such that for `s` close to `t` the function `g s` is `C³` on `[x - r, x + r]`, its derivative is
strictly convex there and positive at both ends. -/
private theorem exists_pos_eventually_strictConvexOn_deriv
    (hg : ContDiffAt ℝ 3 (uncurry g) (t, x)) (h1 : deriv (g t) x = 0)
    (h2 : deriv (deriv (g t)) x = 0) (h3 : 0 < deriv (deriv (deriv (g t))) x) :
    ∃ r > 0, ∀ᶠ s in 𝓝 t, (∀ y ∈ Icc (x - r) (x + r), ContDiffAt ℝ 3 (g s) y) ∧
      StrictConvexOn ℝ (Icc (x - r) (x + r)) (deriv (g s)) ∧
      0 < deriv (g s) (x - r) ∧ 0 < deriv (g s) (x + r) := by
  obtain ⟨r, hr, hev⟩ := exists_pos_forall_exists_pos_eventually_strictConvexOn_deriv hg h1 h2 h3
  obtain ⟨m, hm, hev⟩ := hev r ⟨hr, le_rfl⟩
  exact ⟨r, hr, hev.mono fun s ⟨hC, hconv, hl, hu⟩ ↦ ⟨hC, hconv, hm.trans hl, hm.trans hu⟩⟩

/-- The conclusion of
`TauCeti.exists_pos_eventually_setOf_deriv_eq_zero_eq_pair_and_isIntegralCurve` for one function
`φ` of the family, on an interval `[x - r, x + r]` on which `φ` is `C³`, with a
strictly convex derivative, positive at both ends and negative at `x`. -/
private theorem exists_setOf_deriv_eq_zero_eq_pair_and_isIntegralCurve {φ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hC : ∀ y ∈ Icc (x - r) (x + r), ContDiffAt ℝ 3 φ y)
    (hconv : StrictConvexOn ℝ (Icc (x - r) (x + r)) (deriv φ)) (hl : 0 < deriv φ (x - r))
    (hu : 0 < deriv φ (x + r)) (hneg : deriv φ x < 0) :
    ∃ p q : ℝ, p ∈ Ioo (x - r) x ∧ q ∈ Ioo x (x + r) ∧
      {y ∈ Ioo (x - r) (x + r) | deriv φ y = 0} = {p, q} ∧
      deriv (deriv φ) p < 0 ∧ 0 < deriv (deriv φ) q ∧
      (∀ y ∈ Ioo p q, deriv φ y < 0) ∧
      ∃ γ : ℝ → ℝ, IsIntegralCurve γ (fun _ y ↦ -∇ φ y) ∧ (∀ σ, γ σ ∈ Ioo p q) ∧
        Tendsto γ atBot (𝓝 p) ∧ Tendsto γ atTop (𝓝 q) ∧
        ∀ δ : ℝ → ℝ, IsIntegralCurve δ (fun _ y ↦ -∇ φ y) → Tendsto δ atBot (𝓝 p) →
          Tendsto δ atTop (𝓝 q) → ∃ τ, δ = fun σ ↦ γ (σ + τ) := by
  -- The two zeros of the strictly convex function `φ'`, and the trajectory joining them.
  obtain ⟨p, hp, q, hq, hset, hp0, hq0, hbetween, hdp, hdq⟩ := hconv.exists_setOf_eq_zero_eq_pair
    (fun y hy ↦ ((hC y hy).derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num))
    hl hu ⟨by linarith, by linarith⟩ hneg
  obtain ⟨γ, hγ, -, hmem, hbot, htop, huniq⟩ := exists_isIntegralCurve_neg_gradient_of_deriv_neg
    (hp.2.trans hq.1) (fun y hy ↦ (hC y ⟨by linarith [hy.1, hp.1], by linarith [hy.2, hq.2]⟩).of_le
      (by norm_num)) hp0 hq0 hbetween
  exact ⟨p, q, hp, hq, hset, hdp, hdq, hbetween, γ, hγ, hmem, hbot, htop, huniq⟩

/-- **The two critical points born at a birth, and the trajectory joining them.** Let `g s` be a
family of functions of one variable, jointly `C³` at `(t, x)`, where `(g t)'(x) = 0`,
`(g t)''(x) = 0` and `0 < (g t)'''(x)`. Then there is `r > 0` such that, for every `s` close to `t`
with `(g s)'(x) < 0`:

* the critical points of `g s` in `(x - r, x + r)` are exactly two points `p < x < q`, with
  `(g s)''(p) < 0 < (g s)''(q)`, and `(g s)' < 0` on `(p, q)`;
* there is a negative gradient trajectory `γ` of `g s` with values in `(p, q)`, tending to `p` at
  `-∞` and to `q` at `+∞`, and every negative gradient trajectory of `g s` tending to `p` at `-∞`
  and to `q` at `+∞` is a time translate of `γ`. -/
theorem exists_pos_eventually_setOf_deriv_eq_zero_eq_pair_and_isIntegralCurve
    (hg : ContDiffAt ℝ 3 (uncurry g) (t, x)) (h1 : deriv (g t) x = 0)
    (h2 : deriv (deriv (g t)) x = 0) (h3 : 0 < deriv (deriv (deriv (g t))) x) :
    ∃ r > 0, ∀ᶠ s in 𝓝 t, deriv (g s) x < 0 → ∃ p q : ℝ,
      p ∈ Ioo (x - r) x ∧ q ∈ Ioo x (x + r) ∧
      {y ∈ Ioo (x - r) (x + r) | deriv (g s) y = 0} = {p, q} ∧
      deriv (deriv (g s)) p < 0 ∧ 0 < deriv (deriv (g s)) q ∧
      (∀ y ∈ Ioo p q, deriv (g s) y < 0) ∧
      ∃ γ : ℝ → ℝ, IsIntegralCurve γ (fun _ y ↦ -∇ (g s) y) ∧ (∀ σ, γ σ ∈ Ioo p q) ∧
        Tendsto γ atBot (𝓝 p) ∧ Tendsto γ atTop (𝓝 q) ∧
        ∀ δ : ℝ → ℝ, IsIntegralCurve δ (fun _ y ↦ -∇ (g s) y) → Tendsto δ atBot (𝓝 p) →
          Tendsto δ atTop (𝓝 q) → ∃ τ, δ = fun σ ↦ γ (σ + τ) := by
  obtain ⟨r, hr, hev⟩ := exists_pos_eventually_strictConvexOn_deriv hg h1 h2 h3
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev] with s ⟨hC, hconv, hl, hu⟩ hneg
  exact exists_setOf_deriv_eq_zero_eq_pair_and_isIntegralCurve hr hC hconv hl hu hneg

end Birth

/-! ### The birth with transverse directions -/

section Transverse

variable {g : ℝ → ℝ → ℝ} {t x : ℝ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Q : F → ℝ}

/-- **The birth in the presence of transverse directions.** Let `g s` be a family of functions of
one variable as in `TauCeti.exists_pos_eventually_setOf_deriv_eq_zero_eq_pair_and_isIntegralCurve`,
jointly `C³` at `(t, x)` with `(g t)'(x) = 0`, `(g t)''(x) = 0` and `0 < (g t)'''(x)`, and let `Q`
be a differentiable function on a real Hilbert space `F`. Consider the separated sums
`(a, b) ↦ g s a + Q b` on `ℝ × F`, with the `L²` product metric. There is `r > 0` such that, for
every `s` close to `t` with `(g s)'(x) < 0`, there are `p < x < q` in `(x - r, x + r)` with:

* the critical points of the separated sum in the slab `(x - r, x + r) × F` are the points `(p, b)`
  and `(q, b)` with `b` a critical point of `Q`, where `(g s)''(p) < 0 < (g s)''(q)`; they are
  nondegenerate when `b` is, and when `F` is finite-dimensional and `Q` is `C²` at `b` their
  Morse indices are `ind_Q(b) + 1` and `ind_Q(b)`;
* there is a negative gradient trajectory `γ` of `g s` with values in `(p, q)`, from `p` to `q`,
  such that for every critical point `b` of `Q` the curve `σ ↦ (γ σ, b)` is a negative gradient
  trajectory of the separated sum, and every negative gradient trajectory of the separated sum
  from `(p, b)` to `(q, b)` is one of its time translates.

The uniqueness is global: it concerns all trajectories of the separated sum in `ℝ × F`, not only
those in the slab. Since one statement gives the critical points, their Morse indices and the
trajectories joining them, all three concern the same newborn pair. -/
theorem exists_pos_eventually_setOf_fderiv_separatedSum_eq_zero_and_isIntegralCurve
    [CompleteSpace F] (hg : ContDiffAt ℝ 3 (uncurry g) (t, x)) (h1 : deriv (g t) x = 0)
    (h2 : deriv (deriv (g t)) x = 0) (h3 : 0 < deriv (deriv (deriv (g t))) x)
    (hQ : Differentiable ℝ Q) :
    ∃ r > 0, ∀ᶠ s in 𝓝 t, deriv (g s) x < 0 → ∃ p q : ℝ,
      p ∈ Ioo (x - r) x ∧ q ∈ Ioo x (x + r) ∧
      {z : WithLp 2 (ℝ × F) | z.fst ∈ Ioo (x - r) (x + r) ∧
          fderiv ℝ (separatedSum (g s) Q) z = 0} =
        {z | (z.fst = p ∨ z.fst = q) ∧ fderiv ℝ Q z.snd = 0} ∧
      deriv (deriv (g s)) p < 0 ∧ 0 < deriv (deriv (g s)) q ∧
      (∀ b, IsNondegenerateCriticalPoint Q b →
        IsNondegenerateCriticalPoint (separatedSum (g s) Q) (WithLp.toLp 2 (p, b)) ∧
          IsNondegenerateCriticalPoint (separatedSum (g s) Q) (WithLp.toLp 2 (q, b))) ∧
      (∀ [FiniteDimensional ℝ F] (b : F), ContDiffAt ℝ 2 Q b →
        morseIndex (separatedSum (g s) Q) (WithLp.toLp 2 (p, b)) = morseIndex Q b + 1 ∧
          morseIndex (separatedSum (g s) Q) (WithLp.toLp 2 (q, b)) = morseIndex Q b) ∧
      ∃ γ : ℝ → ℝ, IsIntegralCurve γ (fun _ a ↦ -∇ (g s) a) ∧ (∀ σ, γ σ ∈ Ioo p q) ∧
        Tendsto γ atBot (𝓝 p) ∧ Tendsto γ atTop (𝓝 q) ∧
        ∀ b, fderiv ℝ Q b = 0 →
          IsIntegralCurve (fun σ ↦ WithLp.toLp 2 (γ σ, b))
            (fun _ w ↦ -∇ (separatedSum (g s) Q) w) ∧
          ∀ z : ℝ → WithLp 2 (ℝ × F),
            IsIntegralCurve z (fun _ w ↦ -∇ (separatedSum (g s) Q) w) →
            Tendsto z atBot (𝓝 (WithLp.toLp 2 (p, b))) →
            Tendsto z atTop (𝓝 (WithLp.toLp 2 (q, b))) →
            ∃ τ, z = fun σ ↦ WithLp.toLp 2 (γ (σ + τ), b) := by
  obtain ⟨r, hr, hev⟩ := exists_pos_eventually_strictConvexOn_deriv hg h1 h2 h3
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev] with s ⟨hC, hconv, hl, hu⟩ hneg
  obtain ⟨p, q, hp, hq, hset, hdp, hdq, -, γ, hγ, hmem, hbot, htop, huniq⟩ :=
    exists_setOf_deriv_eq_zero_eq_pair_and_isIntegralCurve hr hC hconv hl hu hneg
  have hdiff (a : ℝ) (ha : a ∈ Ioo (x - r) (x + r)) : DifferentiableAt ℝ (g s) a :=
    (hC a (Ioo_subset_Icc_self ha)).differentiableAt (by norm_num)
  have hpq : p ∈ Ioo (x - r) (x + r) ∧ deriv (g s) p = 0 ∧ q ∈ Ioo (x - r) (x + r) ∧
      deriv (g s) q = 0 := by
    have hp' : p ∈ {y ∈ Ioo (x - r) (x + r) | deriv (g s) y = 0} := hset ▸ Or.inl rfl
    have hq' : q ∈ {y ∈ Ioo (x - r) (x + r) | deriv (g s) y = 0} := hset ▸ Or.inr rfl
    exact ⟨hp'.1, hp'.2, hq'.1, hq'.2⟩
  obtain ⟨hpI, hp0, hqI, hq0⟩ := hpq
  -- The two critical points of `g s` are nondegenerate.
  have hnd (a : ℝ) (ha : a ∈ Ioo (x - r) (x + r)) (h0 : deriv (g s) a = 0)
      (hd2 : deriv (deriv (g s)) a ≠ 0) : IsNondegenerateCriticalPoint (g s) a :=
    (isNondegenerateCriticalPoint_real_iff ((hC a (Ioo_subset_Icc_self ha)).of_le
      (by norm_num))).2 ⟨h0, by rwa [iteratedDeriv_succ, iteratedDeriv_one]⟩
  -- Along `γ` the function `g s` is differentiable, since `γ` stays in `(p, q)`.
  have hγd (σ : ℝ) : DifferentiableAt ℝ (g s) (γ σ) :=
    hdiff _ ⟨hpI.1.trans (hmem σ).1, (hmem σ).2.trans hqI.2⟩
  have hC2 (a : ℝ) (ha : a ∈ Ioo (x - r) (x + r)) : ContDiffAt ℝ 2 (g s) a :=
    (hC a (Ioo_subset_Icc_self ha)).of_le (by norm_num)
  refine ⟨p, q, hp, hq, ?_, hdp, hdq, fun b hb ↦ ⟨(hnd p hpI hp0 hdp.ne).separatedSum hb,
    (hnd q hqI hq0 hdq.ne').separatedSum hb⟩,
    fun b hb ↦ ⟨morseIndex_separatedSum_toLp_of_neg (hC2 p hpI) hdp hb,
      morseIndex_separatedSum_toLp_of_pos (hC2 q hqI) hdq hb⟩,
    γ, hγ, hmem, hbot, htop, fun b hb ↦ ⟨?_, ?_⟩⟩
  · -- The critical points of the separated sum in the slab.
    ext z
    constructor
    · rintro ⟨hz, hz0⟩
      rw [fderiv_separatedSum_eq_zero_iff (hdiff _ hz) (hQ _),
        fderiv_eq_zero_iff_deriv_eq_zero] at hz0
      have hz' : z.fst ∈ ({p, q} : Set ℝ) := hset ▸ ⟨hz, hz0.1⟩
      exact ⟨hz', hz0.2⟩
    · rintro ⟨hz | hz, hz0⟩
      · exact ⟨hz ▸ hpI, (fderiv_separatedSum_eq_zero_iff (hdiff _ (hz ▸ hpI)) (hQ _)).2
          ⟨fderiv_eq_zero_iff_deriv_eq_zero.2 (hz ▸ hp0), hz0⟩⟩
      · exact ⟨hz ▸ hqI, (fderiv_separatedSum_eq_zero_iff (hdiff _ (hz ▸ hqI)) (hQ _)).2
          ⟨fderiv_eq_zero_iff_deriv_eq_zero.2 (hz ▸ hq0), hz0⟩⟩
  · -- The trajectory `σ ↦ (γ σ, b)`.
    exact hγ.separatedSum (isIntegralCurve_const_neg_gradient_iff.2 (gradient_eq_zero_iff.2 hb))
      hγd fun _ ↦ hQ _
  · -- Every trajectory from `(p, b)` to `(q, b)` is a translate of it.
    exact fun z hz ↦ hz.exists_eq_toLp_comp_add_of_separatedSum hQ hγd huniq

/-- **The Morse indices of the two critical points born at a birth, with transverse directions.**
In the situation of
`TauCeti.exists_pos_eventually_setOf_fderiv_separatedSum_eq_zero_and_isIntegralCurve`, on a
finite-dimensional space `F`: there is `r > 0` such that, for every `s` close to `t` with
`(g s)'(x) < 0`, the two critical points `p < x < q` of `g s` in `(x - r, x + r)` give, above every
point `b` at which `Q` is `C²`, points `(p, b)` and `(q, b)` of Morse indices `ind_Q(b) + 1` and
`ind_Q(b)` for the separated sum `(a, b) ↦ g s a + Q b`. Unlike that theorem, which also gives
these indices for the pair it joins by trajectories, this one does not assume `Q` differentiable
everywhere. -/
theorem exists_pos_eventually_morseIndex_separatedSum_toLp [FiniteDimensional ℝ F]
    (hg : ContDiffAt ℝ 3 (uncurry g) (t, x)) (h1 : deriv (g t) x = 0)
    (h2 : deriv (deriv (g t)) x = 0) (h3 : 0 < deriv (deriv (deriv (g t))) x) :
    ∃ r > 0, ∀ᶠ s in 𝓝 t, deriv (g s) x < 0 → ∃ p q : ℝ,
      p ∈ Ioo (x - r) x ∧ q ∈ Ioo x (x + r) ∧
      {a ∈ Ioo (x - r) (x + r) | deriv (g s) a = 0} = {p, q} ∧
      ∀ b, ContDiffAt ℝ 2 Q b →
        morseIndex (separatedSum (g s) Q) (WithLp.toLp 2 (p, b)) = morseIndex Q b + 1 ∧
          morseIndex (separatedSum (g s) Q) (WithLp.toLp 2 (q, b)) = morseIndex Q b := by
  obtain ⟨r, hr, hev⟩ := exists_pos_eventually_strictConvexOn_deriv hg h1 h2 h3
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev] with s ⟨hC, hconv, hl, hu⟩ hneg
  obtain ⟨p, q, hp, hq, hset, hdp, hdq, -⟩ :=
    exists_setOf_deriv_eq_zero_eq_pair_and_isIntegralCurve hr hC hconv hl hu hneg
  have hC2 (a : ℝ) (ha : a ∈ Ioo (x - r) (x + r)) : ContDiffAt ℝ 2 (g s) a :=
    (hC a (Ioo_subset_Icc_self ha)).of_le (by norm_num)
  have hpI : p ∈ Ioo (x - r) (x + r) := ⟨hp.1, by linarith [hp.2, hq.1, hq.2]⟩
  have hqI : q ∈ Ioo (x - r) (x + r) := ⟨by linarith [hp.1, hp.2, hq.1], hq.2⟩
  exact ⟨p, q, hp, hq, hset, fun b hb ↦ ⟨morseIndex_separatedSum_toLp_of_neg (hC2 p hpI) hdp hb,
    morseIndex_separatedSum_toLp_of_pos (hC2 q hqI) hdq hb⟩⟩

end Transverse

/-! ### Families in Cerf's normal form near the birth point -/

section Local

variable {g : ℝ → ℝ → ℝ} {t x : ℝ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] {Q : F → ℝ}

/-- **The gradient of a separated sum on an annulus.** Let `φ` be differentiable on
`[x - r, x + r]` with `φ'` convex there, below `m` at `x` and above `m` at `x ± s / 2`, and let
`c ‖y - b‖ ≤ ‖∇ Q y‖` within distance `r` of `b`, with `c ≥ 0`. On the annulus
`s < dist w (x, b) < r` the gradient of `(a, y) ↦ φ a + Q y` has norm at least
`min m (c * (s / 2))`: either the first coordinate of `w` is at distance at least `s / 2` from
`x`, where `φ' > m`, or its second coordinate is at distance at least `s / 2` from `b`. -/
private theorem min_le_norm_gradient_separatedSum {φ : ℝ → ℝ} {b : F} {r s m c : ℝ}
    (hφ : ∀ a ∈ Icc (x - r) (x + r), DifferentiableAt ℝ φ a)
    (hconv : ConvexOn ℝ (Icc (x - r) (x + r)) (deriv φ)) (hs : 0 < s) (hx : deriv φ x < m)
    (hl : m < deriv φ (x - s / 2)) (hu : m < deriv φ (x + s / 2)) (hQ : Differentiable ℝ Q)
    (hc : 0 ≤ c) (hQb : ∀ y, dist y b < r → c * ‖y - b‖ ≤ ‖∇ Q y‖) {w : WithLp 2 (ℝ × F)}
    (hw₁ : s < dist w (WithLp.toLp 2 (x, b))) (hw₂ : dist w (WithLp.toLp 2 (x, b)) < r) :
    min m (c * (s / 2)) ≤ ‖∇ (separatedSum φ Q) w‖ := by
  have hfst : dist w.fst x ≤ dist w (WithLp.toLp 2 (x, b)) := by
    simpa using WithLp.dist_fst_le w (WithLp.toLp 2 (x, b))
  have hsnd : dist w.snd b ≤ dist w (WithLp.toLp 2 (x, b)) := by
    simpa using WithLp.dist_snd_le w (WithLp.toLp 2 (x, b))
  have hw : w.fst ∈ Icc (x - r) (x + r) := by
    have := hfst.trans hw₂.le
    rw [Real.dist_eq, abs_le] at this
    exact ⟨by linarith, by linarith⟩
  rw [gradient_separatedSum (hφ _ hw) (hQ _)]
  by_cases hcase : s / 2 ≤ dist w.fst x
  · -- Far from `x` in the first coordinate, `φ'` is above `m`.
    have hlt := hconv.lt_of_le_abs_sub ⟨by linarith, by linarith⟩ hw (by positivity) hx hl hu
      (by rwa [← Real.dist_eq])
    calc min m (c * (s / 2)) ≤ m := min_le_left _ _
      _ ≤ ‖∇ φ w.fst‖ := by
        rw [gradient_eq_deriv', Real.norm_eq_abs]
        exact hlt.le.trans (le_abs_self _)
      _ ≤ _ := by simpa using WithLp.norm_fst_le (x := WithLp.toLp 2 (∇ φ w.fst, ∇ Q w.snd))
  · -- Close to `x` in the first coordinate, the second coordinate is far from `b`.
    rw [not_le] at hcase
    have hsum : dist w (WithLp.toLp 2 (x, b)) ≤ dist w.fst x + dist w.snd b := by
      simpa [dist_eq_norm] using
        WithLp.prod_norm_le_norm_fst_add_norm_snd (w - WithLp.toLp 2 (x, b))
    have hfar : s / 2 ≤ ‖w.snd - b‖ := by
      rw [← dist_eq_norm]
      linarith
    calc min m (c * (s / 2)) ≤ c * (s / 2) := min_le_right _ _
      _ ≤ c * ‖w.snd - b‖ := by
        gcongr
      _ ≤ ‖∇ Q w.snd‖ := hQb _ (by linarith)
      _ ≤ _ := by simpa using WithLp.norm_snd_le (x := WithLp.toLp 2 (∇ φ w.fst, ∇ Q w.snd))

/-- **Trajectories of a function equal to a separated sum on a ball.** Let `f'` be a
differentiable function on the `L²` product `ℝ × F` equal to the separated sum
`(a, y) ↦ φ a + Q y` on the ball of radius `R` about `(x, b)`, let the gradient of the separated
sum have norm at least `κ` on the annulus `s < dist w (x, b) < r`, with `s < r < R`, and let `p`
and `q` be within distance `s` and `R` of `x`, with `φ p - φ q < κ * (r - s)`. If every negative
gradient trajectory of `φ` from `p` to `q` is a time translate of `γ`, then every negative gradient
trajectory of `f'` from `(p, b)` to `(q, b)` is a time translate of `σ ↦ (γ σ, b)`: its energy is
too small for it to cross the annulus, so it stays in the ball, where it is a trajectory of the
separated sum. -/
private theorem exists_eq_toLp_comp_add_of_eqOn_separatedSum {φ : ℝ → ℝ}
    {f' : WithLp 2 (ℝ × F) → ℝ} {b : F} {p q s r R κ : ℝ} {γ : ℝ → ℝ}
    (hf' : Differentiable ℝ f') (hQ : Differentiable ℝ Q) (hsr : s < r) (hrR : r < R)
    (heq : EqOn f' (separatedSum φ Q) (Metric.ball (WithLp.toLp 2 (x, b)) R)) (hκ : 0 ≤ κ)
    (hgrad : ∀ w, s < dist w (WithLp.toLp 2 (x, b)) → dist w (WithLp.toLp 2 (x, b)) < r →
      κ ≤ ‖∇ (separatedSum φ Q) w‖)
    (hps : dist p x < s) (hqR : dist q x < R) (henergy : φ p - φ q < κ * (r - s))
    (hγ : ∀ σ, DifferentiableAt ℝ φ (γ σ))
    (huniq : ∀ δ : ℝ → ℝ, IsIntegralCurve δ (fun _ a ↦ -∇ φ a) → Tendsto δ atBot (𝓝 p) →
      Tendsto δ atTop (𝓝 q) → ∃ τ, δ = fun σ ↦ γ (σ + τ))
    {z : ℝ → WithLp 2 (ℝ × F)} (hz : IsIntegralCurve z fun _ w ↦ -∇ f' w)
    (hzp : Tendsto z atBot (𝓝 (WithLp.toLp 2 (p, b))))
    (hzq : Tendsto z atTop (𝓝 (WithLp.toLp 2 (q, b)))) :
    ∃ τ, z = fun σ ↦ WithLp.toLp 2 (γ (σ + τ), b) := by
  have hball (w : WithLp 2 (ℝ × F)) (hw : dist w (WithLp.toLp 2 (x, b)) < R) :
      ∇ f' w = ∇ (separatedSum φ Q) w :=
    (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) heq).gradient_eq
  have hdist (a : ℝ) : dist (WithLp.toLp 2 (a, b)) (WithLp.toLp 2 (x, b)) = dist a x :=
    (WithLp.isometry_toLp_prodMk_right 2 b).dist_eq a x
  have hpb : WithLp.toLp 2 (p, b) ∈ Metric.ball (WithLp.toLp 2 (x, b)) R := by
    rw [Metric.mem_ball, hdist]
    linarith
  have hqb : WithLp.toLp 2 (q, b) ∈ Metric.ball (WithLp.toLp 2 (x, b)) R := by
    rwa [Metric.mem_ball, hdist]
  -- The trajectory stays in the ball of radius `r`, where `f'` is the separated sum.
  have hconf := hz.dist_le_of_sub_lt_mul (s := s) (r := r) (fun _ ↦ hf' _) (hf' _).continuousAt
    (hf' _).continuousAt hzp hzq hκ
    (fun w h₁ h₂ ↦ by rw [hball w (by linarith)]; exact hgrad w h₁ h₂)
    (by rwa [hdist])
    (by simpa [heq hpb, heq hqb] using henergy)
  have hzG : IsIntegralCurve z (fun _ w ↦ -∇ (separatedSum φ Q) w) := fun τ ↦
    (hz τ).congr_deriv (congrArg Neg.neg (hball _ (by linarith [hconf τ])))
  exact hzG.exists_eq_toLp_comp_add_of_separatedSum hQ hγ huniq hzp hzq

/-- **The energy barrier around the pair born at a birth.** Let `g s` be a family of functions of
one variable, jointly `C³` at `(t, x)` with `(g t)'(x) = 0`, `(g t)''(x) = 0` and
`0 < (g t)'''(x)`, and let `Q` be a differentiable function on a real Hilbert space `F` with a
nondegenerate critical point `b`. For every `R > 0` there are radii `ε < s < r < R` and a rate
`κ ≥ 0` such that, for every `s'` close to `t` with `(g s')'(x) < 0`:

* the gradient of the separated sum `(a, y) ↦ g s' a + Q y` has norm at least `κ` on the annulus
  `s < dist w (x, b) < r` of the `L²` product `ℝ × F`;
* the critical points of `g s'` in `(x - ε, x + ε)` are two nondegenerate critical points
  `p < x < q`, whose energy difference `g s' p - g s' q` is less than `κ * (r - s)`, the cost of
  crossing the annulus;
* there is a negative gradient trajectory `γ` of `g s'` with values in `(p, q)`, from `p` to `q`,
  and every negative gradient trajectory of `g s'` from `p` to `q` is a time translate of `γ`;
* `g s'` is differentiable within distance `r` of `x`.

So a negative gradient trajectory from `(p, b)` to `(q, b)` of any function equal to the separated
sum on the ball of radius `R` about `(x, b)` cannot cross the annulus, and never leaves the region
where the function is the separated sum. -/
theorem exists_pos_eventually_le_norm_gradient_separatedSum_and_sub_lt_mul
    (hg : ContDiffAt ℝ 3 (uncurry g) (t, x)) (h1 : deriv (g t) x = 0)
    (h2 : deriv (deriv (g t)) x = 0) (h3 : 0 < deriv (deriv (deriv (g t))) x)
    (hQ : Differentiable ℝ Q) {b : F} (hb : IsNondegenerateCriticalPoint Q b) {R : ℝ}
    (hR : 0 < R) :
    ∃ ε > 0, ∃ s r κ : ℝ, ε < s ∧ s < r ∧ r < R ∧ 0 ≤ κ ∧ ∀ᶠ s' in 𝓝 t, deriv (g s') x < 0 →
      (∀ a, dist a x ≤ r → DifferentiableAt ℝ (g s') a) ∧
      (∀ w, s < dist w (WithLp.toLp 2 (x, b)) → dist w (WithLp.toLp 2 (x, b)) < r →
        κ ≤ ‖∇ (separatedSum (g s') Q) w‖) ∧
      ∃ p q : ℝ, p ∈ Ioo (x - ε) x ∧ q ∈ Ioo x (x + ε) ∧
        {a ∈ Ioo (x - ε) (x + ε) | deriv (g s') a = 0} = {p, q} ∧
        IsNondegenerateCriticalPoint (g s') p ∧ IsNondegenerateCriticalPoint (g s') q ∧
        g s' p - g s' q < κ * (r - s) ∧
        ∃ γ : ℝ → ℝ, IsIntegralCurve γ (fun _ a ↦ -∇ (g s') a) ∧ (∀ σ, γ σ ∈ Ioo p q) ∧
          Tendsto γ atBot (𝓝 p) ∧ Tendsto γ atTop (𝓝 q) ∧
          ∀ δ : ℝ → ℝ, IsIntegralCurve δ (fun _ a ↦ -∇ (g s') a) → Tendsto δ atBot (𝓝 p) →
            Tendsto δ atTop (𝓝 q) → ∃ τ, δ = fun σ ↦ γ (σ + τ) := by
  obtain ⟨r₀, hr₀, hev⟩ := exists_pos_forall_exists_pos_eventually_strictConvexOn_deriv hg h1 h2 h3
  obtain ⟨c, hc, hQev⟩ := hb.exists_mul_norm_sub_le_norm_gradient
  obtain ⟨RQ, hRQ, hRQb⟩ := Metric.eventually_nhds_iff.1 hQev
  -- The annulus `r₁ / 2 < dist w (x, b) < r₁` lies in the ball of radius `R`, over the interval on
  -- which `(g s)'` is convex, and in the ball on which `‖∇ Q‖` grows linearly.
  obtain ⟨r₁, hr₁, hr₁r₀, hr₁R, hr₁Q⟩ : ∃ r₁ > 0, r₁ ≤ r₀ ∧ r₁ < R ∧ r₁ ≤ RQ :=
    ⟨min (min r₀ RQ) (R / 2), lt_min (lt_min hr₀ hRQ) (half_pos hR),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_right _ _).trans_lt (half_lt_self hR),
      (min_le_left _ _).trans (min_le_right _ _)⟩
  obtain ⟨m, hm, hevm⟩ := hev (r₁ / 2 / 2) ⟨by positivity, by linarith⟩
  have hη : 0 < min m (c * (r₁ / 2 / 2)) * (r₁ - r₁ / 2) :=
    mul_pos (lt_min hm (by positivity)) (by linarith)
  -- Near `(t, x)` the values of the family vary by less than half the cost of the crossing.
  obtain ⟨P, hP, ε', hε', hPε⟩ := Metric.eventually_prod_nhds_iff.1 <| show
      ∀ᶠ z in 𝓝 t ×ˢ 𝓝 x, dist (uncurry g z) (g t x) <
        min m (c * (r₁ / 2 / 2)) * (r₁ - r₁ / 2) / 2 by
    rw [← nhds_prod_eq]
    exact hg.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hη))
  obtain ⟨ε, hε, hεε', hεr₁⟩ : ∃ ε > 0, ε ≤ ε' ∧ ε ≤ r₁ / 2 / 2 :=
    ⟨min ε' (r₁ / 2 / 2), lt_min hε' (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨m₀, hm₀, hev₀⟩ := hev ε ⟨hε, by linarith⟩
  refine ⟨ε, hε, r₁ / 2, r₁, min m (c * (r₁ / 2 / 2)), by linarith, by linarith, hr₁R,
    le_min hm.le (by positivity), ?_⟩
  filter_upwards [hevm, hev₀, hP] with s ⟨hC, hconv, hml, hmu⟩ ⟨_, _, hl, hu⟩ hPs hneg
  have hsub : Icc (x - ε) (x + ε) ⊆ Icc (x - r₀) (x + r₀) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hsub₁ : Icc (x - r₁) (x + r₁) ⊆ Icc (x - r₀) (x + r₀) :=
    Icc_subset_Icc (by linarith) (by linarith)
  -- The newborn pair of `g s` and the trajectory joining them, in `(x - ε, x + ε)`.
  obtain ⟨p, q, hp, hq, hset, hdp, hdq, -, γ, hγ, hmem, hbot, htop, huniq⟩ :=
    exists_setOf_deriv_eq_zero_eq_pair_and_isIntegralCurve hε (fun y hy ↦ hC y (hsub hy))
      (hconv.subset hsub (convex_Icc _ _)) (hm₀.trans hl) (hm₀.trans hu) hneg
  have hdist {a : ℝ} (ha : a ∈ Ioo (x - ε) (x + ε)) : dist a x < ε := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hnd {a : ℝ} (ha : a ∈ ({p, q} : Set ℝ)) (hd2 : deriv (deriv (g s)) a ≠ 0) :
      IsNondegenerateCriticalPoint (g s) a := by
    have ha' : a ∈ {y ∈ Ioo (x - ε) (x + ε) | deriv (g s) y = 0} := hset ▸ ha
    exact (isNondegenerateCriticalPoint_real_iff ((hC a (hsub (Ioo_subset_Icc_self ha'.1))).of_le
      (by norm_num))).2 ⟨ha'.2, by rwa [iteratedDeriv_succ, iteratedDeriv_one]⟩
  have hpx := hdist ⟨hp.1, by linarith [hp.2]⟩
  have hqx := hdist ⟨by linarith [hq.1], hq.2⟩
  have hp' := hPε hPs (hpx.trans_le hεε')
  have hq' := hPε hPs (hqx.trans_le hεε')
  simp only [uncurry_apply_pair, Real.dist_eq, abs_lt] at hp' hq'
  refine ⟨fun a ha ↦ (hC a (hsub₁ ?_)).differentiableAt (by norm_num),
    fun w h₁ h₂ ↦ min_le_norm_gradient_separatedSum
      (fun a ha ↦ (hC a (hsub₁ ha)).differentiableAt (by norm_num))
      (hconv.convexOn.subset hsub₁ (convex_Icc _ _)) (by linarith) (hneg.trans hm) hml hmu hQ
      hc.le (fun y hy ↦ hRQb (by linarith)) h₁ h₂,
    p, q, hp, hq, hset, hnd (Or.inl rfl) hdp.ne, hnd (Or.inr rfl) hdq.ne', by linarith,
    γ, hγ, hmem, hbot, htop, huniq⟩
  rw [Real.dist_eq, abs_le] at ha
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

/-- **The birth for a family in Cerf's normal form near the birth point.** Let `g s` be a family
of functions of one variable as in
`TauCeti.exists_pos_eventually_setOf_deriv_eq_zero_eq_pair_and_isIntegralCurve`, jointly `C³` at
`(t, x)` with `(g t)'(x) = 0`, `(g t)''(x) = 0` and `0 < (g t)'''(x)`, and let `Q` be a
differentiable function on a real Hilbert space `F` with a nondegenerate critical point `b`. Let
`f s` be differentiable functions on the `L²` product `ℝ × F` which, for `s` close to `t`, agree
with the separated sums `(a, y) ↦ g s a + Q y` on a fixed neighbourhood `U` of `(x, b)`. There is
`r > 0` such that, for every `s` close to `t` with `(g s)'(x) < 0`, there are `p < x < q` in
`(x - r, x + r)` with:

* the critical points of `g s` in `(x - r, x + r)` are `p` and `q`, and `(p, b)` and `(q, b)` are
  nondegenerate critical points of `f s`;
* there is a negative gradient trajectory `γ` of `g s` with values in `(p, q)`, from `p` to `q`,
  such that `σ ↦ (γ σ, b)` is a negative gradient trajectory of `f s`, and every negative gradient
  trajectory of `f s` from `(p, b)` to `(q, b)` is one of its time translates.

Outside `U` nothing is assumed of `f s` beyond differentiability, so the uniqueness concerns all
the trajectories of `f s`, not only those in `U`: `(p, b)` and `(q, b)` are joined by exactly one
unparametrized negative gradient trajectory of `f s`. -/
theorem exists_pos_eventually_isIntegralCurve_of_eqOn_separatedSum
    {f : ℝ → WithLp 2 (ℝ × F) → ℝ} {b : F} {U : Set (WithLp 2 (ℝ × F))}
    (hg : ContDiffAt ℝ 3 (uncurry g) (t, x)) (h1 : deriv (g t) x = 0)
    (h2 : deriv (deriv (g t)) x = 0) (h3 : 0 < deriv (deriv (deriv (g t))) x)
    (hQ : Differentiable ℝ Q) (hb : IsNondegenerateCriticalPoint Q b)
    (hU : U ∈ 𝓝 (WithLp.toLp 2 (x, b)))
    (hfU : ∀ᶠ s in 𝓝 t, EqOn (f s) (separatedSum (g s) Q) U)
    (hf : ∀ᶠ s in 𝓝 t, Differentiable ℝ (f s)) :
    ∃ r > 0, ∀ᶠ s in 𝓝 t, deriv (g s) x < 0 → ∃ p q : ℝ,
      p ∈ Ioo (x - r) x ∧ q ∈ Ioo x (x + r) ∧
      {a ∈ Ioo (x - r) (x + r) | deriv (g s) a = 0} = {p, q} ∧
      IsNondegenerateCriticalPoint (f s) (WithLp.toLp 2 (p, b)) ∧
      IsNondegenerateCriticalPoint (f s) (WithLp.toLp 2 (q, b)) ∧
      ∃ γ : ℝ → ℝ, IsIntegralCurve γ (fun _ a ↦ -∇ (g s) a) ∧ (∀ σ, γ σ ∈ Ioo p q) ∧
        Tendsto γ atBot (𝓝 p) ∧ Tendsto γ atTop (𝓝 q) ∧
        IsIntegralCurve (fun σ ↦ WithLp.toLp 2 (γ σ, b)) (fun _ w ↦ -∇ (f s) w) ∧
        ∀ z : ℝ → WithLp 2 (ℝ × F), IsIntegralCurve z (fun _ w ↦ -∇ (f s) w) →
          Tendsto z atBot (𝓝 (WithLp.toLp 2 (p, b))) →
          Tendsto z atTop (𝓝 (WithLp.toLp 2 (q, b))) →
          ∃ τ, z = fun σ ↦ WithLp.toLp 2 (γ (σ + τ), b) := by
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨ε, hε, s₁, r₁, κ, hεs, hsr, hrR, hκ, hev⟩ :=
    exists_pos_eventually_le_norm_gradient_separatedSum_and_sub_lt_mul hg h1 h2 h3 hQ hb hR
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hev, hfU, hf] with s hev hfUs hfs hneg
  obtain ⟨hgd, hgrad, p, q, hp, hq, hset, hnp, hnq, henergy, γ, hγ, hmem, hbot, htop, huniq⟩ :=
    hev hneg
  have heq : EqOn (f s) (separatedSum (g s) Q) (Metric.ball (WithLp.toLp 2 (x, b)) R) :=
    hfUs.mono hRU
  have hdist {a : ℝ} (ha : a ∈ Ioo (x - ε) (x + ε)) : dist a x < ε := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  -- Near the newborn pair, `f s` is the separated sum.
  have hnhds {a : ℝ} (ha : dist a x < ε) :
      separatedSum (g s) Q =ᶠ[𝓝 (WithLp.toLp 2 (a, b))] f s := by
    refine Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds ?_) fun v hv ↦ (heq hv).symm
    rw [Metric.mem_ball, (WithLp.isometry_toLp_prodMk_right 2 b).dist_eq a x]
    linarith
  have hpx := hdist ⟨hp.1, by linarith [hp.2]⟩
  have hqx := hdist ⟨by linarith [hq.1], hq.2⟩
  have hγx (σ : ℝ) : dist (γ σ) x < ε :=
    hdist ⟨hp.1.trans (hmem σ).1, (hmem σ).2.trans hq.2⟩
  have hγd (σ : ℝ) : DifferentiableAt ℝ (g s) (γ σ) := hgd _ (by linarith [hγx σ])
  refine ⟨p, q, hp, hq, hset, (hnp.separatedSum hb).congr_of_eventuallyEq (hnhds hpx),
    (hnq.separatedSum hb).congr_of_eventuallyEq (hnhds hqx), γ, hγ, hmem, hbot, htop,
    fun σ ↦ ?_, fun z hz hzp hzq ↦ ?_⟩
  · -- The trajectory `σ ↦ (γ σ, b)` of the separated sum stays where `f s` is the separated sum.
    exact ((hγ.separatedSum (isIntegralCurve_const_neg_gradient_iff.2 (gradient_eq_zero_iff.2
      hb.fderiv_eq_zero)) hγd fun _ ↦ hQ _) σ).congr_deriv
        (congrArg Neg.neg (hnhds (hγx σ)).gradient_eq)
  · -- The energy `g s p - g s q` of a trajectory from `(p, b)` to `(q, b)` is too small for it to
    -- cross the annulus `s₁ < dist w (x, b) < r₁`, on which the gradient is large.
    exact exists_eq_toLp_comp_add_of_eqOn_separatedSum hfs hQ hsr hrR heq hκ hgrad
      (by linarith) (by linarith) henergy hγd huniq hz hzp hzq

end Local

end TauCeti
