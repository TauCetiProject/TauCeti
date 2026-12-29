/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.Contour.Cauchy.Circle
import TauCeti.Analysis.Contour.Cauchy.SingularitySubtraction
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.LaplaceTransform.Uniqueness
import TauCeti.MeasureTheory.Integral.Circle.Integral
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Inversion of the Laplace transform by residues

Let the Laplace transform `F` of `f : ℝ → E` converge absolutely on a half-plane `Re s > x₀`, and
let `F` extend holomorphically to the complement of a finite set `Z`, with `F(s) → 0` as `s → ∞` in
all directions. Then `f` is, almost everywhere on `(0, ∞)`, the sum over `Z` of the residues of
`e^{ts} F(s)`,

`f(t) = ∑ w ∈ Z, (2πi)⁻¹ ∮_{|u - w| = r} e^{tu} F(u) du`,

and the equation holds at every `t ≥ 0` at which `f` is continuous from the right. The residues are
written as integrals over circles of a common radius `r` whose closed discs are disjoint, so the
points of `Z` may be essential singularities of `F`. No regularity of `f` beyond the convergence of
its transform is assumed for the almost everywhere statement.

Only the values of the transform at large real points enter. Outside the discs `F` is the sum of its
exterior Cauchy integrals, by Liouville's theorem, and each of these is the Laplace transform of a
circle integral of `e^{tu} F(u)`. So `f` and the sum of residues have the same transform at every
large real point, and Lerch's uniqueness theorem applies.

## Main results

* `TauCeti.hasLaplace_circleIntegral_cexp_mul_smul`: the Laplace transform of
  `t ↦ ∮ u in C(c, R), e^{tu} • F u` at `s` is `∮ u in C(c, R), (s - u)⁻¹ • F u` when `s` lies to
  the right of the circle.
* `TauCeti.ae_eq_sum_circleIntegral_of_hasLaplace`: inversion by residues almost everywhere.
* `TauCeti.eq_sum_circleIntegral_of_hasLaplace`: inversion by residues at a point of right
  continuity.

## References

* J. L. Schiff, *The Laplace Transform: Theory and Applications*, Springer (1999), Theorem 4.3,
  p. 157, for `f` continuous with piecewise continuous derivative and of exponential order.
* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), Theorem 24.4, pp. 157–158, and §26, pp. 170–171.
-/

public section

open Complex Filter MeasureTheory Metric Set
open scoped Real Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The double integrand for the Laplace transform of a superposition of the exponentials
`t ↦ e^{t u(θ)}`, with `Re u(θ) ≤ a < Re s` and an integrable density `G`, is integrable. -/
private theorem integrable_prod_cexp_neg_sub_mul_smul {A : Set ℝ} {u : ℝ → ℂ} {G : ℝ → E}
    {a : ℝ} {s : ℂ} (hu : Continuous u) (hua : ∀ θ, (u θ).re ≤ a) (hs : a < s.re)
    (hG : IntegrableOn G A) :
    Integrable (fun p : ℝ × ℝ ↦ cexp (-(s - u p.2) * p.1) • G p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict A)) := by
  have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s.re - a) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine (hexp.mul_prod hG.norm).mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).smul hG.aestronglyMeasurable.comp_snd) ?_
  have hmem : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi 0)).prod (volume.restrict A), p.1 ∈ Ioi (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hmem] with p (hp : 0 < p.1)
  rw [norm_smul, norm_exp, re_mul_ofReal, neg_re, sub_re]
  gcongr
  exact hua p.2

/-- **The Laplace transform of a circle integral of exponentials.** If `s` lies to the right of the
circle of centre `c` and radius `|R|`, then `t ↦ ∮ u in C(c, R), e^{tu} • F u` has the absolutely
convergent Laplace transform `∮ u in C(c, R), (s - u)⁻¹ • F u` at `s`. If `F` is not circle
integrable or `E` is not complete, both are `0` by convention. -/
theorem hasLaplace_circleIntegral_cexp_mul_smul (F : ℂ → E) {c s : ℂ} {R : ℝ}
    (hs : c.re + |R| < s.re) :
    HasLaplace (fun t : ℝ ↦ ∮ u in C(c, R), cexp (t * u) • F u) s
      (∮ u in C(c, R), (s - u)⁻¹ • F u) := by
  by_cases hE : CompleteSpace E
  swap
  · simpa only [circleIntegral.integral_of_not_completeSpace hE] using hasLaplace_fun_zero s
  have hre (θ : ℝ) : (circleMap c R θ).re ≤ c.re + |R| := by
    have h := (re_le_norm _).trans_eq (mem_sphere_iff_norm.1 (circleMap_mem_sphere' c R θ))
    rw [sub_re] at h
    linarith
  by_cases hF : CircleIntegrable F c R
  swap
  · rw [Contour.circleIntegral_sub_inv_smul_left_eq_zero_of_not_circleIntegrable hF]
    have h (t : ℝ) : ∮ u in C(c, R), cexp (t * u) • F u = 0 :=
      circleIntegral.integral_undef fun h ↦ hF <| by
        simpa only [smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul] using
          h.fun_continuousOn_smul (g := fun u ↦ cexp (-(t * u))) (by fun_prop)
    simpa only [h] using hasLaplace_fun_zero s
  set G : ℝ → E := fun θ ↦ deriv (circleMap c R) θ • F (circleMap c R θ)
  set ν : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  have hG : Integrable G ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 hF.out
  -- the integrand of the double integral, in the parameter `θ` of the circle
  have hcirc (g : ℂ → ℂ) :
      ∮ u in C(c, R), g u • F u = ∫ θ, g (circleMap c R θ) • G θ ∂ν := by
    rw [circleIntegral, intervalIntegral.integral_of_le (by positivity)]
    exact integral_congr_ae (.of_forall fun θ ↦ smul_comm _ _ _)
  have hlap (t : ℝ) : cexp (-s * t) • ∮ u in C(c, R), cexp (t * u) • F u =
      ∫ θ, cexp (-(s - circleMap c R θ) * t) • G θ ∂ν := by
    rw [hcirc, ← integral_smul]
    refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    simp only [smul_smul, ← Complex.exp_add]
    congr 2
    ring
  have hint := integrable_prod_cexp_neg_sub_mul_smul (continuous_circleMap c R) hre hs hG
  refine .intro ?_ ?_
  · simpa only [hlap] using hint.integral_prod_left
  · rw [integral_congr_ae (.of_forall hlap), hcirc, integral_integral_swap
      (f := fun (t : ℝ) (θ : ℝ) ↦ cexp (-(s - circleMap c R θ) * t) • G θ) hint]
    refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    exact (hasLaplace_const (G θ) (by rw [sub_re]; linarith [hre θ])).integral_eq

variable [CompleteSpace E]

variable {f : ℝ → E} {F : ℂ → E} {Z : Finset ℂ} {r : ℝ}

/-- **Inversion by residues, almost everywhere.** Let the Laplace transform of `f` converge
absolutely at every large real `x`, with the value `F x`, let `F` be holomorphic off a finite set
`Z`, and let `F s → 0` as `s → ∞`. If the closed discs of radius `r > 0` about the points of `Z` are
pairwise disjoint, then for almost every `t > 0` the value `f t` is the sum over `Z` of the residues
of `e^{ts} F(s)`, written as circle integrals of radius `r`. -/
theorem ae_eq_sum_circleIntegral_of_hasLaplace
    (hf : ∀ᶠ x : ℝ in atTop, HasLaplace f x (F x))
    (hF : DifferentiableOn ℂ F (↑Z)ᶜ) (hlim : Tendsto F (Bornology.cobounded ℂ) (𝓝 0))
    (hr : 0 < r) (hZ : (Z : Set ℂ).PairwiseDisjoint fun w ↦ closedBall w r) :
    f =ᵐ[volume.restrict (Ioi 0)] fun t ↦
      ∑ w ∈ Z, (2 * π * I)⁻¹ • ∮ u in C(w, r), cexp (t * u) • F u := by
  -- the residue sum has the transform `F x` at every real `x` to the right of all the discs
  have hg : ∀ᶠ x : ℝ in atTop, HasLaplace (fun t : ℝ ↦
      ∑ w ∈ Z, (2 * π * I)⁻¹ • ∮ u in C(w, r), cexp (t * u) • F u) x (F x) := by
    filter_upwards [Z.eventually_all.2 fun w _ ↦ eventually_gt_atTop (w.re + r)] with x hx
    have hxZ : (x : ℂ) ∈ (⋃ w ∈ Z, closedBall w r)ᶜ := by
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      intro w hw hxw
      have h := (re_le_norm (x - w)).trans (mem_closedBall_iff_norm.1 hxw)
      rw [sub_re, ofReal_re] at h
      linarith [hx w hw]
    rw [Contour.eqOn_sum_circleIntegral_of_tendsto_cobounded hr hZ hF hlim hxZ]
    refine hasLaplace_sum fun w hw ↦ (hasLaplace_circleIntegral_cexp_mul_smul F ?_).const_smul _
    simpa only [abs_of_pos hr, ofReal_re] using hx w hw
  obtain ⟨σ, hfσ, hgσ⟩ := (hf.and hg).exists
  have hint {k : ℝ → E} (hk : HasLaplace k σ (F σ)) :
      IntegrableOn (fun t ↦ Real.exp (-σ * t) • k t) (Ioi 0) := by
    refine hk.integrableOn.congr (.of_forall fun t ↦ ?_)
    simp only [← Complex.coe_smul, ofReal_exp, ofReal_mul, ofReal_neg]
  refine ae_eq_of_eventually_integral_exp_mul_eq (hint hfσ) (hint hgσ) ?_
  filter_upwards [hf, hg] with x hfx hgx
  simpa only [neg_mul] using hfx.integral_eq.trans hgx.integral_eq.symm

/-- **Inversion by residues.** Let the Laplace transform of `f` converge absolutely at every large
real `x`, with the value `F x`, let `F` be holomorphic off a finite set `Z`, and let `F s → 0` as
`s → ∞`; the limit holds for instance if `‖F s‖ ≤ M ‖s‖ ^ (-p)` for large `‖s‖`, with `p > 0`. Let
the closed discs of radius `r > 0` about the points of `Z` be pairwise disjoint. If `f` is
continuous from the right at `t ≥ 0`, then `f t` is the sum over `Z` of the residues of
`e^{ts} F(s)`, written as circle integrals of radius `r`. -/
theorem eq_sum_circleIntegral_of_hasLaplace {t : ℝ}
    (hf : ∀ᶠ x : ℝ in atTop, HasLaplace f x (F x))
    (hF : DifferentiableOn ℂ F (↑Z)ᶜ) (hlim : Tendsto F (Bornology.cobounded ℂ) (𝓝 0))
    (hr : 0 < r) (hZ : (Z : Set ℂ).PairwiseDisjoint fun w ↦ closedBall w r) (ht : 0 ≤ t)
    (hft : ContinuousWithinAt f (Ioi t) t) :
    f t = ∑ w ∈ Z, (2 * π * I)⁻¹ • ∮ u in C(w, r), cexp (t * u) • F u := by
  have hcont (w : ℂ) (hw : w ∈ Z) :
      Continuous fun t : ℝ ↦ ∮ u in C(w, r), cexp (t * u) • F u := by
    have hFs : ContinuousOn F (sphere w r) :=
      continuousOn_sphere_of_closedBall_subset hr le_rfl (U := univ) (fun _ _ ↦ subset_univ _) hZ
        (by simpa only [compl_eq_univ_sdiff] using hF.continuousOn) hw
    have hFc : Continuous fun θ ↦ F (circleMap w r θ) :=
      hFs.comp_continuous (continuous_circleMap w r) fun θ ↦ circleMap_mem_sphere w hr.le θ
    simp only [circleIntegral, deriv_circleMap]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    have hmap (z : ℂ) : Continuous fun p : ℝ × ℝ ↦ circleMap z r p.2 :=
      (continuous_circleMap z r).comp continuous_snd
    exact ((hmap 0).mul continuous_const).smul
      ((continuous_exp.comp ((continuous_ofReal.comp continuous_fst).mul (hmap w))).smul
        (hFc.comp continuous_snd))
  have hsum : Continuous fun t : ℝ ↦ ∑ w ∈ Z, (2 * π * I)⁻¹ • ∮ u in C(w, r), cexp (t * u) • F u :=
    continuous_finsetSum _ fun w hw ↦ (hcont w hw).const_smul _
  -- the two sides agree on a dense subset of `(t, ∞)`
  have hdense := Measure.dense_of_ae ((ae_restrict_iff' measurableSet_Ioi).1
    (ae_eq_sum_circleIntegral_of_hasLaplace hf hF hlim hr hZ))
  have hmem : t ∈ closure (Ioi t) := by simp
  have hfreq := mem_closure_iff_frequently.1
    (closure_minimal (hdense.open_subset_closure_inter isOpen_Ioi) isClosed_closure hmem)
  refine tendsto_nhds_unique_of_frequently_eq hft hsum.continuousWithinAt
    (frequently_nhdsWithin_iff.2 (hfreq.mono fun u hu ↦ ⟨hu.2 (ht.trans_lt hu.1), hu.1⟩))

end TauCeti
