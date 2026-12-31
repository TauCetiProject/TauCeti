/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.HolomorphicGauge
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Wirtinger.Similarity.Hurwitz
import TauCeti.Analysis.PDE.SeibergWitten.RadialGauge

/-!
# Hurwitz's theorem for the sections of flat abelian Higgs pairs

Let `V` be a finite-dimensional complex normed space, such as `ℂ_base × ℂ_normal`, and let
`(a, α)` be a flat abelian Higgs pair on the trivial line over `V`, with `a = i b` for a smooth
real one-form `b` whose curvature is invariant under the complex structure and `∂bar_a α = 0`.
The limits of Taubes's rescaled large-parameter Seiberg–Witten solutions near a pseudoholomorphic
curve are such pairs. This file proves the Hurwitz alternative for their sections: if `α` is the
locally uniform limit, on an open set `U`, of continuous functions without zeros on `U`, then `α`
vanishes identically or has no zeros on `U`
(`TauCeti.SeibergWitten.eq_zero_or_forall_ne_zero_of_tendstoLocallyUniformlyOn`).

The approximants are only assumed continuous: they are the sections of the rescaled solutions,
which solve the large-parameter equations of a curved metric rather than the flat ones. This is the
step of Taubes's zero localization that excludes a zero of a rescaled limit at a point that stays a
fixed rescaled distance away from the zeros of the solutions: unless the limit section vanishes on
the whole ball, it has no zero there.

In a complex gauge, `α = e^(-γ) f` with `f` holomorphic on `V`
(`TauCeti.SeibergWitten.exists_contDiff_differentiable_exp_mul_of_covariantDBar_eq_zero`): a
continuous function without zeros times a holomorphic one. Hurwitz's theorem for continuous
approximants on a complex normed space (`TauCeti.hurwitz_of_continuousOn_of_eq_mul`), which
restricts to complex lines through a zero, then gives the alternative on a ball about a zero.

The same gauge gives unique continuation: since `e^γ α` is holomorphic, hence analytic, a section
that vanishes near a point vanishes identically
(`TauCeti.SeibergWitten.eq_zero_of_covariantDBar_eq_zero_of_eventuallyEq_zero`). So the section
vanishes identically as soon as it vanishes on the ball, and `U` need not be connected.

A quantitative version holds for nearly holomorphic sections on a disc of `ℂ` with bounded
curvature (`TauCeti.SeibergWitten.exists_forall_norm_le_of_norm_covariantDBar_le`): a section with
`∂bar_a α` small, no zeros near the centre and a small value at the centre is small on a smaller
disc. In the radial gauge the connection form is bounded by its curvature, so Hurwitz's theorem
for nearly holomorphic functions
(`TauCeti.exists_forall_norm_le_of_norm_conjWirtingerDeriv_sub_mul_le`) applies.

## Main results

* `TauCeti.SeibergWitten.eq_zero_of_covariantDBar_eq_zero_of_eventuallyEq_zero`: unique
  continuation for the sections of flat pairs.
* `TauCeti.SeibergWitten.eq_zero_or_forall_ne_zero_of_tendstoLocallyUniformlyOn`: a section with
  `∂bar_a α = 0` that is a locally uniform limit of continuous functions without zeros on an open
  set either vanishes identically or has no zeros there.
* `TauCeti.SeibergWitten.exists_forall_norm_le_of_norm_covariantDBar_le`: a nearly holomorphic
  section with bounded curvature on a disc that is small at the centre and has no zeros near it is
  small on a smaller disc.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4 (rescaled limits and Proposition 4.4).
-/

public section

open ContinuousAlternatingMap Complex Filter Metric Set
open scoped ContDiff Topology

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {ι : Type*} {l : Filter ι}

/-- **Unique continuation for flat abelian Higgs pairs.** Let `b` be a smooth connection form on a
finite-dimensional complex space whose curvature is invariant under the complex structure, and let
`α` be a real-differentiable section with `∂bar_a α = 0` for `a = i b`. If `α` vanishes near some
point, it vanishes identically. -/
theorem eq_zero_of_covariantDBar_eq_zero_of_eventuallyEq_zero
    {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} (hb : ContDiff ℝ ∞ b)
    (hJ : ∀ x v w, extDeriv b x ![I • v, I • w] = extDeriv b x ![v, w])
    {α : V → ℂ} (hα : Differentiable ℝ α)
    (hdbar : ∀ x, covariantDBar (AlmostComplexStructure.ofComplexModule V) b α x = 0)
    {x₀ : V} (hαx₀ : α =ᶠ[𝓝 x₀] 0) : α = 0 := by
  obtain ⟨g, -, -, hf⟩ := exists_contDiff_differentiable_exp_mul_of_covariantDBar_eq_zero hb hJ hα
    hdbar
  -- the holomorphic function `e^g α` vanishes near `x₀`, hence everywhere
  have hev : (fun x ↦ cexp (g x) * α x) =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [hαx₀] with x hx
    simp [hx]
  have hzero := (hf.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
    ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ _) hev
  funext x
  simpa [exp_ne_zero] using hzero (mem_univ x)

/-- **Hurwitz's alternative for flat abelian Higgs pairs, globally.** Let `b` be a smooth
connection form on a finite-dimensional complex space whose curvature is invariant under the
complex structure, and let `α` be a real-differentiable section with `∂bar_a α = 0` for `a = i b`.
If `α` is the locally uniform limit, on an open set `U`, of functions `F i` that, for infinitely
many `i` (frequently along `l`), are continuous and without zeros on `U`, then either `α` vanishes
identically or `α` has no zeros on `U`. -/
theorem eq_zero_or_forall_ne_zero_of_tendstoLocallyUniformlyOn
    {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} (hb : ContDiff ℝ ∞ b)
    (hJ : ∀ x v w, extDeriv b x ![I • v, I • w] = extDeriv b x ![v, w])
    {α : V → ℂ} (hα : Differentiable ℝ α)
    (hdbar : ∀ x, covariantDBar (AlmostComplexStructure.ofComplexModule V) b α x = 0)
    {U : Set V} (hUo : IsOpen U) {F : ι → V → ℂ} (hconv : TendstoLocallyUniformlyOn F α l U)
    (hF : ∃ᶠ i in l, ContinuousOn (F i) U ∧ ∀ x ∈ U, F i x ≠ 0) :
    α = 0 ∨ ∀ x ∈ U, α x ≠ 0 := by
  refine or_iff_not_imp_right.2 fun h ↦ ?_
  simp only [not_forall, not_not] at h
  obtain ⟨x₀, hx₀, hαx₀⟩ := h
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hUo x₀ hx₀
  -- in the complex gauge, `α = e^(-γ) f` with `f = e^γ α` holomorphic
  obtain ⟨γ, hγ, -, hf⟩ := exists_contDiff_differentiable_exp_mul_of_covariantDBar_eq_zero hb hJ hα
    hdbar
  -- the alternative on the ball `ball x₀ δ ⊆ U`, which contains the zero `x₀`
  rcases TauCeti.hurwitz_of_continuousOn_of_eq_mul isOpen_ball
      (convex_ball x₀ δ).isPreconnected (u := fun x ↦ cexp (-γ x))
      (continuous_exp.comp hγ.continuous.neg).continuousOn (fun _ _ ↦ exp_ne_zero _)
      hf.differentiableOn (fun _ _ ↦ by simp [← mul_assoc, ← Complex.exp_add]) (hconv.mono hδU)
      (hF.mono fun i ⟨hc, h0⟩ ↦ ⟨hc.mono hδU, fun x hx ↦ h0 x (hδU hx)⟩) with hne | hzero
  · exact absurd hαx₀ (hne x₀ (mem_ball_self hδ))
  -- so `α` vanishes on the ball, hence everywhere by unique continuation
  exact eq_zero_of_covariantDBar_eq_zero_of_eventuallyEq_zero hb hJ hα hdbar
    (eventuallyEq_of_mem (ball_mem_nhds x₀ hδ) hzero)

/-- **A nearly holomorphic section with bounded curvature.** Given radii `R' < R` and `ρ > 0`,
bounds `C` and `M`, and `δ > 0`, there is `ε > 0` with the following property. Let `b` be a `C²`
connection form on the disc `|z| < R` with `‖db‖ ≤ C` and `f` a `C¹` section with `‖f‖ ≤ M` and
`‖∂bar_a f (1)‖ ≤ ε` for `a = i b`. If `f` has no zeros on `|z| < ρ` and `‖f 0‖ ≤ ε`, then
`‖f‖ ≤ δ` on `|z| ≤ R'`.

No bound on `b` itself is needed: in the radial gauge `b` is bounded by its curvature. -/
theorem exists_forall_norm_le_of_norm_covariantDBar_le {R R' ρ : ℝ} (C M : ℝ) {δ : ℝ}
    (hR' : R' < R) (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (b : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) (f : ℂ → ℂ), ContDiffOn ℝ 2 b (ball 0 R) →
      ContDiffOn ℝ 1 f (ball 0 R) → (∀ z ∈ ball 0 R, ‖extDeriv b z‖ ≤ C) →
      (∀ z ∈ ball 0 R, ‖f z‖ ≤ M) →
      (∀ z ∈ ball 0 R, ‖covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b f z 1‖ ≤ ε) →
      (∀ z ∈ ball 0 ρ, f z ≠ 0) → ‖f 0‖ ≤ ε → ∀ z ∈ closedBall 0 R', ‖f z‖ ≤ δ := by
  obtain ⟨ε, hε, h⟩ :=
    exists_forall_norm_le_of_norm_conjWirtingerDeriv_sub_mul_le (C * R) M hR' hρ hδ
  refine ⟨ε, hε, fun b f hb hf hC hM hfε hne hf₀ z hz ↦ ?_⟩
  have hR : 0 < R := (dist_nonneg.trans (mem_closedBall.1 hz)).trans_lt hR'
  have hs : StarConvex ℝ (0 : ℂ) (ball 0 R) := (convex_ball 0 R).starConvex (mem_ball_self hR)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_ball_self hR))
  have hb₁ : ContDiffOn ℝ 1 b (ball 0 R) := hb.of_le (by norm_num)
  -- Pass to the radial gauge, where the connection form is `c`, with `‖c‖ ≤ C R`.
  set c := poincareHomotopy 0 (extDeriv b)
  set u : ℂ → ℂ := fun w ↦ cexp (radialPhase 0 b w * I)
  have hu (w : ℂ) : ‖u w‖ = 1 := norm_exp_ofReal_mul_I _
  have hu₁ : ContDiffOn ℝ 1 u (ball 0 R) :=
    ((ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_radialPhase hs isOpen_ball hb₁)).mul
      contDiffOn_const).cexp
  have hc : ContDiffOn ℝ 1 c (ball 0 R) := hs.contDiffOn_poincareHomotopy isOpen_ball
    (contDiffOn_extDeriv hb isOpen_ball (by norm_num))
  have hcC (w : ℂ) (hw : w ∈ ball 0 R) : ‖c w‖ ≤ C * R := by
    refine (norm_poincareHomotopy_le (n := 1) (B := C) fun y hy ↦
      hC y (hs.segment_subset hw hy)).trans ?_
    have hw' : ‖w - 0‖ ≤ R := by simpa using (mem_ball_zero_iff.1 hw).le
    calc C * ‖w - 0‖ / ((1 : ℕ) + 1) ≤ C * ‖w - 0‖ := div_le_self (by positivity) (by simp)
      _ ≤ C * R := by gcongr
  have hdbar (w : ℂ) (hw : w ∈ ball 0 R) : conjWirtingerDeriv (fun w ↦ u w * f w) w 1 -
      -connectionZeroOneForm c w 1 * (u w * f w) =
        u w * covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b f w 1 := by
    have hfw : DifferentiableAt ℝ f w :=
      (hf.differentiableOn one_ne_zero w hw).differentiableAt (isOpen_ball.mem_nhds hw)
    rw [neg_mul, sub_neg_eq_add, ← covariantDBar_ofComplexModule_apply]
    simp only [covariantDBar_apply]
    rw [covariantDeriv_poincareHomotopy_exp_mul hs isOpen_ball hb₁ hfw hw]
    simp only [smul_apply, smul_eq_mul, u]
    ring
  have key := h 0 (fun w ↦ u w * f w) (fun w ↦ -connectionZeroOneForm c w 1) (hu₁.mul hf)
    (contDiffOn_connectionZeroOneForm_apply hc 1).neg
    (fun w hw ↦ by
      rw [norm_neg]
      simpa using (norm_connectionZeroOneForm_apply_le c w 1).trans (by simpa using hcC w hw))
    (fun w hw ↦ by simpa [hu] using hM w hw)
    (fun w hw ↦ by rw [hdbar w hw, norm_mul, hu, one_mul]; exact hfε w hw)
    (fun w hw ↦ mul_ne_zero (exp_ne_zero _) (hne w hw)) (by simpa [hu] using hf₀) z hz
  simpa [hu] using key

end TauCeti.SeibergWitten
