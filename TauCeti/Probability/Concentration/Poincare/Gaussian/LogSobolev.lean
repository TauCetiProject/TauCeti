/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Concentration.Poincare.CompactSupport
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.HasLaw

/-!
# The scalar Gaussian logarithmic Sobolev inequality

This file proves Gross's logarithmic Sobolev inequality `Ent_γ(f²) ≤ 2 E[(f')²]` for the
standard Gaussian law `γ = gaussianReal 0 1` on `ℝ`. The proof first treats continuously
differentiable functions with bounded values and bounded derivative, then uses compactly supported
cutoffs to obtain the full smooth-test inequality.

The interpolation adapts the trigonometric Ornstein–Uhlenbeck argument from
`TauCeti.Probability.Distributions.Gaussian.Poincare` to the regularized functional
`g x = f x ^ 2 + ε` (`ε > 0`), differentiating
`ψ θ = ∫ x, P θ x * log (P θ x) ∂γ`, where
`P θ x = ∫ y, g (cos θ * x + sin θ * y) ∂γ`.

## Main results

* `TauCeti.Probability.entropy_sq_le_two_mul_integral_deriv_sq_gaussianReal`: the inequality for
  bounded `C¹` test functions.
* `TauCeti.Probability.logSobolevInequality_gaussianReal_zero_one`: the full smooth-test
  logarithmic Sobolev inequality with constant `1`.

## References

* L. Gross, *Logarithmic Sobolev inequalities*, Amer. J. Math. **97** (1975), 1061–1083.
* M. Ledoux, *The Concentration of Measure Phenomenon*, AMS, 2001, §5.1.
* D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer, 2014, §5.5.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open scoped NNReal Topology

namespace TauCeti.Probability

local notation "γ" => gaussianReal 0 1

section Interpolation

variable {g : ℝ → ℝ} {ε M L : ℝ}

/-- Trigonometric Gaussian interpolation `P θ x = E[g(cos θ · x + sin θ · Y)]` for `Y ~ N(0, 1)`. -/
private def gaussianInterp (g : ℝ → ℝ) (θ x : ℝ) : ℝ :=
  ∫ y, g (cos θ * x + sin θ * y) ∂γ

/-- Angle derivative `∂_θ P θ x` of `gaussianInterp`. -/
private def gaussianInterpDerivTheta (g : ℝ → ℝ) (θ x : ℝ) : ℝ :=
  ∫ y, deriv g (cos θ * x + sin θ * y) * (-sin θ * x + cos θ * y) ∂γ

private theorem abs_deriv_mul_le (hdg : ∀ x, |deriv g x| ≤ L) (t x y : ℝ) :
    |deriv g (cos t * x + sin t * y) * (-sin t * x + cos t * y)| ≤ L * (|x| + |y|) := by
  rw [abs_mul]
  refine mul_le_mul (hdg _) ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    ((abs_nonneg _).trans (hdg 0))
  rw [abs_mul, abs_mul, abs_neg]
  nlinarith [abs_sin_le_one t, abs_cos_le_one t, abs_nonneg x, abs_nonneg y]

private theorem integrable_comp_gaussianInterp (hg : ContDiff ℝ 1 g)
    (hε : 0 < ε) (hlo : ∀ x, ε ≤ g x) (hhi : ∀ x, g x ≤ M) (θ x : ℝ) :
    Integrable (fun y ↦ g (cos θ * x + sin θ * y)) γ :=
  have := hg.continuous
  Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable M <| ae_of_all _ fun _ ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (hε.trans_le (hlo _))]; exact hhi _

private theorem gaussianInterp_mem_Icc (hg : ContDiff ℝ 1 g)
    (hε : 0 < ε) (hlo : ∀ x, ε ≤ g x) (hhi : ∀ x, g x ≤ M) (θ x : ℝ) :
    ε ≤ gaussianInterp g θ x ∧ gaussianInterp g θ x ≤ M := by
  have hint := integrable_comp_gaussianInterp hg hε hlo hhi θ x
  exact ⟨by simpa [gaussianInterp] using integral_mono (integrable_const ε) hint fun _ ↦ hlo _,
    by simpa [gaussianInterp] using integral_mono hint (integrable_const M) fun _ ↦ hhi _⟩

private theorem abs_log_gaussianInterp_add_one_le (hg : ContDiff ℝ 1 g)
    (hε : 0 < ε) (hlo : ∀ x, ε ≤ g x) (hhi : ∀ x, g x ≤ M) (θ x : ℝ) :
    |log (gaussianInterp g θ x) + 1| ≤ max |log ε + 1| |log M + 1| := by
  obtain ⟨h₁, h₂⟩ := gaussianInterp_mem_Icc hg hε hlo hhi θ x
  exact abs_le_max_abs_abs (add_le_add_left (log_le_log hε h₁) 1)
    (add_le_add_left (log_le_log (hε.trans_le h₁) h₂) 1)

private theorem hasDerivAt_gaussianInterp_x (hg : ContDiff ℝ 1 g)
    (hε : 0 < ε) (hlo : ∀ x, ε ≤ g x) (hhi : ∀ x, g x ≤ M) (hdg : ∀ x, |deriv g x| ≤ L)
    (θ x : ℝ) :
    HasDerivAt (gaussianInterp g θ)
      (cos θ * ∫ y, deriv g (cos θ * x + sin θ * y) ∂γ) x := by
  have := hg.continuous
  rw [← integral_const_mul]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z y ↦ g (cos θ * z + sin θ * y))
    (F' := fun z y ↦ cos θ * deriv g (cos θ * z + sin θ * y))
    (x₀ := x) (bound := fun _ ↦ L) (s := Set.univ) Filter.univ_mem
    (.of_forall fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (integrable_comp_gaussianInterp hg hε hlo hhi θ x)
    (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun _ _ _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      simpa only [one_mul] using mul_le_mul (abs_cos_le_one θ) (hdg _) (abs_nonneg _) zero_le_one)
    (integrable_const L) (ae_of_all _ fun y z _ ↦
      ((hg.differentiable one_ne_zero _).hasDerivAt.comp z <|
        by simpa using ((hasDerivAt_id z).const_mul (cos θ)).add_const (sin θ * y)).congr_deriv
        (mul_comm _ _))).2

private theorem contDiff_gaussianInterp_x (hg : ContDiff ℝ 1 g)
    (hε : 0 < ε) (hlo : ∀ x, ε ≤ g x) (hhi : ∀ x, g x ≤ M) (hdg : ∀ x, |deriv g x| ≤ L)
    (θ : ℝ) : ContDiff ℝ 1 (gaussianInterp g θ) := by
  have hd := hasDerivAt_gaussianInterp_x hg hε hlo hhi hdg θ
  have hder : deriv (gaussianInterp g θ) =
      fun x ↦ cos θ * ∫ y, deriv g (cos θ * x + sin θ * y) ∂γ :=
    funext fun x ↦ (hd x).deriv
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
  rw [hder]
  exact continuous_const.mul <| continuous_of_dominated
    (fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hdg _))
    (integrable_const L) (ae_of_all _ fun _ ↦ by fun_prop)

private theorem hasDerivAt_gaussianInterp_theta (hg : ContDiff ℝ 1 g)
    (hε : 0 < ε) (hlo : ∀ x, ε ≤ g x) (hhi : ∀ x, g x ≤ M) (hdg : ∀ x, |deriv g x| ≤ L)
    (θ x : ℝ) :
    HasDerivAt (fun t ↦ gaussianInterp g t x) (gaussianInterpDerivTheta g θ x) θ := by
  have := hg.continuous
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t y ↦ g (cos t * x + sin t * y))
    (F' := fun t y ↦ deriv g (cos t * x + sin t * y) * (-sin t * x + cos t * y))
    (x₀ := θ) (bound := fun y ↦ L * (|x| + |y|)) (s := Set.univ) Filter.univ_mem
    (.of_forall fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (integrable_comp_gaussianInterp hg hε hlo hhi θ x)
    (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun y t _ ↦ (Real.norm_eq_abs _).trans_le (abs_deriv_mul_le hdg t x y))
    (((integrable_const |x|).add (integrable_abs_gaussianReal 0 1)).const_mul L)
    (ae_of_all _ fun y t _ ↦ (hg.differentiable one_ne_zero _).hasDerivAt.comp t <|
      ((hasDerivAt_cos t).mul_const x).add ((hasDerivAt_sin t).mul_const y))).2

private theorem abs_gaussianInterpDerivTheta_le (hg : ContDiff ℝ 1 g)
    (hdg : ∀ x, |deriv g x| ≤ L) (t x : ℝ) :
    |gaussianInterpDerivTheta g t x| ≤ L * (|x| + ∫ y, |y| ∂γ) := by
  have hb_int : Integrable (fun y ↦ L * (|x| + |y|)) γ :=
    ((integrable_const |x|).add (integrable_abs_gaussianReal 0 1)).const_mul L
  calc |gaussianInterpDerivTheta g t x|
      ≤ ∫ y, ‖deriv g (cos t * x + sin t * y) * (-sin t * x + cos t * y)‖ ∂γ := by
        rw [gaussianInterpDerivTheta, ← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, L * (|x| + |y|) ∂γ := integral_mono
        (hb_int.mono' (by have := hg.continuous_deriv le_rfl; fun_prop)
          (ae_of_all _ fun y ↦ by
            rw [norm_norm, Real.norm_eq_abs]; exact abs_deriv_mul_le hdg t x y))
        hb_int fun y ↦ (Real.norm_eq_abs _).trans_le (abs_deriv_mul_le hdg t x y)
    _ = L * (|x| + ∫ y, |y| ∂γ) := by
        rw [integral_const_mul,
          integral_add (integrable_const |x|) (integrable_abs_gaussianReal 0 1)]; simp

private theorem integral_mul_deriv_rot_gaussianReal {Φ g : ℝ → ℝ} {A B L : ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hΦb : ∀ x, |Φ x| ≤ A)
    (hΦdb : ∀ x, |deriv Φ x| ≤ B) (hg : ContDiff ℝ 1 g)
    (hdg : ∀ x, |deriv g x| ≤ L) (θ : ℝ) :
    ∫ p, Φ p.1 *
      (deriv g (cos θ * p.1 + sin θ * p.2) * (-sin θ * p.1 + cos θ * p.2))
        ∂(Measure.prod γ γ) =
      -sin θ * ∫ p, deriv Φ p.1 * deriv g (cos θ * p.1 + sin θ * p.2)
        ∂(Measure.prod γ γ) := by
  have hΦc : Continuous Φ := hΦ.continuous
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hΦb 0)
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hdg 0)
  obtain ⟨c, hcdef⟩ : ∃ c, c = cos θ := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s, s = sin θ := ⟨_, rfl⟩
  rw [← hcdef, ← hsdef]
  have hcs : c ^ 2 + s ^ 2 = 1 := by rw [hcdef, hsdef]; exact cos_sq_add_sin_sq θ
  have hmp := measurePreserving_reflection_gaussianReal θ
  rw [← hcdef, ← hsdef] at hmp
  let H : ℝ × ℝ → ℝ := fun q =>
    -(deriv g q.1 * (q.2 * Φ (c * q.1 + s * q.2)))
  have hHc : Continuous H := by fun_prop
  have hHint : Integrable H (Measure.prod γ γ) := by
    refine ((integrable_abs_add_abs_gaussianReal 0 0 1 1).const_mul (A * L)).mono'
      hHc.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs]
    simp only [H, abs_neg, abs_mul]
    calc
      |deriv g q.1| * (|q.2| * |Φ (c * q.1 + s * q.2)|)
          = |deriv g q.1| * |q.2| * |Φ (c * q.1 + s * q.2)| := by ring
      _ ≤ L * |q.2| * A := by
        gcongr <;> first | exact hdg _ | exact hΦb _
      _ ≤ A * L * (|q.1| + |q.2|) := by
        calc
          L * |q.2| * A = A * L * |q.2| := by ring
          _ ≤ A * L * (|q.1| + |q.2|) :=
            mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_left (abs_nonneg _)) (mul_nonneg hA0 hL0)
  have e1 : (fun p : ℝ × ℝ =>
      Φ p.1 * (deriv g (c * p.1 + s * p.2) * (-s * p.1 + c * p.2))) =
      fun p => H (c * p.1 + s * p.2, s * p.1 - c * p.2) := by
    funext p
    simp only [H]
    rw [show c * (c * p.1 + s * p.2) + s * (s * p.1 - c * p.2) = p.1 by
      linear_combination p.1 * hcs]
    ring
  have hchange := hmp.hasLaw.integral_comp hHc.aestronglyMeasurable
  simp only [Function.comp_def] at hchange
  let K : ℝ × ℝ → ℝ := fun q => deriv g q.1 * deriv Φ (c * q.1 + s * q.2)
  have hKc : Continuous K := by fun_prop
  have hKint : Integrable K (Measure.prod γ γ) := by
    refine ((integrable_const (B * L)).mono'
      hKc.aestronglyMeasurable (ae_of_all _ fun q => ?_))
    rw [Real.norm_eq_abs]
    change |deriv g q.1 * deriv Φ (c * q.1 + s * q.2)| ≤ B * L
    rw [abs_mul]
    calc
      |deriv g q.1| * |deriv Φ (c * q.1 + s * q.2)| ≤ L * B :=
        mul_le_mul (hdg _) (hΦdb _) (abs_nonneg _) hL0
      _ = B * L := by ring
  have hchangeK := hmp.hasLaw.integral_comp hKc.aestronglyMeasurable
  simp only [Function.comp_def] at hchangeK
  have e2 : (fun p : ℝ × ℝ =>
      deriv Φ p.1 * deriv g (c * p.1 + s * p.2)) =
      fun p => K (c * p.1 + s * p.2, s * p.1 - c * p.2) := by
    funext p
    simp only [K]
    rw [show c * (c * p.1 + s * p.2) + s * (s * p.1 - c * p.2) = p.1 by
      linear_combination p.1 * hcs]
    ring
  have hinner : ∀ u : ℝ, ∫ v, H (u, v) ∂γ =
      -s * (deriv g u * ∫ v, deriv Φ (c * u + s * v) ∂γ) := by
    intro u
    have hform : ∀ v : ℝ, H (u, v) = -(deriv g u) * (v * Φ (c * u + s * v)) := by
      intro v
      simp only [H]
      ring
    simp_rw [hform]
    rw [integral_const_mul, integral_mul_comp_affine_gaussianReal hΦ hΦb hΦdb (c * u) s]
    ring
  calc
    _ = ∫ p, H p ∂(Measure.prod γ γ) := by rw [e1, hchange]
    _ = -s * ∫ p, K p ∂(Measure.prod γ γ) := by
      rw [integral_prod _ hHint]
      simp_rw [hinner]
      rw [integral_const_mul]
      congr 1
      rw [integral_prod _ hKint]
      simp only [K]
      apply integral_congr_ae
      filter_upwards [] with u
      rw [integral_const_mul]
    _ = -s * ∫ p, deriv Φ p.1 * deriv g (c * p.1 + s * p.2)
          ∂(Measure.prod γ γ) := by rw [e2, hchangeK]

private theorem hasDerivAt_integral_gaussianInterp_mul_log (hg : ContDiff ℝ 1 g)
    (hε : 0 < ε) (hlo : ∀ x, ε ≤ g x) (hhi : ∀ x, g x ≤ M) (hdg : ∀ x, |deriv g x| ≤ L)
    (θ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x, gaussianInterp g t x * log (gaussianInterp g t x) ∂γ)
      (∫ p, (log (gaussianInterp g θ p.1) + 1) *
        (deriv g (cos θ * p.1 + sin θ * p.2) * (-sin θ * p.1 + cos θ * p.2))
        ∂(Measure.prod γ γ)) θ := by
  have := hg.continuous_deriv le_rfl
  let CΦ := max |log ε + 1| |log M + 1|
  let Φ : ℝ → ℝ → ℝ := fun t x ↦ log (gaussianInterp g t x) + 1
  have hP_pos (t x : ℝ) : 0 < gaussianInterp g t x :=
    hε.trans_le (gaussianInterp_mem_Icc hg hε hlo hhi t x).1
  have hP_cont (t : ℝ) : Continuous (gaussianInterp g t) :=
    (contDiff_gaussianInterp_x hg hε hlo hhi hdg t).continuous
  have hΦ_le (t x : ℝ) : |Φ t x| ≤ CΦ :=
    abs_log_gaussianInterp_add_one_le hg hε hlo hhi t x
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦
      Φ θ p.1 * (deriv g (cos θ * p.1 + sin θ * p.2) * (-sin θ * p.1 + cos θ * p.2)))
      (Measure.prod γ γ) := by
    have hΦc : Continuous (Φ θ) :=
      ((hP_cont θ).log fun x ↦ (hP_pos θ x).ne').add continuous_const
    refine ((integrable_abs_add_abs_gaussianReal 0 0 1 1).const_mul (CΦ * L)).mono'
      ((hΦc.comp continuous_fst).mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_assoc]
    exact mul_le_mul (hΦ_le θ p.1) (abs_deriv_mul_le hdg θ p.1 p.2) (abs_nonneg _) (by positivity)
  have hfub_pt (x : ℝ) :
      ∫ y, Φ θ x * (deriv g (cos θ * x + sin θ * y) * (-sin θ * x + cos θ * y)) ∂γ =
        Φ θ x * gaussianInterpDerivTheta g θ x := integral_const_mul _ _
  rw [integral_prod _ hprod_int, integral_congr_ae (ae_of_all _ hfub_pt)]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x ↦ gaussianInterp g t x * log (gaussianInterp g t x))
    (F' := fun t x ↦ Φ t x * gaussianInterpDerivTheta g t x)
    (x₀ := θ) (bound := fun x ↦ CΦ * (L * (|x| + ∫ y, |y| ∂γ))) (s := Set.univ) Filter.univ_mem
    (.of_forall fun t ↦ (Real.continuous_mul_log.comp (hP_cont t)).aestronglyMeasurable)
    (Integrable.of_bound (Real.continuous_mul_log.comp (hP_cont θ)).aestronglyMeasurable
      (1 + |M * log M|) <| ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le <|
        TauCeti.abs_mul_log_le_one_add_abs_mul_log (hP_pos θ x).le
          (gaussianInterp_mem_Icc hg hε hlo hhi θ x).2)
    (hprod_int.integral_prod_left.aestronglyMeasurable.congr (ae_of_all _ hfub_pt))
    (ae_of_all _ fun x t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hΦ_le t x) (abs_gaussianInterpDerivTheta_le hg hdg t x)
        (abs_nonneg _) (by positivity))
    ((((integrable_abs_gaussianReal 0 1).add (integrable_const _)).const_mul L).const_mul CΦ)
    (ae_of_all _ fun x t _ ↦
      (by
        simpa only [Function.comp_def, Φ] using
          (Real.hasDerivAt_mul_log (hP_pos t x).ne').comp t
            (hasDerivAt_gaussianInterp_theta hg hε hlo hhi hdg t x)))).2

end Interpolation

/-- Regularity, range, derivative formula, and `γ`-square-integrability for the regularized square
`x ↦ f x ^ 2 + ε` of a bounded `C¹` test function `f` with bounded derivative. -/
private theorem contDiff_sq_add_and_bounds {f : ℝ → ℝ} {A B : ℝ} (hf : ContDiff ℝ 1 f)
    (hA : ∀ x, |f x| ≤ A) (hB : ∀ x, |deriv f x| ≤ B) (ε : ℝ) :
    ContDiff ℝ 1 (fun x ↦ f x ^ 2 + ε) ∧
      (∀ x, ε ≤ f x ^ 2 + ε) ∧
      (∀ x, f x ^ 2 + ε ≤ A ^ 2 + ε) ∧
      (∀ x, deriv (fun z ↦ f z ^ 2 + ε) x = 2 * f x * deriv f x) ∧
      Integrable (fun x ↦ deriv f x ^ 2) γ :=
  ⟨(hf.pow 2).add contDiff_const,
    fun _ ↦ le_add_of_nonneg_left (sq_nonneg _),
    fun x ↦ add_le_add_left (sq_le_sq.2 ((hA x).trans (le_abs_self _))) ε,
    fun x ↦
      let hdf := (hf.differentiable one_ne_zero x).hasDerivAt
      ((((hdf.mul hdf).add_const ε).congr_of_eventuallyEq
        (.of_forall fun _ ↦ by simp [sq])).congr_deriv (by ring)).deriv,
    (MemLp.of_bound (hf.continuous_deriv le_rfl).aestronglyMeasurable B
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hB x))).integrable_sq⟩

/-- Integrated Fisher-information bound along the Gaussian interpolation. -/
private theorem integral_sq_deriv_div_gaussianInterp_le
    {f : ℝ → ℝ} {A B ε : ℝ} (hf : ContDiff ℝ 1 f) (hA : ∀ x, |f x| ≤ A)
    (hB : ∀ x, |deriv f x| ≤ B) (hε : 0 < ε) (θ : ℝ) :
    (∫ x, (∫ y, 2 * f (cos θ * x + sin θ * y) * deriv f (cos θ * x + sin θ * y) ∂γ) ^ 2 /
        gaussianInterp (fun z ↦ f z ^ 2 + ε) θ x ∂γ) ≤
      4 * ∫ x, deriv f x ^ 2 ∂γ := by
  have := hf.continuous
  have := hf.continuous_deriv le_rfl
  obtain ⟨hg, hg_lo, hg_hi, _, hdsq_int⟩ := contDiff_sq_add_and_bounds hf hA hB ε
  let g : ℝ → ℝ := fun z ↦ f z ^ 2 + ε
  have hP_pos (x : ℝ) : 0 < gaussianInterp g θ x :=
    hε.trans_le (gaussianInterp_mem_Icc hg hε hg_lo hg_hi θ x).1
  have hpt (x : ℝ) :
      (∫ y, 2 * f (cos θ * x + sin θ * y) * deriv f (cos θ * x + sin θ * y) ∂γ) ^ 2 /
          gaussianInterp g θ x ≤
        4 * ∫ y, deriv f (cos θ * x + sin θ * y) ^ 2 ∂γ := by
    have hu : MemLp (fun y ↦ f (cos θ * x + sin θ * y)) 2 γ :=
      MemLp.of_bound (by fun_prop : Continuous _).aestronglyMeasurable A <|
        ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hA _)
    have hv : MemLp (fun y ↦ deriv f (cos θ * x + sin θ * y)) 2 γ :=
      MemLp.of_bound (by fun_prop : Continuous _).aestronglyMeasurable B <|
        ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hB _)
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu hv
    have hleP : (∫ y, f (cos θ * x + sin θ * y) ^ 2 ∂γ) ≤ gaussianInterp g θ x :=
      integral_mono hu.integrable_sq (integrable_comp_gaussianInterp hg hε hg_lo hg_hi θ x)
        fun _ ↦ le_add_of_nonneg_right hε.le
    have hv_nn : 0 ≤ ∫ y, deriv f (cos θ * x + sin θ * y) ^ 2 ∂γ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : (∫ y, 2 * f (cos θ * x + sin θ * y) * deriv f (cos θ * x + sin θ * y) ∂γ) =
        2 * ∫ y, f (cos θ * x + sin θ * y) * deriv f (cos θ * x + sin θ * y) ∂γ := by
      simp_rw [mul_assoc]; exact integral_const_mul 2 _
    rw [div_le_iff₀ (hP_pos x), h2]
    nlinarith [mul_le_mul_of_nonneg_right hleP hv_nn]
  have hmp := (measurePreserving_fst (μ := γ) (ν := γ)).comp
    (measurePreserving_reflection_gaussianReal θ)
  have hrot_int : Integrable (fun p : ℝ × ℝ ↦ deriv f (cos θ * p.1 + sin θ * p.2) ^ 2)
      (Measure.prod γ γ) := hmp.integrable_comp_of_integrable hdsq_int
  have hnum_sm : StronglyMeasurable fun x ↦
      ∫ y, 2 * f (cos θ * x + sin θ * y) * deriv f (cos θ * x + sin θ * y) ∂γ :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      2 * f (cos θ * p.1 + sin θ * p.2) * deriv f (cos θ * p.1 + sin θ * p.2)).stronglyMeasurable
      |>.integral_prod_right'
  have hden_sm : StronglyMeasurable (gaussianInterp g θ) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      g (cos θ * p.1 + sin θ * p.2)).stronglyMeasurable.integral_prod_right'
  have hI_int : Integrable (fun x ↦
      (∫ y, 2 * f (cos θ * x + sin θ * y) * deriv f (cos θ * x + sin θ * y) ∂γ) ^ 2 /
        gaussianInterp g θ x) γ :=
    (hrot_int.integral_prod_left.const_mul 4).mono'
      ((hnum_sm.pow 2).div hden_sm).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hP_pos x).le)]; exact hpt x)
  calc _ ≤ ∫ x, (4 * ∫ y, deriv f (cos θ * x + sin θ * y) ^ 2 ∂γ) ∂γ :=
          integral_mono hI_int (hrot_int.integral_prod_left.const_mul 4) hpt
    _ = 4 * ∫ x, deriv f x ^ 2 ∂γ := by
        rw [integral_const_mul, ← integral_prod _ hrot_int]
        exact congrArg (4 * ·) <| hmp.hasLaw.integral_comp
          (by fun_prop : Continuous fun x ↦ deriv f x ^ 2).aestronglyMeasurable

/-- Exact Fisher-information formula for `∂_θ ∫ P θ log (P θ) ∂γ`. -/
private theorem hasDerivAt_integral_gaussianInterp_mul_log_fisher
    {g : ℝ → ℝ} {ε M L : ℝ} (hg : ContDiff ℝ 1 g) (hε : 0 < ε)
    (hlo : ∀ x, ε ≤ g x) (hhi : ∀ x, g x ≤ M) (hdg : ∀ x, |deriv g x| ≤ L) (θ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x, gaussianInterp g t x * log (gaussianInterp g t x) ∂γ)
      (-sin θ * cos θ *
        ∫ x, (∫ y, deriv g (cos θ * x + sin θ * y) ∂γ) ^ 2 / gaussianInterp g θ x ∂γ) θ := by
  have := hg.continuous_deriv le_rfl
  let Φ : ℝ → ℝ := fun x ↦ log (gaussianInterp g θ x) + 1
  have hP_pos (x : ℝ) : 0 < gaussianInterp g θ x :=
    hε.trans_le (gaussianInterp_mem_Icc hg hε hlo hhi θ x).1
  have hΦ_cd : ContDiff ℝ 1 Φ :=
    ((contDiff_gaussianInterp_x hg hε hlo hhi hdg θ).log fun x ↦ (hP_pos x).ne').add contDiff_const
  have hΦ_deriv (x : ℝ) :
      deriv Φ x = (cos θ * ∫ y, deriv g (cos θ * x + sin θ * y) ∂γ) / gaussianInterp g θ x :=
    (((hasDerivAt_gaussianInterp_x hg hε hlo hhi hdg θ x).log (hP_pos x).ne').add_const 1).deriv
  have hΦ_db (x : ℝ) : |deriv Φ x| ≤ L / ε := by
    rw [hΦ_deriv, abs_div, abs_of_pos (hP_pos x), abs_mul]
    have hint_le : |∫ y, deriv g (cos θ * x + sin θ * y) ∂γ| ≤ L := by
      have hi : Integrable (fun y ↦ ‖deriv g (cos θ * x + sin θ * y)‖) γ :=
        (Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable L <|
          ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hdg _)).norm
      simpa using (norm_integral_le_integral_norm _).trans <|
        integral_mono hi (integrable_const L) fun _ ↦ (Real.norm_eq_abs _).trans_le (hdg _)
    exact (div_le_div_of_nonneg_right (by
        simpa only [one_mul] using
          mul_le_mul (abs_cos_le_one θ) hint_le (abs_nonneg _) zero_le_one) (hP_pos x).le).trans <|
      div_le_div_of_nonneg_left ((abs_nonneg _).trans (hdg 0)) hε
        (gaussianInterp_mem_Icc hg hε hlo hhi θ x).1
  have hraw := hasDerivAt_integral_gaussianInterp_mul_log hg hε hlo hhi hdg θ
  rw [integral_mul_deriv_rot_gaussianReal hΦ_cd
    (abs_log_gaussianInterp_add_one_le hg hε hlo hhi θ) hΦ_db hg hdg θ] at hraw
  have hK_int : Integrable (fun p : ℝ × ℝ ↦ deriv Φ p.1 * deriv g (cos θ * p.1 + sin θ * p.2))
      (Measure.prod γ γ) := by
    have := hΦ_cd.continuous_deriv le_rfl
    exact Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable (L / ε * L) <|
      ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hΦ_db p.1) (hdg _) (abs_nonneg _) ((abs_nonneg _).trans (hΦ_db 0))
  refine hraw.congr_deriv ?_
  have h_ident (x : ℝ) :
      (∫ y, deriv Φ x * deriv g (cos θ * x + sin θ * y) ∂γ) =
        cos θ * ((∫ y, deriv g (cos θ * x + sin θ * y) ∂γ) ^ 2 / gaussianInterp g θ x) := by
    rw [integral_const_mul, hΦ_deriv]; ring
  rw [integral_prod _ hK_int]; simp_rw [h_ident]; rw [integral_const_mul]; ring

/-- Regularized Gaussian logarithmic Sobolev inequality on `ℝ` for `f² + ε` with `0 < ε`. -/
private theorem entropy_add_pos_le_two_mul_integral_deriv_sq_gaussianReal
    {f : ℝ → ℝ} {A B ε : ℝ} (hf : ContDiff ℝ 1 f) (hA : ∀ x, |f x| ≤ A)
    (hB : ∀ x, |deriv f x| ≤ B) (hε : 0 < ε) :
    Measure.entropy γ (fun x ↦ f x ^ 2 + ε) ≤ 2 * ∫ x, deriv f x ^ 2 ∂γ := by
  obtain ⟨hg, hg_lo, hg_hi, hderiv_g, _⟩ := contDiff_sq_add_and_bounds hf hA hB ε
  let g : ℝ → ℝ := fun x ↦ f x ^ 2 + ε
  have hdg (x : ℝ) : |deriv g x| ≤ 2 * A * B := by
    rw [hderiv_g, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hA x) zero_le_two) (hB x)
      (abs_nonneg _) (by have := (abs_nonneg _).trans (hA 0); positivity)
  let D := ∫ x, deriv f x ^ 2 ∂γ
  let ψ : ℝ → ℝ := fun θ ↦ ∫ x, gaussianInterp g θ x * log (gaussianInterp g θ x) ∂γ
  let I : ℝ → ℝ := fun θ ↦
    ∫ x, (∫ y, deriv g (cos θ * x + sin θ * y) ∂γ) ^ 2 / gaussianInterp g θ x ∂γ
  have hmono : MonotoneOn (fun θ ↦ ψ θ + 2 * sin θ ^ 2 * D) (Set.Icc 0 (π / 2)) := by
    have hd (θ : ℝ) : HasDerivAt (fun t ↦ ψ t + 2 * sin t ^ 2 * D)
        (sin θ * cos θ * (4 * D - I θ)) θ :=
      ((hasDerivAt_integral_gaussianInterp_mul_log_fisher hg hε hg_lo hg_hi hdg θ).add
        ((((hasDerivAt_sin θ).pow 2).const_mul 2).mul_const D)).congr_deriv (by
          simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun θ _ ↦ (hd θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hd θ).differentiableAt.differentiableWithinAt) fun θ hθ ↦ ?_
    rw [(hd θ).deriv]; rw [interior_Icc] at hθ
    exact mul_nonneg (mul_nonneg
      (sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, pi_pos]))
      (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2.le⟩))
      (sub_nonneg.2 <| by
        simpa only [I, D, g, hderiv_g] using
          integral_sq_deriv_div_gaussianInterp_le hf hA hB hε θ)
  have hle := hmono ⟨le_rfl, by linarith [pi_pos]⟩ ⟨by linarith [pi_pos], le_rfl⟩
    (by linarith [pi_pos])
  simp [ψ, gaussianInterp] at hle
  rw [Measure.entropy_def]; linarith

/-- **Gross's Gaussian logarithmic Sobolev inequality on `ℝ`** for bounded `C¹` test functions:
if `f : ℝ → ℝ` is continuously differentiable with bounded values and bounded derivative, then
`(gaussianReal 0 1).entropy (fun x ↦ f x ^ 2) ≤ 2 * ∫ x, deriv f x ^ 2 ∂(gaussianReal 0 1)`. -/
theorem entropy_sq_le_two_mul_integral_deriv_sq_gaussianReal {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfb : ∃ A, ∀ x, |f x| ≤ A) (hdb : ∃ B, ∀ x, |deriv f x| ≤ B) :
    (gaussianReal 0 1).entropy (fun x ↦ f x ^ 2) ≤
      2 * ∫ x, deriv f x ^ 2 ∂(gaussianReal 0 1) := by
  obtain ⟨A, hA⟩ := hfb
  obtain ⟨B, hB⟩ := hdb
  let g : ℕ → ℝ → ℝ := fun n x ↦ f x ^ 2 + ((n : ℝ) + 1)⁻¹
  have hg_pos (n : ℕ) : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  have hg_le (n : ℕ) (x : ℝ) : g n x ≤ A ^ 2 + 1 :=
    add_le_add (sq_le_sq.2 ((hA x).trans (le_abs_self _)))
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hgpt (x : ℝ) : Tendsto (fun n ↦ g n x) atTop (𝓝 (f x ^ 2)) := by
    simpa only [g, one_div, add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (f x ^ 2)
  have hent : Tendsto (fun n ↦ Measure.entropy γ (g n)) atTop
      (𝓝 ((gaussianReal 0 1).entropy (fun x ↦ f x ^ 2))) :=
    Measure.tendsto_entropy_of_dominated (fun _ ↦ A ^ 2 + 1)
      (.of_forall fun _ ↦ ((hf.continuous.pow 2).add continuous_const).aestronglyMeasurable)
      (.of_forall fun n ↦ .of_forall fun _ ↦ add_nonneg (sq_nonneg _) (hg_pos n).le)
      (.of_forall fun n ↦ .of_forall (hg_le n))
      (integrable_const _) (integrable_const _) (.of_forall hgpt)
  exact le_of_tendsto hent (.of_forall fun n ↦
    entropy_add_pos_le_two_mul_integral_deriv_sq_gaussianReal hf hA hB (hg_pos n))

/-- The standard Gaussian on `ℝ` satisfies the full smooth-test logarithmic Sobolev inequality
with constant `1`. -/
theorem logSobolevInequality_gaussianReal_zero_one :
    (gaussianReal 0 1).LogSobolevInequality 1 := by
  refine Measure.logSobolevInequality_iff_forall_hasCompactSupport.mpr fun f hf hc ↦ ?_
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨B, hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  simpa only [mul_one, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, sq_abs] using
    entropy_sq_le_two_mul_integral_deriv_sq_gaussianReal (hf.of_le (by simp))
      ⟨A, by simpa only [Real.norm_eq_abs] using hA⟩
      ⟨B, by simpa only [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs] using hB⟩

end TauCeti.Probability
