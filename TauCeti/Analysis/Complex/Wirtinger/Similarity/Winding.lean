/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import TauCeti.Analysis.Analytic.ZeroCount
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Contour.Winding.Number.Basic
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.Conformal.ArgumentPrinciple
import TauCeti.Analysis.Complex.Wirtinger.Potential
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Proximity
import TauCeti.Analysis.Contour.Winding.Number.Homotopy
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# Winding numbers of nearly holomorphic sections around their zeros

Let `f` be a `C¹` function on a disc `|z - c| < R` which nearly solves a scalar Cauchy–Riemann
equation `bar∂f = a f`:

`‖bar∂f - a f‖ ≤ ε`,  `‖a‖ ≤ B`,

and which is bounded below by `m > 0` on a circle `|z - c| = ρ`, `ρ < R`. Such an `f` need not be
holomorphic, and a general `C¹` function can wind negatively around a zero (`z ↦ conj z`). For the
exact equation `bar∂f = a f` every zero of `f` has positive local index, by the similarity
principle (`ContinuousMap.zeroCharge_pos_of_norm_le`); with a defect `ε > 0` this fails, since
`f` may have small spurious zeros of negative index. This file shows that the total winding along
the circle still cannot be negative once the defect is small compared with `m`:

* if `4 R exp (8 R B) ε < m`, the winding number of `f` along the circle is a natural number
  (`TauCeti.exists_nat_windingNumber_comp_circleMap_eq_of_norm_conjWirtingerDeriv_sub_mul_le`);
* if `8 R exp (8 R B) ε < m` and `f` vanishes somewhere inside the circle, it is a positive
  natural number
  (`TauCeti.exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_conjWirtingerDeriv_sub_mul_le`).

The motivating case is a section `α` of a Hermitian line with a unitary connection `d + A` on a
disc: `bar∂_A α = bar∂α + A^{0,1} α`, so a bound `‖bar∂_A α‖ ≤ ε` is the hypothesis above with
`a = -A^{0,1}`. The connection enters only through `B`, so the statement applies at a scale where
the connection is of size one, while the defect `ε` times the radius is small. In Taubes's analysis
of the large-parameter Seiberg–Witten equations near a pseudoholomorphic curve, where `bar∂_A α` is
bounded at the scale of the zeros of `α`, this is the positivity of the winding number of `α` along
a normal disc around circles enclosing its zeros, which makes the charge of such a circle
positive.

The proof has three steps, each a statement of its own. The bounded integrating factor and the
holomorphic approximation are proved in `TauCeti.Analysis.Complex.Wirtinger.Potential`, and the
zero count along a circle in `TauCeti.Analysis.Complex.Conformal.ArgumentPrinciple`.

* **A bounded integrating factor.** The Cauchy transform `g = T(ψ a)` of `a` cut off to the disc
  solves `bar∂g = a` on a smaller disc and is bounded by `4 R B`
  (`TauCeti.exists_contDiff_conjWirtingerDeriv_apply_one_eq_and_norm_le`). Then `F = exp (-g) f`
  has `‖bar∂F‖ ≤ exp (4 R B) ε`, and along the circle `F` and `f` wind equally often
  (`TauCeti.Contour.windingNumber_exp_mul`).
* **Holomorphic approximation.** A function with `‖bar∂F‖ ≤ ε` on a disc of radius `R` is within
  `4 R ε` of a holomorphic function `k` on every smaller closed disc
  (`TauCeti.exists_analyticOnNhd_norm_sub_le_of_norm_conjWirtingerDeriv_apply_one_le`). With a
  cutoff `ψ`, `ψ F` is the Cauchy transform of `bar∂(ψ F) = ψ bar∂F + (bar∂ψ) F`; the transform
  of the first term is small, and that of the second is holomorphic where `ψ = 1`.
* **Counting.** On the circle `‖F - k‖ < ‖F‖`, so `F` and `k` wind equally often
  (`AbsolutelyContinuousOnInterval.windingNumber_eq_of_dist_lt_dist`), and the winding number of
  the holomorphic `k` is its number of zeros in the disc
  (`TauCeti.Contour.windingNumber_comp_circleMap_eq_card_zeroMultiset`). For the positive count
  `k` is replaced by `k - k(z₀)`, which vanishes at the zero `z₀` of `f`.

## References

* I. N. Vekua, *Generalized Analytic Functions*, Pergamon, 1962, Chapter III (the similarity
  principle and the Cauchy transform as a right inverse of `bar∂`).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open Complex Metric Set Function Filter Topology MeasureTheory
open scoped Real ContDiff

namespace TauCeti

/-! ### Winding around the zeros of a nearly holomorphic function -/

/-- A curve along a circle closes up over `[-π, π]`. -/
private lemma comp_circleMap_neg_pi {X : Type*} (f : ℂ → X) (c : ℂ) (ρ : ℝ) :
    (f ∘ circleMap c ρ) (-π) = (f ∘ circleMap c ρ) π := by
  have h := periodic_circleMap c ρ (-π)
  rw [show -π + 2 * π = π by ring] at h
  rw [comp_apply, comp_apply, h]

/-- The conjugate Wirtinger derivative of `exp (-g) f`. -/
private lemma conjWirtingerDeriv_exp_neg_mul_apply_one {f g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g z) (hf : DifferentiableAt ℝ f z) :
    conjWirtingerDeriv (fun w ↦ exp (-g w) * f w) z 1 =
      exp (-g z) * (conjWirtingerDeriv f z 1 - conjWirtingerDeriv g z 1 * f z) := by
  have hd : HasFDerivAt (fun w ↦ exp (-g w) * f w)
      (exp (-g z) • fderiv ℝ f z + f z • (exp (-g z) • -fderiv ℝ g z)) z :=
    hg.hasFDerivAt.neg.cexp.mul hf.hasFDerivAt
  simp only [conjWirtingerDeriv_apply, smul_eq_mul]
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, neg_apply]
  ring

/-- `K exp (4 R B) ε < exp (-4 R B) m` as soon as `K exp (8 R B) ε < m`. -/
private lemma mul_exp_mul_lt_exp_neg_mul {K R B ε m : ℝ}
    (h : K * Real.exp (8 * R * B) * ε < m) :
    K * (Real.exp (4 * R * B) * ε) < Real.exp (-(4 * R * B)) * m := by
  have he : Real.exp (4 * R * B) = Real.exp (-(4 * R * B)) * Real.exp (8 * R * B) := by
    rw [← Real.exp_add]; ring_nf
  calc K * (Real.exp (4 * R * B) * ε)
        = Real.exp (-(4 * R * B)) * (K * Real.exp (8 * R * B) * ε) := by rw [he]; ring
    _ < Real.exp (-(4 * R * B)) * m := mul_lt_mul_of_pos_left h (Real.exp_pos _)

/-- **The integrating factor.** Under the hypotheses of the main theorems, `F = exp (-g) f`, for a
solution `g` of `bar∂g = a` bounded by `4 R B`, winds along the circle as often as `f`, vanishes
where `f` does, is at least `exp (-4 R B) m` on the circle, and is within
`4 R exp (4 R B) ε` of a function `k` analytic on the closed disc. -/
private lemma exists_exp_neg_mul {f a : ℂ → ℂ} {c : ℂ} {ρ R B ε m : ℝ} (hρ : 0 ≤ ρ)
    (hρR : ρ < R) (hf : ContDiffOn ℝ 1 f (ball c R)) (ha : ContDiffOn ℝ 1 a (ball c R))
    (hB : ∀ z ∈ ball c R, ‖a z‖ ≤ B)
    (hε : ∀ z ∈ ball c R, ‖conjWirtingerDeriv f z 1 - a z * f z‖ ≤ ε)
    (hm : ∀ z ∈ sphere c ρ, m ≤ ‖f z‖) (hm₀ : 0 < m) :
    ∃ F k : ℂ → ℂ, ContDiffOn ℝ 1 F (ball c R) ∧ AnalyticOnNhd ℂ k (closedBall c ρ) ∧
      Contour.windingNumber (f ∘ circleMap c ρ) (-π) π 0 =
        Contour.windingNumber (F ∘ circleMap c ρ) (-π) π 0 ∧
      (∀ z, f z = 0 → F z = 0) ∧
      (∀ z ∈ sphere c ρ, Real.exp (-(4 * R * B)) * m ≤ ‖F z‖) ∧
      ∀ z ∈ closedBall c ρ, ‖F z - k z‖ ≤ 4 * R * (Real.exp (4 * R * B) * ε) := by
  have hR' : (ρ + R) / 2 < R := by linarith
  obtain ⟨g, hg, hga⟩ := exists_contDiff_conjWirtingerDeriv_apply_one_eq_and_norm_le hR' ha hB
  have hsub : closedBall c ((ρ + R) / 2) ⊆ ball c R := closedBall_subset_ball hR'
  have hsph : ∀ θ, circleMap c ρ θ ∈ sphere c ρ := circleMap_mem_sphere c hρ
  have hsphB : sphere c ρ ⊆ closedBall c ((ρ + R) / 2) :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans (hε c (mem_ball_self (hρ.trans_lt hρR)))
  -- `‖exp (-g)‖` lies between `exp (-4 R B)` and `exp (4 R B)` on the smaller disc.
  have hexp {z : ℂ} (hz : z ∈ closedBall c ((ρ + R) / 2)) :
      Real.exp (-(4 * R * B)) ≤ ‖exp (-g z)‖ ∧ ‖exp (-g z)‖ ≤ Real.exp (4 * R * B) := by
    have hgz := (hga z hz).2
    have hre := abs_re_le_norm (g z)
    rw [norm_exp, neg_re]
    exact ⟨Real.exp_le_exp.2 (by linarith [le_abs_self (g z).re]),
      Real.exp_le_exp.2 (by linarith [neg_abs_le (g z).re])⟩
  set F : ℂ → ℂ := fun z ↦ exp (-g z) * f z with hF_def
  have hF : ContDiffOn ℝ 1 F (ball c R) := (hg.neg.cexp.contDiffOn).mul hf
  have hdF : ∀ z ∈ ball c ((ρ + R) / 2), ‖conjWirtingerDeriv F z 1‖ ≤
      Real.exp (4 * R * B) * ε := fun z hz ↦ by
    have hzR := hsub (ball_subset_closedBall hz)
    rw [hF_def, conjWirtingerDeriv_exp_neg_mul_apply_one (hg.differentiable one_ne_zero z)
      ((hf.differentiableOn one_ne_zero z hzR).differentiableAt (isOpen_ball.mem_nhds hzR)),
      (hga z (ball_subset_closedBall hz)).1, norm_mul]
    exact mul_le_mul (hexp (ball_subset_closedBall hz)).2 (hε z hzR) (norm_nonneg _)
      (Real.exp_pos _).le
  obtain ⟨k, hk, hFk⟩ := exists_analyticOnNhd_norm_sub_le_of_norm_conjWirtingerDeriv_apply_one_le
    (by linarith : ρ < (ρ + R) / 2) (hF.mono (ball_subset_ball hR'.le)) hdF
  refine ⟨F, k, hF, hk, ?_, fun z hz ↦ by simp [hF_def, hz], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · -- The factor `exp (-g)` does not change the winding number.
    have hfγ : ContDiff ℝ 1 (f ∘ circleMap c ρ) :=
      hf.comp_contDiff (contDiff_circleMap c ρ) fun θ ↦ hsphB.trans hsub (hsph θ)
    exact (Contour.windingNumber_exp_mul (hg.comp (contDiff_circleMap c ρ)).neg hfγ
      (congrArg Neg.neg (comp_circleMap_neg_pi g c ρ)) (comp_circleMap_neg_pi f c ρ)
      fun t _ ↦ norm_pos_iff.1 (hm₀.trans_le (hm _ (hsph t)))).symm
  · rw [hF_def, norm_mul]
    exact mul_le_mul (hexp (hsphB hz)).1 (hm z hz) hm₀.le (norm_nonneg _)
  · exact (hFk z hz).trans (by gcongr)

/-- Along the circle, a `C¹` function within `‖F‖` of a holomorphic `k` winds as often as `k` has
zeros inside. -/
private lemma windingNumber_comp_circleMap_eq_card_of_norm_sub_lt {F k : ℂ → ℂ} {c : ℂ}
    {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R) (hF : ContDiffOn ℝ 1 F (ball c R))
    (hk : AnalyticOnNhd ℂ k (closedBall c ρ)) (hlt : ∀ z ∈ sphere c ρ, ‖F z - k z‖ < ‖F z‖) :
    Contour.windingNumber (F ∘ circleMap c ρ) (-π) π 0 =
      Multiset.card (AnalyticOnNhd.zeroMultiset k (ball c ρ)) := by
  have hsph : ∀ θ, circleMap c ρ θ ∈ sphere c ρ := circleMap_mem_sphere c hρ
  have hk₀ : ∀ z ∈ sphere c ρ, k z ≠ 0 := fun z hz h ↦ by simpa [h] using hlt z hz
  rw [← Contour.windingNumber_comp_circleMap_eq_card_zeroMultiset hρ hk hk₀]
  have hFγ : ContDiff ℝ 1 (F ∘ circleMap c ρ) :=
    hF.comp_contDiff (contDiff_circleMap c ρ) fun θ ↦
      sphere_subset_ball hρR (hsph θ)
  have hkγ : ContDiff ℝ 1 (k ∘ circleMap c ρ) :=
    (hk.mono (by rw [abs_of_nonneg hρ]; exact sphere_subset_closedBall)).contDiff_comp_circleMap
  refine ((IsPiecewiseC1On.of_contDiffOn hFγ.contDiffOn).absolutelyContinuousOnInterval
    |>.windingNumber_eq_of_dist_lt_dist (IsPiecewiseC1On.of_contDiffOn
      hkγ.contDiffOn).absolutelyContinuousOnInterval
    (comp_circleMap_neg_pi F c ρ) (comp_circleMap_neg_pi k c ρ) fun t _ ↦ ?_).symm
  simpa [dist_eq_norm, norm_sub_rev] using hlt _ (hsph t)

/-- **A nearly holomorphic function winds nonnegatively.** Let `f` be `C¹` on the disc
`|z - c| < R` with `‖bar∂f - a f‖ ≤ ε` there, for a `C¹` coefficient `a` with `‖a‖ ≤ B`, and let
`‖f‖ ≥ m` on the circle `|z - c| = ρ`, `0 ≤ ρ < R`. If `4 R exp (8 R B) ε < m`, the image of the
circle under `f`, traversed once from the angle `-π`, winds around the origin a nonnegative number
of times. -/
theorem exists_nat_windingNumber_comp_circleMap_eq_of_norm_conjWirtingerDeriv_sub_mul_le
    {f a : ℂ → ℂ} {c : ℂ} {ρ R B ε m : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (hf : ContDiffOn ℝ 1 f (ball c R)) (ha : ContDiffOn ℝ 1 a (ball c R))
    (hB : ∀ z ∈ ball c R, ‖a z‖ ≤ B)
    (hε : ∀ z ∈ ball c R, ‖conjWirtingerDeriv f z 1 - a z * f z‖ ≤ ε)
    (hm : ∀ z ∈ sphere c ρ, m ≤ ‖f z‖) (hsmall : 4 * R * Real.exp (8 * R * B) * ε < m) :
    ∃ n : ℕ, Contour.windingNumber (f ∘ circleMap c ρ) (-π) π 0 = n := by
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans (hε c (mem_ball_self (hρ.trans_lt hρR)))
  have hm₀ : 0 < m := lt_of_le_of_lt (mul_nonneg (mul_nonneg (by linarith)
    (Real.exp_pos _).le) hε₀) hsmall
  obtain ⟨F, k, hF, hk, hfF, -, hFm, hFk⟩ := exists_exp_neg_mul hρ hρR hf ha hB hε hm hm₀
  refine ⟨_, hfF.trans (windingNumber_comp_circleMap_eq_card_of_norm_sub_lt hρ hρR hF hk
    fun z hz ↦ ?_)⟩
  exact ((hFk z (sphere_subset_closedBall hz)).trans_lt
    (mul_exp_mul_lt_exp_neg_mul hsmall)).trans_le (hFm z hz)

/-- **A nearly holomorphic function winds positively around its zeros.** Let `f` be `C¹` on the
disc `|z - c| < R` with `‖bar∂f - a f‖ ≤ ε` there, for a `C¹` coefficient `a` with `‖a‖ ≤ B`, let
`‖f‖ ≥ m` on the circle `|z - c| = ρ`, `ρ < R`, and let `f` vanish at a point inside the circle.
If `8 R exp (8 R B) ε < m`, the image of the circle under `f`, traversed once from the angle
`-π`, winds around the origin a positive number of times. -/
theorem exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_conjWirtingerDeriv_sub_mul_le
    {f a : ℂ → ℂ} {c z₀ : ℂ} {ρ R B ε m : ℝ} (hρR : ρ < R)
    (hf : ContDiffOn ℝ 1 f (ball c R)) (ha : ContDiffOn ℝ 1 a (ball c R))
    (hB : ∀ z ∈ ball c R, ‖a z‖ ≤ B)
    (hε : ∀ z ∈ ball c R, ‖conjWirtingerDeriv f z 1 - a z * f z‖ ≤ ε)
    (hm : ∀ z ∈ sphere c ρ, m ≤ ‖f z‖) (hz₀ : z₀ ∈ ball c ρ) (hfz₀ : f z₀ = 0)
    (hsmall : 8 * R * Real.exp (8 * R * B) * ε < m) :
    ∃ n : ℕ, 0 < n ∧ Contour.windingNumber (f ∘ circleMap c ρ) (-π) π 0 = n := by
  have hρ : 0 ≤ ρ := dist_nonneg.trans (mem_ball.1 hz₀).le
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans (hε c (mem_ball_self (hρ.trans_lt hρR)))
  have hm₀ : 0 < m := lt_of_le_of_lt (mul_nonneg (mul_nonneg (by linarith)
    (Real.exp_pos _).le) hε₀) hsmall
  obtain ⟨F, k, hF, hk, hfF, hF₀, hFm, hFk⟩ := exists_exp_neg_mul hρ hρR hf ha hB hε hm hm₀
  -- Shift `k` so that it vanishes at `z₀`; this at most doubles its distance from `F`.
  set k' : ℂ → ℂ := fun z ↦ k z - k z₀ with hk'_def
  have hk' : AnalyticOnNhd ℂ k' (closedBall c ρ) := hk.sub analyticOnNhd_const
  have hk'z₀ : ‖k z₀‖ ≤ 4 * R * (Real.exp (4 * R * B) * ε) := by
    simpa [hF₀ z₀ hfz₀] using hFk z₀ (ball_subset_closedBall hz₀)
  have hlt : ∀ z ∈ sphere c ρ, ‖F z - k' z‖ < ‖F z‖ := fun z hz ↦ by
    calc ‖F z - k' z‖ = ‖(F z - k z) + k z₀‖ := by rw [hk'_def]; ring_nf
      _ ≤ ‖F z - k z‖ + ‖k z₀‖ := norm_add_le _ _
      _ ≤ 8 * R * (Real.exp (4 * R * B) * ε) := by
          linarith [hFk z (sphere_subset_closedBall hz)]
      _ < Real.exp (-(4 * R * B)) * m := mul_exp_mul_lt_exp_neg_mul hsmall
      _ ≤ ‖F z‖ := hFm z hz
  refine ⟨_, ?_, hfF.trans (windingNumber_comp_circleMap_eq_card_of_norm_sub_lt hρ hρR hF hk'
    hlt)⟩
  have hk'₀ : ∀ z ∈ sphere c ρ, k' z ≠ 0 := fun z hz h ↦ by simpa [h] using hlt z hz
  exact Multiset.card_pos_iff_exists_mem.2
    ⟨z₀, (hk'.mem_zeroMultiset_iff hk'₀).2 ⟨hz₀, by simp [hk'_def]⟩⟩

end TauCeti
