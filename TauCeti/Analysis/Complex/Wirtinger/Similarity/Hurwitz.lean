/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.Wirtinger.Leibniz
import TauCeti.Analysis.Complex.Wirtinger.Similarity.Basic

/-!
# Hurwitz's theorem for nearly holomorphic sections

Let `f` be a `C¹` function on a disc `|z - c| < R` which nearly solves a scalar Cauchy–Riemann
equation `bar∂f = a f`:

`‖bar∂f - a f‖ ≤ ε`,  `‖a‖ ≤ B`,  `‖f‖ ≤ M`.

If `f` is small at the centre but has no zeros near it, then `f` is small on every smaller disc:
for each `δ > 0` there is `ε > 0`, depending only on `δ`, `B`, `M` and the radii, such that
`‖f c‖ ≤ ε` and `f ≠ 0` on `|z - c| < ρ` imply `‖f‖ ≤ δ` on `|z - c| ≤ R'`
(`TauCeti.exists_forall_norm_le_of_norm_conjWirtingerDeriv_sub_mul_le`). Read in the other
direction, a nearly holomorphic function of size at least `δ` somewhere on the disc, and very small
at the centre, has a zero near the centre. The function `f` need not be close to `0` for this:
only its defect `ε` is small, and the coefficient `a` is of size one.

The motivating case is a section `α` of a Hermitian line with a unitary connection `d + A` on a
disc, where `bar∂_A α = bar∂α + A^{0,1} α`. In Taubes's analysis of the large-parameter
Seiberg–Witten equations this statement, on discs of size `r^(-1/2)`, says that `α` can only be
small near its zeros, or be small on a whole ball.

The proof is by compactness. A bounded integrating factor `exp (-g)` brings `f` within `O(ε)` of a
holomorphic function on smaller discs
(`TauCeti.exists_contDiff_analyticOnNhd_norm_exp_neg_mul_sub_le`). Along a sequence of
counterexamples with `ε → 0` these holomorphic functions converge, by Montel's theorem, to a
holomorphic limit which vanishes at the centre. The limit is also that of the zero-free functions
`exp (-g) f`, so it vanishes identically near the centre by Hurwitz's theorem for continuous
approximants, and then on the whole disc by unique continuation.

## References

* I. N. Vekua, *Generalized Analytic Functions*, Pergamon, 1962, Chapter III (the similarity
  principle).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §4.
-/

public section

open Complex Filter Metric Set Topology

namespace TauCeti

/-- The sequence `C / (n + 1)` tends to `0`. -/
private lemma tendsto_const_div_add_one (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simpa [div_eq_mul_one_div C] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C

/-- An integrating factor `exp (-w)` with `‖w‖ ≤ b` is bounded above and below. -/
private lemma norm_exp_neg_le_and_inv_le {w : ℂ} {b : ℝ} (h : ‖w‖ ≤ b) :
    ‖exp (-w)‖ ≤ Real.exp b ∧ (Real.exp b)⁻¹ ≤ ‖exp (-w)‖ := by
  refine ⟨(norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (by rwa [norm_neg])), ?_⟩
  rw [norm_exp, neg_re, ← Real.exp_neg]
  exact Real.exp_le_exp.2 (neg_le_neg ((re_le_norm w).trans h))

/-- **A locally uniform limit of zero-free functions close to holomorphic ones.** On a disc let
`k n` be holomorphic and locally bounded, uniformly in `n`, and let `F n` be continuous and within
`C / (n + 1)` of `k n`. If `F n` has no zeros on a smaller concentric disc and tends to `0` at the
centre, then a subsequence of `F n` tends to `0` uniformly on every compact subset of the disc. -/
private theorem exists_strictMono_tendstoLocallyUniformlyOn_zero {F k : ℕ → ℂ → ℂ} {ρ R C : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hF : ∀ n, ContinuousOn (F n) (ball 0 R))
    (hk : ∀ n, DifferentiableOn ℂ (k n) (ball 0 R)) (hkb : IsLocallyBoundedOn k (ball 0 R))
    (hFk : ∀ n, ∀ z ∈ ball (0 : ℂ) R, ‖F n z - k n z‖ ≤ C / (n + 1))
    (hF₀ : Tendsto (fun n ↦ F n 0) atTop (𝓝 0)) (hne : ∀ n, ∀ z ∈ ball (0 : ℂ) ρ, F n z ≠ 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n ↦ F (φ n)) 0 atTop (ball 0 R) := by
  obtain ⟨φ, h, hφ, hh, hconv⟩ := montel isOpen_ball hk hkb
  have hlim : Tendsto (fun n : ℕ ↦ C / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_const_div_add_one C).comp hφ.tendsto_atTop
  -- The functions `F (φ n)` have the same limit `h`.
  have hdiff : TendstoLocallyUniformlyOn (fun n z ↦ F (φ n) z - k (φ n) z) 0 atTop (ball 0 R) := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn (Metric.tendstoUniformlyOn_iff.2 ?_)
    intro ε hε
    filter_upwards [hlim.eventually_lt_const hε] with n hn z hz
    simpa [dist_eq_norm, norm_sub_rev] using (hFk (φ n) z hz).trans_lt hn
  have hFh : TendstoLocallyUniformlyOn (fun n ↦ F (φ n)) h atTop (ball 0 R) := by
    simpa [Pi.add_def] using hdiff.add hconv
  have h0R : (0 : ℂ) ∈ ball 0 R := mem_ball_self (hρ.trans_le hρR)
  have hh₀ : h 0 = 0 := tendsto_nhds_unique (hFh.tendsto_at h0R) (hF₀.comp hφ.tendsto_atTop)
  -- By Hurwitz's theorem `h` vanishes near the centre, hence everywhere.
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 R := ball_subset_ball hρR
  have hzero : ∀ z ∈ ball (0 : ℂ) ρ, h z = 0 :=
    (hurwitz_of_continuousOn_of_eq_mul (u := 1) (h := h) isOpen_ball
      (convex_ball _ _).isPreconnected continuousOn_const (by simp) (hh.mono hsub) (by simp)
      (hFh.mono hsub) (Frequently.of_forall fun n ↦ ⟨(hF (φ n)).mono hsub, hne (φ n)⟩)).resolve_left
      fun H ↦ H 0 (mem_ball_self hρ) hh₀
  have hh0 : EqOn h 0 (ball 0 R) :=
    (hh.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected h0R (eventually_of_mem (ball_mem_nhds 0 hρ) hzero)
  exact ⟨φ, hφ, hFh.congr_right hh0⟩

/-- The case of discs centred at the origin. -/
private theorem exists_forall_norm_le_of_norm_conjWirtingerDeriv_sub_mul_le_zero
    {R R' ρ B M δ : ℝ} (hR' : R' < R) (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ f a : ℂ → ℂ, ContDiffOn ℝ 1 f (ball 0 R) → ContDiffOn ℝ 1 a (ball 0 R) →
      (∀ z ∈ ball 0 R, ‖a z‖ ≤ B) → (∀ z ∈ ball 0 R, ‖f z‖ ≤ M) →
      (∀ z ∈ ball 0 R, ‖conjWirtingerDeriv f z 1 - a z * f z‖ ≤ ε) →
      (∀ z ∈ ball 0 ρ, f z ≠ 0) → ‖f 0‖ ≤ ε → ∀ z ∈ closedBall 0 R', ‖f z‖ ≤ δ := by
  by_contra! H
  -- A sequence of counterexamples with `ε = 1 / (n + 1)`.
  choose f a hf ha hB hM hε hne hf₀ z hz hfz using
    fun n : ℕ ↦ H (1 / ((n : ℝ) + 1)) (by positivity)
  have hR'₀ : 0 ≤ R' := dist_nonneg.trans (hz 0)
  set R₁ := (R' + R) / 2
  have hR₁ : R' < R₁ ∧ R₁ < R := by constructor <;> simp only [R₁] <;> linarith
  have hsub : closedBall (0 : ℂ) R₁ ⊆ ball 0 R := closedBall_subset_ball hR₁.2
  -- The integrating factors and the holomorphic approximations.
  choose g k hg hk hgk using fun n ↦
    exists_contDiff_analyticOnNhd_norm_exp_neg_mul_sub_le hR₁.2 (hf n) (ha n) (hB n) (hε n)
  set F : ℕ → ℂ → ℂ := fun n z ↦ exp (-g n z) * f n z with hF_def
  set E := Real.exp (4 * R * B)
  have hE (n : ℕ) (w : ℂ) (hw : w ∈ closedBall 0 R₁) :=
    norm_exp_neg_le_and_inv_le (hgk n w hw).1
  have hE₀ : 0 < E := Real.exp_pos _
  have h0R₁ : (0 : ℂ) ∈ closedBall 0 R₁ := mem_closedBall_self (hR'₀.trans hR₁.1.le)
  have hFM (n : ℕ) (w : ℂ) (hw : w ∈ closedBall 0 R₁) {m : ℝ} (hm : ‖f n w‖ ≤ m) :
      ‖F n w‖ ≤ E * m := by
    rw [hF_def, norm_mul]
    exact mul_le_mul (hE n w hw).1 hm (norm_nonneg _) hE₀.le
  have hFk (n : ℕ) (w : ℂ) (hw : w ∈ ball 0 R₁) : ‖F n w - k n w‖ ≤ 4 * R * E / (n + 1) :=
    (hgk n w (ball_subset_closedBall hw)).2.trans_eq (by ring)
  obtain ⟨φ, -, hconv⟩ := exists_strictMono_tendstoLocallyUniformlyOn_zero (F := F) (k := k)
    (ρ := min ρ R₁) (lt_min hρ (hR'₀.trans_lt hR₁.1)) (min_le_right _ _)
    (fun n ↦ ((hg n).continuous.neg.cexp.continuousOn).mul
      ((hf n).continuousOn.mono (ball_subset_closedBall.trans hsub)))
    (fun n ↦ ((hk n).mono ball_subset_closedBall).differentiableOn)
    (isLocallyBoundedOn_def.2 fun K hK _ ↦ ⟨E * M + 4 * R * E, fun n w hw ↦ by
      have h₁ := hFM n w (ball_subset_closedBall (hK hw))
        (hM n w (hsub (ball_subset_closedBall (hK hw))))
      have h₂ : 4 * R * E / (n + 1) ≤ 4 * R * E :=
        div_le_self (mul_nonneg (by linarith) hE₀.le) (by simp)
      have h₃ := norm_sub_norm_le (k n w) (F n w)
      rw [norm_sub_rev] at h₃
      linarith [hFk n w (hK hw)]⟩)
    hFk
    (squeeze_zero_norm (fun n ↦ (hFM n 0 h0R₁ (hf₀ n)).trans_eq (mul_one_div _ _))
      (tendsto_const_div_add_one E))
    fun n w hw ↦ mul_ne_zero (exp_ne_zero _) (hne n w (ball_subset_ball (min_le_left _ _) hw))
  -- On the compact disc of radius `R'` the convergence is uniform, but `‖F n (z n)‖ > E⁻¹ δ`.
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hconv _
    (closedBall_subset_ball hR₁.1) (isCompact_closedBall (0 : ℂ) R')
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hunif (E⁻¹ * δ) (by positivity)).exists
  have hlt := hn (z (φ n)) (hz (φ n))
  rw [Pi.zero_apply, dist_zero_left, hF_def, norm_mul] at hlt
  exact absurd hlt (not_lt.2 (mul_le_mul
    (hE _ _ (closedBall_subset_closedBall hR₁.1.le (hz (φ n)))).2 (hfz (φ n)).le hδ.le
    (norm_nonneg _)))

/-- **A nearly holomorphic function that is small but nonzero near a point is small on discs.**
Given radii `R' < R` and `ρ > 0`, bounds `B` and `M`, and `δ > 0`, there is `ε > 0` with the
following property. Let `f` be `C¹` on a disc `|z - c| < R` with `‖f‖ ≤ M` and
`‖bar∂f - a f‖ ≤ ε` there, for a `C¹` coefficient `a` with `‖a‖ ≤ B`. If `f` has no zeros on
`|z - c| < ρ` and `‖f c‖ ≤ ε`, then `‖f‖ ≤ δ` on `|z - c| ≤ R'`.

For `ε = 0` and a sequence of such `f` this is Hurwitz's theorem: a limit of zero-free solutions
which vanishes at `c` vanishes identically. -/
theorem exists_forall_norm_le_of_norm_conjWirtingerDeriv_sub_mul_le {R R' ρ : ℝ} (B M : ℝ) {δ : ℝ}
    (hR' : R' < R) (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (c : ℂ) (f a : ℂ → ℂ), ContDiffOn ℝ 1 f (ball c R) → ContDiffOn ℝ 1 a (ball c R) →
      (∀ z ∈ ball c R, ‖a z‖ ≤ B) → (∀ z ∈ ball c R, ‖f z‖ ≤ M) →
      (∀ z ∈ ball c R, ‖conjWirtingerDeriv f z 1 - a z * f z‖ ≤ ε) →
      (∀ z ∈ ball c ρ, f z ≠ 0) → ‖f c‖ ≤ ε → ∀ z ∈ closedBall c R', ‖f z‖ ≤ δ := by
  obtain ⟨ε, hε, h⟩ := exists_forall_norm_le_of_norm_conjWirtingerDeriv_sub_mul_le_zero (B := B)
    (M := M) hR' hρ hδ
  refine ⟨ε, hε, fun c f a hf ha hB hM hfε hne hfc z hz ↦ ?_⟩
  -- Translate the centre to the origin.
  have hmem {s : ℝ} {w : ℂ} (hw : w ∈ ball 0 s) : c + w ∈ ball c s := by simpa using hw
  have htr : ContDiff ℝ 1 fun w : ℂ ↦ c + w := contDiff_const.add contDiff_id
  have hd (w : ℂ) :
      conjWirtingerDeriv (fun w ↦ f (c + w)) w 1 = conjWirtingerDeriv f (c + w) 1 := by
    simp only [conjWirtingerDeriv_apply, fderiv_comp_add_left]
  simpa using h (fun w ↦ f (c + w)) (fun w ↦ a (c + w))
    (hf.comp htr.contDiffOn fun w hw ↦ hmem hw) (ha.comp htr.contDiffOn fun w hw ↦ hmem hw)
    (fun w hw ↦ hB _ (hmem hw)) (fun w hw ↦ hM _ (hmem hw))
    (fun w hw ↦ by rw [hd]; exact hfε _ (hmem hw)) (fun w hw ↦ hne _ (hmem hw)) (by simpa using hfc)
    (z - c) (by simpa [dist_eq_norm] using hz)

end TauCeti
