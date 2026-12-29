/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
public import TauCeti.Topology.MetricSpace.Lipschitz.Extension
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Topology.MetricSpace.Lipschitz.Compact
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Smooth approximation retaining Lipschitz constants

Lipschitz functions on finite-dimensional real normed spaces admit uniform smooth
approximations with the same Lipschitz constant, including for Banach-valued functions.
For real data given only on a subset and valued in a fixed closed interval, the approximant
is defined on the entire space and stays in that interval. Thus both the derivative bound
and boundedness survive the local extension and smoothing used in manifold approximation.
For finite-dimensional values, data which are Lipschitz only on a neighbourhood of a compact set
have smooth approximations, uniformly close on the compact set, whose derivatives are bounded at
its points by the same Lipschitz constant, and by the smaller Lipschitz constants near each point
(`LipschitzOnWith.exists_contDiff_dist_lt_norm_fderiv_le_ball`,
`LipschitzOnWith.exists_seq_contDiff_tendstoUniformlyOn`). The local version
`IsCompact.exists_seq_contDiff_tendstoUniformlyOn_of_lipschitzOnWith` only needs a bound for the
Lipschitz constants near each point of the compact set.
`LipschitzWith.exists_seq_contDiff_lipschitzWith_tendsto` gives a pointwise approximation sequence
of bounded smooth real functions with the same Lipschitz constant and a common bound `|f| + 1`.
`Metric.exists_contDiff_lipschitzWith_sub_le_of_le_dist` separates two sets at distance at least `d`
by a smooth `1`-Lipschitz function: it is at least `d - ε` on one and at most `ε` on the other.
A curve which is only continuous on a compact interval is uniformly close there to a Lipschitz curve
(`ContinuousOn.exists_lipschitzOnWith_norm_sub_le_Icc`).

The construction combines Mathlib's McShane extension and normalized smooth bumps with
`LipschitzWith.normed_convolution`. Derivative bounds follow directly from Mathlib's
`norm_fderiv_le_of_lipschitz`.
`LipschitzWith.exists_contDiffBump_normed_convolution` also bounds the bump's outer radius,
so additional local properties can be proved for the same approximating convolution; for instance
`LipschitzWith.exists_contDiff_lipschitzWith_dist_lt_fderiv_eq_zero` gives approximations whose
differential vanishes wherever the function is constant on a ball of fixed radius. Applied to a
truncation, it gives smooth approximations
(`LipschitzWith.exists_contDiff_lipschitzWith_dist_max_min_lt_fderiv_eq_zero`) of the truncation
`max a (min w b)` of a Lipschitz function `w` whose differential vanishes off the strip
`{a < w < b}`.

## References

* D. Azagra, J. Ferrera, F. López-Mesas and Y. Rangel,
  *Smooth approximation of Lipschitz functions on Riemannian manifolds*,
  J. Math. Anal. Appl. 326 (2007), 1370–1378, Section 2.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped Convolution ContDiff NNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {K : ℝ≥0} {f : E → F}

/-- A Lipschitz function can be mollified with a normalized smooth bump of arbitrarily small
outer radius, retaining its Lipschitz constant and any prescribed strict uniform error. -/
theorem LipschitzWith.exists_contDiffBump_normed_convolution [MeasurableSpace E] [BorelSpace E]
    (hf : LipschitzWith K f) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ φ : ContDiffBump (0 : E), φ.rOut ≤ δ ∧
      ContDiff ℝ ∞ (φ.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] f) ∧
      LipschitzWith K (φ.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] f) ∧
      ∀ x, dist ((φ.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] f) x) (f x) < ε := by
  obtain ⟨r, hr, hbound⟩ := exists_pos_mul_lt hε (K : ℝ)
  have hρ : 0 < min δ r := lt_min hδ hr
  let φ : ContDiffBump (0 : E) :=
    ⟨min δ r / 2, min δ r, half_pos hρ, half_lt_self hρ⟩
  refine ⟨φ, min_le_left _ _, ?_, hf.normed_convolution φ, fun x ↦ ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hf.continuous.locallyIntegrable
  · exact (hf.dist_normed_convolution_le φ x).trans_lt
      ((mul_le_mul_of_nonneg_left (min_le_right δ r) K.coe_nonneg).trans_lt hbound)

/-- A Lipschitz function has smooth uniform approximations with exactly the same Lipschitz
bound. The domain may have dimension zero, and the function need not be bounded. -/
theorem LipschitzWith.exists_contDiff_lipschitzWith_dist_lt (hf : LipschitzWith K f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ LipschitzWith K g ∧ ∀ x, dist (g x) (f x) < ε := by
  borelize E
  obtain ⟨φ, -, hsmooth, hLip, herr⟩ := hf.exists_contDiffBump_normed_convolution one_pos hε
  exact ⟨φ.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] f, hsmooth, hLip, herr⟩

/-- A Lipschitz function has smooth uniform approximations with exactly the same Lipschitz bound
whose differential vanishes at every point `x` such that the function is constant on the ball of
radius `r` about `x`. -/
theorem LipschitzWith.exists_contDiff_lipschitzWith_dist_lt_fderiv_eq_zero (hf : LipschitzWith K f)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ LipschitzWith K g ∧ (∀ x, dist (g x) (f x) < ε) ∧
      ∀ x, (∀ y ∈ ball x r, f y = f x) → fderiv ℝ g x = 0 := by
  borelize E
  obtain ⟨φ, hφr, hsmooth, hLip, herr⟩ :=
    hf.exists_contDiffBump_normed_convolution (half_pos hr) hε
  refine ⟨φ.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] f, hsmooth, hLip, herr,
    fun x hx => ?_⟩
  -- On the ball of radius `r / 2` about `x`, the convolution only averages the constant `f x`.
  have hg : (φ.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] f) =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy
    have hfy : f y = f x := hx y (ball_subset_ball (half_le_self hr.le) hy)
    rw [← hfy]
    refine φ.normed_convolution_eq_right fun z hz => (hx z ?_).trans hfy.symm
    rw [mem_ball] at hy hz ⊢
    linarith [dist_triangle z y x, hz.trans_le hφr]
  rw [hg.fderiv_eq, fderiv_const_apply]

/-- A Lipschitz function `w` has smooth approximations of its truncation `max a (min w b)`, within
any `ε > 0`, with the same Lipschitz bound and whose differential vanishes off the strip
`{a < w < b}`. -/
theorem LipschitzWith.exists_contDiff_lipschitzWith_dist_max_min_lt_fderiv_eq_zero {w : E → ℝ}
    (hw : LipschitzWith K w) (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ LipschitzWith K g ∧
      (∀ x, dist (g x) (max a (min (w x) b)) < ε) ∧ ∀ x, w x ∉ Ioo a b → fderiv ℝ g x = 0 := by
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ 2 * η = ε := ⟨ε / 2, half_pos hε, by ring⟩
  set c : E → ℝ := fun x => max (a + η) (min (w x) (b - η))
  set r := η / (K + 1)
  have hKr : (K : ℝ) * r < η := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [K.coe_nonneg]
  obtain ⟨g, hsmooth, hLip, herr, hconst⟩ :=
    ((hw.min_const _).const_max _).exists_contDiff_lipschitzWith_dist_lt_fderiv_eq_zero
      (f := c) (r := r) (by positivity) hη
  -- On the ball of radius `r`, `w` moves by less than `η`.
  have hnear (x z : E) (hz : z ∈ ball x r) : |w z - w x| < η := by
    refine (hw.dist_le_mul z x).trans_lt (lt_of_le_of_lt ?_ hKr)
    exact mul_le_mul_of_nonneg_left (mem_ball.1 hz).le K.coe_nonneg
  refine ⟨g, hsmooth, hLip, fun x => ?_, fun x hx => ?_⟩
  · refine (dist_triangle _ (c x) _).trans_lt ?_
    have h₁ : dist (c x) (max a (min (w x) b)) ≤ η := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp [abs_of_pos hη]) ?_)
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp [hη.le]) ?_)
      simp [abs_of_pos hη]
    linarith [herr x, hηε]
  · -- Off the strip, the truncation `c` is constant on the ball of radius `r` about `x`.
    refine hconst x fun z hz => ?_
    have h := abs_lt.1 (hnear x z hz)
    rcases not_and_or.1 hx with hxa | hxb
    · replace hxa := not_lt.1 hxa
      have hz : min (w z) (b - η) ≤ a + η := (min_le_left _ _).trans (by linarith)
      have hx : min (w x) (b - η) ≤ a + η := (min_le_left _ _).trans (by linarith)
      simp only [c, max_eq_left hz, max_eq_left hx]
    · replace hxb := not_lt.1 hxb
      simp only [c, min_eq_right (by linarith : b - η ≤ w z),
        min_eq_right (by linarith : b - η ≤ w x)]

/-- Bounded real Lipschitz data on any subset have globally defined smooth approximations
with the same Lipschitz bound and the same closed interval of values.

No openness, closedness or nonemptiness is required of the subset. -/
theorem LipschitzOnWith.exists_contDiff_lipschitzWith_mem_Icc_dist_lt {f : E → ℝ} {s : Set E}
    (hf : LipschitzOnWith K f s) {a b : ℝ} (hab : a ≤ b)
    (hmem : ∀ x ∈ s, f x ∈ Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ LipschitzWith K g ∧
      (∀ x, g x ∈ Icc a b) ∧ ∀ x ∈ s, dist (g x) (f x) < ε := by
  obtain ⟨u, hu, heq, hub⟩ := hf.extend_real_mem_Icc hab hmem
  borelize E
  obtain ⟨ρ, -, hsmooth, hLip, herr⟩ := hu.exists_contDiffBump_normed_convolution one_pos hε
  let g := ρ.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] u
  have hi : ConvolutionExists (ρ.normed Measure.addHaar) u (lsmul ℝ ℝ) Measure.addHaar :=
    ρ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) ρ.integrable_normed.locallyIntegrable hu.continuous
  refine ⟨g, hsmooth, hLip, ?_, ?_⟩
  · intro x
    exact ⟨le_convolution_lsmul_of_forall_le ρ.support_normed_eq.subset
        ρ.nonneg_normed ρ.integral_normed (hi x) (fun y _ => (hub y).1),
      convolution_lsmul_le_of_forall_le ρ.support_normed_eq.subset
        ρ.nonneg_normed ρ.integral_normed (hi x) (fun y _ => (hub y).2)⟩
  · intro x hx
    rw [heq hx]
    exact herr x

/-- Two sets `s` and `t` at distance at least `d` are separated by a smooth `1`-Lipschitz function
with values in `[0, max d 0]` that is at least `d - ε` on `s` and at most `ε` on `t`. -/
theorem Metric.exists_contDiff_lipschitzWith_sub_le_of_le_dist {s t : Set E} {d : ℝ}
    (hst : ∀ x ∈ s, ∀ y ∈ t, d ≤ dist x y) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ LipschitzWith 1 φ ∧ (∀ x, φ x ∈ Icc 0 (max d 0)) ∧
      (∀ x ∈ s, d - ε ≤ φ x) ∧ ∀ x ∈ t, φ x ≤ ε := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact ⟨fun _ ↦ max d 0, contDiff_const, LipschitzWith.const' _,
      fun _ ↦ right_mem_Icc.2 (le_max_right d 0), fun _ _ ↦ by linarith [le_max_left d 0],
      fun _ hx ↦ absurd hx (notMem_empty _)⟩
  -- Approximate the truncated distance `min (max d 0) (infDist · t)`.
  obtain ⟨φ, hφ, hφL, hφI, hφε⟩ :=
    (((lipschitz_infDist_pt t).const_min (max d 0)).lipschitzOnWith
      (s := univ)).exists_contDiff_lipschitzWith_mem_Icc_dist_lt (le_max_right d 0)
      (fun x _ ↦ ⟨le_min (le_max_right d 0) infDist_nonneg, min_le_left _ _⟩) hε
  simp only [mem_univ, Real.dist_eq, abs_lt, forall_const] at hφε
  refine ⟨φ, hφ, hφL, hφI, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hd : max d 0 ≤ infDist x t :=
      (le_infDist ht).2 fun y hy ↦ max_le (hst x hx y hy) dist_nonneg
    have := (hφε x).1
    rw [min_eq_left hd] at this
    linarith [le_max_left d 0]
  · have := (hφε x).2
    rw [infDist_zero_of_mem hx, min_eq_right (le_max_right d 0)] at this
    linarith

/-- A `K`-Lipschitz function is the pointwise limit of smooth functions `g n` with values in
`[-n, n]`, Lipschitz constant `K`, and `|g n| ≤ |f| + 1`. -/
theorem LipschitzWith.exists_seq_contDiff_lipschitzWith_tendsto {f : E → ℝ}
    (hf : LipschitzWith K f) :
    ∃ g : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n x, |g n x| ≤ n) ∧
      (∀ n, LipschitzWith K (g n)) ∧ (∀ n x, |g n x| ≤ |f x| + 1) ∧
      ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
  have H (n : ℕ) := (hf.lipschitzOnWith (s := {x | f x ∈ Icc (-(n : ℝ)) n}))
    |>.exists_contDiff_lipschitzWith_mem_Icc_dist_lt (neg_le_self n.cast_nonneg) (fun _ hx ↦ hx)
      (Nat.one_div_pos_of_nat (n := n))
  choose g hgs hgK hgI hgf using H
  have hclose {n : ℕ} {x : E} (hx : |f x| ≤ n) : |g n x - f x| ≤ 1 / ((n : ℝ) + 1) := by
    rw [← Real.dist_eq]; exact (hgf n x (abs_le.1 hx)).le
  refine ⟨g, hgs, fun n x ↦ abs_le.2 (hgI n x), hgK,
    fun n x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : |f x| ≤ n
    · have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
      linarith [abs_sub_abs_le_abs_sub (g n x) (f x), hclose hx]
    · linarith [abs_le.2 (hgI n x), not_le.1 hx]
  · obtain ⟨N, hN⟩ := exists_nat_ge |f x|
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.dist_eq]
    exact hclose (hN.trans (Nat.cast_le.2 hn))

/-- A map which is Lipschitz on a neighbourhood of a compact set `s` has smooth approximations,
uniformly close on `s`, whose derivative at each `x ∈ s` is bounded by every Lipschitz constant of
the map on the ball of radius `δ` about `x`. -/
theorem LipschitzOnWith.exists_contDiff_dist_lt_norm_fderiv_le_ball [FiniteDimensional ℝ F]
    {s U : Set E} (hf : LipschitzOnWith K f U) (hs : IsCompact s) (hU : U ∈ 𝓝ˢ s) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ (∀ x ∈ s, dist (g x) (f x) < ε) ∧
      ∀ x ∈ s, ∀ L : ℝ≥0, LipschitzOnWith L f (ball x δ) → ‖fderiv ℝ g x‖ ≤ L := by
  obtain ⟨G, hG, hGf⟩ := hf.extend_finite_dimension
  obtain ⟨r, hr, hrU⟩ := hs.exists_thickening_subset_open isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 hU)
  have hρ : 0 < min r δ / 2 := half_pos (lt_min hr hδ)
  borelize E
  obtain ⟨φ, hφ, hsmooth, -, herr⟩ := hG.exists_contDiffBump_normed_convolution hρ hε
  refine ⟨_, hsmooth, fun x hx ↦ ?_, fun x hx L hL ↦ ?_⟩
  · rw [hGf (interior_subset (hrU (self_subset_thickening hr s hx)))]
    exact herr x
  -- Near `x`, the mollification only sees values of `G` in `ball x (min r δ)`, where `G = f`.
  · have hmem {y t : E} (hy : y ∈ ball x (min r δ / 2)) (ht : t ∈ ball (0 : E) φ.rOut) :
        y - t ∈ ball x (min r δ) := by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      rw [mem_ball_zero_iff] at ht
      calc ‖y - t - x‖ ≤ ‖y - x‖ + ‖t‖ := by
            simpa only [sub_right_comm] using _root_.norm_sub_le (y - x) t
        _ < min r δ := by linarith
    have hGf' {z : E} (hz : z ∈ ball x (min r δ)) : G z = f z :=
      (hGf (interior_subset (hrU (ball_subset_thickening hx r
        (ball_subset_ball (min_le_left _ _) hz))))).symm
    refine norm_fderiv_le_of_lipschitzOn ℝ (ball_mem_nhds x hρ)
      (LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_)
    refine φ.dist_normed_convolution_le_of_dist_sub_le hG.continuous fun t ht ↦ ?_
    rw [hGf' (hmem hy ht), hGf' (hmem hz ht), ← dist_sub_right y z t]
    exact hL.dist_le_mul _ (ball_subset_ball (min_le_right _ _) (hmem hy ht)) _
      (ball_subset_ball (min_le_right _ _) (hmem hz ht))

/-- Data with values in a finite-dimensional space which are `K`-Lipschitz on a neighbourhood `U`
of a compact set `s` have smooth approximations, uniformly close on `s`, whose derivatives are
bounded by `K` at every point of `s`. Outside `U` the data are arbitrary. -/
theorem LipschitzOnWith.exists_contDiff_dist_lt_norm_fderiv_le [FiniteDimensional ℝ F]
    {s U : Set E} (hf : LipschitzOnWith K f U) (hs : IsCompact s) (hU : U ∈ 𝓝ˢ s) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ (∀ x ∈ s, dist (g x) (f x) < ε) ∧
      ∀ x ∈ s, ‖fderiv ℝ g x‖ ≤ K := by
  obtain ⟨r, hr, hrU⟩ := hs.exists_thickening_subset_open isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 hU)
  obtain ⟨g, hg, hgf, hgL⟩ := hf.exists_contDiff_dist_lt_norm_fderiv_le_ball hs hU hε hr
  exact ⟨g, hg, hgf, fun x hx ↦ hgL x hx K
    (hf.mono ((ball_subset_thickening hx r).trans (hrU.trans interior_subset)))⟩

/-- Data with values in a finite-dimensional space which are `K`-Lipschitz on a neighbourhood `U`
of a compact set `s` are the uniform limit on `s` of smooth maps `g j` whose derivatives are bounded
by `K` at every point of `s`. Moreover, at each `x ∈ s`, every Lipschitz constant of the data near
`x` bounds the derivative of `g j` at `x` for large `j`. -/
theorem LipschitzOnWith.exists_seq_contDiff_tendstoUniformlyOn [FiniteDimensional ℝ F]
    {s U : Set E} (hf : LipschitzOnWith K f U) (hs : IsCompact s) (hU : U ∈ 𝓝ˢ s) :
    ∃ g : ℕ → E → F, (∀ j, ContDiff ℝ ∞ (g j)) ∧ TendstoUniformlyOn g f atTop s ∧
      (∀ j, ∀ x ∈ s, ‖fderiv ℝ (g j) x‖ ≤ K) ∧
      ∀ x ∈ s, ∀ L : ℝ≥0, ∀ V ∈ 𝓝 x, LipschitzOnWith L f V →
        ∀ᶠ j in atTop, ‖fderiv ℝ (g j) x‖ ≤ L := by
  obtain ⟨r, hr, hrU⟩ := hs.exists_thickening_subset_open isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 hU)
  have hpos (j : ℕ) : 0 < min r (1 / ((j : ℝ) + 1)) := lt_min hr Nat.one_div_pos_of_nat
  choose g hg hgf hgL using fun j : ℕ ↦
    hf.exists_contDiff_dist_lt_norm_fderiv_le_ball hs hU (Nat.one_div_pos_of_nat (n := j)) (hpos j)
  refine ⟨g, hg, Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_, fun j x hx ↦ hgL j x hx K ?_,
    fun x hx L V hV hL ↦ ?_⟩
  · filter_upwards [(tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 ε hε]
      with j hj x hx
    rw [dist_comm]
    exact (hgf j x hx).trans hj
  · exact hf.mono ((ball_subset_ball (min_le_left _ _)).trans
      ((ball_subset_thickening hx r).trans (hrU.trans interior_subset)))
  · obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
    filter_upwards [(tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 δ hδ] with j hj
    exact hgL j x hx L (hL.mono
      ((ball_subset_ball ((min_le_right _ _).trans hj.le)).trans hδV))

/-- **Smooth approximation with local Lipschitz constants**: let `s` be compact, and let `ρ` be such
that, for every `x ∈ s`, every `L > ρ x` is a Lipschitz constant of `f` near `x`. Then `f` is the
uniform limit on `s` of smooth maps `g j` within any given `δ > 0` of `f` on `s`, whose derivatives
are uniformly bounded on `s`, and at each `x ∈ s` are bounded by any given `L > ρ x` for large `j`.
-/
theorem IsCompact.exists_seq_contDiff_tendstoUniformlyOn_of_lipschitzOnWith [FiniteDimensional ℝ F]
    {s : Set E} (hs : IsCompact s) {ρ : E → ℝ≥0}
    (hf : ∀ x ∈ s, ∀ L : ℝ≥0, ρ x < L → ∃ V ∈ 𝓝 x, LipschitzOnWith L f V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℝ≥0) (g : ℕ → E → F), (∀ j, ContDiff ℝ ∞ (g j)) ∧ TendstoUniformlyOn g f atTop s ∧
      (∀ j, ∀ x ∈ s, ‖fderiv ℝ (g j) x‖ ≤ M) ∧ (∀ j, ∀ x ∈ s, ‖g j x - f x‖ ≤ δ) ∧
      ∀ x ∈ s, ∀ L : ℝ≥0, ρ x < L → ∀ᶠ j in atTop, ‖fderiv ℝ (g j) x‖ ≤ L := by
  obtain ⟨M, U, hU, hfU⟩ := hs.exists_mem_nhdsSet_lipschitzOnWith fun x hx ↦
    ⟨ρ x + 1, hf x hx _ (lt_add_one _)⟩
  obtain ⟨g, hg, hgf, hgM, hgρ⟩ := hfU.exists_seq_contDiff_tendstoUniformlyOn hs hU
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hgf δ hδ)
  refine ⟨M, fun j ↦ g (j + N), fun j ↦ hg _, Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
      (tendsto_add_atTop_nat N).eventually (Metric.tendstoUniformlyOn_iff.1 hgf ε hε),
    fun j ↦ hgM _, fun j x hx ↦ ?_, fun x hx L hL ↦ ?_⟩
  · rw [← dist_eq_norm, dist_comm]
    exact (hN _ (Nat.le_add_left N j) x hx).le
  · obtain ⟨V, hV, hfV⟩ := hf x hx L hL
    exact (tendsto_add_atTop_nat N).eventually (hgρ x hx L V hV hfV)

/-- A curve which is continuous on a compact interval is uniformly close, on this interval, to a
curve which is Lipschitz there. -/
theorem ContinuousOn.exists_lipschitzOnWith_norm_sub_le_Icc {B : ℝ → F} {a b : ℝ}
    (hB : ContinuousOn B (Icc a b)) {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ → F, ∃ q : ℝ≥0, LipschitzOnWith q A (Icc a b) ∧ ∀ t ∈ Icc a b, ‖A t - B t‖ ≤ η := by
  rcases lt_or_ge b a with hab | hab
  · exact ⟨B, 0, by simp [Icc_eq_empty_of_lt hab]⟩
  have huc : UniformContinuous fun t ↦ B (projIcc a b hab t) :=
    (CompactSpace.uniformContinuous_of_continuous hB.domRestrict).comp
      (LipschitzWith.projIcc hab).uniformContinuous
  obtain ⟨A, hA, hAB⟩ := huc.exists_contDiff_dist_le hη
  obtain ⟨q, hq⟩ := ((hA.of_le (by simp)).locallyLipschitz.locallyLipschitzOn
    (s := Icc a b)).exists_lipschitzOnWith_of_compact isCompact_Icc
  refine ⟨A, q, hq, fun t ht ↦ ?_⟩
  simpa only [projIcc_of_mem hab ht, dist_eq_norm] using (hAB t).le
