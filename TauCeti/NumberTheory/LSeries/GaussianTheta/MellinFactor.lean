/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.GaussianTheta.Basic

import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor

/-!
# The Gaussian Mellin factor on vertical strips

The Mellin transform of the even or odd Gaussian is half the corresponding shifted real
archimedean gamma factor. It is holomorphic and nonzero on its half-plane of convergence.
On any closed vertical strip in this half-plane, its norm is bounded by the larger of its two
real endpoint norms. In particular the bound on `1/2 ≤ re s ≤ 2` is independent of the height,
as needed when applying three-lines interpolation to mollified Dirichlet L-functions.

## Reference

`lsernau/grh-lean`, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
`grh/src/Lib/Analytic/DirichletTheta.lean` (`New.gaussianMellin_eq`, the strip bound in
`New.gaussianMellin_differentiableOn_and_bdd`, and `New.exists_pos_le_norm_gaussianMellin`).
-/

public section

open Complex Set

namespace TauCeti

variable {j : Fin 2} {s : ℂ}

/-- The Gaussian Mellin factor has no zeros on its half-plane of convergence. -/
theorem gaussianMellin_ne_zero (hs : -(j.val : ℝ) < s.re) : gaussianMellin j s ≠ 0 := by
  rw [gaussianMellin_eq_Gammaℝ_div_two hs]
  exact div_ne_zero (Gammaℝ_ne_zero_of_re_pos (by simp; linarith)) two_ne_zero

/-- The Gaussian Mellin factor is holomorphic on its half-plane of convergence. -/
theorem analyticOnNhd_gaussianMellin (j : Fin 2) :
    AnalyticOnNhd ℂ (gaussianMellin j) {z | -(j.val : ℝ) < z.re} := by
  have hopen : IsOpen {z : ℂ | -(j.val : ℝ) < z.re} :=
    isOpen_lt continuous_const continuous_re
  refine AnalyticOnNhd.congr hopen (f := fun z ↦ Gammaℝ (z + j.val) / 2) ?_ ?_
  · intro z hz
    have hz' : -(j.val : ℝ) < z.re := hz
    have hΓ := analyticAt_Gammaℝ_of_ne_zero
      (Gammaℝ_ne_zero_of_re_pos (s := z + j.val) (by simp; linarith))
    have hshift : AnalyticAt ℂ (fun w : ℂ ↦ w + j.val) z := by fun_prop
    exact (hΓ.comp (f := fun w : ℂ ↦ w + j.val) (x := z) hshift).div_const
  · intro z hz
    exact (gaussianMellin_eq_Gammaℝ_div_two hz).symm

/-- The largest norm of the Gaussian Mellin factor on a closed strip within the convergence
half-plane is attained at one of the two real endpoints. -/
theorem norm_gaussianMellin_le_max {a b : ℝ} (ha : -(j.val : ℝ) < a) (hs : s.re ∈ Icc a b) :
    ‖gaussianMellin j s‖ ≤ max ‖gaussianMellin j (a : ℂ)‖ ‖gaussianMellin j (b : ℂ)‖ := by
  have hb := ha.trans_le (hs.1.trans hs.2)
  rw [gaussianMellin_eq_Gammaℝ_div_two (ha.trans_le hs.1),
    gaussianMellin_eq_Gammaℝ_div_two (by simpa using ha),
    gaussianMellin_eq_Gammaℝ_div_two (by simpa using hb)]
  simp only [Complex.norm_div, norm_ofNat, ← ofReal_natCast, ← ofReal_add,
    max_div_div_right (zero_le_two : 0 ≤ (2 : ℝ))]
  have hΓ : (s + (j.val : ℂ)).re ∈ Icc (a + j.val) (b + j.val) := by
    simpa only [add_re, natCast_re, mem_Icc, add_le_add_iff_right] using hs
  exact div_le_div_of_nonneg_right
    (norm_Gammaℝ_le_max_of_re_mem_Icc (by linarith) hΓ) zero_le_two

/-- A compact subset of the half-plane of convergence carries a positive lower bound for
the Gaussian Mellin factor: the factor is continuous and zero-free there, so its norm attains
a positive minimum on any nonempty such set. -/
theorem exists_pos_le_norm_gaussianMellin_of_isCompact {K : Set ℂ} (hK : IsCompact K)
    (hsub : ∀ s ∈ K, -(j.val : ℝ) < s.re) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ K, c ≤ ‖gaussianMellin j s‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun s hs => (Set.notMem_empty s hs).elim⟩
  · have hcont : ContinuousOn (fun s => ‖gaussianMellin j s‖) K :=
      ((analyticOnNhd_gaussianMellin j).continuousOn.norm).mono hsub
    obtain ⟨s₀, hs₀, hmin⟩ := hK.exists_isMinOn hne hcont
    exact ⟨‖gaussianMellin j s₀‖,
      norm_pos_iff.mpr (gaussianMellin_ne_zero (hsub s₀ hs₀)),
      fun s hs => hmin hs⟩

/-- On a compact box in its half-plane of convergence, the Gaussian Mellin factor is bounded
below by a positive constant. The boxes `1/2 ≤ re s ≤ 1` with `|im s| ≤ H` are the shape in
which this bound is applied downstream. -/
theorem exists_pos_le_norm_gaussianMellin {a b H : ℝ} (ha : -(j.val : ℝ) < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s.re ∈ Icc a b → |s.im| ≤ H → c ≤ ‖gaussianMellin j s‖ := by
  have hKcompact : IsCompact {s : ℂ | s.re ∈ Icc a b ∧ |s.im| ≤ H} := by
    have hclosed : IsClosed {s : ℂ | s.re ∈ Icc a b ∧ |s.im| ≤ H} :=
      (isClosed_Icc.preimage continuous_re).inter
        (isClosed_le (continuous_abs.comp continuous_im) continuous_const)
    have hsub : {s : ℂ | s.re ∈ Icc a b ∧ |s.im| ≤ H} ⊆
        Metric.closedBall 0 (max |a| |b| + |H|) := by
      intro s hs
      have habs : |s.re| ≤ max |a| |b| := abs_le.mpr
        ⟨by linarith [neg_le_abs a, le_max_left |a| |b|, (Set.mem_Icc.mp hs.1).1],
         by linarith [le_abs_self b, le_max_right |a| |b|, (Set.mem_Icc.mp hs.1).2]⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ ≤ max |a| |b| + |H| := add_le_add habs (hs.2.trans (le_abs_self H))
    exact Metric.isCompact_of_isClosed_isBounded hclosed
      (Metric.isBounded_closedBall.subset hsub)
  obtain ⟨c, hc, hbound⟩ := exists_pos_le_norm_gaussianMellin_of_isCompact (j := j) hKcompact
    (fun s hs => ha.trans_le (Set.mem_Icc.mp hs.1).1)
  exact ⟨c, hc, fun s hsre hsim => hbound s ⟨hsre, hsim⟩⟩

end TauCeti
