/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.UnitDisc.EntropyContraction
import TauCeti.Analysis.Fourier.AddCircle.PositiveApproximation
import TauCeti.Analysis.Polynomial.Fourier
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Integral.Entropy.Duality

/-!
# Contractive dilations of holomorphic functions on the unit disc

Let `f` be a function with values in a complex normed space, holomorphic on the open unit disc and
continuous on its closure. For `0 < p`, `0 ≤ q`, `‖c‖ ≤ 1` and `q ‖c‖ ^ 2 ≤ p`, the dilation
`z ↦ f (c z)` is contractive from `Lᵖ` to `L^q` of the unit circle:

`⨍ ‖f (c z)‖ ^ q ≤ (⨍ ‖f z‖ ^ p) ^ (q / p)`

(`DiffContOnCl.circleAverage_norm_comp_mul_rpow_le`). This is the vector-valued form of Weissler's
theorem on dilations of Hardy spaces, in which the condition on the radius is `‖c‖ ^ 2 ≤ p / q`.
Exponents `p < 1` are allowed. For affine functions `f z = x + z • y` it compares moments of random
sums with independent uniform phases.

The proof uses the dual form of the estimate instead of a logarithmic Sobolev inequality. For
`f = exp Q` with a polynomial `Q` and `p = 1`, the Gibbs variational principle bounds the mean of
`re Q * h`, for a positive function `h`, by the entropy of `h` and the mean of `|exp Q|`. Dilations
are self-adjoint on harmonic functions, so the mean of `re Q (c z) * h z` equals that of
`re Q z * h (conj c * z)`, and the entropy of the dilation of `h` is at most `‖c‖ ^ 2` times that
of `h` (`DiffContOnCl.circleAverage_mul_log_re_comp_mul_le`). The choice `h = |exp Q (c z)| ^ q`
gives the estimate. In general `‖f‖ ^ p` is dominated on the circle, up to a small error, by some
`|exp Q|`. The function `exp (-Q / p) • f` is holomorphic, so the maximum principle extends the
domination to the disc.

## Main results

* `DiffContOnCl.circleAverage_norm_comp_mul_rpow_le`: the contraction estimate.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, J. Funct. Anal. **37** (1980), 218–234.
* S. Janson, *On hypercontractivity for multipliers on orthogonal polynomials*, Ark. Mat. **21**
  (1983), 97–110.
* E. A. Carlen and D. Cordero-Erausquin, *Subadditivity of the entropy and its relation to
  Brascamp–Lieb type inequalities*, Geom. Funct. Anal. **19** (2009), 373–405, for the duality
  between entropy inequalities and estimates for exponential integrals.
-/

public section

open MeasureTheory Metric Real Filter
open scoped ComplexConjugate Polynomial Topology

namespace TauCeti

local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- A circle average over the unit circle as a Haar integral over the additive circle. -/
private theorem circleAverage_eq_integral_haarAddCircle (F : ℂ → ℝ) : circleAverage F 0 1 =
    ∫ t : AddCircle (2 * π), F (AddCircle.toCircle t) ∂AddCircle.haarAddCircle := by
  simpa using (AddCircle.integral_haarAddCircle_comp_toCircle (T := 2 * π) F 0 1).symm

/-- The Gibbs variational principle for circle averages: the mean of `W * g`, for `g ≥ 0`, is at
most the entropy of `g` plus the mean of `g` times the logarithm of the mean of `exp W`. -/
private theorem circleAverage_mul_le_entropy_add {W g : ℂ → ℝ} (hW : ContinuousOn W (sphere 0 1))
    (hg : ContinuousOn g (sphere 0 1)) (hg0 : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ g z) :
    circleAverage (fun z ↦ W z * g z) 0 1 ≤
      circleAverage (fun z ↦ g z * log (g z)) 0 1 -
          circleAverage g 0 1 * log (circleAverage g 0 1) +
        circleAverage g 0 1 * log (circleAverage (fun z ↦ exp (W z)) 0 1) := by
  have hmem (t : AddCircle (2 * π)) : (AddCircle.toCircle t : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hWc : Continuous fun t : AddCircle (2 * π) ↦ W (AddCircle.toCircle t) :=
    hW.comp_continuous (by fun_prop) hmem
  have hgc : Continuous fun t : AddCircle (2 * π) ↦ g (AddCircle.toCircle t) :=
    hg.comp_continuous (by fun_prop) hmem
  have hint {F : AddCircle (2 * π) → ℝ} (hF : Continuous F) :
      Integrable F AddCircle.haarAddCircle :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace F)
  simp only [circleAverage_eq_integral_haarAddCircle]
  rw [← Measure.entropy_def]
  exact Measure.integral_mul_le_entropy_add_mul_log_integral_exp _
    (.of_forall fun t ↦ hg0 _ (hmem t)) (hint hgc) (hint (continuous_mul_log.comp hgc))
    (hint hWc.rexp) (hint (hWc.mul hgc))

/-- The dual form of the exponential estimate, for a positive density `re G`. -/
private theorem mul_circleAverage_re_eval_mul_re_eval_le (Q : ℂ[X]) {G : ℂ[X]}
    (hG : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < (G.eval z).re) {s : ℝ} (hs : 0 ≤ s) {c : ℂ}
    (hc1 : ‖c‖ ≤ 1) (hc : s * ‖c‖ ^ 2 ≤ 1) :
    s * circleAverage (fun z ↦ (Q.eval (c * z)).re * (G.eval z).re) 0 1 ≤
      circleAverage (fun z ↦ (G.eval z).re * log (G.eval z).re) 0 1 -
          circleAverage (fun z ↦ (G.eval z).re) 0 1 *
            log (circleAverage (fun z ↦ (G.eval z).re) 0 1) +
        s * (circleAverage (fun z ↦ (G.eval z).re) 0 1 *
          log (circleAverage (fun z ↦ exp (Q.eval z).re) 0 1)) := by
  have hc1' : ‖conj c‖ ≤ 1 := by rwa [Complex.norm_conj]
  have hG' (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) := hG z (sphere_subset_closedBall hz)
  -- The means of `re G` and of its dilation are both `re (G 0)`.
  have hmean : circleAverage (fun z ↦ (G.eval z).re) 0 1 = (G.eval 0).re := by
    simpa [circleAverage_const] using (G.circleAverage_re_eval_mul_mul_re_eval 1 0).symm
  have hmean' : circleAverage (fun z ↦ (G.eval (conj c * z)).re) 0 1 = (G.eval 0).re := by
    rw [← hmean]
    simpa using (Polynomial.circleAverage_re_eval_mul_mul_re_eval 1 G c).symm
  have hgibbs := circleAverage_mul_le_entropy_add (W := fun z ↦ (Q.eval z).re)
    (g := fun z ↦ (G.eval (conj c * z)).re) (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) fun z hz ↦
      (hG _ (balanced_closedBall_zero.smul_mem hc1' (sphere_subset_closedBall hz))).le
  have hent := circleAverage_mul_le_entropy_add (W := fun _ ↦ 0) (g := fun z ↦ (G.eval z).re)
    continuousOn_const (Continuous.continuousOn (by fun_prop)) fun z hz ↦ (hG' z hz).le
  have hcontr := G.differentiable.diffContOnCl.circleAverage_mul_log_re_comp_mul_le hG hc1'
  simp only [zero_mul, exp_zero, circleAverage_const, log_one, mul_zero, add_zero, hmean] at hent
  rw [hmean'] at hgibbs
  rw [Complex.norm_conj] at hcontr
  rw [Polynomial.circleAverage_re_eval_mul_mul_re_eval, hmean]
  set A := circleAverage (fun z ↦ (G.eval z).re * log (G.eval z).re) 0 1
  set m := (G.eval 0).re
  calc _ ≤ s * (‖c‖ ^ 2 * (A - m * log m) +
        m * log (circleAverage (fun z ↦ exp (Q.eval z).re) 0 1)) := by
        gcongr
        linarith
    _ = s * ‖c‖ ^ 2 * (A - m * log m) +
        s * (m * log (circleAverage (fun z ↦ exp (Q.eval z).re) 0 1)) := by ring
    _ ≤ _ := by
        gcongr
        exact mul_le_of_le_one_left hent hc

/-- A strictly positive continuous function on the circle is a uniform limit of real parts of
polynomials with positive real part on the closed unit disc. -/
private theorem exists_polynomial_re_pos_abs_sub_lt {h : C(AddCircle (2 * π), ℝ)}
    (hh : ∀ t, 0 < h t) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ℂ[X], (∀ z ∈ closedBall (0 : ℂ) 1, 0 < (G.eval z).re) ∧
      ∀ t, |(G.eval (AddCircle.toCircle t : ℂ)).re - h t| < ε := by
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty h.continuous.continuousOn
  have hδ : 0 < h t₀ / 2 := half_pos (hh t₀)
  obtain ⟨G, hG⟩ := h.exists_abs_re_polynomial_eval_sub_lt (lt_min hε hδ)
  refine ⟨G, fun z hz ↦ hδ.trans_le ?_, fun t ↦ (hG t).trans_le (min_le_left _ _)⟩
  -- The lower bound `h t₀ / 2` on the circle extends to the disc by the maximum principle.
  have hmax := Complex.norm_le_re_of_forall_mem_frontier_norm_le_re (isBounded_ball (x := (0 : ℂ)))
    (diffContOnCl_const (c := ((h t₀ / 2 : ℝ) : ℂ))) G.differentiable.diffContOnCl
    (fun w hw ↦ ?_) (by rwa [closure_ball _ one_ne_zero])
  · rwa [Complex.norm_real, norm_of_nonneg hδ.le] at hmax
  · rw [frontier_ball _ one_ne_zero] at hw
    rw [Complex.norm_real, norm_of_nonneg hδ.le]
    have hw1 := abs_lt.1 ((hG (Complex.arg w)).trans_le (min_le_right _ _))
    have hmin : h t₀ ≤ h (Complex.arg w) := ht₀ (Set.mem_univ _)
    rw [AddCircle.toCircle_arg_of_mem_sphere hw] at hw1
    linarith

/-- The case of the exponential of a polynomial `Q` and `p = 1`, written with
`|exp Q| = exp (re Q)`. -/
private theorem circleAverage_exp_mul_re_eval_mul_le (Q : ℂ[X]) {s : ℝ} (hs : 0 ≤ s) {c : ℂ}
    (hc1 : ‖c‖ ≤ 1) (hc : s * ‖c‖ ^ 2 ≤ 1) :
    circleAverage (fun z ↦ exp (s * (Q.eval (c * z)).re)) 0 1 ≤
      circleAverage (fun z ↦ exp (Q.eval z).re) 0 1 ^ s := by
  set μ : Measure (AddCircle (2 * π)) := AddCircle.haarAddCircle
  have hhaar (F : ℂ → ℝ) : circleAverage F 0 1 = ∫ t, F (AddCircle.toCircle t) ∂μ :=
    circleAverage_eq_integral_haarAddCircle F
  have hint (F : C(AddCircle (2 * π), ℝ)) : Integrable F μ :=
    F.continuous.integrable_of_hasCompactSupport (.of_compactSpace F)
  have hI : Continuous fun F : C(AddCircle (2 * π), ℝ) ↦ ∫ t, F t ∂μ := by
    refine (continuous_integral.comp (ContinuousMap.toLp (E := ℝ) 1 μ ℝ).continuous).congr
      fun F ↦ integral_congr_ae (ContinuousMap.coeFn_toLp μ F)
  let V : C(AddCircle (2 * π), ℝ) := ⟨fun t ↦ (Q.eval (c * AddCircle.toCircle t)).re, by fun_prop⟩
  let φ : C(ℝ, ℝ) := ⟨fun x ↦ x * log x, continuous_mul_log⟩
  set L := log (circleAverage (fun z ↦ exp (Q.eval z).re) 0 1) with hL
  -- The dual estimate passes from real parts of polynomials to positive continuous densities.
  have key (h : C(AddCircle (2 * π), ℝ)) (hh : ∀ t, 0 < h t) :
      s * ∫ t, (V * h) t ∂μ ≤ ∫ t, φ.comp h t ∂μ - φ (∫ t, h t ∂μ) + s * ((∫ t, h t ∂μ) * L) := by
    refine (isClosed_le (f := fun h : C(AddCircle (2 * π), ℝ) ↦ s * ∫ t, (V * h) t ∂μ)
      (g := fun h ↦ ∫ t, φ.comp h t ∂μ - φ (∫ t, h t ∂μ) + s * ((∫ t, h t ∂μ) * L))
      ((hI.comp (continuous_const.mul continuous_id)).const_mul s)
      (((hI.comp φ.continuous_postcomp).sub (φ.continuous.comp hI)).add
        ((hI.mul_const L).const_mul s))).closure_subset (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
    obtain ⟨G, hG, hGh⟩ := exists_polynomial_re_pos_abs_sub_lt hh hε
    refine ⟨⟨fun t ↦ (G.eval (AddCircle.toCircle t : ℂ)).re, by fun_prop⟩, ?_, ?_⟩
    · have h := mul_circleAverage_re_eval_mul_re_eval_le Q hG hs hc1 hc
      rw [← hL] at h
      simp only [hhaar] at h
      exact h
    · rw [dist_comm, ContinuousMap.dist_lt_iff hε]
      exact fun t ↦ by simpa [Real.dist_eq] using hGh t
  -- At the density `h = exp (s * V)` the entropy cancels the left side.
  let h : C(AddCircle (2 * π), ℝ) := ⟨fun t ↦ exp (s * V t), by fun_prop⟩
  have hkey := key h fun t ↦ exp_pos _
  have hcancel : ∫ t, φ.comp h t ∂μ = s * ∫ t, (V * h) t ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [φ, h, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_apply, log_exp]
    ring
  rw [hcancel] at hkey
  have hM : 0 < ∫ t, h t ∂μ := integral_exp_pos (hint h)
  have hZ : 0 < circleAverage (fun z ↦ exp (Q.eval z).re) 0 1 := by
    rw [hhaar]
    exact integral_exp_pos (hint ⟨fun t ↦ exp (Q.eval (AddCircle.toCircle t : ℂ)).re, by fun_prop⟩)
  have hlog : log (∫ t, h t ∂μ) ≤ s * L := by
    refine le_of_mul_le_mul_left ?_ hM
    simp only [φ, ContinuousMap.coe_mk] at hkey
    linarith
  rw [hhaar, rpow_def_of_pos hZ, ← hL, mul_comm L]
  exact (log_le_iff_le_exp hM).1 hlog

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}

/-- The maximum principle extends the domination `‖f‖ ^ p ≤ |exp Q|` from the unit circle to the
closed unit disc. -/
private theorem norm_le_exp_re_eval_of_rpow_le (hf : DiffContOnCl ℂ f (ball 0 1)) {p : ℝ}
    (hp : 0 < p) {Q : ℂ[X]} (hQ : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ ^ p ≤ exp (Q.eval z).re) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) :
    ‖f w‖ ≤ exp (p⁻¹ * (Q.eval w).re) := by
  rw [← Complex.re_ofReal_mul]
  refine Complex.norm_le_exp_re_of_forall_mem_frontier_norm_le_exp_re isBounded_ball hf
    (Q.differentiable.const_mul _).diffContOnCl (fun z hz ↦ ?_)
    (by rwa [closure_ball _ one_ne_zero])
  rw [frontier_ball _ one_ne_zero] at hz
  rw [Complex.re_ofReal_mul, ← rpow_le_rpow_iff (norm_nonneg _) (exp_pos _).le hp, ← exp_mul]
  refine (hQ z hz).trans_eq (congrArg exp ?_)
  field_simp

/-- The contraction estimate up to an error `ε` in the mean of `‖f‖ ^ p`. -/
private theorem circleAverage_norm_comp_mul_rpow_le_add_rpow (hf : DiffContOnCl ℂ f (ball 0 1))
    {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {c : ℂ} (hc1 : ‖c‖ ≤ 1) (hc : q * ‖c‖ ^ 2 ≤ p) {ε : ℝ}
    (hε : 0 < ε) :
    circleAverage (fun z ↦ ‖f (c * z)‖ ^ q) 0 1 ≤
      (circleAverage (fun z ↦ ‖f z‖ ^ p) 0 1 + ε) ^ (q / p) := by
  have hsub : sphere (0 : ℂ) |1| ⊆ closedBall 0 1 := by simpa using sphere_subset_closedBall
  have hmaps : Set.MapsTo (c * ·) (sphere (0 : ℂ) |1|) (closedBall 0 1) :=
    fun _ hz ↦ balanced_closedBall_zero.smul_mem hc1 (hsub hz)
  have hfc := hf.continuousOn_ball
  have hint : CircleIntegrable (fun z ↦ ‖f z‖ ^ p) 0 1 :=
    ((hfc.mono hsub).norm.rpow_const fun _ _ ↦ .inr hp.le).circleIntegrable'
  obtain ⟨Q, hQ⟩ := ContinuousOn.exists_le_exp_re_polynomial_eval_le
    (F := fun z ↦ ‖f z‖ ^ p)
    ((hfc.mono sphere_subset_closedBall).norm.rpow_const fun _ _ ↦ .inr hp.le)
    (fun _ _ ↦ by positivity) hε
  calc circleAverage (fun z ↦ ‖f (c * z)‖ ^ q) 0 1
      ≤ circleAverage (fun z ↦ exp (q / p * (Q.eval (c * z)).re)) 0 1 := by
        refine circleAverage_mono ((hfc.comp (by fun_prop) hmaps).norm.rpow_const fun _ _ ↦
          .inr hq).circleIntegrable' (Continuous.continuousOn (by fun_prop)).circleIntegrable'
          fun z hz ↦ ?_
        refine (rpow_le_rpow (norm_nonneg _) (norm_le_exp_re_eval_of_rpow_le hf hp
          (fun z hz ↦ (hQ z hz).1) (hmaps hz)) hq).trans_eq ?_
        rw [← exp_mul]
        congr 1
        ring
    _ ≤ circleAverage (fun z ↦ exp (Q.eval z).re) 0 1 ^ (q / p) :=
        circleAverage_exp_mul_re_eval_mul_le Q (by positivity) hc1
          (by rwa [div_mul_eq_mul_div, div_le_one hp])
    _ ≤ _ := by
        gcongr
        · exact circleAverage_nonneg_of_nonneg fun _ _ ↦ by positivity
        · rw [← circleAverage_const ε 0 1,
            ← circleAverage_fun_add hint (circleIntegrable_const _ _ _)]
          exact circleAverage_mono (Continuous.continuousOn (by fun_prop)).circleIntegrable'
            (hint.add (circleIntegrable_const _ _ _)) fun z hz ↦ (hQ z (by simpa using hz)).2

/-- **Contractive dilations of holomorphic functions.** Let `f` be holomorphic on the open unit
disc and continuous on its closure, with values in a complex normed space. If `0 < p`, `0 ≤ q`,
`‖c‖ ≤ 1` and `q ‖c‖ ^ 2 ≤ p`, then the mean of `‖f (c z)‖ ^ q` over the unit circle is at most
the power `q / p` of the mean of `‖f z‖ ^ p`. -/
theorem _root_.DiffContOnCl.circleAverage_norm_comp_mul_rpow_le
    (hf : DiffContOnCl ℂ f (ball 0 1)) {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {c : ℂ}
    (hc1 : ‖c‖ ≤ 1) (hc : q * ‖c‖ ^ 2 ≤ p) :
    circleAverage (fun z ↦ ‖f (c * z)‖ ^ q) 0 1 ≤
      circleAverage (fun z ↦ ‖f z‖ ^ p) 0 1 ^ (q / p) := by
  have hlim : Tendsto (fun ε ↦ (circleAverage (fun z ↦ ‖f z‖ ^ p) 0 1 + ε) ^ (q / p)) (𝓝[>] 0)
      (𝓝 (circleAverage (fun z ↦ ‖f z‖ ^ p) 0 1 ^ (q / p))) :=
    (Continuous.tendsto' (.rpow_const (by fun_prop) fun _ ↦ .inr (by positivity)) 0 _
      (by rw [add_zero])).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε ↦
    circleAverage_norm_comp_mul_rpow_le_add_rpow hf hp hq hc1 hc hε)

end TauCeti
