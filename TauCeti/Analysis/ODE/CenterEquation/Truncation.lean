/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.CenterEquation.WeightedSpace
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Asymptotics

/-!
# Smooth sections of the weighted space of a degenerate end

The weighted space `W_u` of a degenerate end (`TauCeti.DegenerateEndWeight.weightedSobolev`) is the
completion of the compactly supported smooth sections in the norm

`‖ξ‖_{W_u} = ‖σ^{1/2} ξ‖_{L^q} + ‖(σ^{1/2} ξ)'‖_{L^q} + ‖σ (P ξ)'‖_{L^q}`,

realized as the closure of the embedded test functions in a sum of three copies of `L^q(ℝ, E)`.
The tangent data that an affine chart around a reference germ has to absorb, such as translation
variations and the differences between reference germs, are smooth sections that are not
compactly supported. This file shows when such a section defines an element of `W_u`.

* **Truncation.** Let `f` be smooth, with `σ^{1/2} f`, `(σ^{1/2} f)'` and `σ (P f)'` in `L^q`,
  and with `(1 + |s|)⁻¹ σ P f` in `L^q`, for `q < ∞`. Then the triple of these three classes lies in
  `W_u` (`TauCeti.DegenerateEndWeight.mem_weightedSobolev_of_ae_eq`,
  `TauCeti.DegenerateEndWeight.exists_mem_weightedSobolev_ae_eq`). The approximating test functions
  are the truncations `ρ_n f` by cutoffs `ρ_n` equal to one on `[-(n + 1), n + 1]` with
  `|ρ_n'| ≤ C (1 + |s|)⁻¹`. Differentiating, `σ (P (ρ_n f))' = ρ_n σ (P f)' + ρ_n' σ P f`, so the
  last condition is what makes the error term `ρ_n' σ P f` tend to zero; for `(σ^{1/2} f)'` the
  error term `ρ_n' σ^{1/2} f` is already controlled by `σ^{1/2} f`.
* **Sections of translation order at a degenerate tail.** For the tail weight and the longitudinal
  projections of a trajectory whose velocity `v` satisfies the fold estimates `s⁻² = O(‖v‖)` and
  `v' = O(s⁻³)` (`TauCeti.DegenerateEndWeight.ofVelocity`), every smooth section vanishing on a
  left half-line with `f = O(s⁻²)` and `f' = O(s⁻³)` at `+∞` defines an element of `W_u`
  (`TauCeti.DegenerateEndWeight.exists_mem_weightedSobolev_ofVelocity`). These are the decay
  rates of the translation variation `u_s` of the trajectory, and of a change of origin of a
  polynomial reference germ. Since `σ = O(s²)`, `σ^{1/2} = O(s)`, `(σ^{1/2})' = O(1)` and
  `σ ‖P'‖ = O(s)`, all four functions of the truncation criterion are `O(s⁻¹)` at `+∞`.

## Main results

* `TauCeti.DegenerateEndWeight.mem_weightedSobolev_of_ae_eq`: a triple of classes of the weighted
  components of a smooth section lies in `W_u`.
* `TauCeti.DegenerateEndWeight.exists_mem_weightedSobolev_ae_eq`: the same, constructing the triple.
* `TauCeti.DegenerateEndWeight.exists_mem_weightedSobolev_ofVelocity`: sections decaying like the
  translation variation at a degenerate tail lie in `W_u`.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6 (the weighted spaces at a degenerate end).
-/

public section

noncomputable section

open Filter Asymptotics MeasureTheory TopologicalSpace Distributions LineDeriv Set
open scoped ENNReal ContDiff Topology

namespace TauCeti

/-! ### Cutoffs on the line -/

/-- Cutoffs `ρ n`, equal to `1` on `[-(n + 1), n + 1]`, with values in `[-1, 1]` and derivatives
bounded by `C (1 + |s|)⁻¹` uniformly in `n`. At each point they are eventually `1`, with
derivative `0`. -/
private lemma exists_cutoff :
    ∃ C : ℝ, ∃ ρ : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (ρ n)) ∧ (∀ n, HasCompactSupport (ρ n)) ∧
      (∀ n s, |ρ n s| ≤ 1) ∧ (∀ n s, |deriv (ρ n) s| ≤ C * (1 + |s|)⁻¹) ∧
      ∀ s, ∀ᶠ n in atTop, ρ n s = 1 ∧ deriv (ρ n) s = 0 := by
  obtain ⟨C, hC0, hcut⟩ := exists_cutoff_fderiv_bound (E := ℝ)
  choose ρ ρ' hρ hρ01 hρ1 hρ0 hd hdC _ hd0 using
    fun n : ℕ ↦ hcut 0 ((n : ℝ) + 1) (by positivity)
  -- near a point of `(-(n + 1), n + 1)` the cutoff is constant
  have hloc (n : ℕ) (s : ℝ) (hs : |s| < (n : ℝ) + 1) : ρ n =ᶠ[𝓝 s] fun _ ↦ 1 := by
    refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds
      (show s ∈ Metric.ball (0 : ℝ) ((n : ℝ) + 1) by rwa [Metric.mem_ball, Real.dist_0_eq_abs]))
      fun y hy ↦ ?_
    exact hρ1 n y (Metric.ball_subset_closedBall hy)
  refine ⟨3 * C, ρ, fun n ↦ hρ n ⊤, fun n ↦ ?_, fun n s ↦ ?_, fun n s ↦ ?_, fun s ↦ ?_⟩
  · exact .intro (isCompact_closedBall 0 (2 * ((n : ℝ) + 1))) fun x hx ↦ hρ0 n x (not_le.1 hx)
  · rw [abs_of_nonneg (hρ01 n s).1]
    exact (hρ01 n s).2
  · rcases lt_or_ge |s| ((n : ℝ) + 1) with hs | -
    · rw [(hloc n s hs).deriv_eq, deriv_const, abs_zero]
      positivity
    rw [(hd n s).hasDerivAt.deriv]
    rcases lt_or_ge (2 * ((n : ℝ) + 1)) |s| with hs' | hs'
    · have h0 : ρ' n s 1 = 0 := by rw [hd0 n s (by rwa [Real.dist_0_eq_abs])]; rfl
      rw [h0, abs_zero]
      positivity
    -- on the annulus `n + 1 ≤ |s| ≤ 2 (n + 1)`, `C / (n + 1) ≤ 3 C / (1 + |s|)`
    have h₁ : |ρ' n s 1| ≤ C * ((n : ℝ) + 1)⁻¹ := by
      refine ((ρ' n s).le_opNorm 1).trans ?_
      rw [norm_one, mul_one]
      exact hdC n s
    refine h₁.trans ?_
    rw [mul_comm 3 C, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) = (1 + |s|)⁻¹ * (1 + |s|) := (inv_mul_cancel₀ (by positivity)).symm
      _ ≤ (1 + |s|)⁻¹ * (3 * ((n : ℝ) + 1)) := by
          gcongr
          linarith
      _ = 3 * (1 + |s|)⁻¹ * ((n : ℝ) + 1) := by ring
  · filter_upwards [eventually_gt_atTop ⌈|s|⌉₊] with n hn
    have hs : |s| < (n : ℝ) + 1 := by
      have := Nat.le_ceil |s|
      have : (⌈|s|⌉₊ : ℝ) < n := by exact_mod_cast hn
      linarith
    exact ⟨(hloc n s hs).self_of_nhds, by rw [(hloc n s hs).deriv_eq, deriv_const]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pointwise error of a truncation: for `|r| ≤ 1` and `|r'| ≤ C (1 + |t|)⁻¹`,
`‖r g + r' k - g‖ ≤ (2 + |C|) (‖g‖ + ‖(1 + |t|)⁻¹ k‖)`. -/
private lemma norm_smul_add_smul_sub_le {r r' C t : ℝ} (hr : |r| ≤ 1)
    (hr' : |r'| ≤ C * (1 + |t|)⁻¹) (g k : E) :
    ‖r • g + r' • k - g‖ ≤ (2 + |C|) * (‖g‖ + ‖(1 + |t|)⁻¹ • k‖) := by
  have ht : (0 : ℝ) < 1 + |t| := by positivity
  have hid : r • g + r' • k - g = (r - 1) • g + (r' * (1 + |t|)) • ((1 + |t|)⁻¹ • k) := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ ht.ne', mul_one, sub_smul, one_smul]
    abel
  have h₁ : |r - 1| ≤ 2 + |C| := by
    linarith [abs_sub r 1, abs_one (α := ℝ), abs_nonneg C]
  have h₂ : |r' * (1 + |t|)| ≤ 2 + |C| := by
    rw [abs_mul, abs_of_pos ht]
    calc |r'| * (1 + |t|) ≤ C * (1 + |t|)⁻¹ * (1 + |t|) := by gcongr
      _ = C := by field_simp
      _ ≤ 2 + |C| := by linarith [le_abs_self C]
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg g))
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg ((1 + |t|)⁻¹ • k)))).trans_eq
      (mul_add _ _ _).symm

/-- **Truncation in `L^q`.** For cutoffs `ρ n` as in `exists_cutoff`, `g ∈ L^q` and
`(1 + |s|)⁻¹ k ∈ L^q`, the truncated functions `ρ n g + ρ n' k` tend to `g` in `L^q`, `q < ∞`. -/
private lemma tendsto_eLpNorm_cutoff_smul_add_sub {q : ℝ≥0∞} (hq : q ≠ ⊤) {C : ℝ}
    {ρ : ℕ → ℝ → ℝ} (hρc : ∀ n, ContDiff ℝ ∞ (ρ n)) (hρ : ∀ n s, |ρ n s| ≤ 1)
    (hρ' : ∀ n s, |deriv (ρ n) s| ≤ C * (1 + |s|)⁻¹)
    (hlim : ∀ s, ∀ᶠ n in atTop, ρ n s = 1 ∧ deriv (ρ n) s = 0) {g k : ℝ → E}
    (hg : MemLp g q volume) (hk : MemLp (fun s ↦ (1 + |s|)⁻¹ • k s) q volume) :
    Tendsto (fun n ↦ eLpNorm ((fun s ↦ ρ n s • g s + deriv (ρ n) s • k s) - g) q volume) atTop
      (𝓝 0) := by
  have hk_meas : AEStronglyMeasurable k volume := by
    have h : AEStronglyMeasurable (fun s ↦ (1 + |s|) • ((1 + |s|)⁻¹ • k s)) volume :=
      (by fun_prop : Continuous fun s : ℝ ↦ 1 + |s|).aestronglyMeasurable.smul
        hk.aestronglyMeasurable
    refine h.congr (ae_of_all _ fun s ↦ ?_)
    simp only [smul_smul, mul_inv_cancel₀ (show (1 : ℝ) + |s| ≠ 0 by positivity), one_smul]
  set C' : NNReal := ⟨2 + |C|, by positivity⟩
  refine tendsto_eLpNorm_sub_of_ae_tendsto hq (Eventually.of_forall fun n ↦
      ((hρc n).continuous.aestronglyMeasurable.smul hg.aestronglyMeasurable).add
        (((hρc n).continuous_deriv (by simp)).aestronglyMeasurable.smul hk_meas))
    (hg.norm.add hk.norm) (C := C') (Eventually.of_forall fun n ↦ ae_of_all _ fun s ↦ ?_)
    (ae_of_all _ fun s ↦ tendsto_const_nhds.congr' ((hlim s).mono fun n hn ↦ by
      simp [hn.1, hn.2]))
  have hb : 0 ≤ ‖g s‖ + ‖(1 + |s|)⁻¹ • k s‖ := by positivity
  calc ‖ρ n s • g s + deriv (ρ n) s • k s - g s‖ₑ
      = ENNReal.ofReal ‖ρ n s • g s + deriv (ρ n) s • k s - g s‖ :=
        (ofReal_norm (ρ n s • g s + deriv (ρ n) s • k s - g s)).symm
    _ ≤ ENNReal.ofReal ((2 + |C|) * (‖g s‖ + ‖(1 + |s|)⁻¹ • k s‖)) :=
        ENNReal.ofReal_le_ofReal (norm_smul_add_smul_sub_le (hρ n s) (hρ' n s) (g s) (k s))
    _ = C' * ‖‖g s‖ + ‖(1 + |s|)⁻¹ • k s‖‖ₑ := by
        rw [ENNReal.ofReal_mul (by positivity), ← ofReal_norm (‖g s‖ + _),
          Real.norm_of_nonneg hb, ENNReal.ofReal_eq_coe_nnreal (by positivity)]
        rfl

/-! ### Truncation of smooth sections -/

namespace DegenerateEndWeight

/-- The test functions on the line. -/
local notation:max "𝓓ℝ" => 𝓓((⊤ : Opens ℝ), E)

variable (w : DegenerateEndWeight E) (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- The class of a test function `φ` in `L^q` is at distance `‖F - G‖_{L^q}` from `y` when `φ = F`
and `y = G` almost everywhere. -/
private lemma norm_ambientToLp_sub_eq {φ : 𝓓ℝ} {y : Lp E q (volume : Measure ℝ)} {F G : ℝ → E}
    (hφ : ⇑φ = F) (hy : y =ᵐ[volume] G) :
    ‖TestFunction.ambientToLp ℝ q (volume : Measure ℝ) φ - y‖ =
      (eLpNorm (F - G) q volume).toReal := by
  rw [TestFunction.norm_ambientToLp_sub]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((EventuallyEq.of_eq hφ).sub hy))

/-- **The weighted components of a truncation.** For a test function `φ = ρ f`, the three
components `σ^{1/2} φ`, `(σ^{1/2} φ)'` and `σ (P φ)'` of its embedding into `W_u` are
`ρ σ^{1/2} f`, `ρ (σ^{1/2} f)' + ρ' σ^{1/2} f` and `ρ σ (P f)' + ρ' σ P f`. -/
private lemma coe_weightedSobolevEmbedding_smul {ρ : ℝ → ℝ} {f : ℝ → E} (hρ : Differentiable ℝ ρ)
    (hf : ContDiff ℝ ∞ f) {φ : 𝓓ℝ} (hφ : ⇑φ = fun s ↦ ρ s • f s) :
    ⇑(w.sqrtWeightSMul φ) = (fun s ↦ ρ s • (√(w.weight s) • f s)) ∧
    ⇑(lineDerivOpCLM ℝ 𝓓ℝ (1 : ℝ) (w.sqrtWeightSMul φ)) = (fun s ↦
      ρ s • deriv (fun s ↦ √(w.weight s) • f s) s + deriv ρ s • (√(w.weight s) • f s)) ∧
    ⇑(w.weightSMul (lineDerivOpCLM ℝ 𝓓ℝ (1 : ℝ) (w.projApply φ))) = fun s ↦
      ρ s • (w.weight s • deriv (fun s ↦ w.proj s (f s)) s) +
        deriv ρ s • (w.weight s • w.proj s (f s)) := by
  have hg : Differentiable ℝ fun s ↦ √(w.weight s) • f s :=
    (w.contDiff_sqrt_weight.smul hf).differentiable (by simp)
  have hPf : Differentiable ℝ fun s ↦ w.proj s (f s) :=
    (w.contDiff_proj.clm_apply hf).differentiable (by simp)
  have h₀ : ⇑(w.sqrtWeightSMul φ) = fun s ↦ ρ s • (√(w.weight s) • f s) := by
    ext s
    simp only [coe_sqrtWeightSMul, hφ, smul_comm (√(w.weight s)) (ρ s)]
  refine ⟨h₀, ?_, ?_⟩
  · ext s
    rw [lineDerivOpCLM_apply, TestFunction.lineDerivOp_one_apply_eq_deriv, h₀]
    exact ((hρ s).hasDerivAt.smul (hg s).hasDerivAt).deriv
  · ext s
    rw [weightSMul_apply, lineDerivOpCLM_apply, TestFunction.lineDerivOp_one_apply_eq_deriv,
      coe_projApply]
    have : (fun s ↦ w.proj s (φ s)) = fun s ↦ ρ s • w.proj s (f s) := by
      ext s
      simp only [hφ, map_smul]
    rw [this, show deriv (fun s ↦ ρ s • w.proj s (f s)) s = _ from
      ((hρ s).hasDerivAt.smul (hPf s).hasDerivAt).deriv]
    simp only [smul_add, smul_comm (w.weight s) (ρ s), smul_comm (w.weight s) (deriv ρ s)]

/-- **Smooth sections of `W_u`.** Let `f` be a smooth section, `q < ∞`, and let
`x = (x₀, x₁, x₂)` be classes in `L^q` of the three weighted components `σ^{1/2} f`,
`(σ^{1/2} f)'` and `σ (P f)'` of `f`. If moreover `(1 + |s|)⁻¹ σ P f` lies in `L^q`, then `x`
lies in `W_u`: it is the limit of the embeddings of the truncations of `f`. -/
theorem mem_weightedSobolev_of_ae_eq (hq : q ≠ ⊤) {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (hPf : MemLp (fun s ↦ (1 + |s|)⁻¹ • w.weight s • w.proj s (f s)) q volume)
    {x : PiLp 1 (fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ))}
    (h₀ : x 0 =ᵐ[volume] fun s ↦ √(w.weight s) • f s)
    (h₁ : x 1 =ᵐ[volume] deriv fun s ↦ √(w.weight s) • f s)
    (h₂ : x 2 =ᵐ[volume] fun s ↦ w.weight s • deriv (fun s ↦ w.proj s (f s)) s) :
    x ∈ w.weightedSobolev q := by
  obtain ⟨C, ρ, hρc, hρs, hρ, hρ', hlim⟩ := exists_cutoff
  -- the truncations `ρ n f` are test functions
  let φ : ℕ → 𝓓ℝ := fun n ↦ ⟨fun s ↦ ρ n s • f s, (hρc n).smul hf, (hρs n).smul_right, by simp⟩
  have hφ (n : ℕ) := w.coe_weightedSobolevEmbedding_smul ((hρc n).differentiable (by simp)) hf
    (φ := φ n) rfl
  -- each component of their embeddings tends to the corresponding component of `x`
  have hg : MemLp (fun s ↦ √(w.weight s) • f s) q volume := (Lp.memLp (x 0)).ae_eq h₀
  have hgk : MemLp (fun s ↦ (1 + |s|)⁻¹ • √(w.weight s) • f s) q volume :=
    hg.of_le (((continuous_const.add continuous_abs).inv₀ fun s ↦
      (show (0 : ℝ) < 1 + |s| by positivity).ne').aestronglyMeasurable.smul
        hg.aestronglyMeasurable) (ae_of_all _ fun s ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by
        linarith [abs_nonneg s])))
  have hto (F : ℕ → ℝ≥0∞) (hF : Tendsto F atTop (𝓝 0)) :
      Tendsto (fun n ↦ (F n).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hF
  have key₀ := hto _ (tendsto_eLpNorm_smul_sub_of_ae_tendsto_one hq hg
    (Eventually.of_forall fun n ↦ (hρc n).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ ae_of_all _ fun s ↦ (Real.norm_eq_abs _).trans_le (hρ n s))
    (ae_of_all _ fun s ↦ tendsto_const_nhds.congr' ((hlim s).mono fun n hn ↦ hn.1.symm)))
  have key₁ := hto _ (tendsto_eLpNorm_cutoff_smul_add_sub hq hρc hρ hρ' hlim
    ((Lp.memLp (x 1)).ae_eq h₁) hgk)
  have key₂ := hto _ (tendsto_eLpNorm_cutoff_smul_add_sub hq hρc hρ hρ' hlim
    ((Lp.memLp (x 2)).ae_eq h₂) hPf)
  rw [mem_weightedSobolev_iff]
  refine mem_closure_of_tendsto (b := (atTop : Filter ℕ))
    (f := fun n ↦ w.weightedSobolevEmbedding q (φ n)) ?_
    (Eventually.of_forall fun n ↦ mem_range_self _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [PiLp.norm_eq_of_L1, PiLp.sub_apply, Fin.sum_univ_three,
    weightedSobolevEmbedding_apply_zero, weightedSobolevEmbedding_apply_one,
    weightedSobolevEmbedding_apply_two]
  refine ((key₀.add key₁).add key₂).congr' (Eventually.of_forall fun n ↦ ?_) |>.trans_eq
    (by simp)
  rw [norm_ambientToLp_sub_eq q (hφ n).1 h₀, norm_ambientToLp_sub_eq q (hφ n).2.1 h₁,
    norm_ambientToLp_sub_eq q (hφ n).2.2 h₂]

/-- **Smooth sections of `W_u`, constructed.** Let `f` be a smooth section and `q < ∞`. If the
weighted components `σ^{1/2} f`, `(σ^{1/2} f)'` and `σ (P f)'` of `f`, and `(1 + |s|)⁻¹ σ P f`, lie
in `L^q`, then there is an element of `W_u` whose three components are the classes of the weighted
components of `f`. -/
theorem exists_mem_weightedSobolev_ae_eq (hq : q ≠ ⊤) {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (h₀ : MemLp (fun s ↦ √(w.weight s) • f s) q volume)
    (h₁ : MemLp (deriv fun s ↦ √(w.weight s) • f s) q volume)
    (h₂ : MemLp (fun s ↦ w.weight s • deriv (fun s ↦ w.proj s (f s)) s) q volume)
    (hPf : MemLp (fun s ↦ (1 + |s|)⁻¹ • w.weight s • w.proj s (f s)) q volume) :
    ∃ x ∈ w.weightedSobolev q, x 0 =ᵐ[volume] (fun s ↦ √(w.weight s) • f s) ∧
      x 1 =ᵐ[volume] (deriv fun s ↦ √(w.weight s) • f s) ∧
      x 2 =ᵐ[volume] fun s ↦ w.weight s • deriv (fun s ↦ w.proj s (f s)) s := by
  set x : PiLp 1 (fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ)) :=
    WithLp.toLp 1 ![h₀.toLp _, h₁.toLp _, h₂.toLp _]
  have hx₀ : x 0 =ᵐ[volume] fun s ↦ √(w.weight s) • f s := h₀.coeFn_toLp
  have hx₁ : x 1 =ᵐ[volume] deriv fun s ↦ √(w.weight s) • f s := h₁.coeFn_toLp
  have hx₂ : x 2 =ᵐ[volume] fun s ↦ w.weight s • deriv (fun s ↦ w.proj s (f s)) s :=
    h₂.coeFn_toLp
  exact ⟨x, w.mem_weightedSobolev_of_ae_eq q hq hf hPf hx₀ hx₁ hx₂, hx₀, hx₁, hx₂⟩

end DegenerateEndWeight

/-! ### Sections of translation order at a degenerate tail -/

/-- A continuous function vanishing on `(-∞, b)` and of order `s⁻¹` at `+∞` lies in `L^q` for
`1 < q < ∞`. -/
private lemma memLp_of_eq_zero_of_isBigO {F : Type*} [NormedAddCommGroup F] {h : ℝ → F}
    (hc : Continuous h) {b : ℝ} (hb : ∀ s < b, h s = 0) (hO : h =O[atTop] fun s ↦ s⁻¹)
    {q : ℝ≥0∞} (hq : 1 < q) (hq' : q ≠ ⊤) : MemLp h q volume := by
  have hsupp : (Ici b).indicator h = h :=
    indicator_eq_self.2 fun s hs ↦ not_lt.1 fun hsb ↦ hs (hb s hsb)
  rw [← hsupp, memLp_indicator_iff_restrict measurableSet_Ici.nullMeasurableSet,
    ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  refine hc.continuousOn.memLp_Ioi_of_isBigO_rpow (r := -1) ?_ ?_
  · exact hO.trans_eventuallyEq
      ((eventually_gt_atTop 0).mono fun s _ ↦ (Real.rpow_neg_one s).symm)
  · have : 1 < q.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq').2 hq
    linarith

/-- The derivative of a function vanishing on `(-∞, b)` vanishes there. -/
private lemma deriv_eq_zero_of_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ → F} {b : ℝ} (hu : ∀ s < b, u s = 0) {s : ℝ} (hs : s < b) : deriv u s = 0 := by
  have h : u =ᶠ[𝓝 s] fun _ ↦ 0 := Filter.eventually_of_mem (Iio_mem_nhds hs) fun r hr ↦ hu r hr
  rw [h.deriv_eq, deriv_const]

/-- `s ^ m / s ^ n = O(s⁻¹)` at `+∞` for `m < n`. -/
private lemma isBigO_pow_mul_inv_pow {m n : ℕ} (h : m < n) :
    (fun s : ℝ ↦ s ^ m * (s ^ n)⁻¹) =O[atTop] fun s ↦ s⁻¹ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine IsBigO.of_bound 1 ((eventually_ge_atTop 1).mono fun s hs ↦ ?_)
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ,
    mul_inv, ← mul_assoc]
  refine mul_le_of_le_one_left (by positivity) ?_
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  exact pow_le_pow_right₀ hs (by omega)

section Decay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v f : ℝ → E} {c a : ℝ}

/-- Under the fold estimate `s⁻² = O(‖v‖)`, `‖Π_L f‖ ≤ ‖f‖` and `σ = O(s²)` give
`(1 + |s|)⁻¹ σ Π_L f = O(s⁻¹)` for `f = O(s⁻²)`. -/
private lemma isBigO_inv_smul_tailWeight_smul_starProjection
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfO : f =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹) :
    (fun s ↦ (1 + |s|)⁻¹ • tailWeight v c a s • (ℝ ∙ v s).starProjection (f s)) =O[atTop]
      fun s ↦ s⁻¹ := by
  have hinv : (fun s : ℝ ↦ (1 + |s|)⁻¹) =O[atTop] fun s ↦ s⁻¹ :=
    IsBigO.of_bound 1 ((eventually_gt_atTop 0).mono fun s hs ↦ by
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ hs (by linarith [le_abs_self s]))
  have hPfO : (fun s ↦ (ℝ ∙ v s).starProjection (f s)) =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹ :=
    (IsBigO.of_bound 1 (Eventually.of_forall fun s ↦ by
      rw [one_mul]; exact (ℝ ∙ v s).norm_starProjection_apply_le _)).trans hfO
  refine (hinv.smul ((isBigO_tailWeight hfold).smul hPfO)).trans_eventuallyEq
    ((eventually_gt_atTop 0).mono fun s hs ↦ ?_)
  simp only [smul_eq_mul]
  rw [mul_inv_cancel₀ (pow_ne_zero 2 hs.ne'), mul_one]

/-- Under the fold estimates, `(σ^{1/2} f)' = (σ^{1/2})' f + σ^{1/2} f' = O(s⁻¹)` for
`f = O(s⁻²)` and `f' = O(s⁻³)`. -/
private lemma isBigO_deriv_sqrt_tailWeight_smul (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hc : 0 < c) (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) (hf : Differentiable ℝ f)
    (hfO : f =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹) (hf'O : deriv f =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    (deriv fun s ↦ √(tailWeight v c a s) • f s) =O[atTop] fun s ↦ s⁻¹ := by
  have hρ : Differentiable ℝ fun s ↦ √(tailWeight v c a s) :=
    ((contDiff_tailWeight hv fun s _ ↦ hne s).sqrt fun s ↦
      (tailWeight_pos hc (fun s _ ↦ hne s) s).ne').differentiable (by simp)
  have hderiv : (deriv fun s ↦ √(tailWeight v c a s) • f s) = fun s ↦
      deriv (fun s ↦ √(tailWeight v c a s)) s • f s + √(tailWeight v c a s) • deriv f s := by
    ext s
    rw [show deriv (fun s ↦ √(tailWeight v c a s) • f s) s = _ from
      ((hρ s).hasDerivAt.smul (hf s).hasDerivAt).deriv, add_comm]
  rw [hderiv]
  refine IsBigO.add (((isBigO_deriv_sqrt_tailWeight (Eventually.of_forall fun s ↦
    (hv.differentiable (by simp) s).hasDerivAt) hfold hfold').smul hfO).trans ?_)
    (((isBigO_sqrt_tailWeight hfold).smul hf'O).trans ?_)
  · simpa only [pow_zero, one_mul, one_smul] using isBigO_pow_mul_inv_pow (show 0 < 2 by norm_num)
  · simpa only [pow_one, smul_eq_mul] using isBigO_pow_mul_inv_pow (show 1 < 3 by norm_num)

/-- Under the fold estimates, `σ (Π_L f)' = (σ Π_L') f + σ Π_L f' = O(s⁻¹)` for `f = O(s⁻²)` and
`f' = O(s⁻³)`, since `σ ‖Π_L'‖ = O(s)` and `σ = O(s²)`. -/
private lemma isBigO_tailWeight_smul_deriv_starProjection (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) (hf : Differentiable ℝ f)
    (hfO : f =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹) (hf'O : deriv f =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    (fun s ↦ tailWeight v c a s • deriv (fun s ↦ (ℝ ∙ v s).starProjection (f s)) s) =O[atTop]
      fun s ↦ s⁻¹ := by
  have hP' : (fun s ↦ tailWeight v c a s • starProjectionSpanSingletonFDeriv (v s) (deriv v s))
      =O[atTop] fun s ↦ s :=
    (isBigO_inv_norm_smul_starProjectionSpanSingletonFDeriv hfold hfold').congr'
      (tailWeight_eventuallyEq_atTop.mono fun s hs ↦ by dsimp only; rw [hs]) EventuallyEq.rfl
  have hPfO : (fun s ↦ (ℝ ∙ v s).starProjection (deriv f s)) =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹ :=
    (IsBigO.of_bound 1 (Eventually.of_forall fun s ↦ by
      rw [one_mul]; exact (ℝ ∙ v s).norm_starProjection_apply_le _)).trans hf'O
  have hderiv : (fun s ↦
      tailWeight v c a s • deriv (fun s ↦ (ℝ ∙ v s).starProjection (f s)) s) = fun s ↦
      (tailWeight v c a s • starProjectionSpanSingletonFDeriv (v s) (deriv v s)) (f s) +
        tailWeight v c a s • (ℝ ∙ v s).starProjection (deriv f s) := by
    ext s
    rw [(((hv.differentiable (by simp) s).hasDerivAt).starProjection_span_singleton_apply
      (hne s) (hf s).hasDerivAt).deriv, smul_add]
    rfl
  rw [hderiv]
  refine IsBigO.add ((hP'.clm_apply hfO).trans ?_) (((isBigO_tailWeight hfold).smul hPfO).trans ?_)
  · simpa only [pow_one] using isBigO_pow_mul_inv_pow (show 1 < 2 by norm_num)
  · simpa only [smul_eq_mul] using isBigO_pow_mul_inv_pow (show 2 < 3 by norm_num)

end Decay

namespace DegenerateEndWeight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ℝ → E} {c a : ℝ}
  (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- **Sections of translation order at a degenerate tail lie in `W_u`.** Let the velocity `v` of
a trajectory be smooth and never vanish, with the fold estimates `s⁻² = O(‖v s‖)` and
`v' = O(s⁻³)` at `+∞`, and take its tail weight `σ` and longitudinal projections `Π_L`
(`TauCeti.DegenerateEndWeight.ofVelocity`). Let `f` be a smooth section vanishing on `(-∞, b)`
with `f = O(s⁻²)` and `f' = O(s⁻³)` at `+∞`, the decay of the translation variation `u_s`. Then,
for `1 < q < ∞`, there is an element of `W_u` whose components are the classes of `σ^{1/2} f`,
`(σ^{1/2} f)'` and `σ (Π_L f)'`. -/
theorem exists_mem_weightedSobolev_ofVelocity (hq : 1 < q) (hq' : q ≠ ⊤) (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hc : 0 < c)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    {b : ℝ} (hfb : ∀ s < b, f s = 0) (hfO : f =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hf'O : deriv f =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    ∃ x ∈ (ofVelocity v c a hv hne hc).weightedSobolev q,
      x 0 =ᵐ[volume] (fun s ↦ √(tailWeight v c a s) • f s) ∧
      x 1 =ᵐ[volume] (deriv fun s ↦ √(tailWeight v c a s) • f s) ∧
      x 2 =ᵐ[volume] fun s ↦
        tailWeight v c a s • deriv (fun s ↦ (ℝ ∙ v s).starProjection (f s)) s := by
  have hσ : ContDiff ℝ ∞ (tailWeight v c a) := contDiff_tailWeight hv fun s _ ↦ hne s
  have hPf : ContDiff ℝ ∞ fun s ↦ (ℝ ∙ v s).starProjection (f s) :=
    (hv.starProjection_span_singleton hne).clm_apply hf
  have hg : ContDiff ℝ ∞ fun s ↦ √(tailWeight v c a s) • f s :=
    (hσ.sqrt fun s ↦ (tailWeight_pos hc (fun s _ ↦ hne s) s).ne').smul hf
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  -- the four weighted components of `f` are continuous, vanish on `(-∞, b)` and are `O(s⁻¹)`
  have h₀ : MemLp (fun s ↦ √(tailWeight v c a s) • f s) q volume :=
    memLp_of_eq_zero_of_isBigO hg.continuous (b := b) (fun s hs ↦ by simp [hfb s hs])
      (((isBigO_sqrt_tailWeight hfold).smul hfO).trans (by
        simpa only [pow_one, smul_eq_mul] using isBigO_pow_mul_inv_pow (show 1 < 2 by norm_num)))
      hq hq'
  have h₁ : MemLp (deriv fun s ↦ √(tailWeight v c a s) • f s) q volume :=
    memLp_of_eq_zero_of_isBigO (hg.continuous_deriv (by simp)) (b := b)
      (fun s hs ↦ deriv_eq_zero_of_eq_zero (fun r hr ↦ by simp [hfb r hr]) hs)
      (isBigO_deriv_sqrt_tailWeight_smul hv hne hc hfold hfold' hfd hfO hf'O) hq hq'
  have h₂ : MemLp (fun s ↦
      tailWeight v c a s • deriv (fun s ↦ (ℝ ∙ v s).starProjection (f s)) s) q volume :=
    memLp_of_eq_zero_of_isBigO (h := fun s ↦
        tailWeight v c a s • deriv (fun s ↦ (ℝ ∙ v s).starProjection (f s)) s)
      (hσ.continuous.smul (hPf.continuous_deriv (by simp))) (b := b) (fun s hs ↦ by
        rw [deriv_eq_zero_of_eq_zero (fun r hr ↦ by simp [hfb r hr]) hs, smul_zero])
      (isBigO_tailWeight_smul_deriv_starProjection hv hne hfold hfold' hfd hfO hf'O) hq hq'
  have h₃ : MemLp (fun s ↦ (1 + |s|)⁻¹ • tailWeight v c a s • (ℝ ∙ v s).starProjection (f s)) q
      volume :=
    memLp_of_eq_zero_of_isBigO
      (h := fun s ↦ (1 + |s|)⁻¹ • tailWeight v c a s • (ℝ ∙ v s).starProjection (f s))
      (((by fun_prop : Continuous fun s : ℝ ↦ 1 + |s|).inv₀
      fun s ↦ (show (0 : ℝ) < 1 + |s| by positivity).ne').smul (hσ.continuous.smul hPf.continuous))
      (b := b) (fun s hs ↦ by simp [hfb s hs])
      (isBigO_inv_smul_tailWeight_smul_starProjection hfold hfO) hq hq'
  obtain ⟨x, hx, hx₀, hx₁, hx₂⟩ := (ofVelocity v c a hv hne hc).exists_mem_weightedSobolev_ae_eq q
    hq' hf (by simpa only [ofVelocity_weight] using h₀) (by simpa only [ofVelocity_weight] using h₁)
    (by simpa only [ofVelocity_weight, ofVelocity_proj] using h₂)
    (by simpa only [ofVelocity_weight, ofVelocity_proj] using h₃)
  simp only [ofVelocity_weight, ofVelocity_proj] at hx₀ hx₁ hx₂
  exact ⟨x, hx, hx₀, hx₁, hx₂⟩

end DegenerateEndWeight

end TauCeti
