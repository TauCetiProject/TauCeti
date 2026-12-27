/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction
public import TauCeti.MeasureTheory.Function.RadialEnvelope
public import Mathlib.Analysis.Convolution
-- Proof-only: the convolution bridges `MeasureTheory.enorm_convolution_le_lintegral` and
-- `MeasureTheory.convolutionExistsAt_of_lintegral_lt_top`.
import TauCeti.Analysis.Convolution.Young
-- Proof-only: the layer-cake formulas `MeasureTheory.lintegral_eq_lintegral_measure_ofReal_le`
-- and `TauCeti.lintegral_mul_eq_lintegral_setLIntegral_ofReal_le`.
import TauCeti.MeasureTheory.Integral.LayerCake
-- Proof-only: Haar measures on finite-dimensional spaces are invariant under negation.
import Mathlib.MeasureTheory.Measure.Haar.Unique
-- Proof-only: the dilation law `MeasureTheory.Measure.lintegral_comp_inv_smul`.
import TauCeti.MeasureTheory.Integral.Dilation
-- Proof-only: `AntitoneOn.comp_sup_right` for clamping `ρ` at `0`.
import TauCeti.Order.Monotone.Basic

/-!
# Radially decreasing kernels and the maximal function

Let `ρ : ℝ → ℝ≥0∞` be nonincreasing on `[0, ∞)`. Integrating `‖f‖ₑ` against the kernel
`y ↦ ρ (dist y x)` is controlled by the centred maximal function `M f` of
`TauCeti.maximalFunction`:

`∫⁻ y, ρ (dist y x) * ‖f y‖ₑ ∂μ ≤ (∫⁻ y, ρ (dist y x) ∂μ) * M f x`

(`TauCeti.lintegral_mul_le_lintegral_mul_maximalFunction`), at **every** point `x`, for every
measure on a proper metric space that is finite on compact sets. The constant is the mass of the
kernel. By the layer-cake formula the kernel is a superposition of the indicators of its
superlevel sets `{y | t ≤ ρ (dist y x)}`. Each such set contains, together with a point, every
point at most as far from `x`. Such a set is an open ball, a closed ball or the whole space about
`x`, and the integral of `‖f‖ₑ` over it is at most its measure times `M f x`
(`TauCeti.setLIntegral_le_measure_mul_maximalFunction_of_dist_le`).

For an additive Haar measure on a proper normed additive group the bound takes the
convolution form. If `‖k y‖ₑ ≤ ρ ‖y‖` almost everywhere, then
`∫⁻ y, ‖k y‖ₑ * ‖f (x - y)‖ₑ ∂μ ≤ (∫⁻ y, ρ ‖y‖ ∂μ) * M f x`. On a finite-dimensional real
normed space this also holds, with the same constant, for every dilation
`k_ε y = ε⁻ⁿ k (ε⁻¹ • y)`, `ε > 0`, where `n` is the dimension: `k_ε` is dominated by the
dilated profile, which has the same mass. Consequently, the convolution `(k_ε ⋆ f) x` exists
wherever the kernel profile has finite mass and `M f x < ∞`, provided `k` and `f` are almost
everywhere strongly measurable, and its norm is at most `(∫⁻ y, ρ ‖y‖ ∂μ) * M f x`, uniformly
in `ε`. Since `M f ≤ M_u f` for the uncentred maximal function
`TauCeti.uncenteredMaximalFunction`, all bounds also hold with `M_u f`.

These are the uniform bounds behind the convergence of approximate identities with radially
decreasing integrable majorants, such as the Gauss–Weierstrass and Poisson kernels.

The least radially decreasing majorant of a kernel `k` is its radial envelope
`TauCeti.radialEnvelope μ k`, the essential supremum of `‖k‖ₑ` outside centred balls. Hence the
optimal constant obtained this way is the mass `∫⁻ y, radialEnvelope μ k ‖y‖ ∂μ`: if it is finite
and `k` and `f` are almost everywhere strongly measurable, then `(k ⋆[L] f) x` exists wherever
`M f x < ∞`, for every continuous bilinear map `L`, with `‖(k ⋆[L] f) x‖ₑ` at most `‖L‖ₑ` times
this mass times `M f x`.

## Main declarations

* `TauCeti.setLIntegral_closedBall_le_measure_mul_maximalFunction`: closed balls about `x`.
* `TauCeti.lintegral_le_measure_univ_mul_maximalFunction`: the whole space.
* `TauCeti.setLIntegral_le_measure_mul_maximalFunction_of_dist_le`: sets that are closed under
  moving points towards `x`.
* `TauCeti.lintegral_mul_le_lintegral_mul_maximalFunction`: the bound for the kernel
  `ρ (dist · x)`.
* `TauCeti.lintegral_eNorm_mul_eNorm_sub_le_lintegral_mul_maximalFunction`: the convolution form
  for a kernel with a radially decreasing majorant.
* `TauCeti.lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction`: the same bound for its
  dilations.
* `TauCeti.convolutionExistsAt_dilation_of_maximalFunction_ne_top` and
  `TauCeti.eNorm_convolution_dilation_le_lintegral_mul_maximalFunction`: existence and the uniform
  norm bound of the dilated convolutions.
* `TauCeti.lintegral_eNorm_mul_eNorm_sub_le_lintegral_radialEnvelope_mul_maximalFunction`,
  `TauCeti.eNorm_convolution_le_eNorm_mul_lintegral_radialEnvelope_mul_maximalFunction`,
  `TauCeti.eNorm_convolution_le_lintegral_radialEnvelope_mul_maximalFunction` and
  `TauCeti.convolutionExistsAt_of_lintegral_radialEnvelope_ne_top`: the same bounds with the
  radial envelope of the kernel as its majorant, for convolutions along any continuous bilinear
  map `L` (with the factor `‖L‖ₑ`) and in the scalar case.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter III,
  §2.2, Theorem 2.
* L. Grafakos, *Classical Fourier Analysis*, Theorem 2.1.10.
* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces, Volume II*,
  Section 8.2.a, pp. 184–185, for kernels dominated by their radial envelope.
* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces, Volume I*,
  Section 2.3.
-/

public section

open MeasureTheory Metric Set Filter Topology Module ContinuousLinearMap
open scoped ENNReal Convolution

namespace TauCeti

section PseudoMetricSpace

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [ProperSpace X] [ENorm F] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {f : X → F} {x : X}

/-- The integral of `‖f‖ₑ` over a closed ball is at most the measure of the ball times the
maximal function at its centre. The closed ball is the decreasing intersection of the open balls
of larger radii. -/
theorem setLIntegral_closedBall_le_measure_mul_maximalFunction (r : ℝ) :
    ∫⁻ y in closedBall x r, ‖f y‖ₑ ∂μ ≤ μ (closedBall x r) * maximalFunction μ f x := by
  by_cases h0 : μ (closedBall x r) = 0
  · simp [Measure.restrict_eq_zero.2 h0, h0]
  have hlim : Tendsto (fun s => μ (ball x s) * maximalFunction μ f x) (𝓝[>] r)
      (𝓝 (μ (closedBall x r) * maximalFunction μ f x)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl h0)
    rw [← biInter_gt_ball x r]
    exact tendsto_measure_biInter_gt (fun _ _ => measurableSet_ball.nullMeasurableSet)
      (fun _ _ _ hst => ball_subset_ball hst) ⟨r + 1, by linarith, measure_ball_lt_top.ne⟩
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s (hs : r < s) => ?_)
  exact (lintegral_mono_set (closedBall_subset_ball hs)).trans
    (setLIntegral_ball_le_measure_mul_maximalFunction measure_ball_lt_top.ne)

omit [OpensMeasurableSpace X] in
/-- The integral of `‖f‖ₑ` over the whole space is at most its measure times the maximal function
at any point: the space is the increasing union of the balls about that point. -/
theorem lintegral_le_measure_univ_mul_maximalFunction (x : X) :
    ∫⁻ y, ‖f y‖ₑ ∂μ ≤ μ univ * maximalFunction μ f x := by
  rw [← setLIntegral_univ, ← iUnion_ball_nat x, setLIntegral_iUnion_of_directed _
    (Monotone.directed_le fun m n hmn => ball_subset_ball (by exact_mod_cast hmn))]
  exact iSup_le fun n => (setLIntegral_ball_le_measure_mul_maximalFunction
    measure_ball_lt_top.ne).trans
    (by gcongr; exact subset_iUnion (fun n : ℕ => ball x (n : ℝ)) n)

/-- **Sets closed under moving towards the centre.** If `S` contains, together with each of its
points, every point at most as far from `x`, then the integral of `‖f‖ₑ` over `S` is at most
`μ S` times the maximal function at `x`. Such a set is an open ball (possibly empty), a closed
ball or the whole space about `x`. -/
theorem setLIntegral_le_measure_mul_maximalFunction_of_dist_le {S : Set X}
    (hS : ∀ y ∈ S, ∀ z, dist z x ≤ dist y x → z ∈ S) :
    ∫⁻ y in S, ‖f y‖ₑ ∂μ ≤ μ S * maximalFunction μ f x := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  set D := (fun y => dist y x) '' S
  by_cases hbdd : BddAbove D
  · by_cases hR : sSup D ∈ D
    · -- The largest distance is attained, so `S` is the closed ball of that radius.
      obtain ⟨y, hy, hyR⟩ := hR
      have hS' : S = closedBall x (sSup D) := by
        ext z
        refine ⟨fun hz => mem_closedBall.2 (le_csSup hbdd ⟨z, hz, rfl⟩), fun hz => ?_⟩
        exact hS y hy z ((mem_closedBall.1 hz).trans hyR.ge)
      rw [hS']
      exact setLIntegral_closedBall_le_measure_mul_maximalFunction _
    · -- The largest distance is not attained, so `S` is the open ball of that radius.
      have hS' : S = ball x (sSup D) := by
        ext z
        refine ⟨fun hz => mem_ball.2 ((le_csSup hbdd ⟨z, hz, rfl⟩).lt_of_ne
          fun h => hR (h ▸ ⟨z, hz, rfl⟩)), fun hz => ?_⟩
        obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hne.image _) (mem_ball.1 hz)
        exact hS y hy z hlt.le
      rw [hS']
      exact setLIntegral_ball_le_measure_mul_maximalFunction measure_ball_lt_top.ne
  · -- The distances are unbounded, so `S` is the whole space.
    have hS' : S = univ := eq_univ_of_forall fun z => by
      obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := not_bddAbove_iff.1 hbdd (dist z x)
      exact hS y hy z hlt.le
    rw [hS', Measure.restrict_univ]
    exact lintegral_le_measure_univ_mul_maximalFunction x

/-- **Radially decreasing kernels are controlled by the maximal function.** If `ρ` is
nonincreasing on `[0, ∞)`, then at every point `x`

`∫⁻ y, ρ (dist y x) * ‖f y‖ₑ ∂μ ≤ (∫⁻ y, ρ (dist y x) ∂μ) * M f x`.

The kernel may take infinite values, in particular at the centre. -/
theorem lintegral_mul_le_lintegral_mul_maximalFunction {ρ : ℝ → ℝ≥0∞}
    (hρ : AntitoneOn ρ (Ici 0)) (hf : AEMeasurable (fun y => ‖f y‖ₑ) μ) (x : X) :
    ∫⁻ y, ρ (dist y x) * ‖f y‖ₑ ∂μ ≤ (∫⁻ y, ρ (dist y x) ∂μ) * maximalFunction μ f x := by
  set Φ : X → ℝ≥0∞ := fun y => ρ (dist y x)
  -- `ρ (max s 0)` is antitone on all of `ℝ`, which gives the measurability of `Φ`.
  have hΦ : Measurable Φ := by
    have hanti : Antitone fun s : ℝ => ρ (max s 0) := hρ.comp_sup_right
    have hd : Continuous fun y => dist y x := continuous_id.dist continuous_const
    have hcomp : Φ = (fun s : ℝ => ρ (max s 0)) ∘ fun y => dist y x := by
      ext y
      simp [Φ]
    rw [hcomp]
    exact hanti.measurable.comp hd.measurable
  -- The distribution function of `Φ` is antitone, hence measurable.
  have hdist : Measurable fun t : ℝ => μ {y | ENNReal.ofReal t ≤ Φ y} :=
    Antitone.measurable fun s t hst => measure_mono fun y hy =>
      (ENNReal.ofReal_le_ofReal hst).trans hy
  -- Layer cake for `Φ` against the weight `‖f‖ₑ`, and against `μ`.
  rw [lintegral_mul_eq_lintegral_setLIntegral_ofReal_le μ hΦ.aemeasurable hf,
    lintegral_eq_lintegral_measure_ofReal_le _ hΦ.aemeasurable,
    ← lintegral_mul_const'' _ hdist.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun t _ => ?_
  exact setLIntegral_le_measure_mul_maximalFunction_of_dist_le fun y hy z hz =>
    hy.trans (hρ dist_nonneg dist_nonneg hz)

end PseudoMetricSpace

section Haar

variable {E F : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {ρ : ℝ → ℝ≥0∞}

section ENorm

variable [ENorm F] {f : E → F}

/-- **Kernels with a radially decreasing majorant**, in convolution form. If `ρ` is nonincreasing
on `[0, ∞)` and `‖k y‖ₑ ≤ ρ ‖y‖` almost everywhere, then at every point `x`

`∫⁻ y, ‖k y‖ₑ * ‖f (x - y)‖ₑ ∂μ ≤ (∫⁻ y, ρ ‖y‖ ∂μ) * M f x`. -/
theorem lintegral_eNorm_mul_eNorm_sub_le_lintegral_mul_maximalFunction {G : Type*} [ENorm G]
    {k : E → G} (hρ : AntitoneOn ρ (Ici 0)) (hk : ∀ᵐ y ∂μ, ‖k y‖ₑ ≤ ρ ‖y‖)
    (hf : AEMeasurable (fun y => ‖f y‖ₑ) μ) (x : E) :
    ∫⁻ y, ‖k y‖ₑ * ‖f (x - y)‖ₑ ∂μ ≤ (∫⁻ y, ρ ‖y‖ ∂μ) * maximalFunction μ f x := by
  have hconv : ∫⁻ y, ρ ‖y‖ * ‖f (x - y)‖ₑ ∂μ = ∫⁻ y, ρ (dist y x) * ‖f y‖ₑ ∂μ := by
    rw [← lintegral_sub_left_eq_self (fun y => ρ (dist y x) * ‖f y‖ₑ) x]
    simp
  have hmass : ∫⁻ y, ρ ‖y‖ ∂μ = ∫⁻ y, ρ (dist y x) ∂μ := by
    rw [← lintegral_add_right_eq_self (fun y => ρ (dist y x)) x]
    simp [dist_eq_norm]
  calc ∫⁻ y, ‖k y‖ₑ * ‖f (x - y)‖ₑ ∂μ ≤ ∫⁻ y, ρ ‖y‖ * ‖f (x - y)‖ₑ ∂μ :=
        lintegral_mono_ae (hk.mono fun y hy => by gcongr)
    _ ≤ (∫⁻ y, ρ ‖y‖ ∂μ) * maximalFunction μ f x := by
        rw [hconv, hmass]
        exact lintegral_mul_le_lintegral_mul_maximalFunction hρ hf x

/-- **Dilated kernels with a radially decreasing majorant.** If `ρ` is nonincreasing on `[0, ∞)`
and `‖k y‖ₑ ≤ ρ ‖y‖` almost everywhere, then for every `ε > 0` the dilated kernel
`k_ε y = ε⁻ⁿ k (ε⁻¹ • y)`, where `n` is the dimension, satisfies at every point `x`

`∫⁻ y, ‖k_ε y‖ₑ * ‖f (x - y)‖ₑ ∂μ ≤ (∫⁻ y, ρ ‖y‖ ∂μ) * M f x`.

The bound is uniform in `ε`: the dilated profile `s ↦ ε⁻ⁿ ρ (ε⁻¹ s)` dominates `k_ε` and has the
same mass as `ρ`. -/
theorem lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : E → G}
    (hρ : AntitoneOn ρ (Ici 0))
    (hk : ∀ᵐ y ∂μ, ‖k y‖ₑ ≤ ρ ‖y‖) (hf : AEMeasurable (fun y => ‖f y‖ₑ) μ) (x : E) {ε : ℝ}
    (hε : 0 < ε) :
    ∫⁻ y, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)‖ₑ * ‖f (x - y)‖ₑ ∂μ ≤
      (∫⁻ y, ρ ‖y‖ ∂μ) * maximalFunction μ f x := by
  set c : ℝ≥0∞ := ENNReal.ofReal (ε ^ finrank ℝ E)⁻¹
  have hε' : 0 ≤ ε⁻¹ := inv_nonneg.2 hε.le
  have hsmul (y : E) : ε⁻¹ * ‖y‖ = ‖ε⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hε']
  -- The dilated profile `s ↦ c ρ (ε⁻¹ s)` is antitone, dominates `k_ε` and has the mass of `ρ`.
  have hρε : AntitoneOn (fun s => c * ρ (ε⁻¹ * s)) (Ici 0) := fun a ha b hb hab =>
    mul_le_mul_right (hρ (mul_nonneg hε' ha) (mul_nonneg hε' hb)
      (mul_le_mul_of_nonneg_left hab hε')) c
  have hkε : ∀ᵐ y ∂μ, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)‖ₑ ≤ c * ρ (ε⁻¹ * ‖y‖) := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hε.ne')).ae hk] with y hy
    rw [eNorm_smul, Real.eNorm_of_nonneg (by positivity), hsmul]
    gcongr
  have hc : c * ENNReal.ofReal |ε ^ finrank ℝ E| = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hmass : ∫⁻ y, c * ρ (ε⁻¹ * ‖y‖) ∂μ = ∫⁻ y, ρ ‖y‖ ∂μ := by
    simp_rw [hsmul]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Measure.lintegral_comp_inv_smul μ (fun y => ρ ‖y‖) hε.ne', ← mul_assoc, hc, one_mul]
  rw [← hmass]
  exact lintegral_eNorm_mul_eNorm_sub_le_lintegral_mul_maximalFunction hρε hkε hf x

/-- **Kernels controlled by their radial envelope.** At every point `x`,

`∫⁻ y, ‖k y‖ₑ * ‖f (x - y)‖ₑ ∂μ ≤ (∫⁻ y, radialEnvelope μ k ‖y‖ ∂μ) * M f x`,

where `radialEnvelope μ k` is the least radially decreasing majorant of `k`. -/
theorem lintegral_eNorm_mul_eNorm_sub_le_lintegral_radialEnvelope_mul_maximalFunction
    {G : Type*} [ENorm G] (k : E → G) (hf : AEMeasurable (fun y => ‖f y‖ₑ) μ) (x : E) :
    ∫⁻ y, ‖k y‖ₑ * ‖f (x - y)‖ₑ ∂μ ≤
      (∫⁻ y, radialEnvelope μ k ‖y‖ ∂μ) * maximalFunction μ f x :=
  lintegral_eNorm_mul_eNorm_sub_le_lintegral_mul_maximalFunction
    (radialEnvelope_antitone.antitoneOn _) ae_eNorm_le_radialEnvelope hf x

end ENorm

section Dilation

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
  [NormedSpace ℝ 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] {k : E → 𝕜} {f : E → V}

/-- **The dilated convolutions are bounded by the maximal function.** If `ρ` is nonincreasing on
`[0, ∞)` and `‖k y‖ₑ ≤ ρ ‖y‖` almost everywhere, then for every `ε > 0`, every `f` with
a.e.-measurable extended norm `‖f ·‖ₑ`, and every point `x`,

`‖(k_ε ⋆ f) x‖ₑ ≤ (∫⁻ y, ρ ‖y‖ ∂μ) * M f x`,

where `k_ε y = ε⁻ⁿ k (ε⁻¹ • y)` and `n` is the dimension. -/
theorem eNorm_convolution_dilation_le_lintegral_mul_maximalFunction [NormedSpace ℝ V]
    (hρ : AntitoneOn ρ (Ici 0))
    (hk : ∀ᵐ y ∂μ, ‖k y‖ₑ ≤ ρ ‖y‖) (hf : AEMeasurable (fun y => ‖f y‖ₑ) μ) (x : E) {ε : ℝ}
    (hε : 0 < ε) :
    ‖((fun y => (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ ≤
      (∫⁻ y, ρ ‖y‖ ∂μ) * maximalFunction μ f x := by
  rw [convolution_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simpa only [lsmul_apply, eNorm_smul] using
    lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction hρ hk hf x hε

/-- **Existence of the dilated convolutions where the maximal function is finite.** If `ρ` is
nonincreasing on `[0, ∞)` with finite mass `∫⁻ y, ρ ‖y‖ ∂μ` and `‖k y‖ₑ ≤ ρ ‖y‖` almost
everywhere, then for every `ε > 0` the convolution `(k_ε ⋆ f) x`, where
`k_ε y = ε⁻ⁿ k (ε⁻¹ • y)` and `n` is the dimension, exists at every point `x` with `M f x < ∞`. -/
theorem convolutionExistsAt_dilation_of_maximalFunction_ne_top (hρ : AntitoneOn ρ (Ici 0))
    (hmass : ∫⁻ y, ρ ‖y‖ ∂μ ≠ ∞) (hk_meas : AEStronglyMeasurable k μ)
    (hk : ∀ᵐ y ∂μ, ‖k y‖ₑ ≤ ρ ‖y‖) (hf : AEStronglyMeasurable f μ) {x : E}
    (hMf : maximalFunction μ f x ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ConvolutionExistsAt (fun y => (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) f x (lsmul 𝕜 𝕜) μ := by
  have hkε : AEStronglyMeasurable (fun y => (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) μ :=
    (hk_meas.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hε.ne'))).const_smul _
  refine ⟨hkε.convolution_integrand_snd _ hf x, ?_⟩
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hmass.lt_top hMf.lt_top)
  simpa only [lsmul_apply, eNorm_smul] using
    lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction hρ hk hf.eNorm x hε

end Dilation

section NontriviallyNormedField

variable {𝕜 E' V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  (L : E' →L[𝕜] V →L[𝕜] W) {f : E → V}

/-- **Convolution with a kernel is bounded by the mass of its radial envelope**, for a continuous
bilinear map `L`. At every point `x`,
`‖(k ⋆[L] f) x‖ₑ ≤ ‖L‖ₑ * (∫⁻ y, radialEnvelope μ k ‖y‖ ∂μ) * M f x`. -/
theorem eNorm_convolution_le_eNorm_mul_lintegral_radialEnvelope_mul_maximalFunction
    [NormedSpace ℝ W] (k : E → E') (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (x : E) :
    ‖(k ⋆[L, μ] f) x‖ₑ ≤
      ‖L‖ₑ * (∫⁻ y, radialEnvelope μ k ‖y‖ ∂μ) * maximalFunction μ f x := by
  rw [mul_assoc]
  exact (enorm_convolution_le_lintegral L μ x).trans <| mul_le_mul_right
    (lintegral_eNorm_mul_eNorm_sub_le_lintegral_radialEnvelope_mul_maximalFunction k hf x) _

/-- **Convolution with a scalar kernel is bounded by the mass of its radial envelope.** At every
point `x`, `‖(k ⋆ f) x‖ₑ ≤ (∫⁻ y, radialEnvelope μ k ‖y‖ ∂μ) * M f x`. -/
theorem eNorm_convolution_le_lintegral_radialEnvelope_mul_maximalFunction [NormedSpace ℝ V]
    (k : E → 𝕜) (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (x : E) :
    ‖(k ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ ≤ (∫⁻ y, radialEnvelope μ k ‖y‖ ∂μ) * maximalFunction μ f x := by
  refine (eNorm_convolution_le_eNorm_mul_lintegral_radialEnvelope_mul_maximalFunction
    (lsmul 𝕜 𝕜) k hf x).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left' opENorm_lsmul_le

/-- **Convolution with a kernel of finite envelope mass exists where the maximal function is
finite.** If `k` and `f` are almost everywhere strongly measurable and the radial envelope of `k`
has finite mass, then `(k ⋆[L] f) x` exists, for every continuous bilinear map `L`, at every
point `x` with `M f x < ∞`. -/
theorem convolutionExistsAt_of_lintegral_radialEnvelope_ne_top {k : E → E'}
    (hk : AEStronglyMeasurable k μ) (hmass : ∫⁻ y, radialEnvelope μ k ‖y‖ ∂μ ≠ ∞)
    (hf : AEStronglyMeasurable f μ) {x : E} (hMf : maximalFunction μ f x ≠ ∞) :
    ConvolutionExistsAt k f x L μ :=
  convolutionExistsAt_of_lintegral_lt_top L hk hf <|
    (lintegral_eNorm_mul_eNorm_sub_le_lintegral_radialEnvelope_mul_maximalFunction k hf.eNorm
      x).trans_lt (ENNReal.mul_lt_top hmass.lt_top hMf.lt_top)

end NontriviallyNormedField

end Haar

end TauCeti
