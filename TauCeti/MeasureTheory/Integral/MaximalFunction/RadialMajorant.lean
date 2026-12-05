/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.Monotone
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Radially decreasing majorants and the uncentred maximal function

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E`, and let
`M_u f` be the uncentred maximal function of `f` (`TauCeti.uncenteredMaximalFunction`). If a
weight `y ↦ ρ ‖y‖` is radially decreasing, then at **every** point `x`

`∫⁻ y, ρ ‖y‖ * ‖f (x - y)‖ₑ ∂μ ≤ (∫⁻ y, ρ ‖y‖ ∂μ) * M_u f x`.

The weight may take the value `∞`, for instance at the origin, and no integrability is assumed.
Such a weight is a positive mixture of indicators of centred balls: by the layer cake formula it
is the integral of the indicators of its superlevel sets `{y | t ≤ ρ ‖y‖}`, and these are closed
under passing to vectors of smaller norm, hence almost everywhere open balls about `0` or the
whole space. Against a ball `B(0, r)`, the integral of `y ↦ ‖f (x - y)‖ₑ` is the integral of
`‖f‖ₑ` over the ball `B(x, r)`, which contains `x`, so it is at most `μ (B(0, r)) * M_u f x`.

Dilating a kernel `k` by `ε` to `y ↦ ε⁻ᵈ • k (ε⁻¹ • y)`, where `d` is the dimension of `E`, dilates
a radially decreasing majorant of `k` without changing its integral. Hence the bound holds
uniformly in `ε` for every kernel dominated a.e. by a radially decreasing integrable function.
For a real or complex kernel this bounds the convolutions `k_ε ⋆ f` at `x` by the `L¹` norm of the
majorant times `M_u f x`, and shows that these convolutions exist at every point where
`M_u f x < ∞`. For an `Lᵖ` function, `1 ≤ p ≤ ∞`, this holds at every Lebesgue point
(`TauCeti.uncenteredMaximalFunction_lt_top_of_tendsto_setAverage_norm_sub`). These are the
estimates behind the convergence of approximate identities with radially decreasing majorants at
Lebesgue points.

## Main declarations

* `TauCeti.exists_ae_eq_ball_zero`: a bounded set closed under passing to vectors of smaller norm
  is almost everywhere an open ball about `0`.
* `TauCeti.setLIntegral_eNorm_sub_le_measure_mul_uncenteredMaximalFunction`: the bound for the
  indicator of a set closed under passing to vectors of smaller norm.
* `TauCeti.lintegral_mul_eNorm_sub_le_mul_uncenteredMaximalFunction`: the bound for a radially
  decreasing weight.
* `TauCeti.lintegral_eNorm_inv_pow_finrank_smul_comp_inv_smul_mul_le`: the bound for every
  dilation of a kernel dominated by a radially decreasing weight.
* `TauCeti.eNorm_convolution_inv_pow_finrank_smul_comp_inv_smul_le` and
  `TauCeti.convolutionExistsAt_inv_pow_finrank_smul_comp_inv_smul`: the consequences for the
  convolutions `k_ε ⋆ f` with a real or complex kernel.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter III,
  §2.2, Theorem 2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Proposition 2.3.8.
-/

public section

namespace TauCeti

open MeasureTheory Metric Module Set
open scoped ENNReal Convolution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] [ENorm F]

/-- Against the ball `B(0, r)`, the integral of `y ↦ ‖f (x - y)‖ₑ` is at most the measure of the
ball times the uncentred maximal function at `x`: it is the integral of `‖f‖ₑ` over `B(x, r)`. -/
private theorem setLIntegral_ball_zero_eNorm_sub_le (f : E → F) (x : E) (r : ℝ) :
    ∫⁻ y in ball 0 r, ‖f (x - y)‖ₑ ∂μ ≤ μ (ball 0 r) * uncenteredMaximalFunction μ f x := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have hpre : (fun y => x - y) ⁻¹' ball x r = ball 0 r := by
    ext y
    simp [dist_eq_norm]
  calc ∫⁻ y in ball 0 r, ‖f (x - y)‖ₑ ∂μ = ∫⁻ z in ball x r, ‖f z‖ₑ ∂μ := by
        rw [← hpre]
        exact (Measure.measurePreserving_sub_left μ x).setLIntegral_comp_preimage_emb
          (MeasurableEquiv.subLeft x).measurableEmbedding (fun z => ‖f z‖ₑ) (ball x r)
    _ ≤ μ (ball x r) * uncenteredMaximalFunction μ f x :=
        setLIntegral_ball_le_measure_mul_uncenteredMaximalFunction measure_ball_lt_top.ne
          (mem_ball_self hr)
    _ = μ (ball 0 r) * uncenteredMaximalFunction μ f x := by rw [Measure.addHaar_ball_center]

/-- For an additive Haar measure, a set that is closed under passing to vectors of smaller norm
and has bounded norms is almost everywhere equal to an open ball about `0`. -/
theorem exists_ae_eq_ball_zero {A : Set E} (hA : ∀ y ∈ A, ∀ z, ‖z‖ ≤ ‖y‖ → z ∈ A)
    (hAb : BddAbove (norm '' A)) : ∃ r : ℝ, A =ᵐ[μ] ball (0 : E) r := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- On the zero space every nonempty set is the whole space, which is `B(0, 1)`.
    have hball : ball (0 : E) 1 = univ :=
      eq_univ_of_forall fun y => by simp [Subsingleton.elim y 0]
    exact ⟨1, by rw [hne.eq_univ, hball]⟩
  -- Otherwise `A` lies between the open and closed balls of radius `sSup ‖A‖`, and spheres are
  -- null.
  set R := sSup (norm '' A)
  have hball : ball (0 : E) R ⊆ A := fun z hz => by
    obtain ⟨_, ⟨y, hy, rfl⟩, hzy⟩ :=
      exists_lt_of_lt_csSup (hne.image _) (mem_ball_zero_iff.1 hz)
    exact hA y hy z hzy.le
  have hclosed : A ⊆ closedBall (0 : E) R := fun y hy =>
    mem_closedBall_zero_iff.2 (le_csSup hAb (mem_image_of_mem _ hy))
  refine ⟨R, (ae_eq_of_subset_of_measure_ge hball ?_ measurableSet_ball.nullMeasurableSet
    ((measure_mono hclosed).trans_lt measure_closedBall_lt_top).ne).symm⟩
  exact (measure_mono hclosed).trans (Measure.addHaar_closedBall_eq_addHaar_ball μ 0 R).le

/-- **Maximal bound against a centred radial set.** Let `A` be closed under passing to vectors of
smaller norm, for instance an open or closed ball about `0` or a superlevel set of a radially
decreasing function. Then at every point `x`, the integral of `y ↦ ‖f (x - y)‖ₑ` over `A` is at
most `μ A` times the uncentred maximal function of `f` at `x`. No measurability is needed. -/
theorem setLIntegral_eNorm_sub_le_measure_mul_uncenteredMaximalFunction {A : Set E}
    (hA : ∀ y ∈ A, ∀ z, ‖z‖ ≤ ‖y‖ → z ∈ A) (f : E → F) (x : E) :
    ∫⁻ y in A, ‖f (x - y)‖ₑ ∂μ ≤ μ A * uncenteredMaximalFunction μ f x := by
  -- Exhaust `A` by its bounded parts `A ∩ B(0, n)`, each almost everywhere a centred ball.
  have hmono : Monotone fun n : ℕ => A ∩ ball (0 : E) n := fun m n hmn =>
    inter_subset_inter_right _ (ball_subset_ball (Nat.cast_le.2 hmn))
  have hunion : ⋃ n : ℕ, A ∩ ball (0 : E) n = A := by
    rw [← inter_iUnion, iUnion_ball_nat, inter_univ]
  have hpart (n : ℕ) : ∫⁻ y in A ∩ ball 0 n, ‖f (x - y)‖ₑ ∂μ ≤
      μ (A ∩ ball 0 n) * uncenteredMaximalFunction μ f x := by
    obtain ⟨r, hr⟩ := exists_ae_eq_ball_zero (μ := μ) (A := A ∩ ball 0 n)
      (fun y hy z hzy => ⟨hA y hy.1 z hzy, mem_ball_zero_iff.2
        (hzy.trans_lt (mem_ball_zero_iff.1 hy.2))⟩)
      ⟨n, forall_mem_image.2 fun y hy => (mem_ball_zero_iff.1 hy.2).le⟩
    rw [setLIntegral_congr hr, measure_congr hr]
    exact setLIntegral_ball_zero_eNorm_sub_le f x r
  conv_lhs => rw [← hunion]
  rw [setLIntegral_iUnion_of_directed _ hmono.directed_le]
  calc ⨆ n : ℕ, ∫⁻ y in A ∩ ball 0 n, ‖f (x - y)‖ₑ ∂μ
      ≤ ⨆ n : ℕ, μ (A ∩ ball 0 n) * uncenteredMaximalFunction μ f x := iSup_mono hpart
    _ = μ A * uncenteredMaximalFunction μ f x := by
      rw [← ENNReal.iSup_mul, ← hmono.measure_iUnion, hunion]

/-- **Maximal bound for a radially decreasing weight.** If `ρ` is antitone on `[0, ∞)`, then at
every point `x`,

`∫⁻ y, ρ ‖y‖ * ‖f (x - y)‖ₑ ∂μ ≤ (∫⁻ y, ρ ‖y‖ ∂μ) * M_u f x`,

where `M_u f` is the uncentred maximal function. The weight may take the value `∞`. -/
theorem lintegral_mul_eNorm_sub_le_mul_uncenteredMaximalFunction {ρ : ℝ → ℝ≥0∞}
    (hρ : AntitoneOn ρ (Ici 0)) {f : E → F} (hf : AEMeasurable (fun y => ‖f y‖ₑ) μ) (x : E) :
    ∫⁻ y, ρ ‖y‖ * ‖f (x - y)‖ₑ ∂μ ≤
      (∫⁻ y, ρ ‖y‖ ∂μ) * uncenteredMaximalFunction μ f x := by
  set g : E → ℝ≥0∞ := fun y => ‖f (x - y)‖ₑ
  have hg : AEMeasurable g μ :=
    hf.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving
  -- `ρ` is monotone into the order dual of `ℝ≥0∞`, which carries the same measurable space.
  have hρm : Measurable fun y : E => ρ ‖y‖ :=
    hρ.dual_right.measurable_comp (α := ℝ≥0∞ᵒᵈ) continuous_norm.measurable fun y => norm_nonneg y
  -- The superlevel sets of the weight are closed under passing to vectors of smaller norm.
  have hlevel (t : ℝ) : ∀ y ∈ {y : E | ENNReal.ofReal t ≤ ρ ‖y‖}, ∀ z, ‖z‖ ≤ ‖y‖ →
      z ∈ {y : E | ENNReal.ofReal t ≤ ρ ‖y‖} := fun y hy z hzy =>
    le_trans hy (hρ (mem_Ici.2 (norm_nonneg z)) (mem_Ici.2 (norm_nonneg y)) hzy)
  have hdist : Measurable fun t : ℝ => μ {y : E | ENNReal.ofReal t ≤ ρ ‖y‖} :=
    Antitone.measurable fun _ _ hst =>
      measure_mono fun _ hy => le_trans (ENNReal.ofReal_le_ofReal hst) hy
  -- Apply the layer cake formula to the weight, against `g μ` and against `μ`.
  calc ∫⁻ y, ρ ‖y‖ * g y ∂μ
      = ∫⁻ y, ρ ‖y‖ ∂(μ.withDensity g) := by
        rw [lintegral_withDensity_eq_lintegral_mul₀ hg hρm.aemeasurable]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ t in Ioi 0, μ.withDensity g {y | ENNReal.ofReal t ≤ ρ ‖y‖} :=
        lintegral_eq_lintegral_measure_ofReal_le _ hρm.aemeasurable
    _ ≤ ∫⁻ t in Ioi 0, μ {y | ENNReal.ofReal t ≤ ρ ‖y‖} * uncenteredMaximalFunction μ f x := by
        refine lintegral_mono fun t => ?_
        rw [withDensity_apply' g]
        exact setLIntegral_eNorm_sub_le_measure_mul_uncenteredMaximalFunction (hlevel t) f x
    _ = (∫⁻ y, ρ ‖y‖ ∂μ) * uncenteredMaximalFunction μ f x := by
        rw [lintegral_mul_const _ hdist, lintegral_eq_lintegral_measure_ofReal_le μ
          hρm.aemeasurable]

/-- **Maximal bound for dilated kernels.** Let `k` be dominated almost everywhere by `ρ ‖·‖`,
where `ρ` is antitone on `[0, ∞)`. Then for every scale `ε` and every point `x`, the dilation
`y ↦ ε⁻ᵈ • k (ε⁻¹ • y)` of `k`, where `d` is the dimension of `E`, satisfies

`∫⁻ y, ‖ε⁻ᵈ • k (ε⁻¹ • y)‖ₑ * ‖f (x - y)‖ₑ ∂μ ≤ (∫⁻ y, ρ ‖y‖ ∂μ) * M_u f x`,

where `M_u f` is the uncentred maximal function. -/
theorem lintegral_eNorm_inv_pow_finrank_smul_comp_inv_smul_mul_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {k : E → G} {ρ : ℝ → ℝ≥0∞} (hρ : AntitoneOn ρ (Ici 0))
    (hk : ∀ᵐ y ∂μ, ‖k y‖ₑ ≤ ρ ‖y‖) {f : E → F} (hf : AEMeasurable (fun y => ‖f y‖ₑ) μ) (x : E)
    (ε : ℝ) :
    ∫⁻ y, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)‖ₑ * ‖f (x - y)‖ₑ ∂μ ≤
      (∫⁻ y, ρ ‖y‖ ∂μ) * uncenteredMaximalFunction μ f x := by
  have hmain := lintegral_mul_eNorm_sub_le_mul_uncenteredMaximalFunction hρ hf x
  rcases eq_or_ne ε 0 with rfl | hε
  · -- At scale `0` the dilation is `0` in positive dimension and `k` in dimension `0`.
    rcases eq_or_ne (finrank ℝ E) 0 with hd | hd
    · have : Subsingleton E := finrank_zero_iff.1 hd
      refine le_trans (lintegral_mono_ae ?_) hmain
      filter_upwards [hk] with y hy
      simp only [hd, pow_zero, inv_one, one_smul, Subsingleton.elim ((0 : ℝ)⁻¹ • y) y]
      gcongr
    · simp [zero_pow hd]
  -- At scale `ε ≠ 0` the dilation is dominated by the dilated weight, which has the same mass.
  set c : ℝ≥0∞ := ENNReal.ofReal |ε ^ finrank ℝ E|⁻¹
  set ρε : ℝ → ℝ≥0∞ := fun s => c * ρ (|ε|⁻¹ * s)
  have hρε : AntitoneOn ρε (Ici 0) := fun s hs t ht hst => by
    have hε' : 0 ≤ |ε|⁻¹ := inv_nonneg.2 (abs_nonneg ε)
    exact mul_le_mul_right (hρ (mem_Ici.2 (mul_nonneg hε' hs)) (mem_Ici.2 (mul_nonneg hε' ht))
      (mul_le_mul_of_nonneg_left hst hε')) c
  have hnorm (y : E) : ‖ε⁻¹ • y‖ = |ε|⁻¹ * ‖y‖ := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs]
  have hmass : ∫⁻ y, ρε ‖y‖ ∂μ = ∫⁻ y, ρ ‖y‖ ∂μ := by
    simp only [ρε, ← hnorm]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Measure.lintegral_comp_inv_smul μ (fun y => ρ ‖y‖) hε, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.2 (abs_nonneg _)),
      inv_mul_cancel₀ (abs_ne_zero.2 (pow_ne_zero _ hε)), ENNReal.ofReal_one, one_mul]
  have hkε : ∀ᵐ y ∂μ, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)‖ₑ ≤ ρε ‖y‖ := by
    have hk' : ∀ᵐ y ∂μ, ‖k (ε⁻¹ • y)‖ₑ ≤ ρ ‖ε⁻¹ • y‖ :=
      (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hε)).ae hk
    have hc : ‖(ε ^ finrank ℝ E)⁻¹‖ₑ = c := by
      rw [← ofReal_norm, norm_inv, Real.norm_eq_abs]
    filter_upwards [hk'] with y hy
    rw [eNorm_smul, hc]
    exact (mul_le_mul_right hy c).trans_eq (by simp only [ρε, hnorm])
  calc ∫⁻ y, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)‖ₑ * ‖f (x - y)‖ₑ ∂μ
      ≤ ∫⁻ y, ρε ‖y‖ * ‖f (x - y)‖ₑ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hkε] with y hy
        gcongr
    _ ≤ (∫⁻ y, ρε ‖y‖ ∂μ) * uncenteredMaximalFunction μ f x :=
        lintegral_mul_eNorm_sub_le_mul_uncenteredMaximalFunction hρε hf x
    _ = (∫⁻ y, ρ ‖y‖ ∂μ) * uncenteredMaximalFunction μ f x := by rw [hmass]

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Maximal bound for convolutions with dilated kernels.** Let the real or complex kernel `k`
be dominated almost everywhere by `ρ ‖·‖`, where `ρ` is antitone on `[0, ∞)`. Then for every
scale `ε`, the convolution of `f` with the dilation `k_ε(y) = ε⁻ᵈ • k (ε⁻¹ • y)` satisfies
`‖(k_ε ⋆ f) x‖ₑ ≤ (∫⁻ y, ρ ‖y‖ ∂μ) * M_u f x` at every point `x`, where `M_u f` is the uncentred
maximal function. -/
theorem eNorm_convolution_inv_pow_finrank_smul_comp_inv_smul_le [NormedSpace ℝ X] {k : E → 𝕜}
    {ρ : ℝ → ℝ≥0∞} (hρ : AntitoneOn ρ (Ici 0)) (hk : ∀ᵐ y ∂μ, ‖k y‖ₑ ≤ ρ ‖y‖) {f : E → X}
    (hf : AEStronglyMeasurable f μ) (x : E) (ε : ℝ) :
    ‖((fun y => (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) ⋆[ContinuousLinearMap.lsmul 𝕜 𝕜, μ] f) x‖ₑ ≤
      (∫⁻ y, ρ ‖y‖ ∂μ) * uncenteredMaximalFunction μ f x := by
  rw [convolution_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    (le_of_eq_of_le (lintegral_congr fun y => ?_)
      (lintegral_eNorm_inv_pow_finrank_smul_comp_inv_smul_mul_le hρ hk hf.eNorm x ε))
  rw [ContinuousLinearMap.lsmul_apply, eNorm_smul]

/-- **Convolutions with dilated kernels exist where the maximal function is finite.** Let the
real or complex kernel `k` be dominated almost everywhere by `ρ ‖·‖`, where `ρ` is antitone on
`[0, ∞)` with `∫⁻ y, ρ ‖y‖ ∂μ < ∞`. Then at every point `x` where the uncentred maximal function
of `f` is finite, the convolution of `f` with every dilation `y ↦ ε⁻ᵈ • k (ε⁻¹ • y)` exists. -/
theorem convolutionExistsAt_inv_pow_finrank_smul_comp_inv_smul {k : E → 𝕜}
    (hkm : AEStronglyMeasurable k μ) {ρ : ℝ → ℝ≥0∞} (hρ : AntitoneOn ρ (Ici 0))
    (hmass : ∫⁻ y, ρ ‖y‖ ∂μ ≠ ∞)
    (hk : ∀ᵐ y ∂μ, ‖k y‖ₑ ≤ ρ ‖y‖) {f : E → X} (hf : AEStronglyMeasurable f μ) {x : E}
    (hx : uncenteredMaximalFunction μ f x ≠ ∞) (ε : ℝ) :
    ConvolutionExistsAt (fun y => (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) f x
      (ContinuousLinearMap.lsmul 𝕜 𝕜) μ := by
  have hkε : AEStronglyMeasurable (fun y => (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) μ := by
    rcases eq_or_ne ε 0 with rfl | hε
    · simp only [inv_zero, zero_smul]
      exact aestronglyMeasurable_const
    · exact (hkm.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hε))).const_smul _
  refine ⟨hkε.smul (hf.comp_measurePreserving (Measure.measurePreserving_sub_left μ x)), ?_⟩
  refine lt_of_le_of_lt (le_of_eq_of_le (lintegral_congr fun y => ?_)
    (lintegral_eNorm_inv_pow_finrank_smul_comp_inv_smul_mul_le hρ hk hf.eNorm x ε))
    (ENNReal.mul_lt_top hmass.lt_top hx.lt_top)
  dsimp only
  rw [ContinuousLinearMap.lsmul_apply, eNorm_smul]

end TauCeti
