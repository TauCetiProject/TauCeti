/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Deformed.SpectralLimit
public import TauCeti.Probability.RandomMatrices.MatrixBrownian.Basic
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Matrix.SpectralMeasure.ResolventStability
import TauCeti.MeasureTheory.Constructions.BorelSpace.RightContinuous
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence
import TauCeti.Probability.BrownianMotion.Array
import TauCeti.Topology.ContinuousOn.JointLimit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The hydrodynamic limit of matrix Brownian motion

For `N = n + 1` let `H₀ n` be Hermitian `N × N` matrices whose spectral measures tend weakly to a
probability measure `ν`, and let `H n t = matrixBrownian β N (H₀ n) (B n) t` be matrix Brownian
motion started at `H₀ n`, real symmetric noise for `β = 1` and complex Hermitian noise otherwise.
The coordinates of each size are independent Brownian motions; the coupling of the sizes is
arbitrary. This file proves that almost surely the spectral measures of `H n t` converge to
probability measures `μ t`, uniformly for `t` in bounded intervals `[0, T]` in the Lévy–Prokhorov
metric. The limit `μ t` is the law whose resolvent transform solves the Pastur equation
`m = ∫ (x - z - t m)⁻¹ dν(x)` in the upper half-plane; it is continuous in `t`, and `μ 0 = ν`. If
`ν` has compact support, `μ t` is the free convolution `ν ⊞ semicircleReal 0 t`.

At a fixed time this is the limiting spectral law of deformed Gaussian ensembles
(`TauCeti.Probability.ae_tendsto_spectralMeasure_add_smul_gaussianEnsemble`). To pass to all times
at once, no stochastic calculus is used: the resolvent transform moves over a time interval by at
most the root mean square of the increments of the coordinates, up to a constant depending on the
point of evaluation. For the `N²` coordinates, a law of large numbers bounds the mean square of the
increments over an interval of length `δ`, uniformly in the interval, by a multiple of `δ` for all
large `N`. So the transforms are asymptotically equicontinuous in time, and convergence at rational
times suffices.

## Main results

* `TauCeti.Probability.norm_resolventTransform_spectralMeasure_matrixBrownian_sub_le`: the
  resolvent transform moves by at most the root mean square of the coordinate increments.
* `TauCeti.Probability.ae_tendsto_spectralMeasure_matrixBrownian`: almost sure weak convergence at
  a fixed time.
* `TauCeti.Probability.ae_tendstoLocallyUniformly_spectralMeasure_matrixBrownian`: almost sure
  convergence, locally uniformly in time, for the Lévy–Prokhorov metric.
* `TauCeti.Probability.ae_forall_eventually_forall_le_levyProkhorovDist_lt_matrixBrownian`: the
  same convergence in terms of the Lévy–Prokhorov distances for `t ≤ T`.
* `TauCeti.Probability.tendsto_measure_exists_le_lt_levyProkhorovDist_matrixBrownian`: convergence
  in probability, uniformly on `[0, T]`.
* `TauCeti.Probability.exists_ae_tendstoLocallyUniformly_spectralMeasure_matrixBrownian`: existence
  of the limiting family, with its continuity and its value at time `0`.
* `TauCeti.Probability.ae_tendstoLocallyUniformly_spectralMeasure_matrixBrownian_freeConv`: for
  compactly supported `ν` the limit is `ν ⊞ semicircleReal 0 t`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Proposition 4.3.10 and Corollary 4.3.11.
* L. A. Pastur, *On the spectrum of random matrices*, Theoret. and Math. Phys. 10 (1972), 67–74.
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

section Increment

variable {Ω : Type*} {β n : ℕ} {H₀ : Matrix (Fin n) (Fin n) ℂ} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}

open scoped Matrix.Norms.Frobenius in
/-- Between the times `s` and `t`, the resolvent transform at a nonreal point `z` of the spectral
measure of matrix Brownian motion moves by at most `√2 / |Im z|²` times the root mean square of the
increments of the coordinates. -/
theorem norm_resolventTransform_spectralMeasure_matrixBrownian_sub_le [NeZero n]
    (hH₀ : H₀.IsHermitian) (s t : ℝ≥0) (ω : Ω) {z : ℂ} (hz : z.im ≠ 0) :
    ‖resolventTransform ((matrixBrownian β n H₀ B t ω).spectralMeasure
          (isHermitian_matrixBrownian hH₀ t ω) : Measure ℝ) z -
        resolventTransform ((matrixBrownian β n H₀ B s ω).spectralMeasure
          (isHermitian_matrixBrownian hH₀ s ω) : Measure ℝ) z‖ ≤
      |z.im|⁻¹ ^ 2 *
        √(2 * ((Fintype.card (Fin n × Fin n) : ℝ)⁻¹ * ∑ ij, (B ij t ω - B ij s ω) ^ 2)) := by
  refine (norm_resolventTransform_spectralMeasure_sub_le_frobenius _ _ hz).trans ?_
  rw [mul_div_assoc]
  gcongr
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), matrixBrownian_sub_matrixBrownian]
  calc _ ≤ 2 / n * (∑ ij, (B ij t ω - B ij s ω) ^ 2) / (Fintype.card (Fin n) : ℝ) := by
        gcongr
        exact frobenius_norm_gaussianEnsemble_sq_le _
    _ = _ := by
        rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        ring

end Increment

variable {β : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {H₀ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
  {B : ∀ n : ℕ, Fin (n + 1) × Fin (n + 1) → ℝ≥0 → Ω → ℝ}
  {ν : ProbabilityMeasure ℝ} {μ : ℝ≥0 → ProbabilityMeasure ℝ}

/-- **Convergence at a fixed time.** Let `H₀ n` be Hermitian matrices of size `n + 1` whose
spectral measures tend weakly to `ν`, and let the coordinates of each size be independent
pre-Brownian motions, with any coupling across `n`. Almost surely the spectral measures at time `t`
of matrix Brownian motion started at `H₀ n` tend weakly to the probability measure `μ` whose
resolvent transform solves the Pastur equation of `ν` and `t` in the upper half-plane. -/
theorem ae_tendsto_spectralMeasure_matrixBrownian {μ : ProbabilityMeasure ℝ} {t : ℝ≥0}
    (hB : ∀ n ij, IsPreBrownianReal (B n ij) P)
    (hindep : ∀ n, iIndepFun (fun ij ω t ↦ B n ij t ω) P)
    (hH₀ : ∀ n, (H₀ n).IsHermitian)
    (hν : Tendsto (fun n ↦ (H₀ n).spectralMeasure (hH₀ n)) atTop (𝓝 ν))
    (hμ : ∀ z : ℂ, 0 < z.im →
      IsPasturSolution (ν : Measure ℝ) t z (resolventTransform (μ : Measure ℝ) z)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (matrixBrownian β (n + 1) (H₀ n) (B n) t ω).spectralMeasure
      (isHermitian_matrixBrownian (hH₀ n) t ω)) atTop (𝓝 μ) := by
  rcases eq_or_ne t 0 with rfl | ht
  · filter_upwards [ae_all_iff.2 fun n ↦ ae_matrixBrownian_zero (β := β) (H₀ := H₀ n) (hB n)]
      with ω hω
    simp only [hω]
    -- for `t = 0` the measure `ν` itself solves the Pastur equation
    exact (existsUnique_forall_isPasturSolution_resolventTransform (ν : Measure ℝ) 0).unique hμ
      (fun z hz ↦ (isPasturSolution_zero_variance_iff (IsProbabilityMeasure.ne_zero _) hz).2 rfl)
      ▸ hν
  · -- the coordinates at time `t` are `√t` times independent standard Gaussians
    have hG (n : ℕ) : HasLaw (fun ω ij ↦ (√(t : ℝ))⁻¹ * B n ij t ω)
        (Measure.pi fun _ ↦ gaussianReal 0 1) P := by
      refine iIndepFun.hasLaw_pi (fun ij ↦ ?_)
        ((hindep n).comp (fun _ f ↦ (√(t : ℝ))⁻¹ * f t) fun _ ↦ by fun_prop)
      simpa using ((hB n ij).smul ht).hasLaw_eval 1
    filter_upwards [ae_tendsto_spectralMeasure_add_smul_gaussianEnsemble (β := β) hG hH₀ hν hμ]
      with ω hω
    refine hω.congr fun n ↦ ?_
    have h : H₀ n + √(t : ℝ) • gaussianEnsemble β (n + 1) (fun ij ↦ (√(t : ℝ))⁻¹ * B n ij t ω) =
        matrixBrownian β (n + 1) (H₀ n) (B n) t ω := by
      have ht' : √(t : ℝ) ≠ 0 := by positivity
      rw [matrixBrownian_def, ← gaussianEnsemble_smul]
      simp [Pi.smul_def, mul_inv_cancel_left₀ ht']
    simp only [h]

/-- Over a time interval `[a, a + δ]`, almost surely the resolvent transforms at all nonreal points
`z` eventually move by at most `√(6 δ) / |Im z|²` from their values at `a`. -/
private theorem ae_eventually_forall_norm_resolventTransform_sub_le
    (hB : ∀ n ij, IsBrownianReal (B n ij) P)
    (hindep : ∀ n, iIndepFun (fun ij ω t ↦ B n ij t ω) P)
    (hH₀ : ∀ n, (H₀ n).IsHermitian) (a δ : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ s ≤ δ, ∀ z : ℂ, z.im ≠ 0 →
      ‖resolventTransform ((matrixBrownian β (n + 1) (H₀ n) (B n) (a + s) ω).spectralMeasure
            (isHermitian_matrixBrownian (hH₀ n) (a + s) ω) : Measure ℝ) z -
          resolventTransform ((matrixBrownian β (n + 1) (H₀ n) (B n) a ω).spectralMeasure
            (isHermitian_matrixBrownian (hH₀ n) a ω) : Measure ℝ) z‖ ≤
        |z.im|⁻¹ ^ 2 * √(6 * δ) := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · refine .of_forall fun ω ↦ .of_forall fun n s hs z _ ↦ ?_
    simp [nonpos_iff_eq_zero.1 hs]
  have hcard : Summable fun n : ℕ ↦ (Fintype.card (Fin (n + 1) × Fin (n + 1)) : ℝ)⁻¹ := by
    simpa [sq] using (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  have hc : 2 * (δ : ℝ) < 3 * δ := by
    gcongr
    norm_num
  filter_upwards [ae_eventually_forall_le_inv_card_mul_sum_sq_le (fun n ij ↦ (hB n ij).shift a)
    (fun n ↦ (hindep n).comp (fun _ f t ↦ f (a + t) - f a) fun _ ↦ by fun_prop) hcard δ] with ω hω
  filter_upwards [hω _ hc] with n hn s hs z hz
  refine (norm_resolventTransform_spectralMeasure_matrixBrownian_sub_le (hH₀ n) a (a + s) ω
    hz).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
  linarith [hn s hs]

/-- The limiting resolvent transforms move by at most `√(6 δ) / |Im z|²` over a time interval of
length `δ`: the bound for matrix Brownian motion passes to the limit. -/
private theorem norm_resolventTransform_sub_le
    (hB : ∀ n ij, IsBrownianReal (B n ij) P)
    (hindep : ∀ n, iIndepFun (fun ij ω t ↦ B n ij t ω) P)
    (hH₀ : ∀ n, (H₀ n).IsHermitian)
    (hν : Tendsto (fun n ↦ (H₀ n).spectralMeasure (hH₀ n)) atTop (𝓝 ν))
    (hμ : ∀ t, ∀ z : ℂ, 0 < z.im →
      IsPasturSolution (ν : Measure ℝ) t z (resolventTransform (μ t : Measure ℝ) z))
    (a : ℝ≥0) {s δ : ℝ≥0} (hs : s ≤ δ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖resolventTransform (μ (a + s) : Measure ℝ) z - resolventTransform (μ a : Measure ℝ) z‖ ≤
      |z.im|⁻¹ ^ 2 * √(6 * δ) := by
  have := (hindep 0).isProbabilityMeasure
  obtain ⟨ω, h, h₁, h₂⟩ := ((ae_eventually_forall_norm_resolventTransform_sub_le (β := 1)
    hB hindep hH₀ a δ).and ((ae_tendsto_spectralMeasure_matrixBrownian (β := 1)
      (fun n ij ↦ (hB n ij).toIsPreBrownianReal) hindep hH₀ hν (hμ (a + s))).and
      (ae_tendsto_spectralMeasure_matrixBrownian (β := 1)
        (fun n ij ↦ (hB n ij).toIsPreBrownianReal) hindep hH₀ hν (hμ a)))).exists
  exact le_of_tendsto
    ((ProbabilityMeasure.tendsto_resolventTransform_of_tendsto h₁ hz).sub
      (ProbabilityMeasure.tendsto_resolventTransform_of_tendsto h₂ hz)).norm
    (h.mono fun n hn ↦ hn s hs z hz)

/-- Almost surely, at every nonreal point the resolvent transforms of matrix Brownian motion
converge jointly in the size and the time. -/
private theorem ae_forall_tendsto_resolventTransform_prod_nhds
    (hB : ∀ n ij, IsBrownianReal (B n ij) P)
    (hindep : ∀ n, iIndepFun (fun ij ω t ↦ B n ij t ω) P)
    (hH₀ : ∀ n, (H₀ n).IsHermitian)
    (hν : Tendsto (fun n ↦ (H₀ n).spectralMeasure (hH₀ n)) atTop (𝓝 ν))
    (hμ : ∀ t, ∀ z : ℂ, 0 < z.im →
      IsPasturSolution (ν : Measure ℝ) t z (resolventTransform (μ t : Measure ℝ) z)) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (z : ℂ), z.im ≠ 0 → Tendsto (fun p : ℕ × ℝ≥0 ↦
      resolventTransform ((matrixBrownian β (p.1 + 1) (H₀ p.1) (B p.1) p.2 ω).spectralMeasure
        (isHermitian_matrixBrownian (hH₀ p.1) p.2 ω) : Measure ℝ) z) (atTop ×ˢ 𝓝 t)
      (𝓝 (resolventTransform (μ t : Measure ℝ) z)) := by
  filter_upwards [ae_all_iff.2 fun q : ℚ ↦ ae_all_iff.2 fun j : ℕ ↦
      ae_eventually_forall_norm_resolventTransform_sub_le (β := β) hB hindep hH₀ (q : ℝ).toNNReal
        ((j : ℝ≥0) + 1)⁻¹,
    ae_all_iff.2 fun q : ℚ ↦ ae_tendsto_spectralMeasure_matrixBrownian (β := β)
      (fun n ij ↦ (hB n ij).toIsPreBrownianReal) hindep hH₀ hν
        (hμ (q : ℝ).toNNReal)] with ω hcell hlim t z hz
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- choose the length `δ` of the cells so small that the oscillation over a cell is below `ε / 3`
  have hosc : Tendsto (fun j : ℕ ↦ |z.im|⁻¹ ^ 2 * √(6 * (((j : ℝ≥0) + 1)⁻¹ : ℝ≥0))) atTop
      (𝓝 0) := by
    have h : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [mul_zero, Real.sqrt_zero, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one] using ((h.const_mul 6).sqrt).const_mul (|z.im|⁻¹ ^ 2)
  obtain ⟨j, hj⟩ := (hosc.eventually_lt_const (by positivity : 0 < ε / 3)).exists
  have hδ : 0 < ((j : ℝ≥0) + 1)⁻¹ := by positivity
  -- choose a cell `[q, q + δ]` with rational `q` that is a neighbourhood of `t`
  obtain ⟨q, hq⟩ : ∃ q : ℚ, ∀ᶠ s in 𝓝 t,
      s ∈ Set.Icc (q : ℝ).toNNReal ((q : ℝ).toNNReal + ((j : ℝ≥0) + 1)⁻¹) := by
    rcases eq_or_ne t 0 with rfl | ht
    · exact ⟨0, by filter_upwards [Iic_mem_nhds hδ] with s hs using ⟨by simp, by simpa using hs⟩⟩
    · obtain ⟨q, -, hq, hqt⟩ :=
        (NNReal.lt_iff_exists_rat_btwn _ _).1 (tsub_lt_self (pos_iff_ne_zero.2 ht) hδ)
      exact ⟨q, Icc_mem_nhds hqt (lt_add_of_tsub_lt_right hq)⟩
  have hlimq := (ProbabilityMeasure.tendsto_resolventTransform_of_tendsto (hlim q) hz).eventually
    (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3))
  filter_upwards [((hcell q j).and hlimq).prod_mk hq] with ⟨n, s⟩ ⟨⟨hn, hnq⟩, hqs, hsq⟩
  have h₁ := hn (s - (q : ℝ).toNNReal) (tsub_le_iff_left.2 hsq) z hz
  have h₂ := norm_resolventTransform_sub_le hB hindep hH₀ hν hμ (q : ℝ).toNNReal
    (tsub_le_iff_left.2 hq.self_of_nhds.2) hz
  rw [add_tsub_cancel_of_le hqs] at h₁
  rw [add_tsub_cancel_of_le hq.self_of_nhds.1] at h₂
  rw [← dist_eq_norm] at h₁
  rw [← dist_eq_norm, dist_comm] at h₂
  exact ((dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add h₁ hnq.le) h₂)).trans_lt
    (by linarith)

/-- The limiting laws depend continuously on time. -/
private theorem continuous_of_isPasturSolution
    (hB : ∀ n ij, IsBrownianReal (B n ij) P)
    (hindep : ∀ n, iIndepFun (fun ij ω t ↦ B n ij t ω) P)
    (hH₀ : ∀ n, (H₀ n).IsHermitian)
    (hν : Tendsto (fun n ↦ (H₀ n).spectralMeasure (hH₀ n)) atTop (𝓝 ν))
    (hμ : ∀ t, ∀ z : ℂ, 0 < z.im →
      IsPasturSolution (ν : Measure ℝ) t z (resolventTransform (μ t : Measure ℝ) z)) :
    Continuous μ := by
  have := (hindep 0).isProbabilityMeasure
  obtain ⟨ω, hω⟩ := (ae_forall_tendsto_resolventTransform_prod_nhds (β := 1)
    hB hindep hH₀ hν hμ).exists
  refine continuous_iff_continuousAt.2 fun t ↦
    ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform.2 fun z hz ↦ ?_
  have hcont := continuousOn_of_tendsto_prod (l := atTop) (s := Set.univ) (G := fun (n : ℕ) t ↦
      resolventTransform ((matrixBrownian 1 (n + 1) (H₀ n) (B n) t ω).spectralMeasure
        (isHermitian_matrixBrownian (hH₀ n) t ω) : Measure ℝ) z)
      fun t _ ↦ by simpa only [nhdsWithin_univ] using hω t z hz.ne'
  exact (continuousOn_univ.1 hcont).tendsto t

/-- **The hydrodynamic limit of matrix Brownian motion, uniformly in time.** Let `H₀ n` be Hermitian
matrices of size `n + 1` whose spectral measures tend weakly to `ν`, and let the coordinates of each
size be independent Brownian motions, with any coupling across `n`. For each `t` let `μ t` be the
probability measure whose resolvent transform solves the Pastur equation of `ν` and `t` in the upper
half-plane. Almost surely the spectral measures of matrix Brownian motion started at `H₀ n` converge
to `μ t`, locally uniformly in the time `t`, for the Lévy–Prokhorov metric. -/
theorem ae_tendstoLocallyUniformly_spectralMeasure_matrixBrownian
    (hB : ∀ n ij, IsBrownianReal (B n ij) P)
    (hindep : ∀ n, iIndepFun (fun ij ω t ↦ B n ij t ω) P)
    (hH₀ : ∀ n, (H₀ n).IsHermitian)
    (hν : Tendsto (fun n ↦ (H₀ n).spectralMeasure (hH₀ n)) atTop (𝓝 ν))
    (hμ : ∀ t, ∀ z : ℂ, 0 < z.im →
      IsPasturSolution (ν : Measure ℝ) t z (resolventTransform (μ t : Measure ℝ) z)) :
    ∀ᵐ ω ∂P, TendstoLocallyUniformly
      (fun n t ↦ LevyProkhorov.ofMeasure
        ((matrixBrownian β (n + 1) (H₀ n) (B n) t ω).spectralMeasure
          (isHermitian_matrixBrownian (hH₀ n) t ω)))
      (fun t ↦ LevyProkhorov.ofMeasure (μ t)) atTop := by
  filter_upwards [ae_forall_tendsto_resolventTransform_prod_nhds (β := β) hB hindep hH₀ hν hμ]
    with ω hω
  have hlim (t : ℝ≥0) : Tendsto (fun p : ℕ × ℝ≥0 ↦ LevyProkhorov.ofMeasure
      ((matrixBrownian β (p.1 + 1) (H₀ p.1) (B p.1) p.2 ω).spectralMeasure
        (isHermitian_matrixBrownian (hH₀ p.1) p.2 ω))) (atTop ×ˢ 𝓝 t)
      (𝓝 (LevyProkhorov.ofMeasure (μ t))) :=
    (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto _).comp
      (ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform.2 fun z hz ↦ hω t z hz.ne')
  have hcont : Continuous fun t ↦ LevyProkhorov.ofMeasure (μ t) :=
    LevyProkhorov.continuous_ofMeasure_probabilityMeasure.comp
      (continuous_of_isPasturSolution hB hindep hH₀ hν hμ)
  exact tendstoLocallyUniformlyOn_univ.1
    ((isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hcont.continuousOn).2
      fun t _ ↦ hlim t)

/-- **The hydrodynamic limit in terms of distances.** Under the hypotheses of
`TauCeti.Probability.ae_tendstoLocallyUniformly_spectralMeasure_matrixBrownian`, almost surely, for
every `T` and every `ε > 0`, for all large `n` the Lévy–Prokhorov distance of the spectral measure
at time `t` to `μ t` is less than `ε` for all `t ≤ T`. -/
theorem ae_forall_eventually_forall_le_levyProkhorovDist_lt_matrixBrownian
    (hB : ∀ n ij, IsBrownianReal (B n ij) P)
    (hindep : ∀ n, iIndepFun (fun ij ω t ↦ B n ij t ω) P)
    (hH₀ : ∀ n, (H₀ n).IsHermitian)
    (hν : Tendsto (fun n ↦ (H₀ n).spectralMeasure (hH₀ n)) atTop (𝓝 ν))
    (hμ : ∀ t, ∀ z : ℂ, 0 < z.im →
      IsPasturSolution (ν : Measure ℝ) t z (resolventTransform (μ t : Measure ℝ) z)) :
    ∀ᵐ ω ∂P, ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ t ≤ T,
      levyProkhorovDist ((matrixBrownian β (n + 1) (H₀ n) (B n) t ω).spectralMeasure
        (isHermitian_matrixBrownian (hH₀ n) t ω) : Measure ℝ) (μ t) < ε := by
  filter_upwards [ae_tendstoLocallyUniformly_spectralMeasure_matrixBrownian (β := β)
    hB hindep hH₀ hν hμ] with ω hω T ε hε
  have hT : IsCompact (Set.Iic T) := Set.Icc_bot (a := T) ▸ isCompact_Icc
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hω.tendstoUniformlyOn hT) ε hε] with n hn t ht
  simpa only [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist_comm] using hn t ht

/-- **The hydrodynamic limit in probability.** Under the hypotheses of
`TauCeti.Probability.ae_tendstoLocallyUniformly_spectralMeasure_matrixBrownian`, for every `T` and
every `ε > 0` the probability that at some time `t ≤ T` the Lévy–Prokhorov distance of the spectral
measure to `μ t` exceeds `ε` tends to `0`. -/
theorem tendsto_measure_exists_le_lt_levyProkhorovDist_matrixBrownian
    (hB : ∀ n ij, IsBrownianReal (B n ij) P)
    (hindep : ∀ n, iIndepFun (fun ij ω t ↦ B n ij t ω) P)
    (hH₀ : ∀ n, (H₀ n).IsHermitian)
    (hν : Tendsto (fun n ↦ (H₀ n).spectralMeasure (hH₀ n)) atTop (𝓝 ν))
    (hμ : ∀ t, ∀ z : ℂ, 0 < z.im →
      IsPasturSolution (ν : Measure ℝ) t z (resolventTransform (μ t : Measure ℝ) z))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ∃ t ≤ T, ε < levyProkhorovDist
      ((matrixBrownian β (n + 1) (H₀ n) (B n) t ω).spectralMeasure
        (isHermitian_matrixBrownian (hH₀ n) t ω) : Measure ℝ) (μ t)}) atTop (𝓝 0) := by
  have := (hindep 0).isProbabilityMeasure
  have hL (n : ℕ) : Continuous fun x : Fin (n + 1) × Fin (n + 1) → ℝ ↦
      LevyProkhorov.ofMeasure ((H₀ n + gaussianEnsemble β (n + 1) x).spectralMeasure
        ((hH₀ n).add (isHermitian_gaussianEnsemble β _ x))) :=
    LevyProkhorov.continuous_ofMeasure_probabilityMeasure.comp (continuous_spectralMeasure.comp
      ((continuous_const.add continuous_gaussianEnsemble).subtype_mk
        fun x ↦ (hH₀ n).add (isHermitian_gaussianEnsemble β _ x)))
  have hμc := LevyProkhorov.continuous_ofMeasure_probabilityMeasure.comp
    (continuous_of_isPasturSolution hB hindep hH₀ hν hμ)
  -- the supremum over `t ≤ T` of the distances is measurable by continuity in time
  let Y (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
    edist (LevyProkhorov.ofMeasure ((matrixBrownian β (n + 1) (H₀ n) (B n) t ω).spectralMeasure
      (isHermitian_matrixBrownian (hH₀ n) t ω))) (LevyProkhorov.ofMeasure (μ t))
  have hY (n : ℕ) : AEMeasurable (fun ω ↦ ⨆ t ≤ T, Y n t ω) P := by
    refine aemeasurable_iSup_le (fun t _ ↦ ?_) ?_
    · simp only [Y, matrixBrownian_def]
      exact ((hL n).edist continuous_const).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun ij ↦ (hB n ij).aemeasurable t)
    · filter_upwards [ae_all_iff.2 fun ij ↦ (hB n ij).cont] with ω hω t _
      simp only [Y, matrixBrownian_def]
      exact (((hL n).comp (continuous_pi hω)).edist hμc).continuousWithinAt
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ t ≤ T, Y n t ω) atTop (𝓝 0) := by
    filter_upwards [ae_tendstoLocallyUniformly_spectralMeasure_matrixBrownian (β := β)
      hB hindep hH₀ hν hμ] with ω hω
    have hT : IsCompact (Set.Iic T) := Set.Icc_bot (a := T) ▸ isCompact_Icc
    refine ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
    filter_upwards [EMetric.tendstoUniformlyOn_iff.1 (hω.tendstoUniformlyOn hT) δ hδ] with n hn
    exact iSup₂_le fun t ht ↦ (edist_comm _ _).trans_le (hn t ht).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_ge_of_ae_tendsto_zero (.of_forall hY) hlim (ENNReal.ofReal_pos.2 hε).ne')
    (fun _ ↦ zero_le) fun n ↦ measure_mono ?_
  rintro ω ⟨t, ht, hlt⟩
  refine le_trans ?_ (le_iSup₂ (f := fun t (_ : t ≤ T) ↦ Y n t ω) t ht)
  rw [← LevyProkhorov.dist_probabilityMeasure_def (.ofMeasure _) (.ofMeasure _)] at hlt
  exact (ENNReal.ofReal_le_ofReal hlt.le).trans_eq (edist_dist _ _).symm

/-- **The hydrodynamic limit of matrix Brownian motion** (Anderson–Guionnet–Zeitouni,
Corollary 4.3.11). Let `H₀ n` be Hermitian matrices of size `n + 1` whose spectral measures tend
weakly to `ν`, and let the coordinates of each size be independent Brownian motions, with any
coupling across `n`. There is a continuous family `μ t` of probability measures with `μ 0 = ν`,
whose resolvent transforms solve the Pastur equations of `ν` and `t` in the upper half-plane, such
that almost surely the spectral measures of matrix Brownian motion started at `H₀ n` converge to
`μ t`, locally uniformly in the time `t`, for the Lévy–Prokhorov metric. -/
theorem exists_ae_tendstoLocallyUniformly_spectralMeasure_matrixBrownian
    (hB : ∀ n ij, IsBrownianReal (B n ij) P)
    (hindep : ∀ n, iIndepFun (fun ij ω t ↦ B n ij t ω) P)
    (hH₀ : ∀ n, (H₀ n).IsHermitian)
    (hν : Tendsto (fun n ↦ (H₀ n).spectralMeasure (hH₀ n)) atTop (𝓝 ν)) :
    ∃ μ : ℝ≥0 → ProbabilityMeasure ℝ, Continuous μ ∧ μ 0 = ν ∧
      (∀ t, ∀ z : ℂ, 0 < z.im →
        IsPasturSolution (ν : Measure ℝ) t z (resolventTransform (μ t : Measure ℝ) z)) ∧
      ∀ᵐ ω ∂P, TendstoLocallyUniformly
        (fun n t ↦ LevyProkhorov.ofMeasure
          ((matrixBrownian β (n + 1) (H₀ n) (B n) t ω).spectralMeasure
            (isHermitian_matrixBrownian (hH₀ n) t ω)))
        (fun t ↦ LevyProkhorov.ofMeasure (μ t)) atTop := by
  choose μ hμ hunique using
    existsUnique_forall_isPasturSolution_resolventTransform (ν : Measure ℝ)
  exact ⟨μ, continuous_of_isPasturSolution hB hindep hH₀ hν hμ, (hunique 0 ν fun z hz ↦
    (isPasturSolution_zero_variance_iff (IsProbabilityMeasure.ne_zero _) hz).2 rfl).symm, hμ,
    ae_tendstoLocallyUniformly_spectralMeasure_matrixBrownian hB hindep hH₀ hν hμ⟩

/-- **The hydrodynamic limit is a free convolution.** If moreover `ν` has compact support, then
almost surely the spectral measures of matrix Brownian motion converge to `ν ⊞ semicircleReal 0 t`,
locally uniformly in the time `t`, for the Lévy–Prokhorov metric. The support of `ν` is compact when
the operator norms of the starts `H₀ n` are eventually bounded
(`Matrix.isCompact_support_of_tendsto_spectralMeasure`). -/
theorem ae_tendstoLocallyUniformly_spectralMeasure_matrixBrownian_freeConv
    (hB : ∀ n ij, IsBrownianReal (B n ij) P)
    (hindep : ∀ n, iIndepFun (fun ij ω t ↦ B n ij t ω) P)
    (hH₀ : ∀ n, (H₀ n).IsHermitian)
    (hν : Tendsto (fun n ↦ (H₀ n).spectralMeasure (hH₀ n)) atTop (𝓝 ν))
    (hsupp : IsCompact (ν : Measure ℝ).support) :
    ∀ᵐ ω ∂P, TendstoLocallyUniformly
      (fun n t ↦ LevyProkhorov.ofMeasure
        ((matrixBrownian β (n + 1) (H₀ n) (B n) t ω).spectralMeasure
          (isHermitian_matrixBrownian (hH₀ n) t ω)))
      (fun t ↦ LevyProkhorov.ofMeasure
        ⟨(ν : Measure ℝ).freeConv (semicircleReal 0 t),
          Measure.isProbabilityMeasure_freeConv hsupp (isCompact_support_semicircleReal 0 t)⟩)
      atTop :=
  ae_tendstoLocallyUniformly_spectralMeasure_matrixBrownian hB hindep hH₀ hν fun t _ hz ↦
    isPasturSolution_resolventTransform_freeConv_semicircleReal hsupp t hz

end TauCeti.Probability
