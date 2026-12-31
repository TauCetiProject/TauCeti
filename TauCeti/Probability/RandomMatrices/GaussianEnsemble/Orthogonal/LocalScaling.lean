/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Pfaffian
import TauCeti.Analysis.Matrix.DeterminantBound.Pfaffian
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Pfaffian.Convergence
import TauCeti.Topology.Instances.Matrix.Pfaffian
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# Local scaling limits of the Gaussian orthogonal ensemble

The eigenvalues `λᵢ` of the Gaussian orthogonal ensemble (GOE) of even size `N = 2m`, rescaled about
a point `a` with steps `h m > 0`, are a Pfaffian point process with the matrix kernel
`TauCeti.Probability.goeRescaledKernel m a (h m)`. Suppose that the entries of these kernels
converge, uniformly on compact sets as `m → ∞`, to the entries of a matrix kernel `K`. This file
deduces the limits of the local statistics of the rescaled eigenvalues `(λᵢ - a) / h m`:

* the correlation functions converge to the Pfaffians `pf [K(xᵢ, xⱼ)]`;
* the probability that a bounded measurable set contains no rescaled eigenvalue converges to the
  Fredholm Pfaffian of `K` on this set.

The bulk of the spectrum, with the matrix sine kernel as limit, is treated in
`TauCeti.Probability.RandomMatrices.GaussianEnsemble.Orthogonal.BulkLimit`, and the edge, with the
matrix Airy kernel, in `TauCeti.Probability.RandomMatrices.GaussianEnsemble.Orthogonal.EdgeLimit`.
The Fredholm Pfaffians converge because the kernels are uniformly bounded on compact sets, which
follows from the convergence and the boundedness of each of the kernels.

The gap probabilities are treated as those of the Gaussian unitary ensemble in
`TauCeti.Probability.RandomMatrices.GaussianEnsemble.BulkLimit`: the statements and proofs for the
GOE measure and for GOE matrices are adapted from
`TauCeti.Probability.tendsto_measureReal_gueMeasure_particleCount_bulk_eq_zero` and
`TauCeti.Probability.tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_bulk_notMem`, with
Fredholm Pfaffians in place of Fredholm determinants.

## Main results

* `TauCeti.Probability.tendstoLocallyUniformly_kernelPfaffian_goeRescaledKernel`: the limit of the
  correlation functions.
* `TauCeti.Probability.kernelPfaffian_nonneg_of_tendstoLocallyUniformly_goeRescaledKernel`: the
  Pfaffians of a limit kernel are nonnegative.
* `TauCeti.Probability.tendsto_lintegral_sum_embedding_orderedEigenvalues_goeMeasure`,
  `TauCeti.Probability.tendsto_lintegral_particleCount_orderedEigenvalues_goeMeasure`: the limits of
  the expected sums of a function over the `k`-tuples of distinct rescaled eigenvalues, and of the
  expected number of rescaled eigenvalues in a bounded set.
* `TauCeti.Probability.tendsto_measureReal_goeMeasure_particleCount_eq_zero`,
  `tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_one_notMem_of_goeMatrix`: the limit of
  the gap probabilities, under the GOE measure and for GOE matrices.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.9.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Function Matrix selfAdjoint
open scoped ENNReal

namespace TauCeti.Probability

variable {a : ℝ} {h : ℕ → ℝ} {K : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ} {k : ℕ}

/-! ### Bounds -/

/-- The entries of the rescaled GOE kernel are bounded on `[-R, R]²`. -/
private theorem exists_forall_norm_goeRescaledKernel_le (m : ℕ) (a : ℝ) {h : ℝ} (hh : 0 < h)
    (R : ℝ) (σ τ : Fin 2) :
    ∃ C, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ‖goeRescaledKernel m a h x y σ τ‖ ≤ C := by
  have hc {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
      ∃ C, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ‖f (x, y)‖ ≤ C := by
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
      (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn hf.continuousOn
    exact ⟨C, fun x hx y hy ↦ hC (x, y) ⟨hx, hy⟩⟩
  obtain ⟨C, hC⟩ := hc (continuous_goeRescaledKernel_zero_one m a h)
  fin_cases σ <;> fin_cases τ
  · exact hc (continuous_goeRescaledKernel_zero_zero m a h)
  · exact ⟨C, hC⟩
  · exact ⟨C, fun x hx y hy ↦ by simpa [goeRescaledKernel_apply_one_zero] using hC y hy x hx⟩
  · refine ⟨C * (2 * R) + 1 / 2, fun x hx y hy ↦ ?_⟩
    simp only [Fin.mk_one, goeRescaledKernel_apply_one_one_eq_integral m a hh]
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x hx y hy)
    refine (norm_sub_le _ _).trans (add_le_add ?_ (abs_sign_div_two_le _))
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
      hC t (uIcc_subset_Icc hy hx (uIoc_subset_uIcc ht)) y hy).trans ?_
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (by linarith [abs_le.2 hx, abs_le.2 hy])) hC0

section Limit

variable (hh : ∀ᶠ m in atTop, 0 < h m)
  (hK : ∀ σ τ, TendstoLocallyUniformly
    (fun (m : ℕ) (p : ℝ × ℝ) ↦ goeRescaledKernel m a (h m) p.1 p.2 σ τ)
    (fun p ↦ K p.1 p.2 σ τ) atTop)

include hK

/-- A limit of rescaled GOE kernels is skew. -/
private theorem transpose_eq_neg_of_tendstoLocallyUniformly_goeRescaledKernel (x y : ℝ) :
    (K y x)ᵀ = -K x y := by
  ext σ τ
  refine tendsto_nhds_unique ((hK τ σ).tendsto_at (y, x)) ?_
  refine ((hK σ τ).tendsto_at (x, y)).neg.congr fun m ↦ ?_
  exact (congrFun₂ (goeRescaledKernel_transpose m a (h m) x y) σ τ).symm

/-- The rescaled kernels converge uniformly on `[-R, R]²`. -/
private theorem tendstoUniformlyOn_goeRescaledKernel (R : ℝ) (σ τ : Fin 2) :
    TendstoUniformlyOn (fun (m : ℕ) (p : ℝ × ℝ) ↦ goeRescaledKernel m a (h m) p.1 p.2 σ τ)
      (fun p ↦ K p.1 p.2 σ τ) atTop (Icc (-R) R ×ˢ Icc (-R) R) :=
  tendstoLocallyUniformly_iff_forall_isCompact.1 (hK σ τ) _ (isCompact_Icc.prod isCompact_Icc)

include hh

/-- A limit of rescaled GOE kernels is bounded on `[-R, R]²`. -/
private theorem exists_forall_norm_le_of_tendstoLocallyUniformly_goeRescaledKernel (R : ℝ) :
    ∃ C, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ σ τ, ‖K x y σ τ‖ ≤ C := by
  have key (σ τ : Fin 2) : ∃ C, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ‖K x y σ τ‖ ≤ C := by
    obtain ⟨m, hm, hm'⟩ := (hh.and (Metric.tendstoUniformlyOn_iff.1
      (tendstoUniformlyOn_goeRescaledKernel hK R σ τ) 1 one_pos)).exists
    obtain ⟨C, hC⟩ := exists_forall_norm_goeRescaledKernel_le m a hm R σ τ
    refine ⟨C + 1, fun x hx y hy ↦ ?_⟩
    exact norm_le_norm_add_const_of_dist_le (hm' (x, y) ⟨hx, hy⟩).le |>.trans
      (by linarith [hC x hx y hy])
  choose C hC using key
  refine ⟨∑ σ, ∑ τ, |C σ τ|, fun x hx y hy σ τ ↦
    ((hC σ τ x hx y hy).trans (le_abs_self _)).trans ?_⟩
  exact (Finset.single_le_sum (f := fun τ ↦ |C σ τ|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ τ)).trans (Finset.single_le_sum (f := fun σ ↦ ∑ τ, |C σ τ|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ σ))

/-- The correlation functions converge uniformly on `[-R, R]ᵏ`. -/
private theorem tendstoUniformlyOn_kernelPfaffian_goeRescaledKernel (R : ℝ) (k : ℕ) :
    TendstoUniformlyOn (fun (m : ℕ) (x : Fin k → ℝ) ↦
      kernelPfaffian (goeRescaledKernel m a (h m)) x) (kernelPfaffian K) atTop
      (univ.pi fun _ ↦ Icc (-R) R) := by
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_tendstoLocallyUniformly_goeRescaledKernel hh hK R
  exact (ProperSpace.isCompact_closedBall (0 : ℝ) C).tendstoUniformlyOn_kernelPfaffian
    (fun x hx y hy σ τ ↦ mem_closedBall_zero_iff.2 (hC x hx y hy σ τ))
    (tendstoUniformlyOn_goeRescaledKernel hK R)

/-! ### Correlation functions -/

/-- **Local limits of the correlation functions of the GOE.** If the matrix kernels of the GOE of
size `2m`, rescaled about `a` with steps `h m > 0`, converge to a kernel `K` uniformly on compact
sets, then the `k`-point correlation functions of the rescaled eigenvalues converge to the Pfaffians
`pf [K(xᵢ, xⱼ)]`, uniformly on compact subsets of `ℝᵏ`. That the Pfaffians of the rescaled kernels
are the correlation functions is
`TauCeti.Probability.lintegral_sum_embedding_comp_rescaled_orderedEigenvalues_goeMeasure`. -/
theorem tendstoLocallyUniformly_kernelPfaffian_goeRescaledKernel (k : ℕ) :
    TendstoLocallyUniformly (fun (m : ℕ) (x : Fin k → ℝ) ↦
      kernelPfaffian (goeRescaledKernel m a (h m)) x) (kernelPfaffian K) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro Q hQ
  obtain ⟨R, hR⟩ := hQ.isBounded.exists_norm_le
  exact (tendstoUniformlyOn_kernelPfaffian_goeRescaledKernel hh hK R k).mono
    fun x hx i _ ↦ abs_le.1 ((norm_le_pi_norm x i).trans (hR x hx))

/-- The Pfaffians of a local limit of the kernels of the GOE are nonnegative, being limits of
correlation functions. -/
theorem kernelPfaffian_nonneg_of_tendstoLocallyUniformly_goeRescaledKernel (x : Fin k → ℝ) :
    0 ≤ kernelPfaffian K x :=
  ge_of_tendsto ((tendstoLocallyUniformly_kernelPfaffian_goeRescaledKernel hh hK k).tendsto_at x)
    (hh.mono fun m hm ↦ kernelPfaffian_goeRescaledKernel_nonneg m a hm.le x)

/-- **Local limits of the correlation functions of the GOE, tested against functions.** If the
matrix kernels of the GOE of size `2m`, rescaled about `a` with steps `h m > 0`, converge to `K`
uniformly on compact sets, then for a measurable `f ≥ 0` on `ℝᵏ` with finite integral and bounded
support, the expected sum of `f` over the `k`-tuples of distinct rescaled eigenvalues
`(λᵢ - a) / h m` tends to `∫ f(y) pf [K(yᵢ, yⱼ)] dy`. -/
theorem tendsto_lintegral_sum_embedding_orderedEigenvalues_goeMeasure
    {f : (Fin k → ℝ) → ℝ≥0∞} (hf : Measurable f) (hfi : ∫⁻ y, f y ≠ ∞)
    (hfs : Bornology.IsBounded (support f)) :
    Tendsto (fun m : ℕ ↦ ∫⁻ H, ∑ b : Fin k ↪ Fin (2 * m),
      f (fun i ↦ (h m)⁻¹ * (orderedEigenvalues H (b i) - a)) ∂goeMeasure (2 * m))
      atTop (𝓝 (∫⁻ y, f y * ENNReal.ofReal (kernelPfaffian K y))) := by
  obtain ⟨R, hR⟩ := hfs.exists_norm_le
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_tendstoLocallyUniformly_goeRescaledKernel hh hK R
  have hbox {y : Fin k → ℝ} (hy : y ∈ support f) : y ∈ univ.pi fun _ ↦ Icc (-R) R :=
    fun i _ ↦ abs_le.1 ((norm_le_pi_norm y i).trans (hR y hy))
  have hu := tendstoUniformlyOn_kernelPfaffian_goeRescaledKernel hh hK R k
  have hb (y : Fin k → ℝ) (hy : y ∈ univ.pi fun _ ↦ Icc (-R) R) :
      ‖kernelPfaffian K y‖ ≤ (√(2 * k : ℝ) * C) ^ k := by
    simpa using norm_kernelPfaffian_le (x := y)
      (fun i j ↦ transpose_eq_neg_of_tendstoLocallyUniformly_goeRescaledKernel hK _ _)
      fun i j ↦ hC _ (hy i (mem_univ _)) _ (hy j (mem_univ _))
  -- the correlation functions are eventually bounded on the support of `f`
  obtain ⟨C', hC'⟩ : ∃ C', ∀ᶠ m : ℕ in atTop, ∀ y ∈ support f,
      kernelPfaffian (goeRescaledKernel m a (h m)) y ≤ C' := by
    refine ⟨(√(2 * k : ℝ) * C) ^ k + 1, ?_⟩
    filter_upwards [hu.eventually_forall_norm_le_add_one hb] with m hm y hy
    exact (le_abs_self _).trans (hm y (hbox hy))
  have hlim : Tendsto (fun m : ℕ ↦ ∫⁻ y, f y * ENNReal.ofReal (kernelPfaffian
      (goeRescaledKernel m a (h m)) y))
      atTop (𝓝 (∫⁻ y, f y * ENNReal.ofReal (kernelPfaffian K y))) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun y ↦ f y * ENNReal.ofReal C')
      (.of_forall fun m ↦ hf.mul
        (measurable_kernelPfaffian (measurable_goeRescaledKernel m a _)).ennreal_ofReal)
      (hC'.mono fun m hm ↦ .of_forall fun y ↦ ?_) ?_ ((ae_lt_top hf hfi).mono fun y hy ↦ ?_)
    · by_cases hy : y ∈ support f
      · exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hm y hy)) _
      · rw [notMem_support.1 hy, zero_mul, zero_mul]
    · rw [lintegral_mul_const _ hf]
      exact ENNReal.mul_ne_top hfi ENNReal.ofReal_ne_top
    · exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
        ((tendstoLocallyUniformly_kernelPfaffian_goeRescaledKernel hh hK k).tendsto_at y))
        (.inr hy.ne)
  exact hlim.congr' (hh.mono fun m hm ↦
    (lintegral_sum_embedding_comp_rescaled_orderedEigenvalues_goeMeasure a hm hf).symm)

/-- **Local limits of the density of GOE eigenvalues.** If the matrix kernels of the GOE of size
`2m`, rescaled about `a` with steps `h m > 0`, converge to `K` uniformly on compact sets, then the
expected number of rescaled eigenvalues `(λᵢ - a) / h m` in a bounded measurable set `B` tends to
the integral over `B` of the diagonal `K(y, y)₀₁`. -/
theorem tendsto_lintegral_particleCount_orderedEigenvalues_goeMeasure
    {B : Set ℝ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    Tendsto (fun m : ℕ ↦ ∫⁻ H, particleCount
      (fun i ↦ (h m)⁻¹ * (orderedEigenvalues H i - a)) B ∂goeMeasure (2 * m))
      atTop (𝓝 (∫⁻ y in B, ENNReal.ofReal (K y y 0 1))) := by
  have hf : Measurable fun y : Fin 1 → ℝ ↦ B.indicator (1 : ℝ → ℝ≥0∞) (y 0) :=
    (measurable_one.indicator hB).comp (measurable_pi_apply 0)
  have hfi : ∫⁻ y : Fin 1 → ℝ, B.indicator (1 : ℝ → ℝ≥0∞) (y 0) = volume B := by
    simpa [volume_pi] using Measure.lintegral_pi_fin_one_indicator_mul volume hB 1
  have hfs : Bornology.IsBounded
      (support fun y : Fin 1 → ℝ ↦ B.indicator (1 : ℝ → ℝ≥0∞) (y 0)) := by
    refine (Bornology.IsBounded.pi (S := fun _ : Fin 1 ↦ B) fun _ ↦ hBb).subset fun y hy i _ ↦ ?_
    rw [Subsingleton.elim i 0]
    exact mem_of_indicator_ne_zero hy
  have h := tendsto_lintegral_sum_embedding_orderedEigenvalues_goeMeasure hh hK hf
    (hfi ▸ (hBb.measure_lt_top (μ := volume)).ne) hfs
  rw [volume_pi, Measure.lintegral_pi_fin_one_indicator_mul volume hB] at h
  simpa only [kernelPfaffian_fin_one, ← sum_embedding_fin_one_indicator ℝ≥0∞] using h

/-! ### Gap probabilities -/

/-- **Local limits of the gap probabilities of the GOE.** If the matrix kernels of the GOE of size
`2m`, rescaled about `a` with steps `h m > 0`, converge to `K` uniformly on compact sets, then for a
bounded measurable `A` the probability that no rescaled eigenvalue `(λᵢ - a) / h m` lies in `A`
tends to the Fredholm Pfaffian of `K` on `A`, the series
`∑ₖ (-1)ᵏ / k! ∫_{Aᵏ} pf [K(xᵢ, xⱼ)] dx`. -/
theorem tendsto_measureReal_goeMeasure_particleCount_eq_zero {A : Set ℝ}
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    Tendsto (fun m : ℕ ↦ (goeMeasure (2 * m)).real {H | particleCount
      (fun i ↦ (h m)⁻¹ * (orderedEigenvalues H i - a)) A = 0})
      atTop (𝓝 (fredholmPfaffian K (volume.restrict A))) := by
  obtain ⟨R, hR⟩ := hAb.exists_norm_le
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.2 (hAb.measure_lt_top (μ := volume)).ne
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_tendstoLocallyUniformly_goeRescaledKernel hh hK R
  have h := tendsto_fredholmPfaffian_of_tendstoUniformlyOn (μ := volume.restrict A)
    (Kᵢ := fun m : ℕ ↦ goeRescaledKernel m a (h m))
    ((ae_restrict_mem hA).mono fun x hx ↦ abs_le.1 (hR x hx))
    (.of_forall fun m x _ y _ ↦ goeRescaledKernel_transpose m a _ x y)
    (.of_forall fun m ↦ measurable_goeRescaledKernel m a _) hC
    (tendstoUniformlyOn_goeRescaledKernel hK R)
  exact h.congr' (hh.mono fun m hm ↦
    (measureReal_goeMeasure_particleCount_rescaled_orderedEigenvalues_eq_zero a hm hA).symm)

/-- **Local limits of the gap probabilities of the GOE, for matrices.** Let `G m`, on a probability
space `Ω m` that may depend on `m`, be random arrays for which the matrices
`goeMatrix (2 * m) (G m)` have the GOE law. Only the entries of `G m` on and above the diagonal
enter these matrices, and the others are arbitrary. If the matrix kernels of the GOE, rescaled about
`a` with steps `h m > 0`, converge to `K` uniformly on compact sets, then for bounded measurable `A`
the probability that no rescaled eigenvalue `(λᵢ - a) / h m` of `gaussianEnsemble 1 (2 * m) (G m)`
lies in `A` tends to the Fredholm Pfaffian of `K` on `A`. -/
theorem tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_one_notMem_of_goeMatrix
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    {G : ∀ m : ℕ, Ω m → Fin (2 * m) × Fin (2 * m) → ℝ}
    (hG : ∀ m, HasLaw (fun ω ↦ goeMatrix (2 * m) (G m ω)) (goeMeasure (2 * m)) (P m))
    {A : Set ℝ} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    Tendsto (fun m : ℕ ↦ (P m).real {ω | ∀ i, (h m)⁻¹ *
        ((isHermitian_gaussianEnsemble 1 (2 * m) (G m ω)).eigenvalues i - a) ∉ A})
      atTop (𝓝 (fredholmPfaffian K (volume.restrict A))) := by
  refine (tendsto_measureReal_goeMeasure_particleCount_eq_zero hh hK hA hAb).congr fun m ↦ ?_
  have hF : Measurable fun x : Fin (2 * m) → ℝ ↦ particleCount (fun i ↦ (h m)⁻¹ * (x i - a)) A :=
    (measurable_particleCount hA).comp (by fun_prop)
  have h := (hG m).measureReal_comp_eigenvalues_gaussianEnsemble_one_mem_of_goeMatrix hF
    (fun σ x ↦ particleCount_comp_equiv σ (fun i ↦ (h m)⁻¹ * (x i - a)) A)
    (measurableSet_singleton 0)
  simp only [mem_singleton_iff, particleCount_eq_zero_iff] at h ⊢
  exact h.symm

end Limit

end TauCeti.Probability
