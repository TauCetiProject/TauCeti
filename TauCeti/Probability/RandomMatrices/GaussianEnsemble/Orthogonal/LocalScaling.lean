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

For a measurable function `f ≥ 0` on `ℝᵏ` with finite integral and bounded support, the expected sum
of `f` over the `k`-tuples of distinct rescaled eigenvalues converges as soon as the `k`-point
correlation functions converge uniformly on compact sets. In particular the limit of the expected
number of rescaled eigenvalues in a bounded measurable set only requires that the densities, which
are the diagonal values of the upper right entries of the kernels, converge uniformly on compact
sets.

The bulk of the spectrum, with the matrix sine kernel as limit, is treated in
`TauCeti.Probability.RandomMatrices.GaussianEnsemble.Orthogonal.BulkLimit`, and the edge, with the
matrix Airy kernel, in `TauCeti.Probability.RandomMatrices.GaussianEnsemble.Orthogonal.EdgeLimit`.
The Fredholm Pfaffians converge because the kernels are uniformly bounded on compact sets, which
follows from the convergence and the boundedness of each of the kernels. The limit kernel is itself
skew and bounded on compact sets, so its Fredholm Pfaffian on a bounded measurable set is a
convergent series (`TauCeti.hasSum_fredholmPfaffian`).

The determinantal counterparts for the Gaussian unitary ensemble in the bulk, with Fredholm
determinants in place of Fredholm Pfaffians, are
`TauCeti.Probability.tendsto_measureReal_gueMeasure_particleCount_bulk_eq_zero` and
`TauCeti.Probability.tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_bulk_notMem`.

## Main results

* `TauCeti.Probability.tendstoLocallyUniformly_kernelPfaffian_goeRescaledKernel`: the limit of the
  correlation functions.
* `TauCeti.Probability.transpose_eq_neg_of_tendsto_goeRescaledKernel`,
  `TauCeti.Probability.exists_forall_norm_le_of_tendstoLocallyUniformly_goeRescaledKernel`: a limit
  kernel is skew and bounded on compact sets.
* `TauCeti.Probability.kernelPfaffian_nonneg_of_tendsto_goeRescaledKernel`: the Pfaffians of a limit
  kernel are nonnegative.
* `TauCeti.Probability.tendsto_lintegral_sum_embedding_orderedEigenvalues_goeMeasure`,
  `TauCeti.Probability.tendsto_lintegral_particleCount_orderedEigenvalues_goeMeasure`: the limits of
  the expected sums of a measurable function `f ≥ 0` with finite integral and bounded support over
  the `k`-tuples of distinct rescaled eigenvalues, given the locally uniform limit of the `k`-point
  correlation functions, and of the expected number of rescaled eigenvalues in a bounded measurable
  set, given the locally uniform limit of the densities.
* `TauCeti.Probability.tendsto_measureReal_goeMeasure_particleCount_eq_zero`,
  `tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_one_notMem_of_goeMatrix`: the limit of
  the gap probabilities of bounded measurable sets, under the GOE measure and for GOE matrices.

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

/-! ### Pointwise limits -/

/-- A pointwise limit of rescaled GOE kernels is skew: if the entries of the kernels converge at
`(x, y)` and at `(y, x)`, then `K(y, x)ᵀ = -K(x, y)`. -/
theorem transpose_eq_neg_of_tendsto_goeRescaledKernel {x y : ℝ}
    (hxy : ∀ σ τ, Tendsto (fun m ↦ goeRescaledKernel m a (h m) x y σ τ) atTop (𝓝 (K x y σ τ)))
    (hyx : ∀ σ τ, Tendsto (fun m ↦ goeRescaledKernel m a (h m) y x σ τ) atTop (𝓝 (K y x σ τ))) :
    (K y x)ᵀ = -K x y := by
  ext σ τ
  refine tendsto_nhds_unique (hyx τ σ) ((hxy σ τ).neg.congr fun m ↦ ?_)
  exact (congrFun₂ (goeRescaledKernel_transpose m a (h m) x y) σ τ).symm

/-- The Pfaffian at a tuple `x` of a limit of rescaled GOE kernels with steps `h m ≥ 0` is
nonnegative, being a limit of the nonnegative Pfaffians of these kernels. For steps `h m > 0` the
latter are the correlation functions of the rescaled GOE eigenvalues. Only the convergence of the
entries at the pairs `(xᵢ, xⱼ)` is needed. -/
theorem kernelPfaffian_nonneg_of_tendsto_goeRescaledKernel (hh : ∀ᶠ m in atTop, 0 ≤ h m)
    {x : Fin k → ℝ} (hK : ∀ i j σ τ, Tendsto
      (fun m ↦ goeRescaledKernel m a (h m) (x i) (x j) σ τ) atTop (𝓝 (K (x i) (x j) σ τ))) :
    0 ≤ kernelPfaffian K x :=
  ge_of_tendsto (tendsto_kernelPfaffian hK)
    (hh.mono fun m hm ↦ kernelPfaffian_goeRescaledKernel_nonneg m a hm x)

section Limit

variable (hK : ∀ σ τ, TendstoLocallyUniformly
  (fun (m : ℕ) (p : ℝ × ℝ) ↦ goeRescaledKernel m a (h m) p.1 p.2 σ τ)
  (fun p ↦ K p.1 p.2 σ τ) atTop)

include hK

/-! ### Bounds -/

/-- The rescaled kernels converge uniformly on `[-R, R]²`. -/
private theorem tendstoUniformlyOn_goeRescaledKernel (R : ℝ) (σ τ : Fin 2) :
    TendstoUniformlyOn (fun (m : ℕ) (p : ℝ × ℝ) ↦ goeRescaledKernel m a (h m) p.1 p.2 σ τ)
      (fun p ↦ K p.1 p.2 σ τ) atTop (Icc (-R) R ×ˢ Icc (-R) R) :=
  tendstoLocallyUniformly_iff_forall_isCompact.1 (hK σ τ) _ (isCompact_Icc.prod isCompact_Icc)

/-- A locally uniform limit of rescaled GOE kernels is bounded on `[-R, R]²`. -/
theorem exists_forall_norm_le_of_tendstoLocallyUniformly_goeRescaledKernel (R : ℝ) :
    ∃ C, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ σ τ, ‖K x y σ τ‖ ≤ C := by
  obtain ⟨m, hm⟩ := (eventually_all.2 fun σ ↦ eventually_all.2 fun τ ↦
    Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_goeRescaledKernel hK R σ τ) 1
      one_pos).exists
  obtain ⟨C, hC⟩ := exists_forall_norm_goeRescaledKernel_le m a (h m) R
  exact ⟨C + 1, fun x hx y hy σ τ ↦ (norm_le_norm_add_const_of_dist_le
    (hm σ τ (x, y) ⟨hx, hy⟩).le).trans (add_le_add_left (hC x hx y hy σ τ) 1)⟩

/-- The Pfaffians of the rescaled kernels at `k` points converge uniformly on `[-R, R]ᵏ`. -/
private theorem tendstoUniformlyOn_kernelPfaffian_goeRescaledKernel (R : ℝ) (k : ℕ) :
    TendstoUniformlyOn (fun (m : ℕ) (x : Fin k → ℝ) ↦
      kernelPfaffian (goeRescaledKernel m a (h m)) x) (kernelPfaffian K) atTop
      (univ.pi fun _ ↦ Icc (-R) R) := by
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_tendstoLocallyUniformly_goeRescaledKernel hK R
  exact (ProperSpace.isCompact_closedBall (0 : ℝ) C).tendstoUniformlyOn_kernelPfaffian
    (fun x hx y hy σ τ ↦ mem_closedBall_zero_iff.2 (hC x hx y hy σ τ))
    (tendstoUniformlyOn_goeRescaledKernel hK R)

/-! ### Correlation functions -/

/-- **Local limits of the correlation functions of the GOE.** If the matrix kernels of the GOE of
size `2m`, rescaled about `a` with real steps `h m`, converge to a kernel `K` uniformly on compact
sets, then their Pfaffians at `k` points converge to `pf [K(xᵢ, xⱼ)]`, uniformly on compact subsets
of `ℝᵏ`. For `h m > 0` the Pfaffians of the rescaled kernels are the `k`-point correlation functions
of the rescaled eigenvalues, by
`TauCeti.Probability.lintegral_sum_embedding_comp_rescaled_orderedEigenvalues_goeMeasure`. -/
theorem tendstoLocallyUniformly_kernelPfaffian_goeRescaledKernel (k : ℕ) :
    TendstoLocallyUniformly (fun (m : ℕ) (x : Fin k → ℝ) ↦
      kernelPfaffian (goeRescaledKernel m a (h m)) x) (kernelPfaffian K) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro Q hQ
  obtain ⟨R, hR⟩ := hQ.isBounded.exists_norm_le
  exact (tendstoUniformlyOn_kernelPfaffian_goeRescaledKernel hK R k).mono
    fun x hx i _ ↦ abs_le.1 ((norm_le_pi_norm x i).trans (hR x hx))

end Limit

/-- **Local limits of the correlation functions of the GOE, tested against functions.** Suppose that
the `k`-point correlation functions `pf [L(xᵢ, xⱼ)]` of the eigenvalues of the GOE of size `2m`,
rescaled about `a` with steps `h m > 0`, converge to a function `ρ` uniformly on compact sets. Then
for a measurable `f ≥ 0` on `ℝᵏ` with finite integral and bounded support, the expected sum of `f`
over the `k`-tuples of distinct rescaled eigenvalues `(λᵢ - a) / h m` tends to `∫ f(y) ρ(y) dy`. If
the matrix kernels converge to `K`, then `ρ(y) = pf [K(yᵢ, yⱼ)]`, by
`TauCeti.Probability.tendstoLocallyUniformly_kernelPfaffian_goeRescaledKernel`. -/
theorem tendsto_lintegral_sum_embedding_orderedEigenvalues_goeMeasure
    (hh : ∀ᶠ m in atTop, 0 < h m) {ρ : (Fin k → ℝ) → ℝ}
    (hρ : TendstoLocallyUniformly (fun (m : ℕ) (x : Fin k → ℝ) ↦
      kernelPfaffian (goeRescaledKernel m a (h m)) x) ρ atTop)
    {f : (Fin k → ℝ) → ℝ≥0∞} (hf : Measurable f) (hfi : ∫⁻ y, f y ≠ ∞)
    (hfs : Bornology.IsBounded (support f)) :
    Tendsto (fun m : ℕ ↦ ∫⁻ H, ∑ b : Fin k ↪ Fin (2 * m),
      f (fun i ↦ (h m)⁻¹ * (orderedEigenvalues H (b i) - a)) ∂goeMeasure (2 * m))
      atTop (𝓝 (∫⁻ y, f y * ENNReal.ofReal (ρ y))) := by
  obtain ⟨R, hR⟩ := hfs.exists_norm_le
  have hbox {y : Fin k → ℝ} (hy : y ∈ support f) : y ∈ univ.pi fun _ ↦ Icc (-R) R :=
    fun i _ ↦ abs_le.1 ((norm_le_pi_norm y i).trans (hR y hy))
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.1 hρ _
    (isCompact_univ_pi fun _ : Fin k ↦ isCompact_Icc (a := -R) (b := R))
  -- the limit is bounded on the support of `f`, and so are the correlation functions eventually
  obtain ⟨C, hC⟩ : ∃ C, ∀ᶠ m : ℕ in atTop, ∀ y ∈ support f,
      kernelPfaffian (goeRescaledKernel m a (h m)) y ≤ C := by
    obtain ⟨m, hm⟩ := (Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos).exists
    obtain ⟨C, hC⟩ := exists_forall_norm_goeRescaledKernel_le m a (h m) R
    have hρb (y : Fin k → ℝ) (hy : y ∈ univ.pi fun _ ↦ Icc (-R) R) :
        ‖ρ y‖ ≤ (√(2 * Fintype.card (Fin k) : ℝ) * C) ^ Fintype.card (Fin k) + 1 :=
      (norm_le_norm_add_const_of_dist_le (hm y hy).le).trans (add_le_add_left
        (norm_kernelPfaffian_le (fun i j ↦ goeRescaledKernel_transpose m a (h m) _ _)
          fun i j ↦ hC _ (hy i (mem_univ _)) _ (hy j (mem_univ _))) 1)
    exact ⟨_, (hu.eventually_forall_norm_le_add_one hρb).mono fun n hn y hy ↦
      (le_abs_self _).trans (hn y (hbox hy))⟩
  have hlim : Tendsto (fun m : ℕ ↦ ∫⁻ y, f y * ENNReal.ofReal (kernelPfaffian
      (goeRescaledKernel m a (h m)) y)) atTop (𝓝 (∫⁻ y, f y * ENNReal.ofReal (ρ y))) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun y ↦ f y * ENNReal.ofReal C)
      (.of_forall fun m ↦ hf.mul
        (measurable_kernelPfaffian (measurable_goeRescaledKernel m a _)).ennreal_ofReal)
      (hC.mono fun m hm ↦ .of_forall fun y ↦ ?_) ?_ ((ae_lt_top hf hfi).mono fun y hy ↦
        ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (hρ.tendsto_at y)) (.inr hy.ne))
    · by_cases hy : y ∈ support f
      · exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hm y hy)) _
      · rw [notMem_support.1 hy, zero_mul, zero_mul]
    · rw [lintegral_mul_const _ hf]
      exact ENNReal.mul_ne_top hfi ENNReal.ofReal_ne_top
  exact hlim.congr' (hh.mono fun m hm ↦
    (lintegral_sum_embedding_comp_rescaled_orderedEigenvalues_goeMeasure a hm hf).symm)

/-- **Local limits of the density of GOE eigenvalues.** If the densities `L(y, y)₀₁` of the
eigenvalues of the GOE of size `2m`, rescaled about `a` with steps `h m > 0`, converge to a function
`ρ` uniformly on compact sets, then the expected number of rescaled eigenvalues `(λᵢ - a) / h m` in
a bounded measurable set `B` tends to the integral of `ρ` over `B`. Nothing is assumed about the
other entries of the matrix kernels, or about the values off the diagonal. -/
theorem tendsto_lintegral_particleCount_orderedEigenvalues_goeMeasure
    (hh : ∀ᶠ m in atTop, 0 < h m) {ρ : ℝ → ℝ}
    (hρ : TendstoLocallyUniformly (fun (m : ℕ) (y : ℝ) ↦ goeRescaledKernel m a (h m) y y 0 1) ρ
      atTop)
    {B : Set ℝ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    Tendsto (fun m : ℕ ↦ ∫⁻ H, particleCount
      (fun i ↦ (h m)⁻¹ * (orderedEigenvalues H i - a)) B ∂goeMeasure (2 * m))
      atTop (𝓝 (∫⁻ y in B, ENNReal.ofReal (ρ y))) := by
  have hf : Measurable fun y : Fin 1 → ℝ ↦ B.indicator (1 : ℝ → ℝ≥0∞) (y 0) :=
    (measurable_one.indicator hB).comp (measurable_pi_apply 0)
  have hfi : ∫⁻ y : Fin 1 → ℝ, B.indicator (1 : ℝ → ℝ≥0∞) (y 0) = volume B := by
    simpa [volume_pi] using Measure.lintegral_pi_fin_one_indicator_mul volume hB 1
  have hfs : Bornology.IsBounded
      (support fun y : Fin 1 → ℝ ↦ B.indicator (1 : ℝ → ℝ≥0∞) (y 0)) := by
    refine (Bornology.IsBounded.pi (S := fun _ : Fin 1 ↦ B) fun _ ↦ hBb).subset fun y hy i _ ↦ ?_
    rw [Subsingleton.elim i 0]
    exact mem_of_indicator_ne_zero hy
  have h1 : TendstoLocallyUniformly (fun (m : ℕ) (x : Fin 1 → ℝ) ↦
      kernelPfaffian (goeRescaledKernel m a (h m)) x) (fun x ↦ ρ (x 0)) atTop := by
    simpa only [kernelPfaffian_fin_one, comp_def] using hρ.comp _ (continuous_apply (0 : Fin 1))
  have h := tendsto_lintegral_sum_embedding_orderedEigenvalues_goeMeasure hh h1 hf
    (hfi ▸ (hBb.measure_lt_top (μ := volume)).ne) hfs
  rw [volume_pi, Measure.lintegral_pi_fin_one_indicator_mul volume hB] at h
  simpa only [← sum_embedding_fin_one_indicator ℝ≥0∞] using h

/-! ### Gap probabilities -/

section Gap

variable (hh : ∀ᶠ m in atTop, 0 < h m)
  (hK : ∀ σ τ, TendstoLocallyUniformly
    (fun (m : ℕ) (p : ℝ × ℝ) ↦ goeRescaledKernel m a (h m) p.1 p.2 σ τ)
    (fun p ↦ K p.1 p.2 σ τ) atTop)

include hh hK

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
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_tendstoLocallyUniformly_goeRescaledKernel hK R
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

end Gap

end TauCeti.Probability
