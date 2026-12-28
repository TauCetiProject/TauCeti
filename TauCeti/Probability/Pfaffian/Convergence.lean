/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Pfaffian.Ensemble
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.Analysis.Matrix.DeterminantBound.Pfaffian
import TauCeti.Analysis.SpecificLimits.SqrtFactorial
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Topology.Instances.Matrix.Pfaffian
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Convergence and continuity of Fredholm Pfaffians

Let `μ` be a finite measure carried by a set `s`, and let `K` be a skew `2 × 2` matrix kernel,
`(K y x)ᵀ = -K x y`, whose entries are bounded by `c` on `s × s`. Hadamard's inequality for
Pfaffians (`TauCeti.norm_kernelPfaffian_le`) bounds the Pfaffian of `K` at `k` points of `s` by
`(√(2k) * c) ^ k`, so the `k`-th term of the Fredholm Pfaffian is at most
`(√(2k) * c * μ(E)) ^ k / k!`, and the series converges. The same domination makes the Fredholm
Pfaffian continuous in the kernel: if skew kernels are uniformly bounded on `s × s` and converge
there pointwise, their Fredholm Pfaffians converge. The gap probabilities of a sequence of
Pfaffian ensembles whose kernels converge therefore tend to the Fredholm Pfaffian of the limit.

## Main results

* `TauCeti.hasSum_fredholmPfaffian`: the series of the Fredholm Pfaffian converges.
* `TauCeti.tendsto_kernelPfaffian`: Pfaffians at fixed points are continuous in the kernel.
* `TauCeti.tendstoUniformlyOn_kernelPfaffian`: if the entries of kernels converge uniformly on
  `s × s` to bounded functions, their Pfaffians at `k` points converge uniformly on `sᵏ`.
* `TauCeti.tendsto_fredholmPfaffian`, `TauCeti.tendsto_fredholmPfaffian_of_tendstoUniformlyOn`:
  continuity of the Fredholm Pfaffian under dominated pointwise convergence and under uniform
  convergence of the kernels.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.4.1 and §3.9.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Matrix
open scoped Nat

namespace TauCeti

variable {E 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace E] {μ : Measure E}
  {K : E → E → Matrix (Fin 2) (Fin 2) 𝕜} {s : Set E} {c : ℝ}

/-- If `μ` is carried by `s` and the skew kernel `K` has entries of norm at most `c` on `s × s`,
then `‖pf [K (xᵢ, xⱼ)]‖ ≤ (√(2k) * c) ^ k` for `μ^⊗k`-almost all `k`-tuples `x`. -/
private theorem ae_norm_kernelPfaffian_le (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hK : ∀ x ∈ s, ∀ y ∈ s, (K y x)ᵀ = -K x y) (hc : ∀ x ∈ s, ∀ y ∈ s, ∀ σ τ, ‖K x y σ τ‖ ≤ c)
    (k : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin k ↦ μ), ‖kernelPfaffian K x‖ ≤ (√(2 * k : ℝ) * c) ^ k :=
  (Measure.ae_pi_of_ae (μ := fun _ : Fin k ↦ μ) fun _ ↦ hs).mono fun x hx ↦ by
    simpa using norm_kernelPfaffian_le (K := K) (x := x) (fun i j ↦ hK _ (hx i) _ (hx j))
      fun i j ↦ hc _ (hx i) _ (hx j)

/-- The `k`-th term of the Fredholm Pfaffian is at most `(√k * (√2 * (c * μ(E)))) ^ k / k!`. -/
private theorem norm_fredholmPfaffian_term_le [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hK : ∀ x ∈ s, ∀ y ∈ s, (K y x)ᵀ = -K x y) (hc : ∀ x ∈ s, ∀ y ∈ s, ∀ σ τ, ‖K x y σ τ‖ ≤ c)
    (k : ℕ) :
    ‖(-1 : 𝕜) ^ k / k ! * ∫ x : Fin k → E, kernelPfaffian K x ∂(Measure.pi fun _ ↦ μ)‖ ≤
      (√(k : ℝ) * (√2 * (c * μ.real Set.univ))) ^ k / k ! := by
  have h := norm_integral_le_of_norm_le_const (ae_norm_kernelPfaffian_le hs hK hc k)
  have hpi : (Measure.pi fun _ : Fin k ↦ μ).real Set.univ = μ.real Set.univ ^ k := by
    simp [measureReal_def, Measure.pi_univ]
  rw [hpi] at h
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, RCLike.norm_natCast,
    one_div_mul_eq_div]
  gcongr
  refine h.trans_eq ?_
  rw [Real.sqrt_mul zero_le_two]
  ring

/-- **Convergence of the Fredholm Pfaffian.** If the finite measure `μ` is carried by a set `s` on
which the skew matrix kernel `K` is bounded, the series of the Fredholm Pfaffian of `K` converges
to `fredholmPfaffian K μ`. -/
theorem hasSum_fredholmPfaffian [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hK : ∀ x ∈ s, ∀ y ∈ s, (K y x)ᵀ = -K x y)
    (hc : ∀ x ∈ s, ∀ y ∈ s, ∀ σ τ, ‖K x y σ τ‖ ≤ c) :
    HasSum (fun k : ℕ ↦ (-1 : 𝕜) ^ k / k ! *
      ∫ x : Fin k → E, kernelPfaffian K x ∂(Measure.pi fun _ ↦ μ)) (fredholmPfaffian K μ) := by
  have hsum := Real.summable_pow_mul_sqrt_mul_pow_div_factorial 0 (√2 * (c * μ.real Set.univ))
  simp only [pow_zero, one_mul] at hsum
  rw [fredholmPfaffian_def]
  exact (hsum.of_norm_bounded (norm_fredholmPfaffian_term_le hs hK hc)).hasSum

omit [MeasurableSpace E] in
/-- **Pfaffians at fixed points are continuous in the kernel**: if the values of the kernels `Kᵢ`
at the pairs of the points `x` converge to those of `K`, then so do their Pfaffians at `x`. -/
theorem tendsto_kernelPfaffian {ι κ : Type*} [Fintype κ] [LinearOrder κ] {l : Filter ι}
    {Kᵢ : ι → E → E → Matrix (Fin 2) (Fin 2) 𝕜} {x : κ → E}
    (h : ∀ i j σ τ, Tendsto (fun n ↦ Kᵢ n (x i) (x j) σ τ) l (𝓝 (K (x i) (x j) σ τ))) :
    Tendsto (fun n ↦ kernelPfaffian (Kᵢ n) x) l (𝓝 (kernelPfaffian K x)) := by
  simp only [kernelPfaffian_def]
  refine (continuous_id.matrix_pfaffian.tendsto _).comp ?_
  refine tendsto_pi_nhds.2 fun p ↦ tendsto_pi_nhds.2 fun q ↦ ?_
  simp only [kernelPairMatrix_apply]
  exact h _ _ _ _

omit [MeasurableSpace E] in
/-- **Uniform convergence of the Pfaffians of kernels.** If the entries of `K` are bounded on
`s × s` and those of `Kᵢ` converge to them uniformly on `s × s`, then the Pfaffians of `Kᵢ` at
families of points of `s` converge uniformly to those of `K`. No continuity of the kernels in the
points is needed. -/
theorem tendstoUniformlyOn_kernelPfaffian {ι κ : Type*} [Fintype κ] [LinearOrder κ]
    {l : Filter ι} {Kᵢ : ι → E → E → Matrix (Fin 2) (Fin 2) 𝕜}
    (hc : ∀ x ∈ s, ∀ y ∈ s, ∀ σ τ, ‖K x y σ τ‖ ≤ c)
    (h : ∀ σ τ, TendstoUniformlyOn (fun i (p : E × E) ↦ Kᵢ i p.1 p.2 σ τ)
      (fun p ↦ K p.1 p.2 σ τ) l (s ×ˢ s)) :
    TendstoUniformlyOn (fun i (x : κ → E) ↦ kernelPfaffian (Kᵢ i) x)
      (fun x ↦ kernelPfaffian K x) l (Set.univ.pi fun _ ↦ s) := by
  simp only [kernelPfaffian_def]
  -- the Pfaffian is uniformly continuous on matrices with entries of norm at most `c + 1`
  let B : Set (Matrix (κ ×ₗ Fin 2) (κ ×ₗ Fin 2) 𝕜) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Metric.closedBall 0 (c + 1)
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    ProperSpace.isCompact_closedBall _ _
  have hu : UniformContinuousOn (fun A : Matrix (κ ×ₗ Fin 2) (κ ×ₗ Fin 2) 𝕜 ↦ A.pfaffian) B :=
    hB.uniformContinuousOn_of_continuous continuous_id.matrix_pfaffian.continuousOn
  refine hu.comp_tendstoUniformlyOn_eventually ?_ (fun x hx ↦ ?_) ?_
  · have hb (σ τ : Fin 2) := (h σ τ).eventually_forall_norm_le_add_one
      fun p hp ↦ hc _ hp.1 _ hp.2 σ τ
    filter_upwards [eventually_all.2 fun σ ↦ eventually_all.2 (hb σ)] with i hi x hx p _ q _
    simpa [kernelPairMatrix_apply] using hi (ofLex p).2 (ofLex q).2 (x (ofLex p).1, x (ofLex q).1)
      ⟨hx _ (Set.mem_univ _), hx _ (Set.mem_univ _)⟩
  · refine fun p _ q _ ↦ ?_
    simpa [kernelPairMatrix_apply] using (hc _ (hx (ofLex p).1 (Set.mem_univ _)) _
      (hx (ofLex q).1 (Set.mem_univ _)) (ofLex p).2 (ofLex q).2).trans (lt_add_one c).le
  · refine tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.2 <|
      tendstoUniformlyOnFilter_pi_iff.2 fun p ↦ tendstoUniformlyOnFilter_pi_iff.2 fun q ↦ ?_
    refine tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.1 ?_
    simp only [kernelPairMatrix_apply]
    exact ((h (ofLex p).2 (ofLex q).2).comp fun x : κ → E ↦ (x (ofLex p).1, x (ofLex q).1)).mono
      fun x hx ↦ ⟨hx _ (Set.mem_univ _), hx _ (Set.mem_univ _)⟩

section Tendsto

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [IsFiniteMeasure μ]
  {Kᵢ : ι → E → E → Matrix (Fin 2) (Fin 2) 𝕜}

/-- **Continuity of the Fredholm Pfaffian under dominated convergence.** Let the finite measure
`μ` be carried by `s`, and let measurable skew kernels `Kᵢ` be eventually bounded by `c` on
`s × s` and converge pointwise on `s × s` to `K`. Then their Fredholm Pfaffians converge to that
of `K`. -/
theorem tendsto_fredholmPfaffian (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hK : ∀ᶠ i in l, ∀ x ∈ s, ∀ y ∈ s, (Kᵢ i y x)ᵀ = -Kᵢ i x y)
    (hm : ∀ᶠ i in l, ∀ σ τ, Measurable fun p : E × E ↦ Kᵢ i p.1 p.2 σ τ)
    (hc : ∀ᶠ i in l, ∀ x ∈ s, ∀ y ∈ s, ∀ σ τ, ‖Kᵢ i x y σ τ‖ ≤ c)
    (hlim : ∀ x ∈ s, ∀ y ∈ s, ∀ σ τ, Tendsto (fun i ↦ Kᵢ i x y σ τ) l (𝓝 (K x y σ τ))) :
    Tendsto (fun i ↦ fredholmPfaffian (Kᵢ i) μ) l (𝓝 (fredholmPfaffian K μ)) := by
  have hsum := Real.summable_pow_mul_sqrt_mul_pow_div_factorial 0 (√2 * (c * μ.real Set.univ))
  simp only [pow_zero, one_mul] at hsum
  simp only [fredholmPfaffian_def]
  refine tendsto_tsum_of_dominated_convergence hsum (fun k ↦ ?_)
    ((hK.and hc).mono fun i hi k ↦ norm_fredholmPfaffian_term_le hs hi.1 hi.2 k)
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ (√(2 * k : ℝ) * c) ^ k)
    (hm.mono fun i hi ↦ (measurable_kernelPfaffian hi).aestronglyMeasurable)
    ((hK.and hc).mono fun i hi ↦ ae_norm_kernelPfaffian_le hs hi.1 hi.2 k) (integrable_const _)
    ((Measure.ae_pi_of_ae (μ := fun _ : Fin k ↦ μ) fun _ ↦ hs).mono fun x hx ↦ ?_))
  exact tendsto_kernelPfaffian fun i j ↦ hlim _ (hx i) _ (hx j)

/-- **Continuity of the Fredholm Pfaffian under uniform convergence.** If the finite measure `μ` is
carried by `s`, the entries of `K` are bounded on `s × s`, and the entries of measurable skew
kernels `Kᵢ` converge to those of `K` uniformly on `s × s`, then the Fredholm Pfaffians of `Kᵢ`
converge to that of `K`. -/
theorem tendsto_fredholmPfaffian_of_tendstoUniformlyOn (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hK : ∀ᶠ i in l, ∀ x ∈ s, ∀ y ∈ s, (Kᵢ i y x)ᵀ = -Kᵢ i x y)
    (hm : ∀ᶠ i in l, ∀ σ τ, Measurable fun p : E × E ↦ Kᵢ i p.1 p.2 σ τ)
    (hc : ∀ x ∈ s, ∀ y ∈ s, ∀ σ τ, ‖K x y σ τ‖ ≤ c)
    (h : ∀ σ τ, TendstoUniformlyOn (fun i (p : E × E) ↦ Kᵢ i p.1 p.2 σ τ)
      (fun p ↦ K p.1 p.2 σ τ) l (s ×ˢ s)) :
    Tendsto (fun i ↦ fredholmPfaffian (Kᵢ i) μ) l (𝓝 (fredholmPfaffian K μ)) := by
  refine tendsto_fredholmPfaffian (c := c + 1) hs hK hm ?_
    fun x hx y hy σ τ ↦ (h σ τ).tendsto_at (Set.mk_mem_prod hx hy)
  have hb (σ τ : Fin 2) := (h σ τ).eventually_forall_norm_le_add_one
    fun p hp ↦ hc _ hp.1 _ hp.2 σ τ
  filter_upwards [eventually_all.2 fun σ ↦ eventually_all.2 (hb σ)] with i hi x hx y hy σ τ
  exact hi σ τ (x, y) (Set.mk_mem_prod hx hy)

end Tendsto

end TauCeti
