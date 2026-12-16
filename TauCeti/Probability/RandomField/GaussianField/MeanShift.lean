/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.Probability.RandomField.GaussianField.Law
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.InnerProductSpace.LinearCombination
import TauCeti.Analysis.InnerProductSpace.Reproducing
import TauCeti.Analysis.Normed.Module.Dual.Interpolation
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.CramerWold
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ClosedSpan
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.Distributions.Gaussian.Tilted
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Moments.Variance

/-!
# Admissible mean shifts of Gaussian field laws

Let `H` be a Hilbert space of real functions on a set `D` with reproducing kernel `K`
(Mathlib's `RKHS`). Two Gaussian field laws on `D → ℝ` with the same covariance `K` and means
`m₀`, `m₁` are either mutually absolutely continuous or mutually singular, and the first case occurs
exactly when `m₁ - m₀` is a function of `H`. When `m₁ - m₀ = h ∈ H`, the second law has the
Cameron–Martin density `exp (ψ - ‖h‖² / 2)` with respect to the first, with `ψ` centered Gaussian of
variance `‖h‖²`. The set `D` is arbitrary: no topology and no countability is assumed.

## Main results

* `TauCeti.IsGaussianFieldLaw.hasLaw_linearCombination`: the law of a finite linear combination of
  the coordinates.
* `TauCeti.IsGaussianFieldLaw.tilted`: the Cameron–Martin formula. Tilting by a variable `ψ` jointly
  Gaussian with the coordinates adds `cov(x t, ψ)` to the mean and keeps the covariance.
* `TauCeti.IsGaussianFieldLaw.exists_eq_withDensity_exp`: the density when the means differ by a
  function of `H`.
* `TauCeti.IsGaussianFieldLaw.mutuallySingular_of_forall_coe_ne`: mutual singularity when they do
  not.
* `TauCeti.gaussianFieldLaw_absolutelyContinuous_iff_exists_rkhs`,
  `TauCeti.gaussianFieldLaw_equiv_zero_iff_exists_rkhs`: the criteria for absolute continuity of two
  mean shifts, and for equivalence of the laws with means `m` and `0`.

## Implementation notes

The variance of `∑ t, a t * x t` is the squared norm in `H` of `∑ t, a t • K(·, t)`, so `m₁ - m₀` is
a function of `H` exactly when `∑ t, a t * (m₁ t - m₀ t)` is bounded by a multiple of the standard
deviation (`RKHS.exists_norm_le_and_coe_eq_iff`). If it is, `ψ` is the Riesz representative of the
shift on the closed span of the centered coordinates in `L²`. If it is not, normalized linear
combinations converge in measure to different constants under the two laws.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer Series in
  Statistics, Springer, 1999, Chapter 4.
* S. Janson, *Gaussian Hilbert Spaces*, Cambridge Tracts in Mathematics 129, Cambridge University
  Press, 1997, Chapter XIV.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Submodule
open Finsupp (linearCombination)
open scoped RealInnerProductSpace

namespace TauCeti

variable {D : Type*} {m m₀ m₁ : D → ℝ} {K : D → D → ℝ} {μ μ₀ μ₁ : Measure (D → ℝ)}

namespace IsGaussianFieldLaw

/-- Finite linear combinations of the coordinates have a Gaussian law under a Gaussian field
law. -/
theorem hasGaussianLaw_linearCombination (h : IsGaussianFieldLaw m K μ) (a : D →₀ ℝ) :
    HasGaussianLaw (fun x ↦ linearCombination ℝ x a) μ := by
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
    (h.isGaussianProcess.smul a).hasGaussianLaw_fun_sum (I := a.support)

/-- **Laws of finite linear combinations of the coordinates.** Under a Gaussian field law with mean
`m` and covariance `K`, the linear combination `∑ t, a t * x t` is Gaussian with mean
`∑ t, a t * m t` and variance `∑ s, ∑ t, a s * a t * K s t`. -/
theorem hasLaw_linearCombination (h : IsGaussianFieldLaw m K μ) (a : D →₀ ℝ) :
    HasLaw (fun x ↦ linearCombination ℝ x a) (gaussianReal (linearCombination ℝ m a)
      (a.sum fun s c ↦ a.sum fun t d ↦ c * d * K s t).toNNReal) μ := by
  have := h.isProbabilityMeasure
  have hL (t : D) : MemLp (fun x : D → ℝ ↦ x t) 2 μ :=
    (h.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hG := h.hasGaussianLaw_linearCombination a
  convert hG.hasLaw_gaussianReal using 3
  · simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
    rw [integral_finsetSum _ fun t _ ↦ ((hL t).integrable one_le_two).const_mul (a t)]
    simp_rw [integral_const_mul, h.integral_eval]
  · rw [← covariance_self hG.aemeasurable]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
    rw [covariance_fun_sum_fun_sum' (fun t _ ↦ (hL t).const_mul (a t))
      fun t _ ↦ (hL t).const_mul (a t)]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, h.covariance_eval, mul_assoc]

/-- If `⟪v s, v t⟫ = K s t`, the variance of `∑ t, a t * x t` is `‖∑ t, a t • v t‖ ^ 2`. -/
private theorem hasLaw_linearCombination_of_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (h : IsGaussianFieldLaw m K μ) {v : D → E}
    (hv : ∀ s t, ⟪v s, v t⟫ = K s t) (a : D →₀ ℝ) :
    HasLaw (fun x ↦ linearCombination ℝ x a)
      (gaussianReal (linearCombination ℝ m a) (‖linearCombination ℝ v a‖₊ ^ 2)) μ := by
  convert h.hasLaw_linearCombination a using 2
  rw [← norm_toNNReal, ← Real.toNNReal_pow (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_linearCombination_linearCombination]
  simp [hv]

/-- **Cameron–Martin formula for Gaussian field laws.** Let `ψ` be jointly Gaussian with every
finite linear combination of the coordinates under a Gaussian field law `μ` with mean `m` and
covariance `K`. Then the probability measure with density `exp ψ / E[exp ψ]` with respect to `μ` is
the Gaussian field law with mean `t ↦ m t + cov(x t, ψ)` and the same covariance `K`. -/
theorem tilted (h : IsGaussianFieldLaw m K μ) {ψ : (D → ℝ) → ℝ}
    (hψ : ∀ a : D →₀ ℝ, HasGaussianLaw (fun x ↦ (linearCombination ℝ x a, ψ x)) μ) :
    IsGaussianFieldLaw (fun t ↦ m t + cov[fun x : D → ℝ ↦ x t, ψ; μ]) K (μ.tilted ψ) := by
  have := h.isProbabilityMeasure
  have hL (t : D) : MemLp (fun x : D → ℝ ↦ x t) 2 μ :=
    (h.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  -- Compare the tilted measure with the Gaussian field law with the asserted mean.
  have hν := isGaussianFieldLaw_gaussianFieldLaw
    (fun t ↦ m t + cov[fun x : D → ℝ ↦ x t, ψ; μ]) h.posSemidef
  convert hν
  refine Measure.ext_of_map_linearCombination fun a ↦ ?_
  rw [(hψ a).hasLaw_tilted.map_eq, (hν.hasLaw_linearCombination a).map_eq,
    (h.hasLaw_linearCombination a).integral_gaussianReal,
    (h.hasLaw_linearCombination a).variance_gaussianReal, Real.toNNReal_coe]
  congr 1
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  rw [covariance_fun_sum_left' (fun t _ ↦ (hL t).const_mul (a t)) (hψ a).snd.memLp_two]
  simp_rw [covariance_const_mul_left]

/-- Linear combinations are additive in the family: `∑ a t * (f t - g t)` splits. -/
private theorem linearCombination_sub_left (f g : D → ℝ) (a : D →₀ ℝ) :
    linearCombination ℝ (f - g) a = linearCombination ℝ f a - linearCombination ℝ g a := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum, mul_sub]

/-- If `∑ t, a t * (m₁ t - m₀ t)` is not bounded by a multiple of the standard deviation
`‖∑ t, a t • v t‖` of `∑ t, a t * x t`, then the Gaussian field laws with means `m₀` and `m₁` and
covariance `⟪v s, v t⟫` are mutually singular. -/
private theorem mutuallySingular_of_forall_exists_lt {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (h₀ : IsGaussianFieldLaw m₀ K μ₀) (h₁ : IsGaussianFieldLaw m₁ K μ₁)
    {v : D → E} (hv : ∀ s t, ⟪v s, v t⟫ = K s t)
    (hm : ∀ n : ℕ, ∃ a : D →₀ ℝ,
      n * ‖linearCombination ℝ v a‖ < ‖linearCombination ℝ (m₁ - m₀) a‖) :
    μ₁ ⟂ₘ μ₀ := by
  -- Normalize the coefficients so that they pair to `1` with `m₁ - m₀`; the variances then tend
  -- to zero.
  have hb (n : ℕ) : ∃ b : D →₀ ℝ, linearCombination ℝ (m₁ - m₀) b = 1 ∧
      ‖linearCombination ℝ v b‖ ≤ 1 / ((n : ℝ) + 1) := by
    obtain ⟨a, ha⟩ := hm (n + 1)
    have hpos : 0 < ‖linearCombination ℝ (m₁ - m₀) a‖ := lt_of_le_of_lt (by positivity) ha
    refine ⟨(linearCombination ℝ (m₁ - m₀) a)⁻¹ • a, ?_, ?_⟩
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (norm_pos_iff.1 hpos)]
    · rw [map_smul, norm_smul, norm_inv, inv_mul_le_iff₀ hpos, mul_one_div,
        le_div_iff₀' (by positivity)]
      exact_mod_cast ha.le
  choose b hb₁ hb₂ using hb
  have hnorm : Tendsto (fun n ↦ ‖linearCombination ℝ v (b n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hb₂ tendsto_one_div_add_atTop_nhds_zero_nat
  -- By Chebyshev, the functionals centered at their `m₀` mean converge in measure to a constant.
  have key {m : D → ℝ} {μ : Measure (D → ℝ)} (h : IsGaussianFieldLaw m K μ) {c : ℝ}
      (hc : ∀ n, linearCombination ℝ m (b n) - linearCombination ℝ m₀ (b n) = c) :
      TendstoInMeasure μ (fun n x ↦ linearCombination ℝ x (b n) - linearCombination ℝ m₀ (b n))
        atTop fun _ ↦ c := by
    have := h.isProbabilityMeasure
    have hlaw (n : ℕ) := h.hasLaw_linearCombination_of_inner hv (b n)
    have hvar : Tendsto (fun n ↦ Var[fun x ↦ linearCombination ℝ x (b n); μ]) atTop (𝓝 0) := by
      simpa [(hlaw _).variance_gaussianReal] using hnorm.pow 2
    refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
    have hcheb := Probability.tendsto_measure_abs_sub_integral_ge_of_tendsto_variance
      (fun n ↦ (hlaw n).hasGaussianLaw.memLp_two) hvar hε
    simp only [(hlaw _).integral_gaussianReal] at hcheb
    refine hcheb.congr fun n ↦ ?_
    simp only [← hc n, Real.norm_eq_abs, sub_sub_sub_cancel_right]
  have h1 := key h₁ (c := 1) fun n ↦ by rw [← linearCombination_sub_left, hb₁]
  have h0 := key h₀ (c := 0) fun n ↦ sub_self _
  exact h1.mutuallySingular h0 (.of_forall fun _ ↦ one_ne_zero)

/-- The centered coordinates of a Gaussian field law have classes in `L²` whose inner products are
the covariances. -/
private theorem exists_Lp_eq_sub (h : IsGaussianFieldLaw m K μ) :
    ∃ w : D → Lp ℝ 2 μ, (∀ t, w t =ᵐ[μ] fun x ↦ x t - m t) ∧ ∀ s t, ⟪w s, w t⟫ = K s t := by
  have := h.isProbabilityMeasure
  have hX (t : D) : MemLp (fun x : D → ℝ ↦ x t - m t) 2 μ :=
    (h.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.sub (memLp_const _)
  refine ⟨fun t ↦ (hX t).toLp _, fun t ↦ (hX t).coeFn_toLp, fun s t ↦ ?_⟩
  rw [← h.covariance_eval, covariance, h.integral_eval, h.integral_eval, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hX s).coeFn_toLp, (hX t).coeFn_toLp] with x hs ht
  rw [hs, ht, Real.inner_apply]

/-- Linear combinations of the classes of the centered coordinates are centered linear combinations
of the coordinates. -/
private theorem coeFn_linearCombination_ae_eq {w : D → Lp ℝ 2 μ}
    (hw : ∀ t, w t =ᵐ[μ] fun x ↦ x t - m t) (a : D →₀ ℝ) :
    linearCombination ℝ w a =ᵐ[μ]
      fun x ↦ linearCombination ℝ x a - linearCombination ℝ m a := by
  filter_upwards [Lp.coeFn_linearCombination a w,
    (ae_ball_iff a.support.countable_toSet).2 fun t _ ↦ hw t] with x hx hx'
  rw [hx, ← linearCombination_sub_left]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun t ht ↦ by rw [hx' t ht, Pi.sub_apply]

/-- Every element of the closed span of the centered coordinates is jointly Gaussian with the linear
combinations of the coordinates. -/
private theorem hasGaussianLaw_prodMk_of_mem (h : IsGaussianFieldLaw m K μ) {w : D → Lp ℝ 2 μ}
    (hw : ∀ t, w t =ᵐ[μ] fun x ↦ x t - m t) {f : Lp ℝ 2 μ}
    (hf : f ∈ (span ℝ (Set.range w)).topologicalClosure) (a : D →₀ ℝ) :
    HasGaussianLaw (fun x ↦ (linearCombination ℝ x a, f x)) μ := by
  have hwP : IsGaussianProcess (fun t ↦ ⇑(w t)) μ := by
    refine IsGaussianProcess.congr (X := fun t x ↦ x t - m t) ⟨fun I ↦ ?_⟩ fun t ↦ (hw t).symm
    simpa only [sub_eq_add_neg] using!
      (h.isGaussianProcess.hasGaussianLaw I).add_const (fun t ↦ -m t)
  have hg : linearCombination ℝ w a ∈ (span ℝ (Set.range w)).topologicalClosure :=
    le_topologicalClosure _ (Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨a, rfl⟩)
  have hpair := (hwP.topologicalClosure_span.hasGaussianLaw_prodMk (s := ⟨_, hg⟩)
    (t := ⟨f, hf⟩)).add_const (linearCombination ℝ m a, 0)
  refine hpair.congr ?_
  filter_upwards [coeFn_linearCombination_ae_eq hw a] with x hx
  simp [hx]

/-- Every element of the closed span of the centered coordinates has mean zero. -/
private theorem integral_eq_zero_of_mem (h : IsGaussianFieldLaw m K μ) {w : D → Lp ℝ 2 μ}
    (hw : ∀ t, w t =ᵐ[μ] fun x ↦ x t - m t) {f : Lp ℝ 2 μ}
    (hf : f ∈ (span ℝ (Set.range w)).topologicalClosure) : ∫ x, f x ∂μ = 0 := by
  have := h.isProbabilityMeasure
  -- The closed span is orthogonal to the constants.
  have hle : (span ℝ (Set.range w)).topologicalClosure ≤ (ℝ ∙ Lp.const 2 μ (1 : ℝ))ᗮ := by
    refine topologicalClosure_minimal _ (span_le.2 ?_) (isClosed_orthogonal _)
    rintro _ ⟨t, rfl⟩
    rw [SetLike.mem_coe, mem_orthogonal_singleton_iff_inner_right, L2.inner_const_one,
      integral_congr_ae (hw t), integral_sub
        (h.isGaussianProcess.hasGaussianLaw_eval t).integrable (integrable_const _),
      h.integral_eval]
    simp
  rw [← L2.inner_const_one (𝕜 := ℝ)]
  exact mem_orthogonal_singleton_iff_inner_right.1 (hle hf)

/-- If `|∑ t, a t * (m₁ t - m₀ t)| ≤ M * ‖∑ t, a t • v t‖` for all finitely supported `a`, then
some centered Gaussian variable `ψ` of standard deviation `σ ≤ M` satisfies `μ₁ = μ₀.tilted ψ`, and
the bound holds with `σ` in place of `M`. -/
private theorem exists_eq_tilted {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h₀ : IsGaussianFieldLaw m₀ K μ₀) (h₁ : IsGaussianFieldLaw m₁ K μ₁)
    {v : D → E} (hv : ∀ s t, ⟪v s, v t⟫ = K s t) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ a : D →₀ ℝ, ‖linearCombination ℝ (m₁ - m₀) a‖ ≤ M * ‖linearCombination ℝ v a‖) :
    ∃ (ψ : (D → ℝ) → ℝ) (σ : NNReal), σ ≤ M ∧ HasLaw ψ (gaussianReal 0 (σ ^ 2)) μ₀ ∧
      μ₁ = μ₀.tilted ψ ∧
      ∀ a : D →₀ ℝ, ‖linearCombination ℝ (m₁ - m₀) a‖ ≤ σ * ‖linearCombination ℝ v a‖ := by
  obtain ⟨w, hw, hwK⟩ := h₀.exists_Lp_eq_sub
  have hnorm (a : D →₀ ℝ) : ‖linearCombination ℝ w a‖ = ‖linearCombination ℝ v a‖ :=
    Finsupp.norm_linearCombination_eq_of_inner_eq a fun s t ↦ (hwK s t).trans (hv s t).symm
  -- The shift is a bounded functional on the closed span `S` of the centered coordinates; `ψ` is
  -- its Riesz representative.
  obtain ⟨φ, hφM, hφ⟩ := (exists_strongDual_norm_le_and_forall_apply_eq_iff w (m₁ - m₀) hM).2
    fun a ↦ by rw [hnorm]; exact hm a
  let S := (span ℝ (Set.range w)).topologicalClosure
  let ψ : S := (InnerProductSpace.toDual ℝ S).symm (φ.comp S.subtypeL)
  have hψ (f : Lp ℝ 2 μ₀) (hf : f ∈ S) : ⟪f, (ψ : Lp ℝ 2 μ₀)⟫ = φ f := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply (x := ⟨f, hf⟩) (y := φ.comp S.subtypeL)
  have hψ₀ := h₀.integral_eq_zero_of_mem hw ψ.property
  have hwS (a : D →₀ ℝ) : linearCombination ℝ w a ∈ S :=
    le_topologicalClosure _ (Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨a, rfl⟩)
  have hφa (a : D →₀ ℝ) : φ (linearCombination ℝ w a) = linearCombination ℝ (m₁ - m₀) a := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, hφ]
  have hG := h₀.hasGaussianLaw_prodMk_of_mem hw ψ.property
  refine ⟨ψ, ‖(ψ : Lp ℝ 2 μ₀)‖₊, ?_, ?_, ?_, fun a ↦ ?_⟩
  · calc ‖ψ‖ = ‖φ.comp S.subtypeL‖ := LinearIsometryEquiv.norm_map _ _
      _ ≤ ‖φ‖ := (φ.opNorm_comp_le _).trans
        (mul_le_of_le_one_right (norm_nonneg _) S.norm_subtypeL_le)
      _ ≤ M := hφM
  · convert (hG 0).snd.hasLaw_gaussianReal using 2
    · exact hψ₀.symm
    · rw [← covariance_self (hG 0).snd.aemeasurable, covariance, hψ₀, ← norm_toNNReal,
        ← Real.toNNReal_pow (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      simp [sq]
  · convert h₁.measure_eq ?_
    convert h₀.tilted hG using 1
    ext t
    rw [covariance, hψ₀, h₀.integral_eval, ← sub_eq_iff_eq_add', ← Pi.sub_apply, ← hφ,
      ← hψ _ (le_topologicalClosure _ (subset_span ⟨t, rfl⟩)), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw t] with x hx
    rw [hx, Real.inner_apply, sub_zero]
  · rw [← hφa, ← hψ _ (hwS a), ← hnorm, mul_comm]
    exact norm_inner_le_norm _ _

end IsGaussianFieldLaw

section RKHS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H D ℝ]

/-- The kernel functions of a real reproducing kernel Hilbert space have the kernel as inner
products. -/
private theorem inner_kerFun_kerFun (hH : ∀ s t, RKHS.kernel H s t 1 = K s t) (s t : D) :
    ⟪RKHS.kerFun H s 1, RKHS.kerFun H t 1⟫ = K s t := by
  rw [real_inner_comm, ← hH, ← RKHS.kernel_inner]
  simp

/-- **Cameron–Martin theorem for Gaussian field laws.** Let `H` be a reproducing kernel Hilbert
space on `D` with kernel `K`, and let `μ₀` and `μ₁` be Gaussian field laws with covariance `K` whose
means differ by a function `h ∈ H`. Then `μ₁` has the density `exp (ψ - ‖h‖ ^ 2 / 2)` with respect
to `μ₀`, for a random variable `ψ` of law `N(0, ‖h‖ ^ 2)` under `μ₀`. -/
theorem IsGaussianFieldLaw.exists_eq_withDensity_exp (hH : ∀ s t, RKHS.kernel H s t 1 = K s t)
    (h₀ : IsGaussianFieldLaw m₀ K μ₀) (h₁ : IsGaussianFieldLaw m₁ K μ₁) {h : H}
    (hh : ⇑h = m₁ - m₀) :
    ∃ ψ : (D → ℝ) → ℝ, HasLaw ψ (gaussianReal 0 (‖h‖₊ ^ 2)) μ₀ ∧
      μ₁ = μ₀.withDensity fun x ↦ ENNReal.ofReal (Real.exp (ψ x - ‖h‖ ^ 2 / 2)) := by
  obtain ⟨ψ, σ, hσ, hψ, heq, hm⟩ := h₀.exists_eq_tilted h₁ (inner_kerFun_kerFun hH)
    (norm_nonneg h) (by simpa only [conj_trivial] using
      (RKHS.exists_norm_le_and_coe_eq_iff (m₁ - m₀) (norm_nonneg h)).1 ⟨h, le_rfl, hh⟩)
  obtain ⟨h', hh', hcoe⟩ := (RKHS.exists_norm_le_and_coe_eq_iff (H := H) (m₁ - m₀) σ.coe_nonneg).2
    (by simpa only [conj_trivial] using hm)
  -- The standard deviation of `ψ` is exactly the norm of `h`.
  obtain rfl : h' = h := DFunLike.coe_injective (hcoe.trans hh.symm)
  obtain rfl : σ = ‖h'‖₊ := le_antisymm hσ hh'
  refine ⟨ψ, hψ, heq.trans ?_⟩
  rw [Measure.tilted, hψ.hasGaussianLaw.integral_exp, hψ.integral_gaussianReal,
    hψ.variance_gaussianReal]
  simp [Real.exp_sub]

/-- **Singular mean shifts.** Let `H` be a reproducing kernel Hilbert space on `D` with kernel `K`.
Two Gaussian field laws with covariance `K` whose means do not differ by a function of `H` are
mutually singular. -/
theorem IsGaussianFieldLaw.mutuallySingular_of_forall_coe_ne
    (hH : ∀ s t, RKHS.kernel H s t 1 = K s t) (h₀ : IsGaussianFieldLaw m₀ K μ₀)
    (h₁ : IsGaussianFieldLaw m₁ K μ₁) (hm : ∀ h : H, ⇑h ≠ m₁ - m₀) : μ₁ ⟂ₘ μ₀ := by
  refine h₀.mutuallySingular_of_forall_exists_lt h₁ (inner_kerFun_kerFun hH) fun n ↦ ?_
  by_contra! hn
  obtain ⟨h, -, hh⟩ := (RKHS.exists_norm_le_and_coe_eq_iff (H := H) (m₁ - m₀) n.cast_nonneg).2
    (by simpa only [conj_trivial] using hn)
  exact hm h hh

/-- **Absolute continuity of mean shifts.** For a reproducing kernel Hilbert space `H` on `D` with
kernel `K`, `G_D(m₁, K)` is absolutely continuous with respect to `G_D(m₀, K)` if and only if
`m₁ - m₀` is a function of `H`. -/
theorem gaussianFieldLaw_absolutelyContinuous_iff_exists_rkhs (m₀ m₁ : D → ℝ)
    (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H D ℝ]
    (hH : ∀ s t, RKHS.kernel H s t 1 = K s t) :
    gaussianFieldLaw m₁ K ≪ gaussianFieldLaw m₀ K ↔ ∃ h : H, ⇑h = m₁ - m₀ := by
  have hK : (Matrix.of K).PosSemidef := by
    convert Matrix.posSemidef_gram ℝ fun t ↦ RKHS.kerFun H t 1 using 1
    ext s t
    simp only [Matrix.of_apply, Matrix.gram_apply, inner_kerFun_kerFun hH]
  have h₀ := isGaussianFieldLaw_gaussianFieldLaw m₀ hK
  have h₁ := isGaussianFieldLaw_gaussianFieldLaw m₁ hK
  refine ⟨fun hac ↦ ?_, fun ⟨h, hh⟩ ↦ ?_⟩
  · by_contra! hm
    have hs := h₀.mutuallySingular_of_forall_coe_ne hH h₁ hm
    exact IsProbabilityMeasure.ne_zero (gaussianFieldLaw m₁ K)
      
      (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac hs)
  · obtain ⟨ψ, -, hψ⟩ := h₀.exists_eq_withDensity_exp hH h₁ hh
    rw [hψ]
    exact withDensity_absolutelyContinuous _ _

/-- **Admissible mean shifts.** For a reproducing kernel Hilbert space `H` on `D` with kernel `K`,
the Gaussian field laws `G_D(m, K)` and `G_D(0, K)` are mutually absolutely continuous if and only
if `m` is a function of `H`. No topology on `D` is involved, and `D` may be uncountable. -/
theorem gaussianFieldLaw_equiv_zero_iff_exists_rkhs (m : D → ℝ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H D ℝ]
    (hH : ∀ s t, RKHS.kernel H s t 1 = K s t) :
    (gaussianFieldLaw m K ≪ gaussianFieldLaw 0 K ∧ gaussianFieldLaw 0 K ≪ gaussianFieldLaw m K) ↔
      ∃ h : H, ⇑h = m := by
  rw [gaussianFieldLaw_absolutelyContinuous_iff_exists_rkhs 0 m H hH,
    gaussianFieldLaw_absolutelyContinuous_iff_exists_rkhs m 0 H hH, sub_zero, zero_sub]
  refine ⟨And.left, fun ⟨h, hh⟩ ↦ ⟨⟨h, hh⟩, -h, ?_⟩⟩
  rw [RKHS.coe_neg, hh]

end RKHS

end TauCeti
