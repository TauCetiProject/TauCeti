/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Integration
public import TauCeti.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Convex.FiniteMean
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Second moments of sample means

Let `X₁, …, X_r` be pairwise independent, square-integrable random vectors in a real Hilbert space
with a common mean `m`. Their sample mean `S = r⁻¹ ∑ₖ Xₖ` has mean-square error

`∫ ‖S - m‖² dP = r⁻² ∑ₖ ∫ ‖Xₖ - m‖² dP`,

so that averaging `r` samples with a common per-sample error `γ` divides it by `r`. Together with
Chebyshev's inequality for the second moment, `TauCeti.meas_ge_le_integral_sq_div_sq` in
`TauCeti.Probability.Moments.Chebyshev`, this is the scale `1 / r` behind the elementary
concentration of empirical moments.

The identity rests on Bienaymé's identity for random vectors: the squared norm of a sum of
pairwise independent, centered, square-integrable random vectors has expectation equal to the
sum of the expected squared norms. Only pairwise independence is used, through the factorization
`∫ ⟪Xᵢ, Xⱼ⟫ = ⟪∫ Xᵢ, ∫ Xⱼ⟫` of `ProbabilityTheory.IndepFun.integral_bilin`, which makes every
cross term vanish. The sample mean is `TauCeti.finiteMean`, and the scalar statement is the
case `E = ℝ`.

For real variables, the sum of squared deviations from the sample mean then has expectation
`(1 - r⁻¹) ∑ₖ ∫ (Xₖ - m)² dP`, by the König–Huygens identity `TauCeti.sum_sub_finiteMean_sq`.
For a sample `z` of size `r` drawn independently from one law `ν`, that is under
`Measure.pi fun _ ↦ ν`, the sample mean of `f (z i)` has expectation `∫ f dν` for integrable `f`
and `r ≥ 1`, and variance `r⁻¹ Var_ν(f)` for square-integrable real `f`. For square-integrable
real `f` and `r ≥ 1` the sum of the squared deviations from the sample mean has expectation
`(r - 1) Var_ν(f)`, so for `r ≥ 2` the sample variance with divisor `r - 1` is unbiased for
`Var_ν(f)`.

## Main statements

* `TauCeti.integral_norm_sum_sq_of_pairwise_indepFun`: Bienaymé's identity for random vectors.
* `TauCeti.integral_norm_finiteMean_sub_sq`: the mean-square error of a sample mean.
* `TauCeti.integral_finiteMean_sub_sq`: the same identity for real random variables.
* `TauCeti.integral_norm_finiteMean_sub_sq_of_forall_eq` and
  `TauCeti.integral_norm_finiteMean_sub_sq_le_of_forall_le`: the mean-square error is `γ / r`
  when every per-sample error equals `γ`, and at most `γ / r` when every one is at most `γ`.
* `TauCeti.integral_sum_sub_finiteMean_sq`: the expected sum of squared deviations from the
  sample mean.
* `MeasureTheory.MemLp.finiteMean_pi`, `TauCeti.integral_finiteMean_pi` and
  `TauCeti.variance_finiteMean_pi`: integrability, mean and variance of the sample mean of an
  independent sample from one law.
* `TauCeti.lintegral_sum_comp_eval_div_card`: the lower-integral form of the unbiasedness of the
  sample mean, for almost everywhere measurable functions valued in `ℝ≥0∞`.
* `TauCeti.lintegral_sum_comp_eval_div_card_le`: the inequality `≤` there holds without
  measurability.
* `TauCeti.lintegral_eNorm_finiteMean_pi_sub_integral_le` and
  `TauCeti.lintegral_eNorm_finiteMean_pi_sub_integral_le_rpow`: for an independent sample
  from `ν`, the mean absolute deviation of the sample mean of `f` from `∫ f dν` is at most
  `2 ∫ ‖f‖ dν`, and at most `(r⁻¹ ∫ f² dν) ^ (1 / 2)` for a real `f`.
* `TauCeti.integral_sum_sub_finiteMean_sq_pi`: the expected sum of squared deviations of a
  nonempty sample, `(r - 1) Var_ν(f)`; for `r ≥ 2` the sample variance is unbiased.
* `TauCeti.integral_inv_mul_sum_comp` and `TauCeti.integral_inv_mul_sum_comp_le`: the average
  `n⁻¹ ∑_{i<n} g (X i)` over samples `X i` of one law `q`, not necessarily independent, has mean
  `(n⁻¹ n) ∫ g dq`, which is at most `∫ g dq` when `∫ g dq ≥ 0`.

## References

* R. Vershynin, *High-Dimensional Probability* (2018), §1.3: the variance of sums of independent
  random variables.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Bienaymé's identity for random vectors.** If the random vectors `X i`, `i ∈ s`, in a real
Hilbert space are square-integrable, centered and pairwise independent, then the expected squared
norm of their sum is the sum of their expected squared norms. -/
theorem integral_norm_sum_sq_of_pairwise_indepFun [IsFiniteMeasure μ] {X : ι → Ω → E}
    {s : Finset ι} (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hindep : Set.Pairwise ↑s fun i j ↦ X i ⟂ᵢ[μ] X j) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  -- Over `ℝ`, `innerSL ℝ` is linear only up to `starRingEnd ℝ = RingHom.id ℝ`, so its applications
  -- below are not syntactically `⟪·, ·⟫` and `simp` cannot rewrite them with
  -- `innerSL_apply_apply`; they agree with `⟪·, ·⟫` by that lemma, which is `rfl`.
  -- Pairwise independence makes every cross term `∫ ⟪X i, X j⟫` vanish.
  have hcross : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → ∫ ω, ⟪X i ω, X j ω⟫ ∂μ = 0 := by
    intro i hi j hj hji
    have h := (hindep hi hj hji.symm).integral_bilin ((hX i hi).integrable one_le_two)
      ((hX j hj).integrable one_le_two) (innerSL ℝ)
    rw [hmean i hi, map_zero, zero_apply] at h
    exact h
  exact integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero
    (fun i hi j hj ↦ (hX i hi).integrable_inner (hX j hj))
    (fun i hi j hj hij ↦ hcross i hi j hj hij.symm)

/-- For centered, pairwise independent square-integrable variables on a probability space,
a common second-moment bound controls the mean norm of their sum. -/
theorem integral_norm_sum_le_of_pairwise_indepFun [IsProbabilityMeasure μ]
    {X : ι → Ω → E} {s : Finset ι} (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0) (hindep : Set.Pairwise ↑s fun i j ↦ X i ⟂ᵢ[μ] X j)
    {v : ℝ} (hv : ∀ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ ≤ v) :
    (∫ ω, ‖∑ i ∈ s, X i ω‖ ∂μ) ≤ Real.sqrt (s.card * v) := by
  refine (le_of_abs_le ((memLp_finsetSum s hX).norm.integrable_sq.abs_integral_le_sqrt_integral_sq
    prob_le_one)).trans ?_
  rw [integral_norm_sum_sq_of_pairwise_indepFun hX hmean hindep]
  exact Real.sqrt_le_sqrt ((sum_le_sum hv).trans_eq (by simp [nsmul_eq_mul]))

/-- The second moment of a linear form in pairwise independent centered coordinates is the
sum of the coordinate second moments weighted by the squared coefficients. -/
theorem integral_sq_sum_mul_of_pairwise_indepFun [Fintype ι] [IsFiniteMeasure μ]
    {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hind : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) (a : ι → ℝ) :
    ∫ ω, (∑ i, a i * X i ω) ^ 2 ∂μ = ∑ i, a i ^ 2 * ∫ ω, X i ω ^ 2 ∂μ := by
  have h := integral_norm_sum_sq_of_pairwise_indepFun
    (s := (univ : Finset ι)) (X := fun i ω ↦ a i * X i ω)
    (fun i _ ↦ (hX i).const_mul _) (fun i _ ↦ by simp [integral_const_mul, hmean i])
    (fun i _ j _ hij ↦ (hind hij).comp (measurable_const_mul _) (measurable_const_mul _))
  simpa only [Real.norm_eq_abs, sq_abs, mul_pow, integral_const_mul] using h

variable [Fintype ι] [Nonempty ι]

/-- **The mean-square error of a sample mean.** If the random vectors `X i` in a real Hilbert space
are square-integrable, pairwise independent and have a common mean `m`, then their sample mean
`S` satisfies `∫ ‖S - m‖² = r⁻² ∑ᵢ ∫ ‖X i - m‖²`, where `r` is the number of samples. -/
theorem integral_norm_finiteMean_sub_sq [IsProbabilityMeasure μ] {X : ι → Ω → E} {m : E}
    (hX : ∀ i, MemLp (X i) 2 μ) (hmean : ∀ i, μ[X i] = m)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) :
    ∫ ω, ‖finiteMean ℝ (X · ω) - m‖ ^ 2 ∂μ =
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i, ∫ ω, ‖X i ω - m‖ ^ 2 ∂μ := by
  -- The deviation of the sample mean is the sample mean of the deviations.
  simp_rw [← finiteMean_sub_const, finiteMean_eq_inv_smul_sum, norm_smul, mul_pow, norm_inv,
    Real.norm_natCast, inv_pow]
  rw [integral_const_mul, integral_norm_sum_sq_of_pairwise_indepFun (X := fun i ω ↦ X i ω - m)
    (fun i _ ↦ (hX i).sub (memLp_const m)) (fun i _ ↦ ?_)
    (fun i _ j _ hij ↦ (hindep hij).comp (measurable_sub_const m) (measurable_sub_const m))]
  simp [integral_sub ((hX i).integrable one_le_two) (integrable_const m), hmean i]

/-- **The mean-square error of a sample mean of real random variables.** If the real random
variables `Z i` are square-integrable, pairwise independent and have a common mean `c`, then their
sample mean `S` satisfies `∫ (S - c)² = r⁻² ∑ᵢ ∫ (Z i - c)²`, where `r` is the number of
samples. -/
theorem integral_finiteMean_sub_sq [IsProbabilityMeasure μ] {Z : ι → Ω → ℝ} {c : ℝ}
    (hZ : ∀ i, MemLp (Z i) 2 μ) (hmean : ∀ i, μ[Z i] = c)
    (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[μ] Z j) :
    ∫ ω, (finiteMean ℝ (Z · ω) - c) ^ 2 ∂μ =
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i, ∫ ω, (Z i ω - c) ^ 2 ∂μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using integral_norm_finiteMean_sub_sq hZ hmean hindep

omit [Nonempty ι] in
/-- **The expected sum of squared deviations from the sample mean.** If the real random variables
`Z i` are square-integrable, pairwise independent and have a common mean `c`, then the sum of the
squared deviations of the `Z i` from their sample mean has expectation
`(1 - r⁻¹) ∑ᵢ ∫ (Z i - c)²`, where `r` is the number of samples. For no samples both sides
are `0`. -/
theorem integral_sum_sub_finiteMean_sq [IsProbabilityMeasure μ] {Z : ι → Ω → ℝ} {c : ℝ}
    (hZ : ∀ i, MemLp (Z i) 2 μ) (hmean : ∀ i, μ[Z i] = c)
    (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[μ] Z j) :
    ∫ ω, ∑ i, (Z i ω - finiteMean ℝ (Z · ω)) ^ 2 ∂μ =
      (1 - (Fintype.card ι : ℝ)⁻¹) * ∑ i, ∫ ω, (Z i ω - c) ^ 2 ∂μ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hr : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hint (i : ι) : Integrable (fun ω ↦ (Z i ω - c) ^ 2) μ :=
    ((hZ i).sub (memLp_const c)).integrable_sq
  have hbar : MemLp (fun ω ↦ finiteMean ℝ (Z · ω)) 2 μ := by
    simp only [finiteMean_eq_inv_smul_sum]
    exact (memLp_finsetSum univ fun i _ ↦ hZ i).const_smul (Fintype.card ι : ℝ)⁻¹
  have hbar' : Integrable (fun ω ↦ (finiteMean ℝ (Z · ω) - c) ^ 2) μ :=
    (hbar.sub (memLp_const c)).integrable_sq
  simp only [sum_sub_finiteMean_sq _ c]
  rw [integral_sub (integrable_finsetSum _ fun i _ ↦ hint i) (hbar'.const_mul _),
    integral_finsetSum _ fun i _ ↦ hint i, integral_const_mul,
    integral_finiteMean_sub_sq hZ hmean hindep]
  field_simp

/-- If, in addition to the hypotheses of `TauCeti.integral_norm_finiteMean_sub_sq`, every sample
has the same mean-square error `γ`, then the sample mean has mean-square error `γ / r`, where `r`
is the number of samples. -/
theorem integral_norm_finiteMean_sub_sq_of_forall_eq [IsProbabilityMeasure μ] {X : ι → Ω → E}
    {m : E} (hX : ∀ i, MemLp (X i) 2 μ) (hmean : ∀ i, μ[X i] = m)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) {γ : ℝ}
    (hγ : ∀ i, ∫ ω, ‖X i ω - m‖ ^ 2 ∂μ = γ) :
    ∫ ω, ‖finiteMean ℝ (X · ω) - m‖ ^ 2 ∂μ = γ / Fintype.card ι := by
  have hr : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [integral_norm_finiteMean_sub_sq hX hmean hindep, sum_congr rfl fun i _ ↦ hγ i, sum_const,
    card_univ, nsmul_eq_mul]
  field_simp

/-- If, in addition to the hypotheses of `TauCeti.integral_norm_finiteMean_sub_sq`, every sample
has mean-square error at most `γ`, then the sample mean has mean-square error at most `γ / r`,
where `r` is the number of samples. -/
theorem integral_norm_finiteMean_sub_sq_le_of_forall_le [IsProbabilityMeasure μ]
    {X : ι → Ω → E} {m : E} (hX : ∀ i, MemLp (X i) 2 μ) (hmean : ∀ i, μ[X i] = m)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) {γ : ℝ}
    (hγ : ∀ i, ∫ ω, ‖X i ω - m‖ ^ 2 ∂μ ≤ γ) :
    ∫ ω, ‖finiteMean ℝ (X · ω) - m‖ ^ 2 ∂μ ≤ γ / Fintype.card ι := by
  have hr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [integral_norm_finiteMean_sub_sq hX hmean hindep]
  calc ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i, ∫ ω, ‖X i ω - m‖ ^ 2 ∂μ
      ≤ ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ _i : ι, γ := by gcongr with i; exact hγ i
    _ = γ / Fintype.card ι := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        field_simp

section Pi

/-! ### Samples drawn independently from one law -/

variable {M : Type*} [MeasurableSpace M] {ν : Measure M} [IsProbabilityMeasure ν]

omit [Nonempty ι] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] in
/-- The sample mean of a function in `Lᵖ(ν)` over a sample drawn independently from `ν` is in
`Lᵖ` of the product law. -/
theorem _root_.MeasureTheory.MemLp.finiteMean_pi [NormedSpace ℝ E] {p : ℝ≥0∞} {f : M → E}
    (hf : MemLp f p ν) :
    MemLp (fun z : ι → M ↦ finiteMean ℝ (fun i ↦ f (z i))) p (Measure.pi fun _ : ι ↦ ν) := by
  simp only [finiteMean_eq_inv_smul_sum]
  exact (memLp_finsetSum univ fun i _ ↦
    hf.comp_measurePreserving (measurePreserving_eval _ i)).const_smul (Fintype.card ι : ℝ)⁻¹

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- The sample mean of an integrable `f` over a nonempty sample drawn independently from `ν` has
expectation `∫ f dν`. -/
theorem integral_finiteMean_pi [NormedSpace ℝ E] {f : M → E} (hf : Integrable f ν) :
    ∫ z, finiteMean ℝ (fun i ↦ f (z i)) ∂(Measure.pi fun _ : ι ↦ ν) = ∫ x, f x ∂ν := by
  have hr : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have heval (i : ι) : ∫ z, f (z i) ∂(Measure.pi fun _ : ι ↦ ν) = ∫ x, f x ∂ν :=
    integral_comp_eval hf.aestronglyMeasurable
  simp only [finiteMean_eq_inv_smul_sum]
  rw [integral_smul, integral_finsetSum _ fun i _ ↦ integrable_comp_eval hf]
  simp only [heval, sum_const, card_univ, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_mul_cancel₀ hr, one_smul]

/-- **The sample mean of a nonnegative function is unbiased.** For `g : M → ℝ≥0∞` that is
almost everywhere measurable for `ν`, the average `(∑ i, g (z i)) / r` over a nonempty sample of
size `r` drawn independently from `ν` has lower integral `∫⁻ g ∂ν`. No integrability is needed. -/
theorem lintegral_sum_comp_eval_div_card {g : M → ℝ≥0∞} (hg : AEMeasurable g ν) :
    ∫⁻ z : ι → M, (∑ i, g (z i)) / Fintype.card ι ∂(Measure.pi fun _ : ι ↦ ν) =
      ∫⁻ x, g x ∂ν := by
  have hn : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by simp
  have heval (i : ι) := measurePreserving_eval (fun _ : ι ↦ ν) i
  simp_rw [ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hn),
    lintegral_finsetSum' (f := fun i (z : ι → M) ↦ g (z i)) _ fun i _ ↦
      hg.comp_quasiMeasurePreserving (heval i).quasiMeasurePreserving]
  simp_rw [fun i ↦ (heval i).lintegral_comp' hg]
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _), one_mul]

omit [Nonempty ι] in
/-- For every `g : M → ℝ≥0∞`, measurable or not, the average `(∑ i, g (z i)) / r` over a sample of
size `r` drawn independently from `ν` has lower integral at most `∫⁻ g ∂ν`. For `r = 0` the average
is `0`. -/
theorem lintegral_sum_comp_eval_div_card_le (g : M → ℝ≥0∞) :
    ∫⁻ z : ι → M, (∑ i, g (z i)) / Fintype.card ι ∂(Measure.pi fun _ : ι ↦ ν) ≤
      ∫⁻ x, g x ∂ν := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
  obtain ⟨m, hm, hmg, hgm⟩ := exists_measurable_le_lintegral_eq (μ := ν) g
  -- `m` is a largest measurable minorant of `g`, so the set where `g ≤ m + ε` has outer measure `1`
  set B : Set M := {x | g x ≤ m x + ε}
  have hT : MeasurableSet (toMeasurable ν B)ᶜ := (measurableSet_toMeasurable ν B).compl
  have hT0 : ν (toMeasurable ν B)ᶜ = 0 := by
    have h : ∫⁻ x, m x ∂ν + ε * ν (toMeasurable ν B)ᶜ ≤ ∫⁻ x, m x ∂ν + 0 := by
      rw [← lintegral_indicator_const hT, ← lintegral_add_left hm, add_zero, ← hgm]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ toMeasurable ν B
      · simpa [hx] using hmg x
      · have : ¬ g x ≤ m x + ε := fun h ↦ hx (subset_toMeasurable ν B h)
        simpa [hx] using (not_le.1 this).le
    have h0 := ENNReal.le_of_add_le_add_left (hgm ▸ hfin.ne) h
    simpa [hε.ne'] using h0
  have hB : ν B = 1 := by
    rw [← measure_toMeasurable, ← prob_compl_eq_zero_iff (measurableSet_toMeasurable ν B), hT0]
  -- hence `B ^ ι` has outer measure `1`, and a measurable minorant of the average of `g` is almost
  -- everywhere at most the average of `m + ε`
  obtain ⟨φ, hφ, hφg, hgφ⟩ := exists_measurable_le_lintegral_eq (μ := Measure.pi fun _ : ι ↦ ν)
    fun z ↦ (∑ i, g (z i)) / Fintype.card ι
  have hS : MeasurableSet {z : ι → M | φ z ≤ (∑ i, (m (z i) + ε)) / Fintype.card ι} :=
    measurableSet_le hφ (by fun_prop)
  have hae : φ ≤ᵐ[Measure.pi fun _ : ι ↦ ν] fun z ↦ (∑ i, (m (z i) + ε)) / Fintype.card ι := by
    refine (prob_compl_eq_zero_iff hS).2 (le_antisymm prob_le_one ?_)
    calc 1 = (Measure.pi fun _ : ι ↦ ν) (Set.univ.pi fun _ ↦ B) := by simp [Measure.pi_pi, hB]
      _ ≤ _ := measure_mono fun z hz ↦ (hφg z).trans <| ENNReal.div_le_div_right
          (sum_le_sum fun i _ ↦ hz i (Set.mem_univ i)) _
  rw [hgφ, hgm]
  refine (lintegral_mono_ae hae).trans_eq ?_
  rw [lintegral_sum_comp_eval_div_card (hm.add_const _).aemeasurable, lintegral_add_right _
    measurable_const, lintegral_const, measure_univ, mul_one]

omit [Nonempty ι] in
/-- The sample mean of a square-integrable real `f` over a sample of size `r` drawn independently
from `ν` has variance `r⁻¹ Var_ν(f)`. For `r = 0` both sides are `0`. -/
theorem variance_finiteMean_pi {f : M → ℝ} (hf : MemLp f 2 ν) :
    variance (fun z ↦ finiteMean ℝ (fun i ↦ f (z i))) (Measure.pi fun _ : ι ↦ ν) =
      (Fintype.card ι : ℝ)⁻¹ * variance f ν := by
  -- The sample mean is `r⁻¹` times a sum of `r` independent copies of `f`: Mathlib's
  -- `variance_sum_pi` gives the variance `r Var_ν(f)` of the sum.
  have hsum : Var[fun z : ι → M ↦ ∑ i, f (z i); Measure.pi fun _ ↦ ν] = ∑ _ : ι, Var[f; ν] := by
    simpa only [Finset.sum_fn] using variance_sum_pi (μ := fun _ : ι ↦ ν) fun _ ↦ hf
  simp only [finiteMean_eq_inv_smul_sum, smul_eq_mul, variance_const_mul, hsum, sum_const,
    card_univ, nsmul_eq_mul]
  rcases eq_or_ne (Fintype.card ι : ℝ) 0 with hr | hr
  · simp [hr]
  · field_simp

omit [Nonempty ι] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] in
/-- **The mean absolute deviation of a sample mean, crude bound.** Over a sample drawn
independently from `ν`, the sample mean of `f` deviates from `∫ f dν` in mean by at most
`2 ∫ ‖f‖ dν`. Neither integrability nor measurability of `f` is needed, and the sample may be
empty. -/
theorem lintegral_eNorm_finiteMean_pi_sub_integral_le [NormedSpace ℝ E] (f : M → E) :
    ∫⁻ z, ‖finiteMean ℝ (fun i ↦ f (z i)) - ∫ x, f x ∂ν‖ₑ ∂(Measure.pi fun _ : ι ↦ ν) ≤
      2 * ∫⁻ x, ‖f x‖ₑ ∂ν := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [finiteMean_eq_inv_smul_sum, univ_eq_empty, sum_empty, smul_zero, zero_sub,
      eNorm_neg, lintegral_const, measure_univ, mul_one, two_mul]
    exact le_add_right (eNorm_integral_le_lintegral_eNorm f)
  calc ∫⁻ z, ‖finiteMean ℝ (fun i ↦ f (z i)) - ∫ x, f x ∂ν‖ₑ ∂(Measure.pi fun _ : ι ↦ ν)
      ≤ ∫⁻ z, ((∑ i, ‖f (z i)‖ₑ) / Fintype.card ι + ∫⁻ x, ‖f x‖ₑ ∂ν)
          ∂(Measure.pi fun _ : ι ↦ ν) := by
        refine lintegral_mono fun z ↦ (eNorm_sub_le).trans
          (add_le_add ?_ (eNorm_integral_le_lintegral_eNorm f))
        rw [finiteMean_eq_inv_smul_sum, eNorm_smul, eNorm_inv (by simp), Real.eNorm_natCast,
          ENNReal.div_eq_inv_mul]
        gcongr
        exact eNorm_sum_le _ _
    _ ≤ 2 * ∫⁻ x, ‖f x‖ₑ ∂ν := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, two_mul]
        gcongr
        exact lintegral_sum_comp_eval_div_card_le (ν := ν) fun x ↦ ‖f x‖ₑ

omit [Nonempty ι] in
/-- **The mean absolute deviation of a sample mean, variance bound.** Over a sample of size `r`
drawn independently from `ν`, the sample mean of a real `f` deviates from `∫ f dν` in mean by at
most `(r⁻¹ ∫ f² dν) ^ (1 / 2)`. The bound is an extended real number: it is infinite if `f` is not
square-integrable, or if `r = 0` and `f` does not vanish almost everywhere. -/
theorem lintegral_eNorm_finiteMean_pi_sub_integral_le_rpow {f : M → ℝ}
    (hf : AEStronglyMeasurable f ν) :
    ∫⁻ z, ‖finiteMean ℝ (fun i ↦ f (z i)) - ∫ x, f x ∂ν‖ₑ ∂(Measure.pi fun _ : ι ↦ ν) ≤
      ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
  by_cases h2 : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν = ∞
  · rw [h2, ENNReal.mul_top (by simp), ENNReal.top_rpow_of_pos (by norm_num)]
    exact le_top
  replace hf : MemLp f 2 ν := (memLp_iff_lintegral_rpow_eNorm_lt_top
    two_ne_zero ENNReal.ofNat_ne_top hf).2 (by simpa using lt_top_iff_ne_top.2 h2)
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- for an empty sample the bound is infinite unless `f` vanishes almost everywhere
    rcases eq_or_ne (∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν) 0 with h0 | h0
    · have hf0 : f =ᵐ[ν] 0 := by
        filter_upwards [(lintegral_eq_zero_iff' (hf.aestronglyMeasurable.eNorm.pow_const 2)).1 h0]
          with x hx using by simpa using hx
      simp [integral_congr_ae hf0]
    · simp [ENNReal.top_mul h0]
  have hm := hf.finiteMean_pi (ι := ι)
  have hsq : ∫⁻ z, ‖finiteMean ℝ (fun i ↦ f (z i)) - ∫ x, f x ∂ν‖ₑ ^ 2
      ∂(Measure.pi fun _ : ι ↦ ν) ≤ (Fintype.card ι : ℝ≥0∞)⁻¹ * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
    have h := hm.ofReal_variance_eq
    rw [evariance, integral_finiteMean_pi (hf.integrable one_le_two)] at h
    rw [← h, variance_finiteMean_pi hf, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by simp [Fintype.card_pos]), ENNReal.ofReal_natCast,
      hf.ofReal_variance_eq]
    gcongr
    exact (evariance_def' hf.aestronglyMeasurable).trans_le tsub_le_self
  have hd : AEStronglyMeasurable (fun z : ι → M ↦ finiteMean ℝ (fun i ↦ f (z i)) - ∫ x, f x ∂ν)
      (Measure.pi fun _ ↦ ν) := hm.aestronglyMeasurable.sub aestronglyMeasurable_const
  calc _ = eLpNorm (fun z : ι → M ↦ finiteMean ℝ (fun i ↦ f (z i)) - ∫ x, f x ∂ν) 1
          (Measure.pi fun _ ↦ ν) := (eLpNorm_one_eq_lintegral_eNorm hd).symm
    _ ≤ eLpNorm (fun z : ι → M ↦ finiteMean ℝ (fun i ↦ f (z i)) - ∫ x, f x ∂ν) 2
          (Measure.pi fun _ ↦ ν) := eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    _ ≤ _ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hd]
        simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
        gcongr

/-- **Unbiasedness of the sample variance.** For a square-integrable real `f` and a sample of
size `r ≥ 1` drawn independently from `ν`, the sum of the squared deviations of the `f (z i)` from
their sample mean has expectation `(r - 1) Var_ν(f)`. Hence for `r ≥ 2` the sample variance with
divisor `r - 1` is unbiased for `Var_ν(f)`; for `r = 1` both sides are `0`. -/
theorem integral_sum_sub_finiteMean_sq_pi {f : M → ℝ} (hf : MemLp f 2 ν) :
    ∫ z, ∑ i, (f (z i) - finiteMean ℝ (fun i ↦ f (z i))) ^ 2 ∂(Measure.pi fun _ : ι ↦ ν) =
      ((Fintype.card ι : ℝ) - 1) * variance f ν := by
  have hr : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hfm := hf.aestronglyMeasurable
  have hZ (i : ι) : MemLp (fun z : ι → M ↦ f (z i)) 2 (Measure.pi fun _ : ι ↦ ν) :=
    hf.comp_measurePreserving (measurePreserving_eval _ i)
  have hindep : Pairwise fun i j ↦ (fun z : ι → M ↦ f (z i)) ⟂ᵢ[Measure.pi fun _ : ι ↦ ν]
      fun z ↦ f (z j) := fun _ _ hij ↦ (iIndepFun_pi fun _ ↦ hfm.aemeasurable).indepFun hij
  have hsq (i : ι) :
      ∫ z, (f (z i) - ∫ x, f x ∂ν) ^ 2 ∂(Measure.pi fun _ : ι ↦ ν) = variance f ν := by
    rw [variance_eq_integral hfm.aemeasurable]
    exact integral_comp_eval (μ := fun _ : ι ↦ ν) (f := fun x ↦ (f x - ∫ x, f x ∂ν) ^ 2)
      (by fun_prop)
  refine (integral_sum_sub_finiteMean_sq hZ (fun _ ↦ integral_comp_eval hfm) hindep).trans ?_
  simp only [hsq, sum_const, card_univ, nsmul_eq_mul]
  field_simp

end Pi

section HasLaw

/-! ### Averages over samples of a common law -/

variable {α : Type*} [MeasurableSpace α] {q : Measure α} {P : Measure Ω}

/-- The mean of the average `(1/n) ∑_{i<n} g(X i)` of an integrand `g` over `n` samples `X i` of
law `q` is `(n⁻¹ n) ∫ g dq`: it is `∫ g dq` for `n ≠ 0` and `0` for `n = 0`. The samples need not
be independent. -/
theorem integral_inv_mul_sum_comp {X : ℕ → Ω → α} (hX : ∀ i, HasLaw (X i) q P)
    {g : α → ℝ} (hg : Integrable g q) (n : ℕ) :
    ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ range n, g (X i ω) ∂P = (n : ℝ)⁻¹ * n * ∫ x, g x ∂q := by
  have hi (i : ℕ) : ∫ ω, g (X i ω) ∂P = ∫ x, g x ∂q :=
    (hX i).integral_comp hg.aestronglyMeasurable
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hX i).integrable_fun_comp hg]
  simp_rw [hi, sum_const, card_range, nsmul_eq_mul, mul_assoc]

/-- If `∫ g dq ≥ 0`, the mean of the average `(1/n) ∑_{i<n} g(X i)` of `g` over `n` samples `X i`
of law `q` is at most `∫ g dq`, including for `n = 0`. -/
theorem integral_inv_mul_sum_comp_le {X : ℕ → Ω → α}
    (hX : ∀ i, HasLaw (X i) q P) {g : α → ℝ} (hg : Integrable g q) (hg0 : 0 ≤ ∫ x, g x ∂q)
    (n : ℕ) : ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ range n, g (X i ω) ∂P ≤ ∫ x, g x ∂q := by
  rw [integral_inv_mul_sum_comp hX hg n]
  exact mul_le_of_le_one_left hg0 inv_mul_le_one

end HasLaw

end TauCeti
