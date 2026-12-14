/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrix.Concentration.LaplaceTransform
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import TauCeti.Analysis.CStarAlgebra.OrderUnit
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Exponential.Order
import TauCeti.Analysis.Matrix.Exponential.Trace
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.HermitianDilation
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.MeasureTheory.Integral.Bochner.Matrix
import TauCeti.Probability.RandomMatrix.Integrability

/-!
# The matrix Bernstein inequality

Let `X₁, …, X_m` be independent random Hermitian `d × d` matrices with mean zero and eigenvalues
at most `b`, and let `σ²` bound `∑ₖ E Xₖ²` in the Loewner order. The matrix Bernstein inequality
of Tropp bounds the largest eigenvalue of the sum:

`P(λ_max(∑ₖ Xₖ) ≥ t) ≤ d exp (-t² / (2 (σ² + b t / 3)))` for `t > 0`.

Applied to `Xₖ` and `-Xₖ` when `‖Xₖ‖ ≤ L`, it bounds the Euclidean operator norm:

`P(‖∑ₖ Xₖ‖ ≥ t) ≤ 2 d exp (-t² / (2 (v + L t / 3)))` with `v = ‖∑ₖ E Xₖ²‖`.

For independent random `d₁ × d₂` matrices `Zₖ` with mean zero and `‖Zₖ‖ ≤ L`, the Hermitian
dilations `[[0, Zₖᴴ], [Zₖ, 0]]` are Hermitian of size `d₁ + d₂`, their squares are block diagonal
with the Gram matrices `Zₖᴴ Zₖ` and `Zₖ Zₖᴴ`, and the largest eigenvalue of the dilation of
`∑ₖ Zₖ` is `‖∑ₖ Zₖ‖`. The largest-eigenvalue bound therefore gives the rectangular inequality

`P(‖∑ₖ Zₖ‖ ≥ t) ≤ (d₁ + d₂) exp (-t² / (2 (v + L t / 3)))`
with `v = max ‖∑ₖ E Zₖ Zₖᴴ‖ ‖∑ₖ E Zₖᴴ Zₖ‖`.

The proof is the matrix Laplace transform method. The quadratic majorant of the exponential
(`Matrix.IsHermitian.exp_smul_le_one_add_smul_add_smul_sq`) is integrated to
`E exp (θ X) ≤ 1 + g(θ) E X² ≤ exp (g(θ) E X²)` with `g(θ) = θ² / (2 (1 - θ b / 3))`; the operator
monotonicity of the logarithm turns this into the bound `log E exp (θ X) ≤ g(θ) E X²` on the matrix
cumulant generating function; the master tail bound
(`ProbabilityTheory.iIndepFun.measureReal_exists_le_mem_spectrum_sum_le`) and the monotonicity of
the trace exponential give `P(λ_max ≥ t) ≤ d exp (g(θ) σ² - θ t)`; and `θ = t / (σ² + b t / 3)` is
the choice of Bernstein.

As in the master tail bound, `λ_max(Y) ≥ t` is written as the existence of an eigenvalue
`x ∈ spectrum ℝ Y` with `t ≤ x`.

## Main results

* `MeasureTheory.AEStronglyMeasurable.integral_exp_smul_le_one_add_smul`,
  `MeasureTheory.AEStronglyMeasurable.cfc_log_integral_exp_smul_le_smul`: the Bernstein bounds on
  the matrix moment and cumulant generating functions.
* `ProbabilityTheory.iIndepFun.measureReal_exists_le_mem_spectrum_sum_le_of_integral_eq_zero`:
  the tail bound for the largest eigenvalue in Laplace-transform form, for every admissible `θ`.
* `ProbabilityTheory.iIndepFun.measureReal_exists_le_mem_spectrum_sum_le_bernstein`: the matrix
  Bernstein inequality for the largest eigenvalue.
* `ProbabilityTheory.iIndepFun.measureReal_le_norm_sum_le_bernstein`: the Hermitian matrix
  Bernstein inequality for the operator norm.
* `MeasureTheory.Measure.matrix_bernstein`: the same for finitely many everywhere bounded
  measurable matrices, with entrywise expectations.
* `ProbabilityTheory.iIndepFun.measureReal_le_norm_sum_le_bernstein_rectangular`: the
  rectangular matrix Bernstein inequality.

## References

* J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Foundations of
  Computational Mathematics **12** (2012), 389–434, Theorem 1.4, Theorem 1.6, Lemma 6.7,
  Theorem 6.1 and §2.6 (Hermitian dilation).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory NormedSpace
open scoped ComplexOrder MatrixOrder ENNReal Matrix.Norms.L2Operator

variable {Ω ι n : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype n] [DecidableEq n]

namespace MeasureTheory.AEStronglyMeasurable

section RCLike

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {𝕜 : Type*} [RCLike 𝕜] {X : Ω → Matrix n n 𝕜}

/-- **The Bernstein moment generating function bound** (Tropp 2012, Lemma 6.7). For a random
Hermitian matrix `X` with mean zero, integrable square and eigenvalues at most `b` almost surely,
`E exp (θ X) ≤ 1 + (θ² / (2 (1 - θ b / 3))) E X²` for `0 ≤ θ` with `θ * b < 3`. -/
theorem integral_exp_smul_le_one_add_smul [IsProbabilityMeasure μ] (hXm : AEStronglyMeasurable X μ)
    (hX : ∀ᵐ ω ∂μ, (X ω).IsHermitian) (hX2 : Integrable (fun ω ↦ X ω * X ω) μ)
    (hmean : ∫ ω, X ω ∂μ = 0) {b θ : ℝ}
    (hXb : ∀ᵐ ω ∂μ, ∀ x ∈ spectrum ℝ (X ω), x ≤ b) (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    ∫ ω, NormedSpace.exp (θ • X ω) ∂μ ≤
      1 + (θ ^ 2 / (2 * (1 - θ * b / 3))) • ∫ ω, X ω * X ω ∂μ := by
  have hXθ : Integrable (fun ω ↦ θ • X ω) μ :=
    (integrable_of_integrable_mul_self hXm hX hX2).smul θ
  have hX2k : Integrable (fun ω ↦ (θ ^ 2 / (2 * (1 - θ * b / 3))) • (X ω * X ω)) μ :=
    hX2.smul (θ ^ 2 / (2 * (1 - θ * b / 3)))
  have h1 : Integrable (fun ω ↦ 1 + θ • X ω) μ := (integrable_const _).add hXθ
  have hmaj : Integrable
      (fun ω ↦ 1 + θ • X ω + (θ ^ 2 / (2 * (1 - θ * b / 3))) • (X ω * X ω)) μ := h1.add hX2k
  refine (integral_mono_ae (integrable_exp_smul_of_spectrum_le hXm hX hXb hθ) hmaj
    ?_).trans_eq ?_
  · filter_upwards [hX, hXb] with ω hω hωb
    exact hω.exp_smul_le_one_add_smul_add_smul_sq hωb hb hθ hθb
  · rw [integral_add h1 hX2k, integral_add (integrable_const _) hXθ, integral_smul,
      integral_smul, hmean, integral_const]
    simp

end RCLike

variable {X : Ω → Matrix n n ℂ}

/-- **The Bernstein cumulant bound** (Tropp 2012, Lemma 6.7). For a random Hermitian matrix `X`
with mean zero, integrable square and eigenvalues at most `b` almost surely, the matrix cumulant
generating function satisfies `log E exp (θ X) ≤ (θ² / (2 (1 - θ b / 3))) E X²` for `0 ≤ θ` with
`θ * b < 3`. -/
theorem cfc_log_integral_exp_smul_le_smul [IsProbabilityMeasure μ] (hXm : AEStronglyMeasurable X μ)
    (hX : ∀ᵐ ω ∂μ, (X ω).IsHermitian) (hX2 : Integrable (fun ω ↦ X ω * X ω) μ)
    (hmean : ∫ ω, X ω ∂μ = 0) {b θ : ℝ}
    (hXb : ∀ᵐ ω ∂μ, ∀ x ∈ spectrum ℝ (X ω), x ≤ b) (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    cfc Real.log (∫ ω, NormedSpace.exp (θ • X ω) ∂μ) ≤
      (θ ^ 2 / (2 * (1 - θ * b / 3))) • ∫ ω, X ω * X ω ∂μ := by
  have hXθ : Integrable (fun ω ↦ θ • X ω) μ :=
    (integrable_of_integrable_mul_self hXm hX hX2).smul θ
  have hk : 0 ≤ θ ^ 2 / (2 * (1 - θ * b / 3)) := by
    have : 0 < 1 - θ * b / 3 := by linarith
    positivity
  have hB : ((θ ^ 2 / (2 * (1 - θ * b / 3))) • ∫ ω, X ω * X ω ∂μ).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.2
      (IsSelfAdjoint.of_nonneg (smul_nonneg hk (integral_mul_self_nonneg hX)))
  -- `E exp (θ X) ≥ 1 + θ E X = 1`, so the logarithm is monotone at `E exp (θ X)`.
  have hone : (1 : Matrix n n ℂ) ≤ ∫ ω, NormedSpace.exp (θ • X ω) ∂μ := by
    have h1 : Integrable (fun ω ↦ 1 + θ • X ω) μ := (integrable_const _).add hXθ
    have hle := integral_mono_ae h1
      (integrable_exp_smul_of_spectrum_le hXm hX hXb hθ)
      (hX.mono fun ω hω ↦ (Matrix.IsHermitian.smul hω (IsSelfAdjoint.all θ)).one_add_le_exp)
    rwa [integral_add (integrable_const _) hXθ, integral_smul, hmean, integral_const,
      smul_zero, add_zero, probReal_univ, one_smul] at hle
  have hpos : IsStrictlyPositive (1 : Matrix n n ℂ) := isStrictlyPositive_one
  calc cfc Real.log (∫ ω, NormedSpace.exp (θ • X ω) ∂μ)
      ≤ cfc Real.log (NormedSpace.exp
          ((θ ^ 2 / (2 * (1 - θ * b / 3))) • ∫ ω, X ω * X ω ∂μ)) :=
        CFC.log_le_log ((integral_exp_smul_le_one_add_smul hXm hX hX2 hmean hXb hb hθ hθb).trans
          hB.one_add_le_exp) (hpos.of_le hone)
    _ = _ := hB.cfc_log_exp

end MeasureTheory.AEStronglyMeasurable

namespace ProbabilityTheory.iIndepFun

variable [IsProbabilityMeasure μ] {X : ι → Ω → Matrix n n ℂ}

/-- **The matrix Bernstein bound in Laplace-transform form** (Tropp 2012, proof of Theorem 6.1).
Let `Xᵢ` be independent random Hermitian `d × d` matrices with mean zero, integrable squares and
eigenvalues at most `b`, and let `∑ᵢ E Xᵢ² ≤ σ2` in the Loewner order. Then for `0 < θ` with
`θ * b < 3` and every `t`, the probability that `∑ᵢ Xᵢ` has an eigenvalue at least `t` is at most
`d exp ((θ² / (2 (1 - θ b / 3))) σ2 - θ t)`. -/
theorem measureReal_exists_le_mem_spectrum_sum_le_of_integral_eq_zero (hind : iIndepFun X μ)
    (hXm : ∀ i, AEMeasurable (X i) μ) (hX : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hX2 : ∀ i, Integrable (fun ω ↦ X i ω * X i ω) μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {b θ σ2 : ℝ} (hXb : ∀ i, ∀ᵐ ω ∂μ, ∀ x ∈ spectrum ℝ (X i ω), x ≤ b) (hb : 0 ≤ b)
    (hθ : 0 < θ) (hθb : θ * b < 3) (s : Finset ι)
    (hσ : ∑ i ∈ s, ∫ ω, X i ω * X i ω ∂μ ≤ σ2 • (1 : Matrix n n ℂ)) (t : ℝ) :
    μ.real {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, X i ω), t ≤ x} ≤
      Fintype.card n * Real.exp (θ ^ 2 / (2 * (1 - θ * b / 3)) * σ2 - θ * t) := by
  have hk : 0 ≤ θ ^ 2 / (2 * (1 - θ * b / 3)) := by
    have : 0 < 1 - θ * b / 3 := by linarith
    positivity
  have hXs (i : ι) : AEStronglyMeasurable (X i) μ := (hXm i).aestronglyMeasurable
  have hle : ∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp (θ • X i ω) ∂μ) ≤
      algebraMap ℝ (Matrix n n ℂ) (θ ^ 2 / (2 * (1 - θ * b / 3)) * σ2) := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul]
    refine (Finset.sum_le_sum fun i _ ↦ (hXs i).cfc_log_integral_exp_smul_le_smul
      (hX i) (hX2 i) (hmean i) (hXb i) hb hθ.le hθb).trans ?_
    rw [← Finset.smul_sum]
    exact smul_le_smul_of_nonneg_left hσ hk
  have hsa : (∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp (θ • X i ω) ∂μ)).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.2
      (isSelfAdjoint_sum s fun i _ ↦ cfc_predicate Real.log _)
  have htr (c : ℝ) : RCLike.re (NormedSpace.exp (algebraMap ℝ (Matrix n n ℂ) c)).trace =
      Fintype.card n * Real.exp c := by
    rw [← algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one, Matrix.trace_smul,
      Matrix.trace_one, RCLike.smul_re, ← Real.exp_eq_exp_ℝ]
    simp [mul_comm]
  have hexp : Fintype.card n * Real.exp (θ ^ 2 / (2 * (1 - θ * b / 3)) * σ2 - θ * t) =
      Real.exp (-θ * t) * (Fintype.card n * Real.exp (θ ^ 2 / (2 * (1 - θ * b / 3)) * σ2)) := by
    rw [sub_eq_add_neg, Real.exp_add, neg_mul]
    ring
  rw [hexp, ← htr]
  exact (hind.measureReal_exists_le_mem_spectrum_sum_le hXm hX hθ (fun i ↦
    (hXs i).integrable_exp_smul_of_spectrum_le (hX i) (hXb i) hθ.le)
    s t).trans
    (mul_le_mul_of_nonneg_left (hsa.re_trace_exp_le_of_le hle) (Real.exp_pos _).le)

/-- **The matrix Bernstein inequality for the largest eigenvalue** (Tropp 2012, Theorem 6.1). Let
`Xᵢ` be independent random Hermitian `d × d` matrices with mean zero, integrable squares and
eigenvalues at most `b`, and let `∑ᵢ E Xᵢ² ≤ σ2` in the Loewner order. Then for `t > 0` the
probability that `∑ᵢ Xᵢ` has an eigenvalue at least `t` is at most
`d exp (-t² / (2 (σ2 + b t / 3)))`. -/
theorem measureReal_exists_le_mem_spectrum_sum_le_bernstein (hind : iIndepFun X μ)
    (hXm : ∀ i, AEMeasurable (X i) μ) (hX : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hX2 : ∀ i, Integrable (fun ω ↦ X i ω * X i ω) μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {b σ2 : ℝ} (hXb : ∀ i, ∀ᵐ ω ∂μ, ∀ x ∈ spectrum ℝ (X i ω), x ≤ b) (hb : 0 ≤ b)
    (s : Finset ι) (hσ0 : 0 ≤ σ2)
    (hσ : ∑ i ∈ s, ∫ ω, X i ω * X i ω ∂μ ≤ σ2 • (1 : Matrix n n ℂ)) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, X i ω), t ≤ x} ≤
      Fintype.card n * Real.exp (-t ^ 2 / (2 * (σ2 + b * t / 3))) := by
  -- For a variance proxy `v > 0`, optimise the Chernoff bound at `θ = t / (v + b t / 3)`.
  have key {v : ℝ} (hv : 0 < v) (hσv : σ2 ≤ v) :
      μ.real {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, X i ω), t ≤ x} ≤
        Fintype.card n * Real.exp (-t ^ 2 / (2 * (v + b * t / 3))) := by
    have hD : 0 < v + b * t / 3 := by positivity
    have hθb : t / (v + b * t / 3) * b < 3 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
      nlinarith
    have h3 : 1 - t / (v + b * t / 3) * b / 3 = v / (v + b * t / 3) := by
      field_simp
      ring
    have hσv' : ∑ i ∈ s, ∫ ω, X i ω * X i ω ∂μ ≤ v • (1 : Matrix n n ℂ) :=
      hσ.trans (smul_le_smul_of_nonneg_right hσv zero_le_one)
    refine (hind.measureReal_exists_le_mem_spectrum_sum_le_of_integral_eq_zero hXm hX hX2 hmean
      hXb hb (div_pos ht hD) hθb s hσv' t).trans_eq ?_
    rw [h3]
    congr 2
    field_simp
    ring
  have hbt : 0 ≤ b * t / 3 := by positivity
  rcases (add_nonneg hσ0 hbt).eq_or_lt with h0 | hpos
  · -- Degenerate denominator: the right-hand side is `card n`.
    rw [← h0, mul_zero, div_zero, Real.exp_zero, mul_one]
    refine (key zero_lt_one (by linarith)).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.exp_le_one_iff.2 ?_))
    have : 0 < 2 * (1 + b * t / 3) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg t)) this.le
  · -- Let the variance proxy decrease to `σ2`.
    have hcont : ContinuousAt (fun ε : ℝ ↦
        Fintype.card n * Real.exp (-t ^ 2 / (2 * (σ2 + ε + b * t / 3)))) 0 := by
      have hne : 2 * (σ2 + 0 + b * t / 3) ≠ 0 := by rw [add_zero]; positivity
      fun_prop (disch := exact hne)
    have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [add_zero] at hlim
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε ↦
      key (add_pos_of_nonneg_of_pos hσ0 hε) (le_add_of_nonneg_right (le_of_lt hε)))

/-- **The Hermitian matrix Bernstein inequality** (Tropp 2012, Theorem 1.4 applied to `±Xᵢ`). Let
`Xᵢ` be independent random Hermitian `d × d` matrices with mean zero and `‖Xᵢ‖ ≤ L` almost surely,
and let `v = ‖∑ᵢ E Xᵢ²‖`. Then for `t > 0` the Euclidean operator norm of `∑ᵢ Xᵢ` is at least `t`
with probability at most `2 d exp (-t² / (2 (v + L t / 3)))`. -/
theorem measureReal_le_norm_sum_le_bernstein (hind : iIndepFun X μ)
    (hXm : ∀ i, AEMeasurable (X i) μ) (hX : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) {L : ℝ} (hXL : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L)
    (s : Finset ι) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      2 * Fintype.card n * Real.exp (-t ^ 2 /
        (2 * (‖∑ i ∈ s, ∫ ω, X i ω * X i ω ∂μ‖ + L * t / 3))) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, -⟩
  · simp only [Finset.sum_empty, norm_zero, ht.not_ge, Set.ofPred_false, measureReal_empty]
    positivity
  have hL : 0 ≤ L := by
    obtain ⟨ω, hω⟩ := (hXL i₀).exists
    exact (norm_nonneg _).trans hω
  have hX2 (i : ι) : Integrable (fun ω ↦ X i ω * X i ω) μ :=
    (Integrable.of_bound (hXm i).aestronglyMeasurable L (hXL i)).bdd_mul
      (hXm i).aestronglyMeasurable (hXL i)
  -- Every eigenvalue is at most the operator norm, hence at most `L`.
  have hspec {Y : Ω → Matrix n n ℂ} (hY : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ L) :
      ∀ᵐ ω ∂μ, ∀ x ∈ spectrum ℝ (Y ω), x ≤ L :=
    hY.mono fun ω hω x hx ↦ (le_abs_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans hω)
  have hXb (i : ι) : ∀ᵐ ω ∂μ, ∀ x ∈ spectrum ℝ (X i ω), x ≤ L := hspec (hXL i)
  -- The second moment is at most its norm times the identity.
  have hV : IsSelfAdjoint (∑ i ∈ s, ∫ ω, X i ω * X i ω ∂μ) :=
    isSelfAdjoint_sum s fun i _ ↦ IsSelfAdjoint.of_nonneg
      (MeasureTheory.integral_mul_self_nonneg (hX i))
  have hσ : ∑ i ∈ s, ∫ ω, X i ω * X i ω ∂μ ≤
      ‖∑ i ∈ s, ∫ ω, X i ω * X i ω ∂μ‖ • (1 : Matrix n n ℂ) := hV.le_norm_smul_one
  -- The same hypotheses hold for `-Xᵢ`.
  have hneg : iIndepFun (fun i ω ↦ -X i ω) μ := hind.comp (fun _ A ↦ -A) fun _ ↦ measurable_neg
  have hσ' : ∑ i ∈ s, ∫ ω, -X i ω * -X i ω ∂μ ≤
      ‖∑ i ∈ s, ∫ ω, X i ω * X i ω ∂μ‖ • (1 : Matrix n n ℂ) := by simpa only [neg_mul_neg]
  have h₁ := hind.measureReal_exists_le_mem_spectrum_sum_le_bernstein hXm hX hX2 hmean hXb hL s
    (norm_nonneg _) hσ ht
  have h₂ := hneg.measureReal_exists_le_mem_spectrum_sum_le_bernstein (fun i ↦ (hXm i).neg)
    (fun i ↦ (hX i).mono fun ω hω ↦ hω.neg) (fun i ↦ by simpa only [neg_mul_neg] using hX2 i)
    (fun i ↦ by rw [integral_neg, hmean i, neg_zero])
    (fun i ↦ hspec ((hXL i).mono fun ω hω ↦ by rwa [norm_neg]))
    hL s (norm_nonneg _) hσ' ht
  have hsub : {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤ᵐ[μ]
      {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, X i ω), t ≤ x} ∪
        {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, -X i ω), t ≤ x} := by
    filter_upwards [(Filter.eventually_all_finset s).2 fun i _ ↦ hX i] with ω hω hmem
    have hH : (∑ i ∈ s, X i ω).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.2
        (isSelfAdjoint_sum s fun i hi ↦ (hω i hi).isSelfAdjoint)
    have h := hH.exists_le_mem_spectrum_or_of_le_norm ht hmem
    rw [← Finset.sum_neg_distrib] at h
    exact h
  calc μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖}
      ≤ μ.real ({ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, X i ω), t ≤ x} ∪
          {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, -X i ω), t ≤ x}) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ _ := (measureReal_union_le _ _).trans (by linarith)

omit [IsProbabilityMeasure μ] in
open scoped Matrix in
/-- The Gram product `Mᴴ M` of an almost surely bounded random rectangular matrix is integrable. -/
private theorem integrable_conjTranspose_mul_self [IsFiniteMeasure μ] {k l : Type*} [Fintype k]
    [Fintype l] [DecidableEq l] {M : Ω → Matrix k l ℂ} (hM : AEMeasurable M μ) {L : ℝ}
    (hML : ∀ᵐ ω ∂μ, ‖M ω‖ ≤ L) : Integrable (fun ω ↦ (M ω)ᴴ * M ω) μ :=
  Integrable.of_bound (C := L * L)
    ((continuous_id.matrix_conjTranspose.matrix_mul continuous_id).comp_aestronglyMeasurable
      hM.aestronglyMeasurable)
    (hML.mono fun ω hω ↦ by
      rw [Matrix.l2_opNorm_conjTranspose_mul_self]
      exact mul_self_le_mul_self (norm_nonneg _) hω)

omit [IsProbabilityMeasure μ] in
open scoped Matrix in
/-- The second moments of the Hermitian dilations `[[0, Zᵢᴴ], [Zᵢ, 0]]` of bounded random
rectangular matrices are block diagonal with the Gram moments `E Zᵢᴴ Zᵢ` and `E Zᵢ Zᵢᴴ`, so their
sum is at most `max ‖∑ᵢ E Zᵢ Zᵢᴴ‖ ‖∑ᵢ E Zᵢᴴ Zᵢ‖` times the identity. -/
private theorem sum_integral_fromBlocks_zero_conjTranspose_mul_self_le [IsFiniteMeasure μ]
    {m : Type*} [Fintype m] [DecidableEq m] {Z : ι → Ω → Matrix m n ℂ}
    (hZm : ∀ i, AEMeasurable (Z i) μ) {L : ℝ} (hZL : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ L) (s : Finset ι) :
    ∑ i ∈ s, ∫ ω, Matrix.fromBlocks 0 (Z i ω)ᴴ (Z i ω) 0 *
        Matrix.fromBlocks 0 (Z i ω)ᴴ (Z i ω) 0 ∂μ ≤
      max ‖∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ‖ ‖∑ i ∈ s, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ‖ •
        (1 : Matrix (n ⊕ m) (n ⊕ m) ℂ) := by
  have hZ₁ (i : ι) : Integrable (fun ω ↦ (Z i ω)ᴴ * Z i ω) μ :=
    integrable_conjTranspose_mul_self (hZm i) (hZL i)
  -- `Z Zᴴ` is the Gram product of `Zᴴ`, which has the same norm.
  have hZ₂ (i : ι) : Integrable (fun ω ↦ Z i ω * (Z i ω)ᴴ) μ := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      integrable_conjTranspose_mul_self (M := fun ω ↦ (Z i ω)ᴴ)
        (continuous_id.matrix_conjTranspose.measurable.comp_aemeasurable (hZm i))
        ((hZL i).mono fun ω hω ↦ by simpa only [Matrix.l2_opNorm_conjTranspose] using hω)
  have hV : ∑ i ∈ s, ∫ ω, Matrix.fromBlocks 0 (Z i ω)ᴴ (Z i ω) 0 *
      Matrix.fromBlocks 0 (Z i ω)ᴴ (Z i ω) 0 ∂μ = Matrix.fromBlocks
        (∑ i ∈ s, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ) 0 0 (∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ) := by
    have hB (i : ι) : ∫ ω, Matrix.fromBlocks ((Z i ω)ᴴ * Z i ω) 0 0 (Z i ω * (Z i ω)ᴴ) ∂μ =
        Matrix.fromBlocks (∫ ω, (Z i ω)ᴴ * Z i ω ∂μ) 0 0 (∫ ω, Z i ω * (Z i ω)ᴴ ∂μ) := by
      simpa only [Pi.zero_apply, integral_zero] using integral_fromBlocks (hZ₁ i)
        (integrable_zero Ω (Matrix n m ℂ) μ) (integrable_zero Ω (Matrix m n ℂ) μ) (hZ₂ i)
    simp only [Matrix.fromBlocks_zero_conjTranspose_mul_self, hB]
    ext (k | k) (l | l) <;> simp [Matrix.sum_apply]
  -- Both Gram moments are Hermitian, hence at most their norms times the identity.
  have hH := isSelfAdjoint_sum s fun i _ ↦ IsSelfAdjoint.of_nonneg
    (integral_mul_self_nonneg (μ := μ) (ae_of_all _ fun ω ↦
      Matrix.isHermitian_fromBlocks_zero_conjTranspose (Z i ω)))
  rw [hV, ← Matrix.isHermitian_iff_isSelfAdjoint, Matrix.isHermitian_fromBlocks_iff] at hH
  obtain ⟨h₁₁, -, -, h₂₂⟩ := hH
  rw [hV, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, smul_zero,
    Matrix.fromBlocks_le_fromBlocks_iff]
  exact ⟨h₁₁.isSelfAdjoint.le_norm_smul_one.trans
      (smul_le_smul_of_nonneg_right (le_max_right _ _) zero_le_one),
    h₂₂.isSelfAdjoint.le_norm_smul_one.trans
      (smul_le_smul_of_nonneg_right (le_max_left _ _) zero_le_one)⟩

omit [IsProbabilityMeasure μ] in
open scoped Matrix in
/-- **The rectangular matrix Bernstein inequality** (Tropp 2012, Theorem 1.6). Let `Zᵢ` be
independent random complex `d₁ × d₂` matrices with mean zero and `‖Zᵢ‖ ≤ L` almost surely, and let
`v = max ‖∑ᵢ E Zᵢ Zᵢᴴ‖ ‖∑ᵢ E Zᵢᴴ Zᵢ‖`. Then for `t > 0` the Euclidean operator norm of `∑ᵢ Zᵢ` is
at least `t` with probability at most `(d₁ + d₂) exp (-t² / (2 (v + L t / 3)))`. -/
theorem measureReal_le_norm_sum_le_bernstein_rectangular {m : Type*} [Fintype m] [DecidableEq m]
    {Z : ι → Ω → Matrix m n ℂ} (hind : iIndepFun Z μ) (hZm : ∀ i, AEMeasurable (Z i) μ)
    (hmean : ∀ i, ∫ ω, Z i ω ∂μ = 0) {L : ℝ} (hZL : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ L)
    (s : Finset ι) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      (Fintype.card m + Fintype.card n) * Real.exp (-t ^ 2 /
        (2 * (max ‖∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ‖ ‖∑ i ∈ s, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ‖ +
          L * t / 3))) := by
  have := hind.isProbabilityMeasure
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, -⟩
  · simp only [Finset.sum_empty, norm_zero, ht.not_ge, Set.ofPred_false, measureReal_empty]
    positivity
  have hL : 0 ≤ L := by
    obtain ⟨ω, hω⟩ := (hZL i₀).exists
    exact (norm_nonneg _).trans hω
  -- The Hermitian dilations `Xᵢ = [[0, Zᵢᴴ], [Zᵢ, 0]]` satisfy the hypotheses of the
  -- largest-eigenvalue inequality, with the same bound `L` and the variance proxy `v`.
  let X : ι → Ω → Matrix (n ⊕ m) (n ⊕ m) ℂ := fun i ω ↦ Matrix.fromBlocks 0 (Z i ω)ᴴ (Z i ω) 0
  have hXD (i : ι) : X i = Matrix.hermitianDilationCLM ∘ Z i := by
    ext1 ω
    simp only [X, Function.comp_apply, Matrix.hermitianDilationCLM_apply]
  have hXm (i : ι) : AEMeasurable (X i) μ := by
    rw [hXD]
    exact Matrix.hermitianDilationCLM.continuous.measurable.comp_aemeasurable (hZm i)
  have hXL (i : ι) : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L := (hZL i).mono fun ω hω ↦ by
    rwa [Matrix.l2_opNorm_fromBlocks_zero_conjTranspose]
  have hmeanX (i : ι) : ∫ ω, X i ω ∂μ = 0 := by
    rw [hXD, Function.comp_def, ContinuousLinearMap.integral_comp_comm _
      (Integrable.of_bound (hZm i).aestronglyMeasurable L (hZL i)), hmean i, map_zero]
  have hindX : iIndepFun X μ := by
    rw [show X = fun i ↦ Matrix.hermitianDilationCLM ∘ Z i from funext hXD]
    exact hind.comp _ fun _ ↦ Matrix.hermitianDilationCLM.continuous.measurable
  have h := hindX.measureReal_exists_le_mem_spectrum_sum_le_bernstein hXm
    (fun i ↦ ae_of_all _ fun ω ↦ Matrix.isHermitian_fromBlocks_zero_conjTranspose _)
    (fun i ↦ (Integrable.of_bound (hXm i).aestronglyMeasurable L (hXL i)).bdd_mul
      (hXm i).aestronglyMeasurable (hXL i)) hmeanX
    (fun i ↦ (hXL i).mono fun ω hω x hx ↦
      (le_abs_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans hω)) hL s
    ((norm_nonneg _).trans (le_max_left _ _))
    (sum_integral_fromBlocks_zero_conjTranspose_mul_self_le hZm hZL s) ht
  rw [Fintype.card_sum, Nat.cast_add, add_comm] at h
  -- The largest eigenvalue of the dilation of `∑ᵢ Zᵢ` is `‖∑ᵢ Zᵢ‖`.
  refine le_trans (measureReal_mono fun ω hω ↦ ?_) h
  have hsum : ∑ i ∈ s, X i ω = Matrix.fromBlocks 0 (∑ i ∈ s, Z i ω)ᴴ (∑ i ∈ s, Z i ω) 0 := by
    simp only [X, ← Matrix.hermitianDilationCLM_apply, map_sum]
  rw [Set.mem_ofPred_eq, hsum]
  exact Matrix.exists_le_mem_spectrum_fromBlocks_zero_conjTranspose_of_le_norm _ ht hω

end ProbabilityTheory.iIndepFun

namespace MeasureTheory.Measure

/-- **The Hermitian matrix Bernstein inequality** (Tropp 2012, Theorem 1.4 applied to `±Xₖ`), with
entrywise expectations. For independent measurable random Hermitian `d × d` matrices `Xₖ` with
entrywise mean zero and `‖Xₖ‖ ≤ L` everywhere, and `v = ‖∑ₖ E Xₖ²‖`, the Euclidean operator norm of
`∑ₖ Xₖ` is at least `t > 0` with probability at most `2 d exp (-(t² / 2) / (v + L t / 3))`. -/
theorem matrix_bernstein {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d m : ℕ} (X : Fin m → Ω → Matrix (Fin d) (Fin d) ℂ) (hmeas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hmean : ∀ k i j, ∫ ω, X k ω i j ∂P = 0) (L : ℝ) (hbound : ∀ k ω, ‖X k ω‖ ≤ L)
    (t : ℝ) (ht : 0 < t) :
    P.real {ω | t ≤ ‖∑ k, X k ω‖} ≤
      2 * d * Real.exp (-(t ^ 2 / 2) /
        (‖Matrix.of fun i j ↦ ∑ k, ∫ ω, (X k ω * X k ω) i j ∂P‖ + L * t / 3)) := by
  have hXi (k : Fin m) : Integrable (X k) P :=
    (integrable_const L).mono' (hmeas k).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ hbound k ω)
  have hX2 (k : Fin m) : Integrable (fun ω ↦ X k ω * X k ω) P :=
    (hXi k).bdd_mul (hmeas k).aestronglyMeasurable (ae_of_all _ (hbound k))
  have hmean' (k : Fin m) : ∫ ω, X k ω ∂P = 0 := by
    ext i j
    rw [integral_matrix_apply (hXi k), hmean k i j, Matrix.zero_apply]
  have hV : (Matrix.of fun i j ↦ ∑ k, ∫ ω, (X k ω * X k ω) i j ∂P) =
      ∑ k, ∫ ω, X k ω * X k ω ∂P := by
    ext i j
    simp only [Matrix.of_apply, Matrix.sum_apply, integral_matrix_apply (hX2 _)]
  have h := hindep.measureReal_le_norm_sum_le_bernstein (fun k ↦ (hmeas k).aemeasurable)
    (fun k ↦ ae_of_all _ (hherm k)) hmean' (fun k ↦ ae_of_all _ (hbound k)) Finset.univ ht
  rw [hV, neg_div, div_div, ← neg_div]
  simpa using h

end MeasureTheory.Measure
