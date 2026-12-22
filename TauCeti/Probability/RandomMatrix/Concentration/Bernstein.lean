/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrix.Concentration.LaplaceTransform
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Exponential.Order
import TauCeti.Analysis.Matrix.Exponential.Trace
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.HermitianDilation
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.MeasureTheory.Integral.Bochner.Matrix
import TauCeti.Probability.Moments.Bernstein.Basic
import TauCeti.Probability.RandomMatrix.Integrability

/-!
# The matrix Bernstein inequality

Let `X₁, …, X_m` be independent random Hermitian `d × d` matrices with mean zero and eigenvalues
at most `b`, and let `σ²` bound `∑ₖ E Xₖ²` in the Loewner order. The matrix Bernstein inequality
of Tropp bounds the largest eigenvalue of the sum:

`P(λ_max(∑ₖ Xₖ) ≥ t) ≤ d exp (-t² / (2 (σ² + b t / 3)))` for `t ≥ 0`.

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
    (hXb : ∀ᵐ ω ∂μ, ∀ x ∈ spectrum ℝ (X ω), x ≤ b) (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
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
    exact hω.exp_smul_le_one_add_smul_add_smul_sq hωb hθ hθb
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
    (hXb : ∀ᵐ ω ∂μ, ∀ x ∈ spectrum ℝ (X ω), x ≤ b) (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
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
        CFC.log_le_log ((integral_exp_smul_le_one_add_smul hXm hX hX2 hmean hXb hθ hθb).trans
          hB.one_add_le_exp) (hpos.of_le hone)
    _ = _ := hB.cfc_log_exp

end MeasureTheory.AEStronglyMeasurable

namespace ProbabilityTheory.iIndepFun

variable {X : ι → Ω → Matrix n n ℂ}

/-- The Laplace-transform form of the matrix Bernstein bound for `0 < θ`, with hypotheses on
every term of the family. -/
private theorem measureReal_exists_le_mem_spectrum_sum_le_of_forall (hind : iIndepFun X μ)
    (hXm : ∀ i, AEMeasurable (X i) μ) (hX : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) (s : Finset ι)
    (hX2 : ∀ i ∈ s, Integrable (fun ω ↦ X i ω * X i ω) μ) (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    {b θ σ2 : ℝ} (hXb : ∀ i, ∀ᵐ ω ∂μ, ∀ x ∈ spectrum ℝ (X i ω), x ≤ b)
    (hθ : 0 < θ) (hθb : θ * b < 3)
    (hσ : ∑ i ∈ s, ∫ ω, X i ω * X i ω ∂μ ≤ σ2 • (1 : Matrix n n ℂ)) (t : ℝ) :
    μ.real {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, X i ω), t ≤ x} ≤
      Fintype.card n * Real.exp (θ ^ 2 / (2 * (1 - θ * b / 3)) * σ2 - θ * t) := by
  have := hind.isProbabilityMeasure
  have hk : 0 ≤ θ ^ 2 / (2 * (1 - θ * b / 3)) := by
    have : 0 < 1 - θ * b / 3 := by linarith
    positivity
  have hXs (i : ι) : AEStronglyMeasurable (X i) μ := (hXm i).aestronglyMeasurable
  have hle : ∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp (θ • X i ω) ∂μ) ≤
      algebraMap ℝ (Matrix n n ℂ) (θ ^ 2 / (2 * (1 - θ * b / 3)) * σ2) := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul]
    refine (Finset.sum_le_sum fun i hi ↦ (hXs i).cfc_log_integral_exp_smul_le_smul
      (hX i) (hX2 i hi) (hmean i hi) (hXb i) hθ.le hθb).trans ?_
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

/-- **The matrix Bernstein bound in Laplace-transform form** (Tropp 2012, proof of Theorem 6.1).
Let `Xᵢ` be independent random `d × d` matrices, and for `i ∈ s` let `Xᵢ` be Hermitian with mean
zero, integrable square and eigenvalues at most `b`, with `∑ᵢ E Xᵢ² ≤ σ2` over `s` in the Loewner
order. Then for `0 ≤ θ` with `θ * b < 3` and every `t`, the probability that `∑ᵢ Xᵢ` over `s` has
an eigenvalue at least `t` is at most `d exp ((θ² / (2 (1 - θ b / 3))) σ2 - θ t)`. -/
theorem measureReal_exists_le_mem_spectrum_sum_le_of_integral_eq_zero (hind : iIndepFun X μ)
    (s : Finset ι) (hXm : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hX : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hX2 : ∀ i ∈ s, Integrable (fun ω ↦ X i ω * X i ω) μ) (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    {b θ σ2 : ℝ} (hXb : ∀ i ∈ s, ∀ᵐ ω ∂μ, ∀ x ∈ spectrum ℝ (X i ω), x ≤ b)
    (hθ : 0 ≤ θ) (hθb : θ * b < 3)
    (hσ : ∑ i ∈ s, ∫ ω, X i ω * X i ω ∂μ ≤ σ2 • (1 : Matrix n n ℂ)) (t : ℝ) :
    μ.real {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, X i ω), t ≤ x} ≤
      Fintype.card n * Real.exp (θ ^ 2 / (2 * (1 - θ * b / 3)) * σ2 - θ * t) := by
  have := hind.isProbabilityMeasure
  rcases hθ.eq_or_lt with rfl | hθ
  · rcases isEmpty_or_nonempty n
    · simp [spectrum.of_subsingleton]
    simpa using measureReal_le_one.trans (Nat.one_le_cast.2 (Fintype.card_pos (α := n)))
  have hsum (ω : Ω) : ∑ i : s, X i ω = ∑ i ∈ s, X i ω := Finset.sum_coe_sort s fun i ↦ X i ω
  have h := (hind.precomp (g := ((↑) : s → ι)) Subtype.val_injective
    ).measureReal_exists_le_mem_spectrum_sum_le_of_forall (fun i ↦ hXm i i.property)
    (fun i ↦ hX i i.property) Finset.univ (fun i _ ↦ hX2 i i.property)
    (fun i _ ↦ hmean i i.property) (fun i ↦ hXb i i.property) hθ hθb (σ2 := σ2)
    (by rwa [Finset.sum_coe_sort s fun i ↦ ∫ ω, X i ω * X i ω ∂μ]) t
  simpa only [hsum] using h

/-- **The matrix Bernstein inequality for the largest eigenvalue** (Tropp 2012, Theorem 6.1). Let
`Xᵢ` be independent random `d × d` matrices, and for `i ∈ s` let `Xᵢ` be Hermitian with mean zero,
integrable square and eigenvalues at most `b`, with `∑ᵢ E Xᵢ² ≤ σ2` over `s` in the Loewner order.
Then for `0 ≤ t` the probability that `∑ᵢ Xᵢ` over `s` has an eigenvalue at least `t` is at most
`d exp (-t² / (2 (σ2 + b t / 3)))`. The bound `b` may have either sign: if `σ2 + b t / 3 ≤ 0` the
right-hand side is at least `d`. -/
theorem measureReal_exists_le_mem_spectrum_sum_le_bernstein (hind : iIndepFun X μ)
    (s : Finset ι) (hXm : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hX : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hX2 : ∀ i ∈ s, Integrable (fun ω ↦ X i ω * X i ω) μ) (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    {b σ2 : ℝ} (hXb : ∀ i ∈ s, ∀ᵐ ω ∂μ, ∀ x ∈ spectrum ℝ (X i ω), x ≤ b)
    (hσ : ∑ i ∈ s, ∫ ω, X i ω * X i ω ∂μ ≤ σ2 • (1 : Matrix n n ℂ)) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, X i ω), t ≤ x} ≤
      Fintype.card n * Real.exp (-t ^ 2 / (2 * (σ2 + b * t / 3))) := by
  have := hind.isProbabilityMeasure
  rcases isEmpty_or_nonempty n
  · simp [spectrum.of_subsingleton]
  -- The variance proxy is nonnegative: read off a diagonal entry of `σ2 • 1`.
  have hσ0 : 0 ≤ σ2 := by
    have h0 : (0 : Matrix n n ℂ) ≤ σ2 • 1 :=
      (Finset.sum_nonneg fun i hi ↦ MeasureTheory.integral_mul_self_nonneg (hX i hi)).trans hσ
    simpa using (Matrix.nonneg_iff_posSemidef.1 h0).diag_nonneg (i := Classical.arbitrary n)
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  rw [← div_le_iff₀' hcard]
  refine TauCeti.le_exp_neg_sq_div_of_forall_le_exp_mul_exp hσ0 ht fun θ hθ hθb ↦ ?_
  rw [div_le_iff₀' hcard, ← Real.exp_add]
  refine (hind.measureReal_exists_le_mem_spectrum_sum_le_of_integral_eq_zero s hXm hX hX2 hmean
    hXb hθ hθb hσ t).trans_eq ?_
  ring_nf

/-- **The Hermitian matrix Bernstein inequality** (Tropp 2012, Theorem 1.4 applied to `±Xᵢ`). Let
`Xᵢ` be independent random `d × d` matrices, for `i ∈ s` Hermitian with mean zero and `‖Xᵢ‖ ≤ L`
almost surely, and let `v = ‖∑ᵢ E Xᵢ²‖` over `s`. Then for `t > 0` the Euclidean operator norm of
`∑ᵢ Xᵢ` over `s` is at least `t` with probability at most `2 d exp (-t² / (2 (v + L t / 3)))`. -/
theorem measureReal_le_norm_sum_le_bernstein (hind : iIndepFun X μ)
    (s : Finset ι) (hXm : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hX : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) {L : ℝ}
    (hXL : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      2 * Fintype.card n * Real.exp (-t ^ 2 /
        (2 * (‖∑ i ∈ s, ∫ ω, X i ω * X i ω ∂μ‖ + L * t / 3))) := by
  have := hind.isProbabilityMeasure
  have hX2 (i : ι) (hi : i ∈ s) : Integrable (fun ω ↦ X i ω * X i ω) μ :=
    (Integrable.of_bound (hXm i hi).aestronglyMeasurable L (hXL i hi)).bdd_mul
      (hXm i hi).aestronglyMeasurable (hXL i hi)
  -- Every eigenvalue is at most the operator norm, hence at most `L`.
  have hspec {Y : Ω → Matrix n n ℂ} (hY : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ L) :
      ∀ᵐ ω ∂μ, ∀ x ∈ spectrum ℝ (Y ω), x ≤ L :=
    hY.mono fun ω hω x hx ↦ (le_abs_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans hω)
  have hXb (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, ∀ x ∈ spectrum ℝ (X i ω), x ≤ L := hspec (hXL i hi)
  -- The second moment is at most its norm times the identity.
  have hV : IsSelfAdjoint (∑ i ∈ s, ∫ ω, X i ω * X i ω ∂μ) :=
    isSelfAdjoint_sum s fun i hi ↦ IsSelfAdjoint.of_nonneg
      (MeasureTheory.integral_mul_self_nonneg (hX i hi))
  have hσ : ∑ i ∈ s, ∫ ω, X i ω * X i ω ∂μ ≤
      ‖∑ i ∈ s, ∫ ω, X i ω * X i ω ∂μ‖ • (1 : Matrix n n ℂ) := hV.le_norm_smul_one
  -- The same hypotheses hold for `-Xᵢ`.
  have hneg : iIndepFun (fun i ω ↦ -X i ω) μ := hind.comp (fun _ A ↦ -A) fun _ ↦ measurable_neg
  have hσ' : ∑ i ∈ s, ∫ ω, -X i ω * -X i ω ∂μ ≤
      ‖∑ i ∈ s, ∫ ω, X i ω * X i ω ∂μ‖ • (1 : Matrix n n ℂ) := by simpa only [neg_mul_neg]
  have h₁ := hind.measureReal_exists_le_mem_spectrum_sum_le_bernstein s hXm hX hX2 hmean hXb hσ
    ht.le
  have h₂ := hneg.measureReal_exists_le_mem_spectrum_sum_le_bernstein s
    (fun i hi ↦ (hXm i hi).neg) (fun i hi ↦ (hX i hi).mono fun ω hω ↦ hω.neg)
    (fun i hi ↦ by simpa only [neg_mul_neg] using hX2 i hi)
    (fun i hi ↦ by rw [integral_neg, hmean i hi, neg_zero])
    (fun i hi ↦ hspec ((hXL i hi).mono fun ω hω ↦ by rwa [norm_neg])) hσ' ht.le
  have hsub : {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤ᵐ[μ]
      {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, X i ω), t ≤ x} ∪
        {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, -X i ω), t ≤ x} := by
    filter_upwards [(Filter.eventually_all_finset s).2 hX] with ω hω hmem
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

open scoped Matrix in
/-- The second moments of the Hermitian dilations `[[0, Zᵢᴴ], [Zᵢ, 0]]` of bounded random
rectangular matrices are block diagonal with the Gram moments `E Zᵢᴴ Zᵢ` and `E Zᵢ Zᵢᴴ`, so their
sum is at most `max ‖∑ᵢ E Zᵢ Zᵢᴴ‖ ‖∑ᵢ E Zᵢᴴ Zᵢ‖` times the identity. -/
private theorem sum_integral_fromBlocks_zero_conjTranspose_mul_self_le [IsFiniteMeasure μ]
    {m : Type*} [Fintype m] [DecidableEq m] {Z : ι → Ω → Matrix m n ℂ} (s : Finset ι)
    (hZm : ∀ i ∈ s, AEMeasurable (Z i) μ) {L : ℝ} (hZL : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ L) :
    ∑ i ∈ s, ∫ ω, Matrix.fromBlocks 0 (Z i ω)ᴴ (Z i ω) 0 *
        Matrix.fromBlocks 0 (Z i ω)ᴴ (Z i ω) 0 ∂μ ≤
      max ‖∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ‖ ‖∑ i ∈ s, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ‖ •
        (1 : Matrix (n ⊕ m) (n ⊕ m) ℂ) := by
  have hZ₁ (i : ι) (hi : i ∈ s) : Integrable (fun ω ↦ (Z i ω)ᴴ * Z i ω) μ :=
    (MemLp.of_bound (hZm i hi).aestronglyMeasurable L (hZL i hi)).integrable_conjTranspose_mul_self
  -- `Z Zᴴ` is the Gram product of `Zᴴ`, which has the same norm.
  have hZ₂ (i : ι) (hi : i ∈ s) : Integrable (fun ω ↦ Z i ω * (Z i ω)ᴴ) μ := by
    have hZ : MemLp (fun ω ↦ (Z i ω)ᴴ) 2 μ :=
      .of_bound (continuous_id.matrix_conjTranspose.comp_aestronglyMeasurable
        (hZm i hi).aestronglyMeasurable) L
        ((hZL i hi).mono fun ω hω ↦ by simpa only [Matrix.l2_opNorm_conjTranspose] using hω)
    simpa only [Matrix.conjTranspose_conjTranspose] using hZ.integrable_conjTranspose_mul_self
  have hV : ∑ i ∈ s, ∫ ω, Matrix.fromBlocks 0 (Z i ω)ᴴ (Z i ω) 0 *
      Matrix.fromBlocks 0 (Z i ω)ᴴ (Z i ω) 0 ∂μ = Matrix.fromBlocks
        (∑ i ∈ s, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ) 0 0 (∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ) := by
    have hB (i : ι) (hi : i ∈ s) :
        ∫ ω, Matrix.fromBlocks ((Z i ω)ᴴ * Z i ω) 0 0 (Z i ω * (Z i ω)ᴴ) ∂μ =
        Matrix.fromBlocks (∫ ω, (Z i ω)ᴴ * Z i ω ∂μ) 0 0 (∫ ω, Z i ω * (Z i ω)ᴴ ∂μ) := by
      simpa only [Pi.zero_apply, integral_zero] using integral_fromBlocks (hZ₁ i hi)
        (integrable_zero Ω (Matrix n m ℂ) μ) (integrable_zero Ω (Matrix m n ℂ) μ) (hZ₂ i hi)
    simp only [Matrix.fromBlocks_zero_conjTranspose_mul_self]
    rw [Finset.sum_congr rfl hB]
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

open scoped Matrix in
/-- **The rectangular matrix Bernstein inequality** (Tropp 2012, Theorem 1.6). Let `Zᵢ` be
independent random complex `d₁ × d₂` matrices, for `i ∈ s` with mean zero and `‖Zᵢ‖ ≤ L` almost
surely, and let `v = max ‖∑ᵢ E Zᵢ Zᵢᴴ‖ ‖∑ᵢ E Zᵢᴴ Zᵢ‖` over `s`. Then for `t > 0` the Euclidean
operator norm of `∑ᵢ Zᵢ` over `s` is at least `t` with probability at most
`(d₁ + d₂) exp (-t² / (2 (v + L t / 3)))`. -/
theorem measureReal_le_norm_sum_le_bernstein_rectangular {m : Type*} [Fintype m] [DecidableEq m]
    {Z : ι → Ω → Matrix m n ℂ} (hind : iIndepFun Z μ) (s : Finset ι)
    (hZm : ∀ i ∈ s, AEMeasurable (Z i) μ) (hmean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0) {L : ℝ}
    (hZL : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ L) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      (Fintype.card m + Fintype.card n) * Real.exp (-t ^ 2 /
        (2 * (max ‖∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ‖ ‖∑ i ∈ s, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ‖ +
          L * t / 3))) := by
  have := hind.isProbabilityMeasure
  -- The Hermitian dilations `Xᵢ = [[0, Zᵢᴴ], [Zᵢ, 0]]` satisfy the hypotheses of the
  -- largest-eigenvalue inequality, with the same bound `L` and the variance proxy `v`.
  let X : ι → Ω → Matrix (n ⊕ m) (n ⊕ m) ℂ := fun i ω ↦ Matrix.fromBlocks 0 (Z i ω)ᴴ (Z i ω) 0
  have hXD (i : ι) : X i = Matrix.hermitianDilationCLM ∘ Z i := by
    ext1 ω
    simp only [X, Function.comp_apply, Matrix.hermitianDilationCLM_apply]
  have hXm (i : ι) (hi : i ∈ s) : AEMeasurable (X i) μ := by
    rw [hXD]
    exact Matrix.hermitianDilationCLM.continuous.measurable.comp_aemeasurable (hZm i hi)
  have hXL (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L := (hZL i hi).mono fun ω hω ↦ by
    rwa [Matrix.l2_opNorm_fromBlocks_zero_conjTranspose]
  have hmeanX (i : ι) (hi : i ∈ s) : ∫ ω, X i ω ∂μ = 0 := by
    rw [hXD, Function.comp_def, ContinuousLinearMap.integral_comp_comm _
      (Integrable.of_bound (hZm i hi).aestronglyMeasurable L (hZL i hi)), hmean i hi, map_zero]
  have hX : X = fun i ↦ Matrix.hermitianDilationCLM ∘ Z i := funext hXD
  have hindX : iIndepFun X μ := by
    rw [hX]
    exact hind.comp _ fun _ ↦ Matrix.hermitianDilationCLM.continuous.measurable
  have h := hindX.measureReal_exists_le_mem_spectrum_sum_le_bernstein s hXm
    (fun i _ ↦ ae_of_all _ fun ω ↦ Matrix.isHermitian_fromBlocks_zero_conjTranspose _)
    (fun i hi ↦ (Integrable.of_bound (hXm i hi).aestronglyMeasurable L (hXL i hi)).bdd_mul
      (hXm i hi).aestronglyMeasurable (hXL i hi)) hmeanX
    (fun i hi ↦ (hXL i hi).mono fun ω hω x hx ↦
      (le_abs_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans hω))
    (sum_integral_fromBlocks_zero_conjTranspose_mul_self_le s hZm hZL) ht.le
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
theorem matrix_bernstein {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d m : ℕ} (X : Fin m → Ω → Matrix (Fin d) (Fin d) ℂ) (hmeas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hmean : ∀ k i j, ∫ ω, X k ω i j ∂P = 0) (L : ℝ) (hbound : ∀ k ω, ‖X k ω‖ ≤ L)
    (t : ℝ) (ht : 0 < t) :
    P.real {ω | t ≤ ‖∑ k, X k ω‖} ≤
      2 * d * Real.exp (-(t ^ 2 / 2) /
        (‖Matrix.of fun i j ↦ ∑ k, ∫ ω, (X k ω * X k ω) i j ∂P‖ + L * t / 3)) := by
  have := hindep.isProbabilityMeasure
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
  have h := hindep.measureReal_le_norm_sum_le_bernstein Finset.univ
    (fun k _ ↦ (hmeas k).aemeasurable) (fun k _ ↦ ae_of_all _ (hherm k)) (fun k _ ↦ hmean' k)
    (fun k _ ↦ ae_of_all _ (hbound k)) ht
  rw [hV, neg_div, div_div, ← neg_div]
  simpa using h

end MeasureTheory.Measure
