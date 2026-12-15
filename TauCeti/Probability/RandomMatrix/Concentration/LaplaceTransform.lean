/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.LiebConcavity

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convex.Integral
import TauCeti.Analysis.Matrix.Exponential.Trace
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Trace.Rank

/-!
# The matrix Laplace transform method

For a random Hermitian matrix `Y`, the largest eigenvalue `λ_max(Y)` is controlled by the expected
trace exponential `E Tr exp (θ Y)`, the matrix analogue of the moment generating function. For a
sum `Y = ∑ₖ Xₖ` of independent random Hermitian matrices, Lieb's concavity theorem bounds that
expectation by the trace exponential of the sum of the matrix cumulant generating functions
`log E exp (θ Xₖ)`. Together these give Tropp's master tail bound

`P(λ_max(∑ₖ Xₖ) ≥ t) ≤ e^{-θ t} Tr exp (∑ₖ log E exp (θ Xₖ))` for every `θ > 0`,

which reduces matrix Bernstein and Chernoff inequalities to semidefinite bounds on each matrix
cumulant generating function.

Here `λ_max(Y) ≥ t` is written as the existence of an eigenvalue `x ∈ spectrum ℝ Y` with `t ≤ x`,
and `log` is the logarithm `cfc Real.log` of the continuous functional calculus.

## Main results

* `Matrix.IsHermitian.integrable_re_trace_exp_add`: `Tr exp (H + X)` is integrable whenever
  `exp X` is.
* `Matrix.IsHermitian.integral_re_trace_exp_add_le`: **Lieb's expectation bound**,
  `E Tr exp (H + X) ≤ Tr exp (H + log E exp X)` for a fixed Hermitian `H`.
* `ProbabilityTheory.iIndepFun.integral_re_trace_exp_add_sum_le`: **subadditivity of matrix
  cumulant generating functions**, `E Tr exp (H + ∑ₖ Xₖ) ≤ Tr exp (H + ∑ₖ log E exp Xₖ)` for
  independent `Xₖ`, with `ProbabilityTheory.iIndepFun.integrable_re_trace_exp_add_sum`.
* `TauCeti.Probability.measureReal_exists_le_mem_spectrum_le`: **the Laplace transform bound**
  `P(λ_max(Y) ≥ t) ≤ e^{-θ t} E Tr exp (θ Y)` for `θ > 0`.
* `TauCeti.Probability.measureReal_exists_mem_spectrum_le_card`: the trivial bound `d` on the
  probability that a random `d × d` matrix has an eigenvalue in a given set.
* `ProbabilityTheory.iIndepFun.measureReal_exists_le_mem_spectrum_sum_le`: **the master tail
  bound** for sums of independent random Hermitian matrices.

## Implementation notes

Lieb's theorem `Matrix.IsHermitian.concaveOn_re_trace_exp_add_cfc_log` is concavity on the
positive definite matrices, which have empty interior in the space of all complex matrices.
Precomposing with the Hermitian part `A ↦ (A + Aᴴ) / 2` gives a concave function on an open convex
set, where Jensen's inequality `ConcaveOn.le_map_integral_of_isOpen` applies. The independent
summands are integrated out one at a time with Tonelli's theorem, which needs no integrability.

## References

* J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Foundations of
  Computational Mathematics **12** (2012), 389–434, Proposition 3.1, Corollary 3.3, Lemma 3.4 and
  Theorem 3.6.
* R. Ahlswede and A. Winter, *Strong converse for identification via quantum channels*, IEEE
  Transactions on Information Theory **48** (2002), 569–579.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix.Norms.L2Operator

variable {Ω ι n : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype n] [DecidableEq n]

namespace Matrix

omit [Fintype n] [DecidableEq n] in
/-- A finite sum of almost surely Hermitian random matrices is almost surely Hermitian. -/
private theorem ae_isHermitian_sum {𝕜 : Type*} [RCLike 𝕜] {X : ι → Ω → Matrix n n 𝕜}
    (hX : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) (s : Finset ι) :
    ∀ᵐ ω ∂μ, (∑ i ∈ s, X i ω).IsHermitian :=
  ((Filter.eventually_all_finset s).2 fun i _ ↦ hX i).mono fun _ hω ↦
    isSelfAdjoint_sum s fun i hi ↦ (hω i hi).isSelfAdjoint

/-- The trace exponential `Tr exp (H + X)` of a Hermitian `H` plus a random Hermitian matrix `X`
is integrable whenever `exp X` is. -/
theorem IsHermitian.integrable_re_trace_exp_add {𝕜 : Type*} [RCLike 𝕜] {H : Matrix n n 𝕜}
    (hH : H.IsHermitian) {X : Ω → Matrix n n 𝕜} (hX : ∀ᵐ ω ∂μ, (X ω).IsHermitian)
    (hXm : AEMeasurable X μ) (hXi : Integrable (fun ω ↦ NormedSpace.exp (X ω)) μ) :
    Integrable (fun ω ↦ RCLike.re (NormedSpace.exp (H + X ω)).trace) μ := by
  obtain ⟨r, hr⟩ := (finite_real_spectrum (A := H)).bddAbove
  -- `Tr exp (H + X) ≤ e^r Tr exp X ≤ e^r card n ‖exp X‖`.
  refine Integrable.mono' ((hXi.norm.const_mul (Fintype.card n)).const_mul (Real.exp r))
    ((continuous_re_trace_exp_add H).measurable.comp_aemeasurable hXm).aestronglyMeasurable ?_
  filter_upwards [hX] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (hH.add hω).re_trace_exp_nonneg]
  refine (hH.re_trace_exp_add_le hω hr).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos r).le)
  calc RCLike.re (NormedSpace.exp (X ω)).trace ≤ ‖(NormedSpace.exp (X ω)).trace‖ :=
        RCLike.re_le_norm _
    _ ≤ (NormedSpace.exp (X ω)).rank * ‖NormedSpace.exp (X ω)‖ :=
        norm_trace_le_rank_mul_l2_opNorm _
    _ ≤ Fintype.card n * ‖NormedSpace.exp (X ω)‖ := by
        gcongr
        exact_mod_cast rank_le_card_width _

/-- **Lieb's expectation bound.** For a Hermitian matrix `H` and a random Hermitian matrix `X` with
integrable exponential, `E Tr exp (H + X) ≤ Tr exp (H + log E exp X)`. -/
theorem IsHermitian.integral_re_trace_exp_add_le [IsProbabilityMeasure μ] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {X : Ω → Matrix n n ℂ} (hX : ∀ᵐ ω ∂μ, (X ω).IsHermitian)
    (hXm : AEMeasurable X μ) (hXi : Integrable (fun ω ↦ NormedSpace.exp (X ω)) μ) :
    ∫ ω, RCLike.re (NormedSpace.exp (H + X ω)).trace ∂μ ≤
      RCLike.re (NormedSpace.exp (H + cfc Real.log (∫ ω, NormedSpace.exp (X ω) ∂μ))).trace := by
  -- Lieb's function `g`, precomposed with the Hermitian part `P`, is concave on the open set `U`.
  let P : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    (selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtypeL ∘L selfAdjointPartL ℝ (Matrix n n ℂ)
  have hPapply (A : Matrix n n ℂ) : P A = (selfAdjointPartL ℝ (Matrix n n ℂ) A : Matrix n n ℂ) :=
    Submodule.subtypeL_apply _ _
  have hP {A : Matrix n n ℂ} (hA : A.IsHermitian) : P A = A := by
    rw [hPapply, selfAdjointPartL_apply_coe, (isHermitian_iff_isSelfAdjoint.mp hA).star_eq,
      invOf_two_smul_add_invOf_two_smul]
  let U : Set (Matrix n n ℂ) := P ⁻¹' {A | A.PosDef}
  have hU : IsOpen U := by
    convert isOpen_setOfPred_posDef_selfAdjoint.preimage
      (selfAdjointPartL ℝ (Matrix n n ℂ)).continuous using 1
    ext A
    simp [U, hPapply]
  let g : Matrix n n ℂ → ℝ := fun A ↦ RCLike.re (NormedSpace.exp (H + cfc Real.log A)).trace
  have hg : ConcaveOn ℝ U (g ∘ P) :=
    hH.concaveOn_re_trace_exp_add_cfc_log.comp_linearMap P.toLinearMap
  -- Along `exp X`, which takes values in `U`, the function `g ∘ P` is `Tr exp (H + X)`.
  have hmem : ∀ᵐ ω ∂μ, NormedSpace.exp (X ω) ∈ U :=
    hX.mono fun ω hω ↦ by simpa [U, hP hω.exp] using hω.posDef_exp
  have hgX : ∀ᵐ ω ∂μ, (g ∘ P) (NormedSpace.exp (X ω)) =
      RCLike.re (NormedSpace.exp (H + X ω)).trace :=
    hX.mono fun ω hω ↦ by simp [g, hP hω.exp, hω.cfc_log_exp]
  have hint : P (∫ ω, NormedSpace.exp (X ω) ∂μ) = ∫ ω, NormedSpace.exp (X ω) ∂μ := by
    rw [← P.integral_comp_comm hXi]
    exact integral_congr_ae (hX.mono fun ω hω ↦ hP hω.exp)
  have hJ := hg.le_map_integral_of_isOpen (ConcaveOn.continuousOn hU hg) hU hmem hXi
    ((hH.integrable_re_trace_exp_add hX hXm hXi).congr (hgX.mono fun _ h ↦ h.symm))
  rwa [integral_congr_ae hgX, Function.comp_apply, hint] at hJ

end Matrix

namespace ProbabilityTheory.iIndepFun

variable [IsProbabilityMeasure μ] {X : ι → Ω → Matrix n n ℂ}

/-- The lower integral form of subadditivity of matrix cumulant generating functions, proved by
integrating out one independent summand at a time with Tonelli's theorem. -/
private theorem lintegral_ofReal_re_trace_exp_add_sum_le (hind : iIndepFun X μ)
    (hXm : ∀ i, AEMeasurable (X i) μ) (hX : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hXi : ∀ i, Integrable (fun ω ↦ NormedSpace.exp (X i ω)) μ) (s : Finset ι) :
    ∀ {H : Matrix n n ℂ}, H.IsHermitian →
      ∫⁻ ω, ENNReal.ofReal (RCLike.re (NormedSpace.exp (H + ∑ i ∈ s, X i ω)).trace) ∂μ ≤
        ENNReal.ofReal (RCLike.re (NormedSpace.exp
          (H + ∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp (X i ω) ∂μ))).trace) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro H _; simp
  | insert a s ha ih =>
    intro H hH
    set L : Matrix n n ℂ := cfc Real.log (∫ ω, NormedSpace.exp (X a ω) ∂μ)
    have hL : L.IsHermitian :=
      (cfc_predicate Real.log (∫ ω, NormedSpace.exp (X a ω) ∂μ)).isHermitian
    set S : Ω → Matrix n n ℂ := ∑ i ∈ s, X i
    have hSapp (ω : Ω) : S ω = ∑ i ∈ s, X i ω := Finset.sum_apply ω s X
    have hSm : AEMeasurable S μ := s.aemeasurable_sum fun i _ ↦ hXm i
    have hSH : ∀ᵐ ω ∂μ, (S ω).IsHermitian :=
      (Matrix.ae_isHermitian_sum hX s).mono fun ω h ↦ by rwa [hSapp]
    -- The joint law of `(S, X a)` is the product of the laws.
    have hprod : μ.map (fun ω ↦ (S ω, X a ω)) = (μ.map S).prod (μ.map (X a)) :=
      (indepFun_iff_map_prod_eq_prod_map_map hSm (hXm a)).1
        (hind.indepFun_finsetSum_of_notMem₀ hXm ha)
    let F : Matrix n n ℂ × Matrix n n ℂ → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (RCLike.re (NormedSpace.exp (H + (p.2 + p.1))).trace)
    have hFm : Measurable F := (ENNReal.continuous_ofReal.comp
      ((Matrix.continuous_re_trace_exp_add H).comp (continuous_snd.add continuous_fst))).measurable
    -- Integrating out `X a` at a fixed Hermitian value `y` of `S` is Lieb's expectation bound.
    have hinner {y : Matrix n n ℂ} (hy : y.IsHermitian) :
        ∫⁻ x, F (y, x) ∂μ.map (X a) ≤
          ENNReal.ofReal (RCLike.re (NormedSpace.exp ((H + L) + y)).trace) := by
      rw [lintegral_map' (f := fun x ↦ F (y, x)) (hFm.comp measurable_prodMk_left).aemeasurable
        (hXm a)]
      have hHy := hH.add hy
      simp only [F, ← add_assoc, add_right_comm H _ y]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hHy.integrable_re_trace_exp_add (hX a) (hXm a) (hXi a))
        ((hX a).mono fun ω hω ↦ (hHy.add hω).re_trace_exp_nonneg)]
      exact ENNReal.ofReal_le_ofReal (hHy.integral_re_trace_exp_add_le (hX a) (hXm a) (hXi a))
    calc ∫⁻ ω, ENNReal.ofReal (RCLike.re (NormedSpace.exp (H + ∑ i ∈ insert a s, X i ω)).trace) ∂μ
        = ∫⁻ y, ∫⁻ x, F (y, x) ∂μ.map (X a) ∂μ.map S := by
          rw [← lintegral_prod _ hFm.aemeasurable, ← hprod,
            lintegral_map' hFm.aemeasurable (hSm.prodMk (hXm a))]
          simp only [F, Finset.sum_insert ha, hSapp]
      _ ≤ ∫⁻ ω, ENNReal.ofReal (RCLike.re (NormedSpace.exp ((H + L) + S ω)).trace) ∂μ := by
          rw [lintegral_map' (hFm.lintegral_prod_right').aemeasurable hSm]
          exact lintegral_mono_ae (hSH.mono fun ω hω ↦ hinner hω)
      _ ≤ ENNReal.ofReal (RCLike.re (NormedSpace.exp
            (H + ∑ i ∈ insert a s, cfc Real.log (∫ ω, NormedSpace.exp (X i ω) ∂μ))).trace) := by
          simpa only [hSapp, Finset.sum_insert ha, ← add_assoc] using ih (hH.add hL)

/-- For a sum of independent random Hermitian matrices with integrable exponentials, the trace
exponential `Tr exp (H + ∑ₖ Xₖ)` is integrable. -/
theorem integrable_re_trace_exp_add_sum (hind : iIndepFun X μ) (hXm : ∀ i, AEMeasurable (X i) μ)
    (hX : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hXi : ∀ i, Integrable (fun ω ↦ NormedSpace.exp (X i ω)) μ) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (s : Finset ι) :
    Integrable (fun ω ↦ RCLike.re (NormedSpace.exp (H + ∑ i ∈ s, X i ω)).trace) μ := by
  have hSm : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) μ := s.aemeasurable_fun_sum fun i _ ↦ hXm i
  have hnonneg : ∀ᵐ ω ∂μ, 0 ≤ RCLike.re (NormedSpace.exp (H + ∑ i ∈ s, X i ω)).trace :=
    (Matrix.ae_isHermitian_sum hX s).mono fun ω h ↦ (hH.add h).re_trace_exp_nonneg
  refine ⟨((Matrix.continuous_re_trace_exp_add H).measurable.comp_aemeasurable
    hSm).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnonneg).2 ?_⟩
  exact (lintegral_ofReal_re_trace_exp_add_sum_le hind hXm hX hXi s hH).trans_lt
    ENNReal.ofReal_lt_top

/-- **Subadditivity of matrix cumulant generating functions.** For independent random Hermitian
matrices `Xₖ` with integrable exponentials and a Hermitian matrix `H`,
`E Tr exp (H + ∑ₖ Xₖ) ≤ Tr exp (H + ∑ₖ log E exp Xₖ)`. -/
theorem integral_re_trace_exp_add_sum_le (hind : iIndepFun X μ) (hXm : ∀ i, AEMeasurable (X i) μ)
    (hX : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hXi : ∀ i, Integrable (fun ω ↦ NormedSpace.exp (X i ω)) μ) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (s : Finset ι) :
    ∫ ω, RCLike.re (NormedSpace.exp (H + ∑ i ∈ s, X i ω)).trace ∂μ ≤
      RCLike.re (NormedSpace.exp
        (H + ∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp (X i ω) ∂μ))).trace := by
  have hS := hind.integrable_re_trace_exp_add_sum hXm hX hXi hH s
  have hnonneg : ∀ᵐ ω ∂μ, 0 ≤ RCLike.re (NormedSpace.exp (H + ∑ i ∈ s, X i ω)).trace :=
    (Matrix.ae_isHermitian_sum hX s).mono fun ω h ↦ (hH.add h).re_trace_exp_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hS.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (Matrix.IsHermitian.re_trace_exp_nonneg
    (hH.add (isSelfAdjoint_sum s fun i _ ↦
      cfc_predicate Real.log (∫ ω, NormedSpace.exp (X i ω) ∂μ))))
    (lintegral_ofReal_re_trace_exp_add_sum_le hind hXm hX hXi s hH)

end ProbabilityTheory.iIndepFun

namespace TauCeti.Probability

/-- **The matrix Laplace transform bound.** For a random Hermitian matrix `Y`, `θ > 0` and every
`t`, the probability that `Y` has an eigenvalue at least `t` (that is, `λ_max(Y) ≥ t`) is at most
`e^{-θ t} E Tr exp (θ Y)`. -/
theorem measureReal_exists_le_mem_spectrum_le {𝕜 : Type*} [RCLike 𝕜] [IsFiniteMeasure μ]
    {Y : Ω → Matrix n n 𝕜} (hY : ∀ᵐ ω ∂μ, (Y ω).IsHermitian) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun ω ↦ RCLike.re (NormedSpace.exp (θ • Y ω)).trace) μ) (t : ℝ) :
    μ.real {ω | ∃ x ∈ spectrum ℝ (Y ω), t ≤ x} ≤
      Real.exp (-θ * t) * ∫ ω, RCLike.re (NormedSpace.exp (θ • Y ω)).trace ∂μ := by
  -- On the event, `e^{θ t} ≤ e^{θ x} ≤ Tr exp (θ Y)`; conclude by Markov's inequality.
  have hsub : {ω | ∃ x ∈ spectrum ℝ (Y ω), t ≤ x} ≤ᵐ[μ]
      {ω | Real.exp (θ * t) ≤ RCLike.re (NormedSpace.exp (θ • Y ω)).trace} := by
    filter_upwards [hY] with ω hω ⟨x, hx, htx⟩
    have hθx : θ * x ∈ spectrum ℝ (θ • Y ω) :=
      spectrum.smul_mem_smul_iff (r := Units.mk0 θ hθ.ne') |>.2 hx
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htx hθ.le)).trans
      ((Matrix.IsHermitian.smul hω (IsSelfAdjoint.all θ)).exp_le_re_trace_exp hθx)
  have hM := mul_meas_ge_le_integral_of_nonneg (hY.mono fun ω hω ↦
    Matrix.IsHermitian.re_trace_exp_nonneg (Matrix.IsHermitian.smul hω (IsSelfAdjoint.all θ)))
    hint (Real.exp (θ * t))
  rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae hsub)) (Real.exp_pos _).le).trans hM

/-- The probability that a random `d × d` matrix has an eigenvalue in a given set is at most `d`:
it is at most `1`, and the spectrum is empty when `d = 0`. Spectral tail bounds of the form
`d e^{…}` reduce to it when the exponent vanishes. -/
theorem measureReal_exists_mem_spectrum_le_card {R : Type*} [Ring R] [Algebra ℝ R]
    [IsZeroOrProbabilityMeasure μ] (Y : Ω → Matrix n n R) (p : ℝ → Prop) :
    μ.real {ω | ∃ x ∈ spectrum ℝ (Y ω), p x} ≤ Fintype.card n := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [spectrum.of_subsingleton]
  · exact measureReal_le_one.trans (by exact_mod_cast Fintype.card_pos)

end TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

variable [IsProbabilityMeasure μ] {X : ι → Ω → Matrix n n ℂ}

/-- **The master tail bound** for sums of independent random Hermitian matrices. If the `Xₖ` are
independent and Hermitian, `θ > 0` and each `exp (θ Xₖ)` is integrable, then the probability that
`∑ₖ Xₖ` has an eigenvalue at least `t` is at most `e^{-θ t} Tr exp (∑ₖ log E exp (θ Xₖ))`. -/
theorem measureReal_exists_le_mem_spectrum_sum_le (hind : iIndepFun X μ)
    (hXm : ∀ i, AEMeasurable (X i) μ) (hX : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) {θ : ℝ}
    (hθ : 0 < θ) (hXi : ∀ i, Integrable (fun ω ↦ NormedSpace.exp (θ • X i ω)) μ)
    (s : Finset ι) (t : ℝ) :
    μ.real {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, X i ω), t ≤ x} ≤
      Real.exp (-θ * t) * RCLike.re (NormedSpace.exp
        (∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp (θ • X i ω) ∂μ))).trace := by
  have hindθ : iIndepFun (fun i ω ↦ θ • X i ω) μ :=
    hind.comp (fun _ A ↦ θ • A) fun _ ↦ measurable_const_smul θ
  have hXmθ (i : ι) : AEMeasurable (fun ω ↦ θ • X i ω) μ := (hXm i).const_smul θ
  have hXθ (i : ι) : ∀ᵐ ω ∂μ, (θ • X i ω).IsHermitian :=
    (hX i).mono fun ω hω ↦ Matrix.IsHermitian.smul hω (IsSelfAdjoint.all θ)
  have hsum (ω : Ω) : θ • ∑ i ∈ s, X i ω = 0 + ∑ i ∈ s, θ • X i ω := by
    rw [zero_add, Finset.smul_sum]
  have hint := hindθ.integrable_re_trace_exp_add_sum hXmθ hXθ hXi Matrix.isHermitian_zero s
  simp only [← hsum] at hint
  refine (TauCeti.Probability.measureReal_exists_le_mem_spectrum_le
    (Matrix.ae_isHermitian_sum hX s) hθ hint t).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  simpa only [hsum, zero_add] using
    hindθ.integral_re_trace_exp_add_sum_le hXmθ hXθ hXi Matrix.isHermitian_zero s

end ProbabilityTheory.iIndepFun
