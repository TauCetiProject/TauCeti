/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Analysis.Matrix.SpectralMeasure.SingularValues
public import TauCeti.Probability.Distributions.CircularLaw
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SpectralMeasure.Hermitization
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.HasLaw
import TauCeti.Probability.RandomMatrix.CircularLaw.SingularValueLaw
import TauCeti.Probability.RandomMatrix.ColumnDistance.AlmostSure
import TauCeti.Probability.RandomMatrix.Frobenius
import TauCeti.Probability.RandomMatrix.LeastSingularValue.FiniteSecondMoment

/-!
# The circular law for matrices with i.i.d. entries

Let `ξ` be an infinite array of independent complex random variables with a common law `μ` of
mean zero and `E |ξ|² = 1`, and let `Xₙ` be its top-left `n × n` corner. Almost surely the
empirical eigenvalue measures of `Xₙ / √n` converge weakly to the circular law, the uniform
probability measure on the unit disc (`ProbabilityTheory.iIndepFun.circular_law_ae`).

The proof is Girko's hermitization,
`Matrix.ae_tendsto_eigenvalueMeasure_of_ae_ae_tendsto_singularValueMeasure`, which needs three
almost-sure inputs for the shifted matrices `Xₙ / √n - z`.

* **Weak limits of singular values.** At every shift `z`, the singular-value measures converge to
  a deterministic law whose logarithmic integral is the logarithmic potential of the circular law
  at `z` (`TauCeti.Probability.exists_ae_tendsto_singularValueMeasure_of_hasLaw`).
* **Small singular values.** At every shift the logarithmic tails at zero of the singular-value
  measures vanish
  (`TauCeti.Probability.ae_log_tail_zero_singularValueMeasure_inv_sqrt_smul_sub_smul_one`).
  Tao and Vu's polynomial lower bound on the least singular value holds almost surely for all
  large `n`, by
  `exists_ae_eventually_rpow_neg_le_minimalStretch_toEuclideanLin_add_inv_sqrt_smul` in the
  namespace `TauCeti.Probability`. Together with almost-sure lower bounds on the distance from
  each row to the span of the other rows it controls the small singular values
  (`TauCeti.Probability.ae_log_tail_zero_singularValueMeasure_addInvSqrtCardSmulEntries`).
* **Large singular values.** The normalized squared Frobenius norms stay bounded.

The first two inputs hold for matrices with i.i.d. entries however the matrices of different
sizes are coupled, which gives the circular law for any such sequence with almost surely bounded
normalized Frobenius norms
(`TauCeti.Probability.ae_tendsto_eigenvalueMeasure_of_frobenius_le`). For the corners of one
array the third input is the strong law of large numbers
(`TauCeti.Probability.ae_tendsto_frobenius_norm_sq_div_sq`). For matrices of different sizes
coupled in another way, a finite second moment alone does not give it.

## Main results

* `TauCeti.Probability.ae_log_tail_zero_singularValueMeasure_inv_sqrt_smul_sub_smul_one`: almost
  surely the logarithmic tails at zero of the singular-value measures of `Xₙ / √n - z` vanish,
  for square matrices with i.i.d. entries of finite nonzero variance, coupled in any way across
  sizes, and any fixed shift `z`.
* `TauCeti.Probability.ae_tendsto_eigenvalueMeasure_of_frobenius_le`: the almost-sure circular
  law for square matrices with i.i.d. entries of mean zero and `E |ξ|² = 1`, coupled in any way
  across sizes, whose squared Frobenius norms divided by the number of entries are almost surely
  eventually bounded.
* `ProbabilityTheory.iIndepFun.circular_law_ae`: the almost-sure circular law for the square
  corners of an infinite array of i.i.d. entries of mean zero and `E |ξ|² = 1`.

## References

* T. Tao, *Topics in random matrix theory*, Graduate Studies in Mathematics 132, AMS, 2012,
  Theorem 2.8.1.
* T. Tao, V. Vu, and M. Krishnapur, *Random matrices: universality of ESDs and the circular law*,
  Ann. Probab. 38 (2010), Theorem 1.13, https://arxiv.org/abs/0807.4898.
* C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89,
  Theorem 2.2 and Lemma 4.3.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace TauCeti.Probability

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

open scoped Matrix.Norms.L2Operator in
/-- **Logarithmic tails at zero for i.i.d. entries.** For every `n` let `X n` be an
`(n + 1) × (n + 1)` random matrix with independent entries of a common law `μ` on `ℂ` of nonzero
variance `∫ ‖w - ∫ w dμ‖² dμ`, all on one probability space, with any coupling between different
sizes, and fix a shift `z`. Almost surely, for every `ε > 0` there is `a > 0` such that for all
large `n` the integral of `-log x` over `0 < x < a` against the singular-value measure of
`X n / √(n + 1) - z` is at most `ε`.

Tao and Vu's polynomial lower bound on the least singular value holds almost surely for all large
`n`; together with the distances from each row to the span of the other rows it controls the
small singular values. -/
theorem ae_log_tail_zero_singularValueMeasure_inv_sqrt_smul_sub_smul_one {μ : Measure ℂ}
    {X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hind : ∀ n, iIndepFun (fun (ij : Fin (n + 1) × Fin (n + 1)) ω ↦ X n ω ij.1 ij.2) P)
    (hX : ∀ n i j, HasLaw (fun ω ↦ X n ω i j) μ P) (hv : 0 < ∫ w, ‖w - ∫ x, x ∂μ‖ ^ 2 ∂μ)
    (z : ℂ) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ a > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∫⁻ x in Set.Ioo 0 a, ENNReal.ofReal (-Real.log x)
        ∂((Complex.ofReal ((Real.sqrt (n + 1))⁻¹) • X n ω - z • 1).singularValueMeasure :
          Measure ℝ) ≤ ENNReal.ofReal ε := by
  have := (hind 0).isProbabilityMeasure
  have : IsProbabilityMeasure μ := (hX 0 0 0).isProbabilityMeasure_iff.1 ‹_›
  -- The entry law has a finite second moment and is not a point mass.
  have hμ2 : MemLp id 2 μ := by
    convert ((memLp_two_iff_integrable_sq_norm (by fun_prop)).2
      (Integrable.of_integral_ne_zero hv.ne')).add (memLp_const (∫ x, x ∂μ)) using 1
    ext w
    simp
  have hμ : ∀ c, μ ≠ Measure.dirac c := by
    rintro c rfl
    simp [integral_dirac] at hv
  -- The entry arrays have the product law.
  let Y (n : ℕ) (ω : Ω) (ij : Fin (n + 1) × Fin (n + 1)) : ℂ := X n ω ij.1 ij.2
  have hY (n : ℕ) : HasLaw (Y n) (Measure.pi fun _ ↦ μ) P :=
    hasLaw_pi_iff.2 ⟨hind n, fun ij ↦ hX n ij.1 ij.2⟩
  -- The rows are i.i.d. as well, with the zero matrix in size zero.
  let X' (N : ℕ) : Ω → Matrix (Fin N) (Fin N) ℂ := match N with
    | 0 => fun _ ↦ 0
    | n + 1 => X n
  have hrows (N : ℕ) : iIndepFun (fun i ω ↦ (X' N ω).row i) P ∧
      ∀ i, HasLaw (fun ω ↦ (X' N ω).row i) (Measure.pi fun _ ↦ μ) P := by
    cases N with
    | zero => exact ⟨iIndepFun.of_subsingleton, fun i ↦ i.elim0⟩
    | succ n =>
      exact hasLaw_pi_iff.1
        ((measurePreserving_curry fun (_ _ : Fin (n + 1)) ↦ μ).hasLaw.comp (hY n))
  -- The shift has operator norm at most the dimension for all large dimensions.
  have hD : ∀ᶠ N : ℕ in atTop, ‖(-(z • 1) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ (N : ℝ) ^ (1 : ℝ) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ‖z‖] with N hN
    rw [Real.rpow_one, norm_neg, smul_one_eq_diagonal]
    exact l2_opNorm_diagonal_le (by positivity) fun _ ↦ hN
  -- The polynomial least singular value bound holds almost surely for all large sizes.
  obtain ⟨B, hB⟩ :=
    exists_ae_eventually_rpow_neg_le_minimalStretch_toEuclideanLin_add_inv_sqrt_smul.{u}
      hμ2 hμ 1
  have hmin := hB (fun N ↦ (hrows N).1) (fun N ↦ (hrows N).2) hD
  refine ae_log_tail_zero_singularValueMeasure_addInvSqrtCardSmulEntries hY
    (fun _ ↦ -(z • 1)) hv (B := B) ?_ |>.mono fun ω hω ↦ ?_
  · filter_upwards [hmin] with ω hω
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hω] with n hn
    have hA : (-(z • 1) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).addInvSqrtCardSmulEntries
        (Y n ω) = -(z • 1) + (√((n + 1 : ℕ) : ℝ))⁻¹ • X' (n + 1) ω := by
      ext i j
      simp [Y, X']
    rw [hA, ← Nat.cast_add_one]
    exact hn.trans (LinearMap.minimalStretch_le_singularValues _ (by simp))
  · have hshift (n : ℕ) :
        (-(z • 1) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).addInvSqrtCardSmulEntries (Y n ω) =
          Complex.ofReal ((Real.sqrt (n + 1))⁻¹) • X n ω - z • 1 := by
      ext i j
      simp [Y, Complex.real_smul, sub_eq_neg_add]
    simpa only [hshift] using hω

open scoped Matrix.Norms.Frobenius in
/-- **The circular law for i.i.d. entries under bounded Frobenius norms.** For every `n` let
`X n` be an `(n + 1) × (n + 1)` random matrix with independent entries of a common law `μ` on
`ℂ` of mean zero and `E |ξ|² = 1`, all on one probability space, with any coupling between
different sizes. If almost surely the squared Frobenius norms of `X n` divided by the number
`(n + 1) ^ 2` of entries are bounded for all large `n`, then almost surely the empirical
eigenvalue measures of `X n / √(n + 1)` converge weakly to the circular law. -/
theorem ae_tendsto_eigenvalueMeasure_of_frobenius_le {μ : Measure ℂ}
    {X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hind : ∀ n, iIndepFun (fun (ij : Fin (n + 1) × Fin (n + 1)) ω ↦ X n ω ij.1 ij.2) P)
    (hX : ∀ n i j, HasLaw (fun ω ↦ X n ω i j) μ P) (hmean : ∫ w, w ∂μ = 0)
    (hvar : ∫ w, ‖w‖ ^ 2 ∂μ = 1)
    (hfrob : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ‖X n ω‖ ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ C) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (Complex.ofReal ((Real.sqrt (n + 1))⁻¹) • X n ω).eigenvalueMeasure) atTop
      (𝓝 (⟨circularLaw, inferInstance⟩ : ProbabilityMeasure ℂ)) := by
  have := (hind 0).isProbabilityMeasure
  have : IsProbabilityMeasure μ := (hX 0 0 0).isProbabilityMeasure_iff.1 ‹_›
  -- The entry arrays have the product law.
  let Y (n : ℕ) (ω : Ω) (ij : Fin (n + 1) × Fin (n + 1)) : ℂ := X n ω ij.1 ij.2
  have hY (n : ℕ) : HasLaw (Y n) (Measure.pi fun _ ↦ μ) P :=
    hasLaw_pi_iff.2 ⟨hind n, fun ij ↦ hX n ij.1 ij.2⟩
  have hXm (n : ℕ) : AEMeasurable (fun ω ↦ Complex.ofReal ((Real.sqrt (n + 1))⁻¹) • X n ω) P := by
    have h := (Matrix.measurable_of _ _ ℂ).comp_aemeasurable
      ((MeasurableEquiv.curry _ _ ℂ).measurable.comp_aemeasurable (hY n).aemeasurable)
    refine (measurable_const_smul _).comp_aemeasurable (h.congr (.of_forall fun ω ↦ ?_))
    ext i j
    simp [Y, MeasurableEquiv.coe_curry]
  refine ae_tendsto_eigenvalueMeasure_of_ae_ae_tendsto_singularValueMeasure hXm
    integrable_posLog_norm_circularLaw ?_ ?_ ?_
  · -- Large singular values: the normalized squared Frobenius norms are bounded.
    filter_upwards [hfrob] with ω ⟨C, hC⟩
    refine ⟨C.toNNReal, ?_⟩
    filter_upwards [hC] with n hn
    have hc : Complex.ofReal ((Real.sqrt (n + 1))⁻¹) • X n ω = (Real.sqrt (n + 1))⁻¹ • X n ω :=
      (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
    rw [hc, norm_inv_sqrt_smul_sq (by positivity), Fintype.card_fin, Nat.cast_add_one, div_div,
      ← sq]
    exact hn.trans (Real.le_coe_toNNReal C)
  · -- Singular-value laws converge to a limit whose logarithmic integral is the potential.
    refine ae_of_all _ fun z ↦ ?_
    obtain ⟨ν, -, hlog, hlim⟩ := exists_ae_tendsto_singularValueMeasure_of_hasLaw hY hmean hvar z
    filter_upwards [hlim] with ω hω
    have hshift (n : ℕ) :
        (-(z • 1) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).addInvSqrtCardSmulEntries (Y n ω) =
          Complex.ofReal ((Real.sqrt (n + 1))⁻¹) • X n ω - z • 1 := by
      ext i j
      simp [Y, Complex.real_smul, sub_eq_neg_add]
    exact ⟨ν, by simpa only [hshift] using hω, hlog⟩
  · -- Small singular values: the logarithmic tails at zero vanish.
    exact ae_of_all _ fun z ↦ ae_log_tail_zero_singularValueMeasure_inv_sqrt_smul_sub_smul_one
      hind hX (by simp only [hmean, sub_zero, hvar, zero_lt_one]) z

/-- **The circular law** (Tao–Vu–Krishnapur). Let `ξ` be an infinite array of independent
complex random variables with a common law `μ` of mean zero and `E |ξ|² = 1`. Almost surely the
empirical eigenvalue measures of the top-left `(n + 1) × (n + 1)` corners of `ξ`, divided by
`√(n + 1)`, converge weakly to the circular law. -/
theorem _root_.ProbabilityTheory.iIndepFun.circular_law_ae {μ : Measure ℂ} {ξ : ℕ × ℕ → Ω → ℂ}
    (hind : iIndepFun ξ P) (hξ : ∀ ij, HasLaw (ξ ij) μ P) (hmean : ∫ w, w ∂μ = 0)
    (hvar : ∫ w, ‖w‖ ^ 2 ∂μ = 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (Complex.ofReal ((Real.sqrt (n + 1))⁻¹) •
        Matrix.of fun i j : Fin (n + 1) ↦ ξ (i, j) ω).eigenvalueMeasure) atTop
      (𝓝 (⟨circularLaw, inferInstance⟩ : ProbabilityMeasure ℂ)) := by
  have := hind.isProbabilityMeasure
  have : IsProbabilityMeasure μ := (hξ 0).isProbabilityMeasure_iff.1 ‹_›
  have hμ2 : MemLp id 2 μ := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2
    (Integrable.of_integral_ne_zero (by simp [hvar]))
  refine ae_tendsto_eigenvalueMeasure_of_frobenius_le
    (fun n ↦ hind.precomp (Fin.val_injective.prodMap Fin.val_injective))
    (fun n i j ↦ hξ _) hmean hvar ?_
  -- The strong law of large numbers for the squared moduli of the entries.
  filter_upwards [ae_tendsto_frobenius_norm_sq_div_sq ((hξ _).memLp hμ2)
    (fun _ _ h ↦ hind.indepFun h) fun ij ↦ (hξ ij).identDistrib (hξ (0, 0))] with ω hω
  obtain ⟨C, hC⟩ := (hω.comp (tendsto_add_atTop_nat 1)).isBoundedUnder_le.eventually_le
  exact ⟨C, by simpa only [Function.comp_apply, Nat.cast_add_one] using hC⟩

end TauCeti.Probability
