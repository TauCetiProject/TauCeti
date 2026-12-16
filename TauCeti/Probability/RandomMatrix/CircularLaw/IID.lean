/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Distributions.CircularLaw
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SpectralMeasure.Hermitization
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
probability measure on the unit disc (`TauCeti.Probability.circular_law_ae`).

The proof is Girko's hermitization,
`Matrix.ae_tendsto_eigenvalueMeasure_of_ae_ae_tendsto_singularValueMeasure`, which needs three
almost-sure inputs for the shifted matrices `Xₙ / √n - z`.

* **Weak limits of singular values.** At every shift `z`, the singular-value measures converge to
  a deterministic law whose logarithmic integral is the logarithmic potential of the circular law
  at `z` (`TauCeti.Probability.exists_ae_tendsto_singularValueMeasure_of_hasLaw`).
* **Small singular values.** Tao and Vu's polynomial lower bound on the least singular value holds
  almost surely for all large `n`, by
  `exists_ae_eventually_rpow_neg_le_minimalStretch_toEuclideanLin_add_inv_sqrt_smul` in the
  namespace `TauCeti.Probability`. Together with the almost-sure distances between rows it makes
  the logarithmic tails at zero vanish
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

* `TauCeti.Probability.ae_tendsto_eigenvalueMeasure_of_frobenius_le`: the almost-sure circular
  law for square matrices with i.i.d. entries of mean zero and `E |ξ|² = 1`, coupled in any way
  across sizes, whose squared Frobenius norms divided by the number of entries are almost surely
  eventually bounded.
* `TauCeti.Probability.circular_law_ae`: the almost-sure circular law for the square corners of
  an infinite array of i.i.d. entries of mean zero and `E |ξ|² = 1`.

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
/-- A fixed scalar shift has operator norm at most the dimension, for all large dimensions. -/
private theorem eventually_l2_opNorm_neg_smul_one_le (z : ℂ) :
    ∀ᶠ N : ℕ in atTop, ‖(-(z • 1) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ (N : ℝ) ^ (1 : ℝ) := by
  filter_upwards [eventually_ge_atTop ⌈‖z‖⌉₊] with N hN
  rw [Real.rpow_one, norm_neg]
  calc ‖z • (1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ ‖z‖ * ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ :=
        norm_smul_le _ _
    _ ≤ ‖z‖ * 1 := by gcongr; exact l2_opNorm_one_le
    _ ≤ N := by simpa using (Nat.le_ceil ‖z‖).trans (Nat.cast_le.2 hN)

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
  -- The entry law has a finite second moment and is not a point mass.
  have hμ2 : MemLp id 2 μ := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2
    (Integrable.of_integral_ne_zero (by simp [hvar]))
  have hμ : ∀ c, μ ≠ Measure.dirac c := by
    rintro c rfl
    rw [integral_dirac] at hmean
    simp [hmean] at hvar
  have hv : ∫ w, ‖w - ∫ x, x ∂μ‖ ^ 2 ∂μ = 1 := by simp only [hmean, sub_zero, hvar]
  -- The entry arrays have the product law.
  let Y (n : ℕ) (ω : Ω) (ij : Fin (n + 1) × Fin (n + 1)) : ℂ := X n ω ij.1 ij.2
  have hY (n : ℕ) : HasLaw (Y n) (Measure.pi fun _ ↦ μ) P :=
    hasLaw_pi_iff.2 ⟨hind n, fun ij ↦ hX n ij.1 ij.2⟩
  have hshift (n : ℕ) (ω : Ω) (z : ℂ) :
      (-(z • 1) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).addInvSqrtCardSmulEntries (Y n ω) =
        Complex.ofReal ((Real.sqrt (n + 1))⁻¹) • X n ω - z • 1 := by
    ext i j
    simp [Y, Complex.real_smul, sub_eq_neg_add]
  have hXm (n : ℕ) : AEMeasurable (fun ω ↦ Complex.ofReal ((Real.sqrt (n + 1))⁻¹) • X n ω) P :=
    (measurable_const_smul _).comp_aemeasurable
      ((MeasurableEquiv.curry _ _ ℂ).measurable.comp_aemeasurable (hY n).aemeasurable)
  -- The polynomial least singular value bound holds for matrices of every size.
  obtain ⟨B, hB⟩ :=
    exists_ae_eventually_rpow_neg_le_minimalStretch_toEuclideanLin_add_inv_sqrt_smul.{u}
      hμ2 hμ 1
  refine ae_tendsto_eigenvalueMeasure_of_ae_ae_tendsto_singularValueMeasure hXm
    integrable_posLog_norm_circularLaw ?_ ?_ ?_
  · -- Large singular values: the normalized squared Frobenius norms are bounded.
    filter_upwards [hfrob] with ω ⟨C, hC⟩
    refine ⟨C.toNNReal, ?_⟩
    filter_upwards [hC] with n hn
    have hc : ‖Complex.ofReal ((Real.sqrt (n + 1))⁻¹)‖ ^ 2 = ((n : ℝ) + 1)⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (by positivity)]
    rw [norm_smul, mul_pow, hc, Fintype.card_fin, Nat.cast_add_one]
    calc ((n : ℝ) + 1)⁻¹ * ‖X n ω‖ ^ 2 / ((n : ℝ) + 1) = ‖X n ω‖ ^ 2 / ((n : ℝ) + 1) ^ 2 := by
          field_simp
      _ ≤ C := hn
      _ ≤ C.toNNReal := Real.le_coe_toNNReal C
  · -- Singular-value laws converge to a limit whose logarithmic integral is the potential.
    refine ae_of_all _ fun z ↦ ?_
    obtain ⟨ν, -, hlog, hlim⟩ := exists_ae_tendsto_singularValueMeasure_of_hasLaw hY hmean hvar z
    filter_upwards [hlim] with ω hω
    exact ⟨ν, by simpa only [hshift] using hω, hlog⟩
  · -- Small singular values: the logarithmic tails at zero vanish.
    refine ae_of_all _ fun z ↦ ?_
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
    have hmin := hB (fun N ↦ (hrows N).1) (fun N ↦ (hrows N).2)
      (eventually_l2_opNorm_neg_smul_one_le z)
    refine ae_log_tail_zero_singularValueMeasure_addInvSqrtCardSmulEntries hY
      (fun _ ↦ -(z • 1)) (by rw [hv]; exact one_pos) (B := B) ?_ |>.mono fun ω hω ↦ ?_
    · filter_upwards [hmin] with ω hω
      filter_upwards [(tendsto_add_atTop_nat 1).eventually hω] with n hn
      have hA : (-(z • 1) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).addInvSqrtCardSmulEntries
          (Y n ω) = -(z • 1) + (√((n + 1 : ℕ) : ℝ))⁻¹ • X' (n + 1) ω := by
        ext i j
        simp [Y, X']
      rw [hA, ← Nat.cast_add_one]
      exact hn.trans (LinearMap.minimalStretch_le_singularValues _ (by simp))
    · simpa only [hshift] using hω

/-- **The circular law** (Tao–Vu–Krishnapur). Let `ξ` be an infinite array of independent
complex random variables with a common law `μ` of mean zero and `E |ξ|² = 1`. Almost surely the
empirical eigenvalue measures of the top-left `(n + 1) × (n + 1)` corners of `ξ`, divided by
`√(n + 1)`, converge weakly to the circular law. -/
theorem circular_law_ae {μ : Measure ℂ} {ξ : ℕ × ℕ → Ω → ℂ} (hind : iIndepFun ξ P)
    (hξ : ∀ ij, HasLaw (ξ ij) μ P) (hmean : ∫ w, w ∂μ = 0) (hvar : ∫ w, ‖w‖ ^ 2 ∂μ = 1) :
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
  have hid (ij : ℕ × ℕ) : IdentDistrib (ξ ij) (ξ (0, 0)) P P :=
    ⟨(hξ ij).aemeasurable, (hξ _).aemeasurable, (hξ ij).map_eq.trans (hξ _).map_eq.symm⟩
  have hlim : ∫ ω, ‖ξ (0, 0) ω‖ ^ 2 ∂P = 1 := by
    rw [← hvar, ← (hξ (0, 0)).integral_comp (f := fun w : ℂ ↦ ‖w‖ ^ 2) (by fun_prop)]
    rfl
  filter_upwards [ae_tendsto_frobenius_norm_sq_div_sq ((hξ _).memLp hμ2)
    (fun _ _ h ↦ hind.indepFun h) hid] with ω hω
  rw [hlim] at hω
  refine ⟨2, ?_⟩
  filter_upwards [(hω.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds one_lt_two)]
    with n hn
  simpa only [Function.comp_apply, Nat.cast_add_one] using hn.le

end TauCeti.Probability
