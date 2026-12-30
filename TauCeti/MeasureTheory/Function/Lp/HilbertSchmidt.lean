/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.HilbertSchmidt
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Hilbert–Schmidt energies and `L²`

For an `L²` field `U` of operators on a finite-dimensional inner product space, the integral of
the squared pointwise Hilbert–Schmidt norm is the sum, over an orthonormal basis `b`, of the
squared `L²` norms of the fields `x ↦ U x (b i)`. For the gradient of a Sobolev function, these
fields are the directional derivatives. Likewise, for real scalars, the integral of the pointwise
Hilbert–Schmidt inner product of two `L²` operator fields is the sum of the `L²` inner products of
their columns.

An operator from an inner product space into `L²(μ)`, for `μ` finite, whose values are functions
bounded by a fixed multiple of the norm of the argument, has finite Hilbert–Schmidt energy. In
particular it is compact.

## Main statements

* `MeasureTheory.Lp.integral_sq_hilbertSchmidtNorm_eq_sum_norm_sq`:
  `∫ ‖U x‖_HS² dμ = ∑ i, ‖U(·)(b i)‖²` for `U ∈ L²`.
* `MeasureTheory.Lp.norm_sq_le_integral_sq_hilbertSchmidtNorm`: `‖U‖² ≤ ∫ ‖U x‖_HS² dμ` for
  `U ∈ L²`, whose norm is defined with the operator norm at each point.
* `MeasureTheory.Lp.integral_hilbertSchmidtInner_eq_sum_inner`:
  `∫ ⟪U x, U' x⟫_HS dμ = ∑ i, ⟪U(·)(b i), U'(·)(b i)⟫` for `U, U' ∈ L²`.
* `MeasureTheory.Lp.integral_hilbertSchmidtInner_of_isSymmetric`: an operator on `L²` operator
  fields that acts on each column by a symmetric operator is symmetric for the integrated
  Hilbert–Schmidt pairing.
* `ContinuousLinearMap.hilbertSchmidtEnergy_le_of_ae_norm_le`: if `|(T u) x| ≤ C ‖u‖` for almost
  every `x`, for each `u`, then the Hilbert–Schmidt energy of `T` is at most `C² μ(X)`.
* `ContinuousLinearMap.isCompactOperator_of_ae_norm_le`: such an operator is compact if `μ` is
  finite.
-/

public section

namespace MeasureTheory

variable {α 𝕜 V W ι : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  [Fintype ι]

/-- **The Hilbert–Schmidt energy of an `L²` operator field is the sum of the energies of its
columns.** For `U ∈ L²` and an orthonormal basis `b` of the source, the integral of
`‖U x‖_HS²` is the sum of the squared `L²` norms of `x ↦ U x (b i)`. Completeness of the source is
supplied by the finite basis. -/
theorem Lp.integral_sq_hilbertSchmidtNorm_eq_sum_norm_sq (U : Lp (V →L[𝕜] W) 2 μ)
    (b : OrthonormalBasis ι 𝕜 V) :
    letI := b.toBasis.finiteDimensional_of_finite
    letI := FiniteDimensional.completeSpace 𝕜 V
    ∫ x, (U x).hilbertSchmidtNorm ^ 2 ∂μ =
      ∑ i, ‖(ContinuousLinearMap.apply 𝕜 W (b i)).compLpL 2 μ U‖ ^ 2 := by
  simp_rw [ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_sum _ b, ← Lp.integral_norm_sq_eq_norm_sq]
  rw [← integral_finsetSum _ fun i _ ↦ (Lp.memLp _).integrable_norm_pow two_ne_zero]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun i ↦
    (ContinuousLinearMap.apply 𝕜 W (b i)).coeFn_compLpL U] with x hx
  simp only [hx, ContinuousLinearMap.apply_apply]

/-- **The Hilbert–Schmidt energy dominates the `L²` norm.** The norm of `U ∈ L²` is defined with the
operator norm at each point, which the Hilbert–Schmidt norm dominates, so
`‖U‖² ≤ ∫ ‖U x‖_HS²`. -/
theorem Lp.norm_sq_le_integral_sq_hilbertSchmidtNorm [FiniteDimensional 𝕜 V]
    (U : Lp (V →L[𝕜] W) 2 μ) :
    letI := FiniteDimensional.completeSpace 𝕜 V
    ‖U‖ ^ 2 ≤ ∫ x, (U x).hilbertSchmidtNorm ^ 2 ∂μ := by
  let := FiniteDimensional.completeSpace 𝕜 V
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 V
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_mono ((Lp.memLp U).integrable_norm_pow two_ne_zero)
    (Lp.memLp U).hilbertSchmidtNorm.integrable_sq fun x ↦ pow_le_pow_left₀ (norm_nonneg _)
      ((U x).norm_le_hilbertSchmidtNorm b ((U x).hilbertSchmidtEnergy_ne_top b)) 2

open scoped InnerProductSpace in
/-- **The integrated Hilbert–Schmidt inner product of `L²` operator fields is the sum of the `L²`
inner products of their columns.** For `U, U' ∈ L²` and an orthonormal basis `b` of the
finite-dimensional real source, `∫ ⟪U x, U' x⟫_HS = ∑ i, ⟪U(·)(b i), U'(·)(b i)⟫`. -/
theorem Lp.integral_hilbertSchmidtInner_eq_sum_inner {G H : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (U U' : Lp (G →L[ℝ] H) 2 μ) (b : OrthonormalBasis ι ℝ G) :
    ∫ x, (U x).hilbertSchmidtInner (U' x) ∂μ =
      ∑ i, ⟪(ContinuousLinearMap.apply ℝ H (b i)).compLpL 2 μ U,
        (ContinuousLinearMap.apply ℝ H (b i)).compLpL 2 μ U'⟫_ℝ := by
  simp_rw [ContinuousLinearMap.hilbertSchmidtInner_eq_sum _ _ b, L2.inner_def]
  rw [← integral_finsetSum _ fun i _ ↦ L2.integrable_inner _ _]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun i ↦ (ContinuousLinearMap.apply ℝ H (b i)).coeFn_compLpL U,
    ae_all_iff.2 fun i ↦ (ContinuousLinearMap.apply ℝ H (b i)).coeFn_compLpL U'] with x hx hx'
  simp only [hx, hx', ContinuousLinearMap.apply_apply]

open scoped InnerProductSpace in
/-- **Operators acting column by column are symmetric for the integrated Hilbert–Schmidt
pairing.** If `T` acts on `L²` operator fields through a symmetric operator `S` on each column
`x ↦ U x v`, then `∫ ⟪T U, U'⟫_HS = ∫ ⟪U, T U'⟫_HS`. -/
theorem Lp.integral_hilbertSchmidtInner_of_isSymmetric {G H : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : Lp (G →L[ℝ] H) 2 μ → Lp (G →L[ℝ] H) 2 μ}
    {S : Lp H 2 μ → Lp H 2 μ} (hS : ∀ f g, ⟪S f, g⟫_ℝ = ⟪f, S g⟫_ℝ)
    (hT : ∀ v U, (ContinuousLinearMap.apply ℝ H v).compLpL 2 μ (T U) =
      S ((ContinuousLinearMap.apply ℝ H v).compLpL 2 μ U))
    (U U' : Lp (G →L[ℝ] H) 2 μ) :
    ∫ x, (T U x).hilbertSchmidtInner (U' x) ∂μ = ∫ x, (U x).hilbertSchmidtInner (T U' x) ∂μ := by
  set b := stdOrthonormalBasis ℝ G
  rw [integral_hilbertSchmidtInner_eq_sum_inner _ _ b,
    integral_hilbertSchmidtInner_eq_sum_inner _ _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hT, hT]
  exact hS _ _

end MeasureTheory

namespace ContinuousLinearMap

open MeasureTheory
open scoped ENNReal NNReal

variable {𝕜 X H : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {T : H →L[𝕜] Lp 𝕜 2 μ} {C : ℝ≥0}

/-- If `|(T u) x| ≤ C ‖u‖` for almost every `x`, for each `u`, and `v` is a finite orthonormal
family, then `∑ᵢ |(T vᵢ) x|² ≤ C²` for almost every `x`. -/
private theorem ae_sum_norm_sq_le {κ : Type*} [Fintype κ]
    (hT : ∀ u, ∀ᵐ x ∂μ, ‖T u x‖ ≤ C * ‖u‖) {v : κ → H} (hv : Orthonormal 𝕜 v) :
    ∀ᵐ x ∂μ, ∑ i, ‖T (v i) x‖ ^ 2 ≤ (C : ℝ) ^ 2 := by
  -- The bound for `T (∑ᵢ aᵢ vᵢ)` holds for all `a` in a countable dense set, outside a null set.
  have h1 (a : EuclideanSpace 𝕜 κ) : ∀ᵐ x ∂μ, ‖∑ i, a i * T (v i) x‖ ≤ C * ‖a‖ := by
    have hsum : ∀ᵐ x ∂μ, T (∑ i, a i • v i) x = ∑ i, a i * T (v i) x := by
      rw [map_sum]
      filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i ↦ T (a i • v i),
        ae_all_iff.2 fun i ↦ Lp.coeFn_smul (a i) (T (v i))] with x hx hx'
      rw [hx, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hx' i, Pi.smul_apply, smul_eq_mul]
    have hnorm : ‖∑ i, a i • v i‖ = ‖a‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        ← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜),
        hv.inner_sum]
      simp [RCLike.conj_mul]
    filter_upwards [hT (∑ i, a i • v i), hsum] with x hx hx'
    rwa [← hx', ← hnorm]
  have h2 : ∀ᵐ x ∂μ, ∀ k, ‖∑ i, TopologicalSpace.denseSeq (EuclideanSpace 𝕜 κ) k i * T (v i) x‖ ≤
      C * ‖TopologicalSpace.denseSeq (EuclideanSpace 𝕜 κ) k‖ := ae_all_iff.2 fun k ↦ h1 _
  filter_upwards [h2] with x hx
  have h3 (a : EuclideanSpace 𝕜 κ) : ‖∑ i, a i * T (v i) x‖ ≤ C * ‖a‖ :=
    (TopologicalSpace.denseRange_denseSeq (EuclideanSpace 𝕜 κ)).induction_on a
      (isClosed_le (by fun_prop) (by fun_prop)) hx
  -- Take `aᵢ` conjugate to `(T vᵢ) x`.
  set a : EuclideanSpace 𝕜 κ := WithLp.toLp 2 fun i ↦ star (T (v i) x)
  have ha : ‖a‖ ^ 2 = ∑ i, ‖T (v i) x‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq, a]
  have h4 : ‖∑ i, a i * T (v i) x‖ = ‖a‖ ^ 2 := by
    have : ∑ i, a i * T (v i) x = ((‖a‖ ^ 2 : ℝ) : 𝕜) := by
      rw [ha]
      simp [a, RCLike.conj_mul]
    rw [this, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)]
  rw [← ha]
  have h5 := h4 ▸ h3 a
  have h6 : ‖a‖ ≤ C := by nlinarith [norm_nonneg a, C.coe_nonneg]
  gcongr

/-- **Operators into bounded functions are Hilbert–Schmidt.** Let `T` be an operator from an inner
product space into `L²(μ)` such that `|(T u) x| ≤ C ‖u‖` for almost every `x`, for each `u`. Then
its Hilbert–Schmidt energy is at most `C² μ(X)`. -/
theorem hilbertSchmidtEnergy_le_of_ae_norm_le {ι : Type*} (b : HilbertBasis ι 𝕜 H)
    (hT : ∀ u, ∀ᵐ x ∂μ, ‖T u x‖ ≤ C * ‖u‖) :
    T.hilbertSchmidtEnergy b ≤ (C : ℝ≥0∞) ^ 2 * μ Set.univ := by
  rw [hilbertSchmidtEnergy_def, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have h (i : ι) : ‖T (b i)‖ₑ ^ 2 = ∫⁻ x, ‖T (b i) x‖ₑ ^ 2 ∂μ := by
    rw [Lp.eNorm_def, TauCeti.eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable _)]
  simp only [h]
  rw [← lintegral_finsetSum' _ fun i _ ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2,
    ← lintegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_sum_norm_sq_le hT (b.orthonormal.comp ((↑) : s → ι) Subtype.val_injective)]
    with x hx
  rw [← Finset.sum_coe_sort]
  simpa [← ofReal_norm, ← ENNReal.ofReal_pow, ← ENNReal.ofReal_sum_of_nonneg,
    ENNReal.ofReal_le_iff_le_toReal] using hx

/-- An operator from an inner product space into `L²(μ)`, for a finite measure `μ`, is compact if
`|(T u) x| ≤ C ‖u‖` for almost every `x`, for each `u`. -/
theorem isCompactOperator_of_ae_norm_le [IsFiniteMeasure μ]
    (hT : ∀ u, ∀ᵐ x ∂μ, ‖T u x‖ ≤ C * ‖u‖) : IsCompactOperator T := by
  -- The extension of `T` to the completion of `H` satisfies the same bound.
  let ι : H →L[𝕜] UniformSpace.Completion H := UniformSpace.Completion.toComplL
  have hι : DenseRange ι := UniformSpace.Completion.denseRange_coe
  have hι' : IsUniformInducing ι := UniformSpace.Completion.isUniformInducing_coe H
  set S := T.extend ι
  have hS (u : H) : S (ι u) = T u := T.extend_eq hι hι' u
  have hSb (v : UniformSpace.Completion H) : ∀ᵐ x ∂μ, ‖S v x‖ ≤ C * ‖v‖ := by
    obtain ⟨w, hw, hu⟩ := mem_closure_iff_seq_limit.1 (hι v)
    choose u hwu using hw
    obtain rfl : (fun n ↦ ι (u n)) = w := funext hwu
    obtain ⟨φ, hφ, h⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((S.continuous.tendsto v).comp hu)).exists_seq_tendsto_ae
    filter_upwards [h, ae_all_iff.2 fun n ↦ hT (u n)] with x hx hx'
    refine le_of_tendsto_of_tendsto' hx.norm
      (((hu.comp hφ.tendsto_atTop).norm).const_mul (C : ℝ)) fun n ↦ ?_
    change ‖S (ι (u (φ n))) x‖ ≤ C * ‖ι (u (φ n))‖
    rw [hS]
    exact (hx' (φ n)).trans_eq (by simp [ι])
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 (UniformSpace.Completion H)
  have h := isCompactOperator_of_hilbertSchmidtEnergy_ne_top (b := b)
    ((hilbertSchmidtEnergy_le_of_ae_norm_le b hSb).trans_lt
      (ENNReal.mul_lt_top (by simp) (measure_lt_top μ _))).ne
  simpa only [Function.comp_def, hS] using h.comp_clm ι

end ContinuousLinearMap
