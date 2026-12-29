/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.HilbertSchmidt

/-!
# The Hilbert–Schmidt energy of an `L²` operator field

For an `L²` field `U` of operators on a finite-dimensional inner product space, the integral of
the squared pointwise Hilbert–Schmidt norm is the sum, over an orthonormal basis `b`, of the
squared `L²` norms of the fields `x ↦ U x (b i)`. For the gradient of a Sobolev function, these
fields are the directional derivatives. Likewise, for real scalars, the integral of the pointwise
Hilbert–Schmidt inner product of two `L²` operator fields is the sum of the `L²` inner products of
their columns.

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
