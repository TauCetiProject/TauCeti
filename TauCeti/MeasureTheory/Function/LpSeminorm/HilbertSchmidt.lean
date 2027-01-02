/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Bilinear
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.TwoSlotInner
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# The pointwise Hilbert–Schmidt norm of an `Lᵖ` operator field

On a finite-dimensional source the Hilbert–Schmidt norm is continuous for the operator norm and
bounded by a multiple of it. Hence the pointwise Hilbert–Schmidt norm of an operator field in
`Lᵖ` is in `Lᵖ`. For `p = 2`, `MeasureTheory.MemLp.integrable_sq` then gives the integrability of
`x ↦ ‖U x‖_HS²`. The same holds for the Hilbert–Schmidt size of a field of bilinear maps whose
two input spaces are finite-dimensional.

## Main statements

* `MeasureTheory.MemLp.hilbertSchmidtNorm`: if `U ∈ Lᵖ`, then `x ↦ ‖U x‖_HS` is in `Lᵖ`.
* `MeasureTheory.MemLp.sqrt_bilinearHilbertSchmidtEnergy`: if a field `T` of bilinear maps is in
  `Lᵖ` for the operator norm, then its Hilbert–Schmidt size `x ↦ (∑_{i,j} ‖T x eᵢ e'ⱼ‖²)^{1/2}` is
  in `Lᵖ`.
* `MeasureTheory.MemLp.sqrt_half_bilinearHilbertSchmidtEnergy`: the same for the normalized size
  `x ↦ (½ ∑_{i,j} ‖T x eᵢ e'ⱼ‖²)^{1/2}`.
* `MeasureTheory.MemLp.integrable_bilinearHilbertSchmidtInner`: the two-slot Hilbert–Schmidt inner
  product of two fields of bilinear maps in conjugate `Lᵖ` spaces is integrable.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α 𝕜 V W : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜] [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  {p : ℝ≥0∞} {U : α → V →L[𝕜] W}

/-- If an operator field with finite-dimensional source is in `Lᵖ` for the operator norm, then its
pointwise Hilbert–Schmidt norm is in `Lᵖ`. -/
theorem MemLp.hilbertSchmidtNorm (hU : MemLp U p μ) :
    letI := FiniteDimensional.completeSpace 𝕜 V
    MemLp (fun x ↦ (U x).hilbertSchmidtNorm) p μ := by
  let := FiniteDimensional.completeSpace 𝕜 V
  refine hU.of_le_mul (c := (ContinuousLinearMap.id 𝕜 V).hilbertSchmidtNorm)
    (ContinuousLinearMap.continuous_hilbertSchmidtNorm.comp_aestronglyMeasurable
      hU.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (U x).hilbertSchmidtNorm_nonneg, mul_comm]
  simpa only [ContinuousLinearMap.comp_id] using
    (U x).hilbertSchmidtNorm_comp_le_left_of_finiteDimensional (ContinuousLinearMap.id 𝕜 V)

/-- If a field of bilinear maps with finite-dimensional inputs is in `Lᵖ` for the operator norm,
then its pointwise Hilbert–Schmidt size, the square root of
`ContinuousLinearMap.bilinearHilbertSchmidtEnergy`, is in `Lᵖ`. -/
theorem MemLp.sqrt_bilinearHilbertSchmidtEnergy {V₂ : Type*} [NormedAddCommGroup V₂]
    [InnerProductSpace 𝕜 V₂] [FiniteDimensional 𝕜 V₂] {T : α → V →L[𝕜] V₂ →L[𝕜] W}
    (hT : MemLp T p μ) : MemLp (fun x ↦ √(T x).bilinearHilbertSchmidtEnergy) p μ := by
  -- `hT` is stated for the topology of the space of continuous linear maps, which agrees with the
  -- norm topology only up to unfolding; `by exact` lets the two instances unify.
  refine MemLp.of_le_mul (F := V →L[𝕜] V₂ →L[𝕜] W) (by exact hT)
    (c := √(Module.finrank 𝕜 V * Module.finrank 𝕜 V₂))
    ((Real.continuous_sqrt.comp ContinuousLinearMap.continuous_bilinearHilbertSchmidtEnergy
      ).comp_aestronglyMeasurable hT.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (norm_nonneg (T x)),
    ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (T x).bilinearHilbertSchmidtEnergy_le_finrank_mul_finrank_mul_sq_norm

/-- If a field of bilinear maps with finite-dimensional inputs is in `Lᵖ` for the operator norm,
then its normalized Hilbert–Schmidt size, the square root of half of
`ContinuousLinearMap.bilinearHilbertSchmidtEnergy`, is in `Lᵖ`. For a two-form this is the size
`(∑_{j<k} ‖T x eⱼ eₖ‖²)^{1/2}`. -/
theorem MemLp.sqrt_half_bilinearHilbertSchmidtEnergy {V₂ : Type*} [NormedAddCommGroup V₂]
    [InnerProductSpace 𝕜 V₂] [FiniteDimensional 𝕜 V₂] {T : α → V →L[𝕜] V₂ →L[𝕜] W}
    (hT : MemLp T p μ) : MemLp (fun x ↦ √(2⁻¹ * (T x).bilinearHilbertSchmidtEnergy)) p μ := by
  simpa only [Real.sqrt_mul (inv_nonneg.2 zero_le_two)] using
    hT.sqrt_bilinearHilbertSchmidtEnergy.const_mul √2⁻¹

/-- The two-slot Hilbert–Schmidt inner product of two fields of bilinear maps in conjugate `Lᵖ`
spaces, for instance of two square integrable ones, is integrable. -/
theorem MemLp.integrable_bilinearHilbertSchmidtInner {V V₂ W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V₂]
    [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {T T' : α → V →L[ℝ] V₂ →L[ℝ] W} (hT : MemLp T p μ) (hT' : MemLp T' q μ) :
    Integrable (fun x ↦ (T x).bilinearHilbertSchmidtInner (T' x)) μ := by
  have hn : MemLp (fun x ↦ ‖T x‖) p μ :=
    MemLp.norm (E := V →L[ℝ] V₂ →L[ℝ] W) hT
  have hn' : MemLp (fun x ↦ ‖T' x‖) q μ :=
    MemLp.norm (E := V →L[ℝ] V₂ →L[ℝ] W) hT'
  have hmul : Integrable (fun x ↦ ‖T x‖ * ‖T' x‖) μ := by
    simpa only [Pi.mul_def] using hn.integrable_mul hn'
  refine (hmul.const_mul (Module.finrank ℝ V * Module.finrank ℝ V₂ : ℝ)).mono' ?_
    (ae_of_all _ fun x ↦ ContinuousLinearMap.abs_bilinearHilbertSchmidtInner_le (T x) (T' x))
  exact ContinuousLinearMap.continuous_bilinearHilbertSchmidtInner.comp_aestronglyMeasurable
    (hT.aestronglyMeasurable.prodMk hT'.aestronglyMeasurable)

end MeasureTheory
