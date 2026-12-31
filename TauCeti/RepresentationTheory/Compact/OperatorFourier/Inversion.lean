/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.OperatorFourier.Parseval
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Convolution
public import TauCeti.RepresentationTheory.Continuous.TraceCoefficient
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Trace

/-!
# Fourier inversion for coefficients of the regular representation

Let `G` be a compact group, let `𝕜` be an algebraically closed `RCLike` field, and let `models` be
a skeleton of the unitary dual of `G` over `𝕜`. A coefficient `x ↦ ⟪u, L_x v⟫` of the left regular
representation on `L²(G)`, where `(L_x v) y = v (x⁻¹ * y)`, is a continuous function. This file
proves that it is the sum of its Fourier series

`⟪u, L_x v⟫ = ∑ i, dim i * trace ((fourierCoeff u)† ∘ fourierCoeff v ∘ rep x⁻¹)`,

absolutely and uniformly in `x`. Every convolution `f ⋆ g` of functions in `L²(G)` is such a
coefficient, read at `x⁻¹`, so it is continuous and is recovered at every point from its Fourier
coefficients `fourierCoeff g ∘ fourierCoeff f`
(`TauCeti.IrrepModel.fourierCoeff_mconvolution_of_memLp_two`).

The field must be algebraically closed because the result rests on Parseval's identity, hence on
Schur orthogonality: over `ℝ` the weights `dim i` are wrong for irreducible representations whose
commutant is larger than `ℝ`. Neither second countability of `G` nor measurability of the
multiplication `G × G → G` for the product `σ`-algebra is assumed.

## Main statements

* `TauCeti.hasSum_dim_smul_traceCoeff_adjoint_fourierCoeff_comp`: the Fourier series of a
  coefficient of the regular representation converges to it in `C(G, 𝕜)`.
* `TauCeti.summable_norm_dim_smul_traceCoeff_adjoint_fourierCoeff_comp`: that series is absolutely
  convergent in the supremum norm.
* `TauCeti.hasSum_dim_mul_trace_fourierCoeff_comp`: **Fourier inversion for a convolution** of
  two `L²` functions, at every point.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC (2016), §5.3.
-/

public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {𝕜 G ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

namespace TauCeti

/-! ### Coefficients of the regular representation -/

section RegularCoefficient

variable [IsAlgClosed 𝕜] {models : ι → IrrepModel 𝕜 G}

/-- Pointwise form of Fourier inversion: Parseval's identity for `u` and the translate `L_x v`. -/
private theorem hasSum_dim_mul_traceCoeff_apply (h : IsIrrepSkeleton models)
    (u v : Lp 𝕜 2 (haarProb G)) (x : G) :
    HasSum (fun i ↦ ((models i).dim : 𝕜) *
        ContRepresentation.traceCoeff (models i).rep (models i).continuous_rep
          (ContinuousLinearMap.adjoint ((models i).fourierCoeff u) ∘L (models i).fourierCoeff v) x)
      ⟪u, leftRegularLp 𝕜 G x v⟫_𝕜 := by
  simpa only [IrrepModel.fourierCoeff_leftRegularLp, ContRepresentation.traceCoeff_apply,
    ContinuousLinearMap.comp_assoc] using
    hasSum_dim_mul_trace_adjoint_fourierCoeff_comp h u (leftRegularLp 𝕜 G x v)

omit [IsAlgClosed 𝕜] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- A trace coefficient of `A† ∘ B` is bounded by the product of Hilbert–Schmidt norms. -/
private theorem norm_traceCoeff_adjoint_comp_apply_le (m : IrrepModel 𝕜 G)
    (A B : EuclideanSpace 𝕜 (Fin m.dim) →L[𝕜] EuclideanSpace 𝕜 (Fin m.dim)) (x : G) :
    ‖ContRepresentation.traceCoeff m.rep m.continuous_rep
        (ContinuousLinearMap.adjoint A ∘L B) x‖ ≤ A.hilbertSchmidtNorm * B.hilbertSchmidtNorm := by
  have hB : (B ∘L m.rep x⁻¹).hilbertSchmidtNorm = B.hilbertSchmidtNorm :=
    B.hilbertSchmidtNorm_comp_coisometry _ fun v ↦ by
      rw [m.isUnitary.adjoint_eq_inv, m.isUnitary.norm_map]
  rw [← hB, ContRepresentation.traceCoeff_apply, ContinuousLinearMap.comp_assoc]
  exact ContinuousLinearMap.norm_traceCLM_adjoint_comp_le _ _

/-- **Absolute convergence of the Fourier series of a regular coefficient**, in the supremum norm
of `C(G, 𝕜)`, for an algebraically closed `𝕜`. -/
theorem summable_norm_dim_smul_traceCoeff_adjoint_fourierCoeff_comp (h : IsIrrepSkeleton models)
    (u v : Lp 𝕜 2 (haarProb G)) :
    Summable fun i ↦ ‖((models i).dim : 𝕜) •
      ContRepresentation.traceCoeff (models i).rep (models i).continuous_rep
        (ContinuousLinearMap.adjoint ((models i).fourierCoeff u) ∘L
          (models i).fourierCoeff v)‖ := by
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    ((hasSum_dim_mul_sq_hilbertSchmidtNorm_fourierCoeff h u).summable.add
      (hasSum_dim_mul_sq_hilbertSchmidtNorm_fourierCoeff h v).summable)
  have hu := ((models i).fourierCoeff u).hilbertSchmidtNorm_nonneg
  have hv := ((models i).fourierCoeff v).hilbertSchmidtNorm_nonneg
  rw [norm_smul, RCLike.norm_natCast, ← mul_add]
  refine mul_le_mul_of_nonneg_left (((ContinuousMap.norm_le _ (mul_nonneg hu hv)).2
    (norm_traceCoeff_adjoint_comp_apply_le _ _ _)).trans ?_) (Nat.cast_nonneg _)
  nlinarith [two_mul_le_add_sq ((models i).fourierCoeff u).hilbertSchmidtNorm
    ((models i).fourierCoeff v).hilbertSchmidtNorm]

/-- **Fourier inversion for coefficients of the regular representation.** For an algebraically
closed `𝕜` and `u`, `v` in `L²(G)`, the continuous function `x ↦ ⟪u, L_x v⟫` is the uniformly
convergent sum of the functions
`x ↦ dim i * trace ((fourierCoeff u)† ∘ fourierCoeff v ∘ rep x⁻¹)`. -/
theorem hasSum_dim_smul_traceCoeff_adjoint_fourierCoeff_comp (h : IsIrrepSkeleton models)
    (u v : Lp 𝕜 2 (haarProb G)) :
    HasSum (fun i ↦ ((models i).dim : 𝕜) •
        ContRepresentation.traceCoeff (models i).rep (models i).continuous_rep
          (ContinuousLinearMap.adjoint ((models i).fourierCoeff u) ∘L (models i).fourierCoeff v))
      (⟨fun x ↦ ⟪u, leftRegularLp 𝕜 G x v⟫_𝕜,
        continuous_const.inner (continuous_leftRegularLp_apply v)⟩ : C(G, 𝕜)) := by
  have hsum := (summable_norm_dim_smul_traceCoeff_adjoint_fourierCoeff_comp h u v).of_norm.hasSum
  convert hsum using 1
  ext x
  refine (hasSum_dim_mul_traceCoeff_apply h u v x).unique ?_
  simpa only [ContinuousMap.evalCLM_apply, smul_apply, smul_eq_mul] using
    hsum.mapL (ContinuousMap.evalCLM 𝕜 x)

end RegularCoefficient

/-! ### Convolutions of `L²` functions -/

section Convolution

variable {f g : G → 𝕜}

/-- **Fourier inversion for a convolution.** For an algebraically closed `𝕜` and `f`, `g` in
`L²(G)`, the convolution `f ⋆ g` is at every point `x` the sum of
`dim i * trace (fourierCoeff g ∘ fourierCoeff f ∘ rep x)`. -/
theorem hasSum_dim_mul_trace_fourierCoeff_comp [IsAlgClosed 𝕜] {models : ι → IrrepModel 𝕜 G}
    (h : IsIrrepSkeleton models) (hf : MemLp f 2 (haarProb G)) (hg : MemLp g 2 (haarProb G))
    (x : G) :
    HasSum (fun i ↦ ((models i).dim : 𝕜) * traceCLM 𝕜 _
        ((models i).fourierCoeff g ∘L (models i).fourierCoeff f ∘L (models i).rep x))
      ((f ⋆ₘ[haarProb G] g) x) := by
  rw [mconvolution_apply_eq_inner_leftRegular hf hg, Measure.leftRegular_apply,
    ← leftRegularLp_apply]
  refine (hasSum_dim_mul_traceCoeff_apply h _ _ x⁻¹).congr_fun fun i ↦ ?_
  rw [ContRepresentation.traceCoeff_apply, inv_inv,
    (models i).fourierCoeff_congr_ae hg.conj_comp_inv.coeFn_toLp,
    (models i).fourierCoeff_congr_ae hf.coeFn_toLp, IrrepModel.fourierCoeff_conj_comp_inv,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

end Convolution

end TauCeti
