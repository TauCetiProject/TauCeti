/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.OperatorFourier.Parseval
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Convolution
public import TauCeti.RepresentationTheory.Continuous.TraceCoefficient
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace

/-!
# Fourier inversion for coefficients of the regular representation

Let `G` be a compact group and let `models` be a skeleton of its unitary dual. A coefficient
`x ↦ ⟪u, L_x v⟫` of the left regular representation on `L²(G)`, where `(L_x v) y = v (x⁻¹ * y)`, is
a continuous function. This file proves that it is the sum of its Fourier series

`⟪u, L_x v⟫ = ∑ i, dim i * trace ((fourierCoeff u)† ∘ fourierCoeff v ∘ rep x⁻¹)`,

absolutely and uniformly in `x`. Every convolution `f ⋆ g` of functions in `L²(G)` is such a
coefficient, read at `x⁻¹`, so it is continuous, its Fourier coefficients are
`fourierCoeff g ∘ fourierCoeff f`, and it is recovered from them at every point.

Neither second countability of `G` nor measurability of the multiplication `G × G → G` for the
product `σ`-algebra is assumed.

## Main statements

* `TauCeti.hasSum_dim_smul_traceCoeff_adjoint_fourierCoeff_comp`: the Fourier series of a
  coefficient of the regular representation converges to it in `C(G, 𝕜)`.
* `TauCeti.summable_norm_dim_smul_traceCoeff_adjoint_fourierCoeff_comp`: that series is absolutely
  convergent in the supremum norm.
* `TauCeti.IrrepModel.fourierCoeff_mconvolution_of_memLp_two`: the convolution identity for `L²`
  functions on an arbitrary compact group.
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
  rw [← hB, ContinuousLinearMap.hilbertSchmidtNorm_eq_frobenius,
    ContinuousLinearMap.hilbertSchmidtNorm_eq_frobenius, ContRepresentation.traceCoeff_apply,
    ContinuousLinearMap.comp_assoc, traceCLM_apply, ContinuousLinearMap.toLinearMap_comp,
    ← ContinuousLinearMap.adjoint_toLinearMap]
  exact UnitarilyInvariantSeminorm.norm_trace_adjoint_comp_le _ _

/-- **Absolute convergence of the Fourier series of a regular coefficient**, in the supremum norm
of `C(G, 𝕜)`. -/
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

/-- **Fourier inversion for coefficients of the regular representation.** For `u` and `v` in
`L²(G)`, the continuous function `x ↦ ⟪u, L_x v⟫` is the uniformly convergent sum of the functions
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
  exact (hasSum_dim_mul_traceCoeff_apply h u v x).unique
    (hsum.mapL (ContinuousMap.evalCLM 𝕜 x))

end RegularCoefficient

/-! ### Convolutions of `L²` functions -/

section Convolution

variable {f g : G → 𝕜}

/-- A convolution of `L²` functions is a coefficient of the regular representation at the inverse:
`(f ⋆ g) x = ⟪g', L_{x⁻¹} f⟫` with `g' y = conj (g y⁻¹)`. -/
private theorem mconvolution_apply_eq_inner (hf : MemLp f 2 (haarProb G))
    (hg : MemLp g 2 (haarProb G)) (x : G) :
    (f ⋆ₘ[haarProb G] g) x =
      ⟪hg.conj_comp_inv.toLp _, leftRegularLp 𝕜 G x⁻¹ (hf.toLp f)⟫_𝕜 := by
  rw [mconvolution_apply_eq_inner_leftRegular hf hg, Measure.leftRegular_apply, leftRegularLp_apply]

/-- Convolving with a matrix coefficient of the model evaluates the Fourier coefficient. -/
private theorem convolutionCLM_inner_rep_apply (m : IrrepModel 𝕜 G)
    (w v : EuclideanSpace 𝕜 (Fin m.dim)) {φ : C(G, 𝕜)} (hφ : ∀ x, φ x = ⟪w, m.rep x v⟫_𝕜)
    (hf : MemLp f 2 (haarProb G)) (z : G) :
    convolutionCLM φ (hf.toLp f) z = ⟪w, m.rep z (m.fourierCoeff f v)⟫_𝕜 := by
  have hz : ⟪w, m.rep z (m.fourierCoeff f v)⟫_𝕜 = ⟪m.rep z⁻¹ w, m.fourierCoeff f v⟫_𝕜 := by
    simpa using (m.isUnitary.inner_map_left z⁻¹ w (m.fourierCoeff f v)).symm
  rw [hz, m.inner_fourierCoeff_apply (hf.integrable one_le_two), convolutionCLM_apply_apply]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy, hφ, mul_comm, m.isUnitary.inner_map_left z⁻¹, inv_inv, map_mul]
  rfl

/-- **Convolution becomes composition, in the reverse order**, for `L²` functions on an arbitrary
compact group. -/
theorem IrrepModel.fourierCoeff_mconvolution_of_memLp_two (m : IrrepModel 𝕜 G)
    (hf : MemLp f 2 (haarProb G)) (hg : MemLp g 2 (haarProb G)) :
    m.fourierCoeff (f ⋆ₘ[haarProb G] g) = m.fourierCoeff g ∘L m.fourierCoeff f := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left 𝕜 fun w ↦ ?_
  let φ : C(G, 𝕜) := ⟨fun x ↦ ⟪w, m.rep x v⟫_𝕜,
    continuous_const.inner (m.continuous_rep.clm_apply continuous_const)⟩
  have hφ (x : G) : φ x = ⟪w, m.rep x v⟫_𝕜 := rfl
  set F := hf.toLp f
  set g' := hg.conj_comp_inv.toLp _
  have hint : Integrable (fun x ↦ φ x • leftRegularLp 𝕜 G x F) (haarProb G) :=
    integrable_continuousMap G ⟨_, φ.continuous.smul (continuous_leftRegularLp_apply F)⟩
  calc ⟪w, m.fourierCoeff (f ⋆ₘ[haarProb G] g) v⟫_𝕜
      = ∫ x, (f ⋆ₘ[haarProb G] g) x * φ x⁻¹ ∂haarProb G :=
        m.inner_fourierCoeff_apply (integrable_continuousMap G
          ⟨_, hf.continuous_mconvolution hg⟩) w v
    _ = ∫ x, ⟪g', φ x • leftRegularLp 𝕜 G x F⟫_𝕜 ∂haarProb G := by
        rw [← integral_inv_eq_self]
        simp only [mconvolution_apply_eq_inner hf hg, inv_inv, inner_smul_right, mul_comm, F, g']
    _ = ⟪g', convolutionOperator φ F⟫_𝕜 := by
        rw [integral_inner hint, convolutionOperator_apply_eq_integral_leftRegularLp]
    _ = ∫ z, g z⁻¹ * ⟪w, m.rep z (m.fourierCoeff f v)⟫_𝕜 ∂haarProb G := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hg.conj_comp_inv.coeFn_toLp, coeFn_convolutionOperator φ F] with z hz hzF
        rw [hz, hzF, convolutionCLM_inner_rep_apply m w v hφ hf z, RCLike.inner_apply,
          RCLike.conj_conj, mul_comm]
    _ = ⟪w, (m.fourierCoeff g ∘L m.fourierCoeff f) v⟫_𝕜 := by
        rw [ContinuousLinearMap.comp_apply, m.inner_fourierCoeff_apply (hg.integrable one_le_two),
          ← integral_inv_eq_self]
        simp only [inv_inv]

/-- **Fourier inversion for a convolution.** For `f` and `g` in `L²(G)`, the convolution `f ⋆ g` is
at every point `x` the sum of `dim i * trace (fourierCoeff g ∘ fourierCoeff f ∘ rep x)`. -/
theorem hasSum_dim_mul_trace_fourierCoeff_comp [IsAlgClosed 𝕜] {models : ι → IrrepModel 𝕜 G}
    (h : IsIrrepSkeleton models) (hf : MemLp f 2 (haarProb G)) (hg : MemLp g 2 (haarProb G))
    (x : G) :
    HasSum (fun i ↦ ((models i).dim : 𝕜) * traceCLM 𝕜 _
        ((models i).fourierCoeff g ∘L (models i).fourierCoeff f ∘L (models i).rep x))
      ((f ⋆ₘ[haarProb G] g) x) := by
  rw [mconvolution_apply_eq_inner hf hg]
  refine (hasSum_dim_mul_traceCoeff_apply h _ _ x⁻¹).congr_fun fun i ↦ ?_
  rw [ContRepresentation.traceCoeff_apply, inv_inv,
    (models i).fourierCoeff_congr_ae hg.conj_comp_inv.coeFn_toLp,
    (models i).fourierCoeff_congr_ae hf.coeFn_toLp, IrrepModel.fourierCoeff_conj_comp_inv,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

end Convolution

end TauCeti
