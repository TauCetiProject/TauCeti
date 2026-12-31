/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.OperatorFourier.Basic
public import TauCeti.Topology.Algebra.Module.Trace
import TauCeti.Analysis.InnerProductSpace.Trace.Free

/-!
# Parseval's identity for operator-valued Fourier coefficients

Let `G` be a compact group and let `models` be a skeleton of its unitary dual. For `f` and `g` in
`L²(G)` this file proves

`⟪f, g⟫ = ∑ i, dim i * trace ((fourierCoeff f)† ∘ fourierCoeff g)` and
`‖f‖ ^ 2 = ∑ i, dim i * ‖fourierCoeff f‖_HS ^ 2`,

where `‖·‖_HS` is the Hilbert–Schmidt norm. These are the coordinate-free forms of the Parseval
identities for the Peter–Weyl basis: the matrix entries of the Fourier coefficient of `f` are, up
to the factor `√(dim i)`, the Peter–Weyl coefficients of the reflection `y ↦ f y⁻¹`.

## Main statements

* `TauCeti.peterWeylCoeff_compMeasurePreserving_inv`: the comparison with Peter–Weyl coefficients.
* `TauCeti.hasSum_dim_mul_trace_adjoint_fourierCoeff_comp`: the polarized Parseval identity.
* `TauCeti.hasSum_dim_mul_sq_hilbertSchmidtNorm_fourierCoeff` and
  `TauCeti.tsum_dim_mul_sq_hilbertSchmidtNorm_fourierCoeff`: **Parseval's identity.**

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC (2016), §5.3.
-/

public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace TauCeti

variable {𝕜 G ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Fourier coefficients and Peter–Weyl coefficients.** The Peter–Weyl coefficient of the
reflection `y ↦ f y⁻¹` at the position `(a, b)` of a model is `√(dim)` times the entry
`⟪e_b, fourierCoeff f e_a⟫` of the operator-valued Fourier coefficient of `f`. -/
theorem peterWeylCoeff_compMeasurePreserving_inv (models : ι → IrrepModel 𝕜 G)
    (f : Lp 𝕜 2 (haarProb G)) (x : Σ i, Fin (models i).dim × Fin (models i).dim) :
    peterWeylCoeff models
        (Lp.compMeasurePreserving Inv.inv (Measure.measurePreserving_inv (haarProb G)) f) x =
      (Real.sqrt (models x.1).dim : 𝕜) *
        ⟪(models x.1).basis x.2.2, (models x.1).fourierCoeff f ((models x.1).basis x.2.1)⟫_𝕜 := by
  rw [peterWeylCoeff_def,
    (models x.1).inner_fourierCoeff_apply ((Lp.memLp f).integrable one_le_two),
    ← integral_const_mul, ← integral_inv_eq_self]
  refine integral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_inv (haarProb G)).quasiMeasurePreserving.ae
    (Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_inv (haarProb G)))] with y hy
  rw [hy]
  simp only [Function.comp_apply, inv_inv, ContRepresentation.matrixCoeff_apply, map_mul,
    RCLike.conj_ofReal, inner_conj_symm]
  ring

variable [IsAlgClosed 𝕜] {models : ι → IrrepModel 𝕜 G}

/-- **Polarized Parseval identity.** The `L²` inner product of `f` and `g` is the sum over a
skeleton of the unitary dual of the Hilbert–Schmidt pairings `trace (A† ∘ B)` of their Fourier
coefficients, weighted by the dimensions. -/
theorem hasSum_dim_mul_trace_adjoint_fourierCoeff_comp (h : IsIrrepSkeleton models)
    (f g : Lp 𝕜 2 (haarProb G)) :
    HasSum (fun i ↦ ((models i).dim : 𝕜) *
        traceCLM 𝕜 _ (ContinuousLinearMap.adjoint ((models i).fourierCoeff f) ∘L
          (models i).fourierCoeff g))
      ⟪f, g⟫_𝕜 := by
  have hinv := Measure.measurePreserving_inv (haarProb G)
  have hsum := hasSum_conj_peterWeylCoeff_mul_peterWeylCoeff h
    (Lp.compMeasurePreserving Inv.inv hinv f) (Lp.compMeasurePreserving Inv.inv hinv g)
  rw [show ⟪Lp.compMeasurePreserving Inv.inv hinv f, Lp.compMeasurePreserving Inv.inv hinv g⟫_𝕜 =
    ⟪f, g⟫_𝕜 from (Lp.compMeasurePreservingₗᵢ 𝕜 Inv.inv hinv).inner_map_map f g] at hsum
  refine hsum.sigma fun i ↦ ?_
  have hd : (Real.sqrt (models i).dim : 𝕜) * Real.sqrt (models i).dim = (models i).dim := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), RCLike.ofReal_natCast]
  convert hasSum_fintype _ using 1
  rw [Fintype.sum_prod_type, traceCLM_apply, ContinuousLinearMap.toLinearMap_comp,
    ← ContinuousLinearMap.adjoint_toLinearMap,
    LinearMap.trace_adjoint_comp_eq_sum_inner (models i).basis, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [ContinuousLinearMap.coe_coe]
  rw [← (models i).basis.sum_inner_mul_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [peterWeylCoeff_compMeasurePreserving_inv, peterWeylCoeff_compMeasurePreserving_inv, map_mul,
    RCLike.conj_ofReal, inner_conj_symm, ← hd]
  ring

/-- **Parseval's identity for operator-valued Fourier coefficients.** The squared `L²` norm of `f`
is the sum of the squared Hilbert–Schmidt norms of its Fourier coefficients over a skeleton of the
unitary dual, weighted by the dimensions. -/
theorem hasSum_dim_mul_sq_hilbertSchmidtNorm_fourierCoeff (h : IsIrrepSkeleton models)
    (f : Lp 𝕜 2 (haarProb G)) :
    HasSum (fun i ↦ ((models i).dim : ℝ) * ((models i).fourierCoeff f).hilbertSchmidtNorm ^ 2)
      (‖f‖ ^ 2) := by
  refine (RCLike.hasSum_ofReal 𝕜).1 ?_
  have hsum := hasSum_dim_mul_trace_adjoint_fourierCoeff_comp h f f
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at hsum
  refine hsum.congr_fun fun i ↦ ?_
  rw [traceCLM_apply, ContinuousLinearMap.toLinearMap_comp,
    ← ContinuousLinearMap.adjoint_toLinearMap,
    LinearMap.trace_adjoint_comp_self_eq_sum_norm_apply_sq _ (models i).basis,
    ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_sum _ (models i).basis, RCLike.ofReal_mul,
    RCLike.ofReal_natCast]
  rfl

/-- **Parseval's identity for operator-valued Fourier coefficients** (`tsum` form). -/
theorem tsum_dim_mul_sq_hilbertSchmidtNorm_fourierCoeff (h : IsIrrepSkeleton models)
    (f : Lp 𝕜 2 (haarProb G)) :
    ∑' i, ((models i).dim : ℝ) * ((models i).fourierCoeff f).hilbertSchmidtNorm ^ 2 = ‖f‖ ^ 2 :=
  (hasSum_dim_mul_sq_hilbertSchmidtNorm_fourierCoeff h f).tsum_eq

end TauCeti
