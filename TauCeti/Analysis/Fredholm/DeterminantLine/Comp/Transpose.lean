/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Transpose
public import TauCeti.LinearAlgebra.Determinant.Comp.Dual

/-!
# The composition law of determinant lines, the transpose and the Hilbert adjoint

For Fredholm operators `T : E → F` and `S : F → G`, the determinant line of the composite splits as
`det (S ∘ T) ≃ det T ⊗ det S` (`LinearMap.detLineCompEquiv`), and the determinant line of the
transpose `T' = ContinuousLinearMap.precomp 𝕜 T` is identified with that of `T`
(`ContinuousLinearMap.detLinePrecompEquiv`). The transpose of `S ∘ T` is `T' ∘ S'`, so there are
two ways to identify `det (S ∘ T)'` with `det T ⊗ det S`: through `det (S ∘ T)' ≃ det (S ∘ T)` and
the composition law of `S ∘ T`, or through the composition law `det (T' ∘ S') ≃ det S' ⊗ det T'`
of the transposes, followed by `det S' ≃ det S`, `det T' ≃ det T` and the exchange of the two
factors. They agree up to the sign

`(-1) ^ ((k_T + k_{ST}) (k_{ST} + k_S) + (c_T + c_{ST}) (c_{ST} + c_S))`,

where `k` and `c` are the dimensions of the kernels and cokernels
(`ContinuousLinearMap.detLineCompEquiv_detLinePrecompEquiv`).

The kernels and cokernels of the transposes are those of the algebraic dual maps
(`ContinuousLinearMap.kerPrecompEquivKerDualMap`,
`ContinuousLinearMap.cokerPrecompEquivCokerDualMap`), and these identifications commute with the
maps of the two kernel–cokernel sequences. So the statement is the one for algebraic dual maps,
`LinearMap.detLineCompEquiv_detLineDualMapEquiv`, transported along the naturality of the
composition law `LinearMap.detLineCompEquiv_detLineCongrKerCoker`.

On real Hilbert spaces the Riesz isomorphisms carry the adjoint `T†` to the transpose, and
`(S ∘ T)† = T† ∘ S†` (`ContinuousLinearMap.adjoint_comp`). The same sign then compares the
composition law with `ContinuousLinearMap.detLineAdjointEquiv`
(`ContinuousLinearMap.detLineCompEquiv_detLineAdjointEquiv`), by the naturality of the
composition law along the Riesz isomorphisms (`LinearMap.detLineCompEquiv_detLineCongr`).

## Main results

* `ContinuousLinearMap.detLineCompEquiv_detLinePrecompEquiv`: the composition law of determinant
  lines is compatible with transposes, up to the sign above.
* `ContinuousLinearMap.detLineCompEquiv_detLineAdjointEquiv`: the composition law of determinant
  lines is compatible with Hilbert adjoints, up to the same sign.

## References

* A. Zinger, *The determinant line bundle for Fredholm operators: construction, properties, and
  classification*, Math. Scand. **118** (2016), 203–268, arXiv:1304.6368 (dualization of
  determinant lines).
-/

public section

noncomputable section

open Module TensorProduct

namespace ContinuousLinearMap

section Transpose

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [T2Space E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F] [T2Space F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousSMul 𝕜 G] [T2Space G]
  {T : E →L[𝕜] F} {S : F →L[𝕜] G}

/-- The identifications of the kernels and cokernels of the transposes `S'`, `T'` and
`(S ∘ T)' = T' ∘ S'` with those of the algebraic dual maps intertwine the composition laws of the
transposes and of the dual maps. -/
private theorem detLineCompEquiv_detLineCongrKerCoker_precomp (hT : IsFredholm T)
    (hS : IsFredholm S) [FiniteDimensional 𝕜 T.ker] [FiniteDimensional 𝕜 (F ⧸ T.range)]
    [FiniteDimensional 𝕜 S.ker] [FiniteDimensional 𝕜 (G ⧸ S.range)]
    [FiniteDimensional 𝕜 (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).ker]
    [FiniteDimensional 𝕜
      (StrongDual 𝕜 E ⧸ (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range)]
    [FiniteDimensional 𝕜 (precomp 𝕜 S : StrongDual 𝕜 G →L[𝕜] StrongDual 𝕜 F).ker]
    [FiniteDimensional 𝕜
      (StrongDual 𝕜 F ⧸ (precomp 𝕜 S : StrongDual 𝕜 G →L[𝕜] StrongDual 𝕜 F).range)]
    [FiniteDimensional 𝕜 (G ⧸ (S ∘L T).range)]
    (z : ((precomp 𝕜 (S ∘L T) : StrongDual 𝕜 G →L[𝕜] StrongDual 𝕜 E) :
      StrongDual 𝕜 G →ₗ[𝕜] StrongDual 𝕜 E).detLine) :
    (S : F →ₗ[𝕜] G).dualMap.detLineCompEquiv (T : E →ₗ[𝕜] F).dualMap
        (LinearMap.detLineCongrKerCoker
          (kerPrecompEquivKerDualMap (S ∘L T) (hS.comp hT).isClosed_range)
          (cokerPrecompEquivCokerDualMap (hS.comp hT)) z) =
      TensorProduct.congr
        (LinearMap.detLineCongrKerCoker (kerPrecompEquivKerDualMap S hS.isClosed_range)
          (cokerPrecompEquivCokerDualMap hS))
        (LinearMap.detLineCongrKerCoker (kerPrecompEquivKerDualMap T hT.isClosed_range)
          (cokerPrecompEquivCokerDualMap hT))
        (((precomp 𝕜 S : StrongDual 𝕜 G →L[𝕜] StrongDual 𝕜 F) :
          StrongDual 𝕜 G →ₗ[𝕜] StrongDual 𝕜 F).detLineCompEquiv
          ((precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) :
            StrongDual 𝕜 F →ₗ[𝕜] StrongDual 𝕜 E) z) := by
  refine LinearMap.detLineCompEquiv_detLineCongrKerCoker
    ((precomp 𝕜 S : StrongDual 𝕜 G →L[𝕜] StrongDual 𝕜 F) : StrongDual 𝕜 G →ₗ[𝕜] StrongDual 𝕜 F)
    ((precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) : StrongDual 𝕜 F →ₗ[𝕜] StrongDual 𝕜 E)
    (f' := (S : F →ₗ[𝕜] G).dualMap) (g' := (T : E →ₗ[𝕜] F).dualMap)
    (kerPrecompEquivKerDualMap S hS.isClosed_range)
    (kerPrecompEquivKerDualMap (S ∘L T) (hS.comp hT).isClosed_range)
    (kerPrecompEquivKerDualMap T hT.isClosed_range) (cokerPrecompEquivCokerDualMap hS)
    (cokerPrecompEquivCokerDualMap (T := S ∘L T) (hS.comp hT))
    (cokerPrecompEquivCokerDualMap hT) ?_ ?_ ?_ ?_ ?_ z
  -- The kernel and cokernel of `(S ∘ T)'` are those of `T' ∘ S'` only up to the definitional
  -- equality `precomp (S ∘ T) = precomp T ∘ precomp S`, so `simp` does not apply the value lemmas
  -- of `kerPrecompEquivKerDualMap (S ∘L T)` and `cokerPrecompEquivCokerDualMap` for `S ∘ T` to
  -- elements of the latter; they are applied by hand.
  · ext φ x
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      Submodule.coe_inclusion, coe_kerPrecompEquivKerDualMap_apply, coe_coe]
    exact (LinearMap.congr_fun (coe_kerPrecompEquivKerDualMap_apply (S ∘L T)
      (hS.comp hT).isClosed_range (Submodule.inclusion (LinearMap.ker_le_ker_comp _
        ((precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) :
          StrongDual 𝕜 F →ₗ[𝕜] StrongDual 𝕜 E)) φ)) x).symm
  · ext φ x
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_kerCompToKer_apply,
      LinearMap.dualMap_apply, coe_coe, LinearEquiv.coe_toLinearMap,
      coe_kerPrecompEquivKerDualMap_apply, precomp_apply, toLinearMap_comp]
    exact LinearMap.congr_fun
      (coe_kerPrecompEquivKerDualMap_apply (S ∘L T) (hS.comp hT).isClosed_range φ) (S x)
  · ext φ
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearMap.kerToCoker_apply, coe_kerPrecompEquivKerDualMap_apply,
      cokerPrecompEquivCokerDualMap_mk]
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun θ ↦ ?_)
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      Submodule.mkQ_apply, cokerPrecompEquivCokerDualMap_mk, LinearMap.cokerToCokerComp_mk,
      coe_coe, precomp_apply]
    exact (cokerPrecompEquivCokerDualMap_mk (T := S ∘L T) (hS.comp hT) (θ ∘L T)).symm
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun θ ↦ ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      LinearEquiv.coe_toLinearMap, Submodule.mapQ_apply, LinearMap.id_coe, id_eq,
      cokerPrecompEquivCokerDualMap_mk]
    exact congrArg (Submodule.factor _) (cokerPrecompEquivCokerDualMap_mk (T := S ∘L T) _ θ)

/-- **The composition law of determinant lines is compatible with transposes.** For Fredholm
operators `T : E → F` and `S : F → G`, and `z` in the determinant line of the transpose
`(S ∘ T)' = T' ∘ S'`, identifying `z` with an element of `det T ⊗ det S` through
`det (S ∘ T)' ≃ det (S ∘ T) ≃ det T ⊗ det S` gives
`(-1) ^ ((k_T + k_{ST}) (k_{ST} + k_S) + (c_T + c_{ST}) (c_{ST} + c_S))` times the identification
through `det (T' ∘ S') ≃ det S' ⊗ det T' ≃ det S ⊗ det T ≃ det T ⊗ det S`, where `k` and `c`
denote the dimensions of kernels and cokernels. The kernels and cokernels of `T`, `S` and their
transposes are finite-dimensional; they are assumed as instances so that the composition laws can
be stated. -/
theorem detLineCompEquiv_detLinePrecompEquiv (hT : IsFredholm T) (hS : IsFredholm S)
    [FiniteDimensional 𝕜 T.ker] [FiniteDimensional 𝕜 (F ⧸ T.range)]
    [FiniteDimensional 𝕜 S.ker] [FiniteDimensional 𝕜 (G ⧸ S.range)]
    [FiniteDimensional 𝕜 (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).ker]
    [FiniteDimensional 𝕜
      (StrongDual 𝕜 E ⧸ (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range)]
    [FiniteDimensional 𝕜 (precomp 𝕜 S : StrongDual 𝕜 G →L[𝕜] StrongDual 𝕜 F).ker]
    [FiniteDimensional 𝕜
      (StrongDual 𝕜 F ⧸ (precomp 𝕜 S : StrongDual 𝕜 G →L[𝕜] StrongDual 𝕜 F).range)]
    (z : ((precomp 𝕜 (S ∘L T) : StrongDual 𝕜 G →L[𝕜] StrongDual 𝕜 E) :
      StrongDual 𝕜 G →ₗ[𝕜] StrongDual 𝕜 E).detLine) :
    (T : E →ₗ[𝕜] F).detLineCompEquiv (S : F →ₗ[𝕜] G) (detLinePrecompEquiv (hS.comp hT) z) =
      (-1 : 𝕜) ^ ((finrank 𝕜 T.ker + finrank 𝕜 (S ∘L T).ker) *
            (finrank 𝕜 (S ∘L T).ker + finrank 𝕜 S.ker) +
          (finrank 𝕜 (F ⧸ T.range) + finrank 𝕜 (G ⧸ (S ∘L T).range)) *
            (finrank 𝕜 (G ⧸ (S ∘L T).range) + finrank 𝕜 (G ⧸ S.range))) •
        TensorProduct.comm 𝕜 _ _ (TensorProduct.congr (detLinePrecompEquiv hS)
          (detLinePrecompEquiv hT)
          (((precomp 𝕜 S : StrongDual 𝕜 G →L[𝕜] StrongDual 𝕜 F) :
            StrongDual 𝕜 G →ₗ[𝕜] StrongDual 𝕜 F).detLineCompEquiv
            ((precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) :
              StrongDual 𝕜 F →ₗ[𝕜] StrongDual 𝕜 E) z)) := by
  have hST := hS.comp hT
  have := hST.finite_ker
  have := hST.finite_coker
  have : FiniteDimensional 𝕜 (LinearMap.ker ((S : F →ₗ[𝕜] G) ∘ₗ (T : E →ₗ[𝕜] F))) :=
    hST.finite_ker
  have : FiniteDimensional 𝕜 (G ⧸ LinearMap.range ((S : F →ₗ[𝕜] G) ∘ₗ (T : E →ₗ[𝕜] F))) :=
    Module.Finite.quotient_range_comp _ _
  -- Unfold the three transposed determinant lines into the identifications of kernels and
  -- cokernels followed by the isomorphisms for the algebraic dual maps; the latter are compared
  -- by `LinearMap.detLineCompEquiv_detLineDualMapEquiv`, the former by the naturality of the
  -- composition law.
  rw [detLinePrecompEquiv_def, detLinePrecompEquiv_def hS, detLinePrecompEquiv_def hT,
    LinearEquiv.trans_apply, TensorProduct.congr_trans, LinearEquiv.trans_apply,
    ← detLineCompEquiv_detLineCongrKerCoker_precomp hT hS]
  exact LinearMap.detLineCompEquiv_detLineDualMapEquiv (T : E →ₗ[𝕜] F) (S : F →ₗ[𝕜] G) _

end Transpose

section Hilbert

open InnerProductSpace
open scoped InnerProduct

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {T : E →L[ℝ] F} {S : F →L[ℝ] G}

/-- **The composition law of determinant lines is compatible with Hilbert adjoints.** For Fredholm
operators `T : E → F` and `S : F → G` between real Hilbert spaces, and `z` in the determinant line
of `(S ∘ T)†`, identifying `z` with an element of `det T ⊗ det S` through
`det (S ∘ T)† ≃ det (S ∘ T) ≃ det T ⊗ det S` gives
`(-1) ^ ((k_T + k_{ST}) (k_{ST} + k_S) + (c_T + c_{ST}) (c_{ST} + c_S))` times the identification
through `det (S ∘ T)† = det (T† ∘ S†) ≃ det S† ⊗ det T† ≃ det S ⊗ det T ≃ det T ⊗ det S`, where
`k` and `c` denote the dimensions of kernels and cokernels and the first step is
`ContinuousLinearMap.adjoint_comp`. The kernels and cokernels of `T`, `S` and their adjoints are
finite-dimensional; they are assumed as instances so that the composition laws can be stated. -/
theorem detLineCompEquiv_detLineAdjointEquiv (hT : IsFredholm T) (hS : IsFredholm S)
    [FiniteDimensional ℝ T.ker] [FiniteDimensional ℝ (F ⧸ T.range)]
    [FiniteDimensional ℝ S.ker] [FiniteDimensional ℝ (G ⧸ S.range)]
    [FiniteDimensional ℝ (T†).ker] [FiniteDimensional ℝ (E ⧸ (T†).range)]
    [FiniteDimensional ℝ (S†).ker] [FiniteDimensional ℝ (F ⧸ (S†).range)]
    (z : ((S ∘L T)† : G →ₗ[ℝ] E).detLine) :
    (T : E →ₗ[ℝ] F).detLineCompEquiv (S : F →ₗ[ℝ] G) (detLineAdjointEquiv (hS.comp hT) z) =
      (-1 : ℝ) ^ ((finrank ℝ T.ker + finrank ℝ (S ∘L T).ker) *
            (finrank ℝ (S ∘L T).ker + finrank ℝ S.ker) +
          (finrank ℝ (F ⧸ T.range) + finrank ℝ (G ⧸ (S ∘L T).range)) *
            (finrank ℝ (G ⧸ (S ∘L T).range) + finrank ℝ (G ⧸ S.range))) •
        TensorProduct.comm ℝ _ _ (TensorProduct.congr (detLineAdjointEquiv hS)
          (detLineAdjointEquiv hT)
          ((S† : G →ₗ[ℝ] F).detLineCompEquiv (T† : F →ₗ[ℝ] E)
            (LinearMap.detLineCongrOfEq (congrArg toLinearMap (adjoint_comp S T)) z))) := by
  have := hT.precomp.finite_ker
  have := hT.precomp.finite_coker
  have := hS.precomp.finite_ker
  have := hS.precomp.finite_coker
  -- The Riesz isomorphisms carry the composition law of the adjoints to that of the transposes
  -- (`LinearMap.detLineCompEquiv_detLineCongr`), and the transport of `z` along the commuting
  -- square of `(S ∘ T)†` is its transport along that of `T† ∘ S†`.
  have hz : ((S ∘L T)† : G →ₗ[ℝ] E).detLineCongr (toDual ℝ G).toLinearEquiv
      (toDual ℝ E).toLinearEquiv (precomp_comp_toDual (S ∘L T)) z =
        ((T† : F →ₗ[ℝ] E) ∘ₗ (S† : G →ₗ[ℝ] F)).detLineCongr (toDual ℝ G).toLinearEquiv
          (toDual ℝ E).toLinearEquiv
          (by rw [precomp_comp_toDual, adjoint_comp]; rfl)
          (LinearMap.detLineCongrOfEq (congrArg toLinearMap (adjoint_comp S T)) z) := by
    rw [LinearMap.detLineCongrOfEq_eq_detLineCongr]
    exact (LinearEquiv.congr_fun (LinearMap.detLineCongr_congr (LinearEquiv.refl_trans _).symm
      (LinearEquiv.refl_trans _).symm _ _) z).trans
        (LinearEquiv.congr_fun (LinearMap.detLineCongr_trans _ _ _ _ _ _ _) z)
  have hnat := LinearMap.detLineCompEquiv_detLineCongr (S† : G →ₗ[ℝ] F) (T† : F →ₗ[ℝ] E)
    (toDual ℝ G).toLinearEquiv
    (toDual ℝ F).toLinearEquiv (toDual ℝ E).toLinearEquiv (precomp_comp_toDual S)
    (precomp_comp_toDual T)
    (LinearMap.detLineCongrOfEq (congrArg toLinearMap (adjoint_comp S T)) z)
  have hadjS : detLineAdjointEquiv hS = ((S† : G →ₗ[ℝ] F).detLineCongr (toDual ℝ G).toLinearEquiv
      (toDual ℝ F).toLinearEquiv (precomp_comp_toDual S)).trans (detLinePrecompEquiv hS) :=
    LinearEquiv.ext (detLineAdjointEquiv_apply hS)
  have hadjT : detLineAdjointEquiv hT = ((T† : F →ₗ[ℝ] E).detLineCongr (toDual ℝ F).toLinearEquiv
      (toDual ℝ E).toLinearEquiv (precomp_comp_toDual T)).trans (detLinePrecompEquiv hT) :=
    LinearEquiv.ext (detLineAdjointEquiv_apply hT)
  rw [detLineAdjointEquiv_apply, detLineCompEquiv_detLinePrecompEquiv hT hS, hadjS, hadjT,
    TensorProduct.congr_trans, LinearEquiv.trans_apply, ← hnat, hz]
  -- The two sides differ only in the implicit target of the transport of determinant lines,
  -- `precomp (S ∘ T)` against `precomp T ∘ precomp S`, which agree definitionally.
  rfl

end Hilbert

end ContinuousLinearMap
