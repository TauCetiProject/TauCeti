/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ComplexLinear
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ExternalTensor.BundleDistribution
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.RealToComplex

/-!
# External tensor products of distributional sections of complex vector bundles

Let `M` and `N` be manifolds without boundary modelled on finite-dimensional real inner product
spaces, and let `V` over `M` and `W` over `N` be smooth complex vector bundles of finite rank. For
distributional sections `S` of `V` and `T` of `W` (`TauCeti.BundleDistribution`), the external
tensor product `S ⊠ T` of `TauCeti.BundleDistribution.externalTensorProduct` treats `V` and `W` as
real bundles, and is a distributional section of the bundle with fibre `V x ⊗[ℝ] W y`. This file
constructs the **complex external tensor product** `S ⊠_ℂ T`
(`TauCeti.BundleDistribution.externalTensorProductComplex`), a distributional section of the
complex external tensor product bundle, with fibre `V x ⊗[ℂ] W y`. It is the image `q (S ⊠ T)` of
`S ⊠ T` under the quotient map `q : v ⊗ w ↦ v ⊗ w` from the real to the complex tensor product
(`TauCeti.externalTensorToComplexCLM`), and it is complex-bilinear in `S` and `T` for the action
of complex scalars through the fibres (`TauCeti.BundleDistribution.constSMulCLM`).

**The complex-linear extension.** A distributional section `u` of a complex bundle is a real
functional on tests, the real part of exactly one complex-linear functional `u_ℂ`
(`TauCeti.BundleDistribution.extendComplexCLM`). The functionals `S_ℂ` and `T_ℂ` are
complex-valued distributional sections of `V` and `W`, and

`(S ⊠_ℂ T)_ℂ = ½ q (S_ℂ ⊠ T_ℂ)`

(`TauCeti.BundleDistribution.extendComplexCLM_externalTensorProductComplex`). To see this, write
`T_ℂ = T - i (i T)`, where the inner `i` acts on the fibres and the outer one on the values. Since
`q (v ⊗ i w) = i q (v ⊗ w)`, this gives `q (S ⊠ T_ℂ) = R` for `R = (S ⊠_ℂ T)_ℂ`. Expanding `S_ℂ`
in the same way gives `q (S_ℂ ⊠ T_ℂ) = R - i (i R)`, which is `2 R` since `R` is complex-linear. The
argument applies to any complex-bilinear bundle map in place of `q`
(`TauCeti.BundleDistribution.extendComplexCLM_mapCLM_externalTensorProduct`).

**The wave front set.** The wave front set of a real functional is symmetric, and that of `u` is
`WF(u_ℂ) ∪ -WF(u_ℂ)`, so the bound `WF(S ⊠_ℂ T) ⊆ WF(S) ⊠ WF(T)` forgets on which side the covectors
lie. The formula for the complex-linear extension gives the one-sided bound

`WF((S ⊠_ℂ T)_ℂ) ⊆ WF(S_ℂ) ⊠ WF(T_ℂ)`

(`TauCeti.BundleDistribution.waveFrontSet_extendComplexCLM_externalTensorProductComplex_subset`),
for the tensor cone `TauCeti.BundleDistribution.tensorCone`. This is Hörmander's bound for the
tensor product of complex distributions (Hörmander I, Theorem 8.2.9), for distributional sections of
complex vector bundles.

## Main declarations

* `TauCeti.BundleDistribution.externalTensorProductComplex`: the complex external tensor product.
* `TauCeti.BundleDistribution.extendComplexCLM_externalTensorProductComplex`:
  `(S ⊠_ℂ T)_ℂ = ½ q (S_ℂ ⊠ T_ℂ)`, and
  `TauCeti.BundleDistribution.extendComplexCLM_mapCLM_externalTensorProduct`: the same for a
  complex-bilinear bundle map `ψ` in place of `q`.
* `TauCeti.BundleDistribution.constSMulCLM_externalTensorProductComplex`,
  `TauCeti.BundleDistribution.externalTensorProductComplex_constSMulCLM`: complex homogeneity.
* `TauCeti.BundleDistribution.waveFrontSet_externalTensorProductComplex_subset`,
  `TauCeti.BundleDistribution.waveFrontSet_extendComplexCLM_externalTensorProductComplex_subset`:
  the bounds for the wave front sets.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 5.1.1 (the tensor product of distributions), §6.3 (distributions with
  values in complex vector bundles) and Theorem 8.2.9 (the wave front set of a tensor product).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, Theorem 4.6.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold CompactConvergenceCLM TensorProduct

namespace TauCeti.BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [MeasurableSpace E] [BorelSpace E]
  {E' H' N : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N] [SigmaCompactSpace N]
  [MeasurableSpace E'] [BorelSpace E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {W : N → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)]
  [∀ y, IsScalarTower ℝ ℂ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [VectorBundle ℂ F' W] [ContMDiffVectorBundle ∞ F' W J]

/-! ### Complex-bilinear bundle maps

A smooth bundle map `ψ` from the real external tensor product `V ⊠ W` to a complex bundle `U` which
is complex-bilinear, `ψ (c v ⊗ w) = c ψ (v ⊗ w) = ψ (v ⊗ c w)`, pulls the complex scalars acting on
the fibres of `V` and `W` out of `S ⊠ T`. -/

section Bilinear

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {U : M × N → Type*} [TopologicalSpace (TotalSpace G U)]
  [∀ p, AddCommGroup (U p)] [∀ p, Module ℝ (U p)] [∀ p, Module ℂ (U p)]
  [∀ p, IsScalarTower ℝ ℂ (U p)] [∀ p, TopologicalSpace (U p)]
  [∀ p, IsTopologicalAddGroup (U p)] [∀ p, ContinuousSMul ℝ (U p)]
  [FiberBundle G U] [VectorBundle ℝ G U] [VectorBundle ℂ G U]
  [ContMDiffVectorBundle ∞ G U (I.prodWithLp J)]
  {ψ : ∀ p, ExternalTensor ℝ V W p →L[ℝ] U p}
  (hψ : ContMDiff (I.prodWithLp J)
    ((I.prodWithLp J).prod 𝓘(ℝ, ProjectiveTensor ℝ F F' →L[ℝ] G)) ∞
    (fun p ↦ TotalSpace.mk' (ProjectiveTensor ℝ F F' →L[ℝ] G)
      (E := fun p ↦ ExternalTensor ℝ V W p →L[ℝ] U p) p (ψ p)))
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

omit [∀ y, Module ℂ (W y)] [∀ y, IsScalarTower ℝ ℂ (W y)] [VectorBundle ℂ F' W] in
/-- If `ψ (c v ⊗ w) = c ψ (v ⊗ w)`, then `ψ ((c S) ⊠ T) = c ψ (S ⊠ T)`, where `c` acts through the
fibres. -/
theorem mapCLM_externalTensorProduct_mapCLM_fiberSMulCLM_left {c : ℂ}
    (hc : ∀ (p : M × N) (v : V p.1) (w : W p.2),
      ψ p ((c • v) ⊗ₜ w : ExternalTensor ℝ V W p) = c • ψ p (v ⊗ₜ w : ExternalTensor ℝ V W p))
    (S : BundleDistribution I M F V 𝕜) (T : BundleDistribution J N F' W 𝕜) :
    mapCLM hψ ((mapCLM (contMDiff_fiberSMulCLM F V c) S).externalTensorProduct T) =
      mapCLM (contMDiff_fiberSMulCLM G U c) (mapCLM hψ (S.externalTensorProduct T)) := by
  have key := externalTensorProduct_mapCLM_mapCLM (S := S) (T := T)
    (contMDiff_fiberSMulCLM F V c)
    (contMDiff_id_endomorphism (𝕜 := ℝ) (I := J) (n := ∞) (F₁ := F') (V := W))
  rw [mapCLM_id] at key
  rw [key, mapCLM_comp, mapCLM_comp]
  refine mapCLM_congr _ _ (fun p ↦ ContinuousLinearMap.coe_injective <|
    ExternalTensor.linearMap_ext fun v w ↦ ?_) _
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ExternalTensor.mapL_tmul, fiberSMulCLM_apply,
    ContinuousLinearMap.id_apply, hc, fiberSMulCLM_apply]

omit [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℂ F V] in
/-- If `ψ (v ⊗ c w) = c ψ (v ⊗ w)`, then `ψ (S ⊠ (c T)) = c ψ (S ⊠ T)`, where `c` acts through the
fibres. -/
theorem mapCLM_externalTensorProduct_mapCLM_fiberSMulCLM_right {c : ℂ}
    (hc : ∀ (p : M × N) (v : V p.1) (w : W p.2),
      ψ p (v ⊗ₜ (c • w) : ExternalTensor ℝ V W p) = c • ψ p (v ⊗ₜ w : ExternalTensor ℝ V W p))
    (S : BundleDistribution I M F V 𝕜) (T : BundleDistribution J N F' W 𝕜) :
    mapCLM hψ (S.externalTensorProduct (mapCLM (contMDiff_fiberSMulCLM F' W c) T)) =
      mapCLM (contMDiff_fiberSMulCLM G U c) (mapCLM hψ (S.externalTensorProduct T)) := by
  have key := externalTensorProduct_mapCLM_mapCLM (S := S) (T := T)
    (contMDiff_id_endomorphism (𝕜 := ℝ) (I := I) (n := ∞) (F₁ := F) (V := V))
    (contMDiff_fiberSMulCLM F' W c)
  rw [mapCLM_id] at key
  rw [key, mapCLM_comp, mapCLM_comp]
  refine mapCLM_congr _ _ (fun p ↦ ContinuousLinearMap.coe_injective <|
    ExternalTensor.linearMap_ext fun v w ↦ ?_) _
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ExternalTensor.mapL_tmul, fiberSMulCLM_apply,
    ContinuousLinearMap.id_apply, hc, fiberSMulCLM_apply]

/-- **The complex-linear extension of a complex-bilinear image of an external tensor product.** If
`ψ` is complex-bilinear, then `(ψ (S ⊠ T))_ℂ = ½ ψ (S_ℂ ⊠ T_ℂ)`. -/
theorem extendComplexCLM_mapCLM_externalTensorProduct
    (hl : ∀ (p : M × N) (v : V p.1) (w : W p.2),
      ψ p ((Complex.I • v) ⊗ₜ w : ExternalTensor ℝ V W p) =
        Complex.I • ψ p (v ⊗ₜ w : ExternalTensor ℝ V W p))
    (hr : ∀ (p : M × N) (v : V p.1) (w : W p.2),
      ψ p (v ⊗ₜ (Complex.I • w) : ExternalTensor ℝ V W p) =
        Complex.I • ψ p (v ⊗ₜ w : ExternalTensor ℝ V W p))
    (S : BundleDistribution I M F V) (T : BundleDistribution J N F' W) :
    extendComplexCLM (mapCLM hψ (S.externalTensorProduct T)) =
      (2⁻¹ : ℂ) • mapCLM hψ
        (externalTensorProduct (extendComplexCLM S : BundleDistribution I M F V ℂ)
          (extendComplexCLM T : BundleDistribution J N F' W ℂ)) := by
  -- Let `R = (ψ (S ⊠ T))_ℂ`. Expanding `T_ℂ = T - i (i T)` gives `ψ (S ⊠ T_ℂ) = R`, and expanding
  -- `S_ℂ` in the same way gives `ψ (S_ℂ ⊠ T_ℂ) = R - i (i R) = 2 R`.
  rw [extendComplexCLM_eq_add_smul_mapCLM S, add_externalTensorProduct, smul_externalTensorProduct,
    map_add, mapCLM_smul, mapCLM_externalTensorProduct_mapCLM_fiberSMulCLM_left hψ hl,
    extendComplexCLM_eq_add_smul_mapCLM T, externalTensorProduct_add, externalTensorProduct_smul,
    map_add, mapCLM_smul, mapCLM_externalTensorProduct_mapCLM_fiberSMulCLM_right hψ hr,
    externalTensorProduct_algebraMap_postcomp, mapCLM_postcomp,
    ← extendComplexCLM_eq_add_smul_mapCLM, extendComplexCLM_add_smul_mapCLM, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

end Bilinear

/-! ### The complex external tensor product -/

variable (S : BundleDistribution I M F V) (T : BundleDistribution J N F' W)

/-- **The complex external tensor product of distributional sections** `S` of a complex bundle `V`
over `M` and `T` of a complex bundle `W` over `N`: the distributional section `S ⊠_ℂ T` of the
complex external tensor product bundle over `M × N`, with fibre `V x ⊗[ℂ] W y`, which is the image
of the real external tensor product `S ⊠ T` under the quotient map `v ⊗ w ↦ v ⊗ w`. Its
complex-linear extension is `½ q (S_ℂ ⊠ T_ℂ)`
(`TauCeti.BundleDistribution.extendComplexCLM_externalTensorProductComplex`). -/
def externalTensorProductComplex :
    BundleDistribution (I.prodWithLp J) (M × N) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) :=
  mapCLM contMDiff_externalTensorToComplexCLM (S.externalTensorProduct T)

/-- The defining formula of `TauCeti.BundleDistribution.externalTensorProductComplex`. -/
theorem externalTensorProductComplex_eq_mapCLM :
    S.externalTensorProductComplex T =
      mapCLM contMDiff_externalTensorToComplexCLM (S.externalTensorProduct T) :=
  (rfl)

/-- **The complex-linear extension of a complex external tensor product** is
`(S ⊠_ℂ T)_ℂ = ½ q (S_ℂ ⊠ T_ℂ)`, for the quotient map `q : v ⊗ w ↦ v ⊗ w` from the real to the
complex external tensor product. -/
theorem extendComplexCLM_externalTensorProductComplex :
    extendComplexCLM (S.externalTensorProductComplex T) =
      (2⁻¹ : ℂ) • mapCLM (contMDiff_externalTensorToComplexCLM (I := I) (J := J) (F := F) (F' := F')
          (V := V) (W := W))
        (externalTensorProduct (V := V) (W := W) (𝕜 := ℂ) (extendComplexCLM S)
          (extendComplexCLM T)) := by
  refine (congrArg extendComplexCLM (externalTensorProductComplex_eq_mapCLM S T)).trans ?_
  apply extendComplexCLM_mapCLM_externalTensorProduct
  · exact fun p v w ↦ externalTensorToComplexCLM_smul_tmul p Complex.I v w
  · exact fun p v w ↦ externalTensorToComplexCLM_tmul_smul p Complex.I v w

/-! ### Complex bilinearity -/

variable {S T}

/-- The complex external tensor product is additive in the first factor. -/
@[simp]
theorem add_externalTensorProductComplex (S' : BundleDistribution I M F V) :
    (S + S').externalTensorProductComplex T =
      S.externalTensorProductComplex T + S'.externalTensorProductComplex T := by
  simp only [externalTensorProductComplex_eq_mapCLM, add_externalTensorProduct, map_add]

/-- The complex external tensor product is additive in the second factor. -/
@[simp]
theorem externalTensorProductComplex_add (T' : BundleDistribution J N F' W) :
    S.externalTensorProductComplex (T + T') =
      S.externalTensorProductComplex T + S.externalTensorProductComplex T' := by
  simp only [externalTensorProductComplex_eq_mapCLM, externalTensorProduct_add, map_add]

/-- The complex external tensor product is complex-homogeneous in the first factor. -/
@[simp]
theorem constSMulCLM_externalTensorProductComplex (c : ℂ) :
    (constSMulCLM c S).externalTensorProductComplex T =
      constSMulCLM c (S.externalTensorProductComplex T) := by
  rw [constSMulCLM_eq_mapCLM, constSMulCLM_eq_mapCLM, externalTensorProductComplex_eq_mapCLM,
    externalTensorProductComplex_eq_mapCLM]
  exact mapCLM_externalTensorProduct_mapCLM_fiberSMulCLM_left _
    (fun p v w ↦ externalTensorToComplexCLM_smul_tmul p c v w) S T

/-- The complex external tensor product is complex-homogeneous in the second factor. -/
@[simp]
theorem externalTensorProductComplex_constSMulCLM (c : ℂ) :
    S.externalTensorProductComplex (constSMulCLM c T) =
      constSMulCLM c (S.externalTensorProductComplex T) := by
  rw [constSMulCLM_eq_mapCLM, constSMulCLM_eq_mapCLM, externalTensorProductComplex_eq_mapCLM,
    externalTensorProductComplex_eq_mapCLM]
  exact mapCLM_externalTensorProduct_mapCLM_fiberSMulCLM_right _
    (fun p v w ↦ externalTensorToComplexCLM_tmul_smul p c v w) S T

variable (S T)

/-- The complex external tensor product with zero on the left vanishes. -/
@[simp]
theorem zero_externalTensorProductComplex :
    (0 : BundleDistribution I M F V).externalTensorProductComplex T = 0 := by
  rw [externalTensorProductComplex_eq_mapCLM, zero_externalTensorProduct, map_zero]

/-- The complex external tensor product with zero on the right vanishes. -/
@[simp]
theorem externalTensorProductComplex_zero :
    S.externalTensorProductComplex (0 : BundleDistribution J N F' W) = 0 := by
  rw [externalTensorProductComplex_eq_mapCLM, externalTensorProduct_zero, map_zero]

/-! ### The wave front set -/

/-- **The wave front set of a complex external tensor product**, as a real functional, lies in the
tensor cone `WF(S) ⊠ WF(T)` (Hörmander I, Theorem 8.2.9). -/
theorem waveFrontSet_externalTensorProductComplex_subset :
    BundleTest.waveFrontSet (I.prodWithLp J) (S.externalTensorProductComplex T) ⊆
      tensorCone (BundleTest.waveFrontSet I S) (BundleTest.waveFrontSet J T) :=
  externalTensorProductComplex_eq_mapCLM S T ▸ (waveFrontSet_mapCLM_subset _ _).trans
    (waveFrontSet_externalTensorProduct_subset S T)

/-- **The one-sided bound for the wave front set of a complex external tensor product**
(Hörmander I, Theorem 8.2.9, for distributional sections of complex vector bundles). The wave front
set of the complex-linear extension of `S ⊠_ℂ T` lies in the tensor cone of those of the
complex-linear extensions `S_ℂ` and `T_ℂ`, which need not be symmetric under `ξ ↦ -ξ`. -/
theorem waveFrontSet_extendComplexCLM_externalTensorProductComplex_subset :
    BundleTest.waveFrontSet (I.prodWithLp J)
        (extendComplexCLM (S.externalTensorProductComplex T)) ⊆
      tensorCone (BundleTest.waveFrontSet I (extendComplexCLM S))
        (BundleTest.waveFrontSet J (extendComplexCLM T)) := by
  rw [extendComplexCLM_externalTensorProductComplex]
  exact (BundleTest.waveFrontSet_smul_subset _ _).trans <| (waveFrontSet_mapCLM_subset _ _).trans <|
    waveFrontSet_externalTensorProduct_subset _ _

end TauCeti.BundleDistribution
