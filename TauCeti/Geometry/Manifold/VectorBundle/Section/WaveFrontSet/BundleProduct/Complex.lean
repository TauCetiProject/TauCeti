/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleProduct
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ComplexLinear
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct.RealToComplex
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.OfSection

/-!
# Products of distributional sections of complex vector bundles

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space,
and let `V` and `W` be smooth complex vector bundles of finite rank over `M`. The product `S T` of
distributional sections `S` of `V` and `T` of `W` of `TauCeti.BundleDistribution.bundleProduct`
treats `V` and `W` as real bundles: it is a distributional section of the bundle with fibre
`V x ⊗[ℝ] W x`, and it needs that no covector of the wave front set of `S` is opposite to one of
the wave front set of `T`. This file constructs the product as a distributional section of the
**complex tensor product bundle**, with fibre `V x ⊗[ℂ] W x`
(`TauCeti.BundleDistribution.bundleProductComplex`), under Hörmander's condition for complex
distributions, which is weaker.

**Hörmander's condition.** A distributional section `u` of a complex bundle
(`TauCeti.BundleDistribution`) is a real functional on tests, the real part of exactly one
complex-linear functional `u_ℂ` (`TauCeti.BundleDistribution.extendComplexCLM`), and
`WF(u) = WF(u_ℂ) ∪ -WF(u_ℂ)`. The set `WF(u)` is symmetric under `ξ ↦ -ξ`, so `S` and `T` have no
opposite covectors only if their wave front sets are disjoint. The condition imposed here is that
`S_ℂ` and `T_ℂ` have no opposite covectors
(`TauCeti.BundleDistribution.NoOppositeCovectors`). It holds, for instance, when both wave front
sets `WF(S_ℂ)` and `WF(T_ℂ)` lie in the same closed cone containing no two opposite covectors, as
for the square of the boundary value `(x + i 0)⁻¹` on the real line.

**The product.** Let `q : v ⊗ w ↦ v ⊗ w` be the quotient map from the real to the complex tensor
product (`TauCeti.tensorToComplexCLM`). Under this condition `S_ℂ` and `T_ℂ`, which are
complex-valued distributional sections of `V` and `W`, have a product `S_ℂ T_ℂ` with values in
the real tensor product. Since `q (i v ⊗ w) = i q (v ⊗ w)`, the functional `q (S_ℂ T_ℂ)` is
complex-linear, and `S T` is the distributional section with

`(S T)_ℂ = ½ q (S_ℂ T_ℂ)`

(`TauCeti.BundleDistribution.extendComplexCLM_bundleProductComplex`). The factor `½` is the right
one: if `S` and `T` themselves have no opposite covectors, then `S T` is the image under `q` of
their product as sections of real bundles
(`TauCeti.BundleDistribution.bundleProductComplex_eq_mapCLM_bundleProduct`). In particular the
product of smooth sections is their pointwise complex tensor product
(`TauCeti.BundleDistribution.ofSection_bundleProductComplex_ofSection`). The product is
complex-bilinear, and its wave front set obeys the one-sided bound

`WF((S T)_ℂ) ⊆ {(x, ξ + η) | ξ ∈ Σ_x(S_ℂ) ∪ {0}, η ∈ Σ_x(T_ℂ) ∪ {0}}`,

where `Σ_x(u)` is the set of covectors `ξ` at `x` with `(x, ξ) ∈ WF(u)`
(`TauCeti.BundleDistribution.waveFrontSet_extendComplexCLM_bundleProductComplex_subset`).

## Main declarations

* `TauCeti.BundleDistribution.bundleProductComplex`: the product `S T`, a distributional section of
  the complex tensor product bundle.
* `TauCeti.BundleDistribution.extendComplexCLM_bundleProductComplex`: `(S T)_ℂ = ½ q (S_ℂ T_ℂ)`.
* `TauCeti.BundleDistribution.bundleProductComplex_eq_mapCLM_bundleProduct`: the comparison with the
  product for real bundles.
* `TauCeti.BundleDistribution.bundleProductComplex_add_left`,
  `TauCeti.BundleDistribution.bundleProductComplex_sum_left`,
  `TauCeti.BundleDistribution.bundleProductComplex_constSMulCLM_left` and their mirrors: complex
  bilinearity.
* `TauCeti.BundleDistribution.waveFrontSet_extendComplexCLM_bundleProductComplex_subset`,
  `TauCeti.BundleDistribution.singularSupport_bundleProductComplex_subset`: the bounds for the wave
  front set and the singular support.
* `TauCeti.BundleDistribution.ofSection_bundleProductComplex`,
  `TauCeti.BundleDistribution.bundleProductComplex_ofSection`: products with smooth sections.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions with values in complex vector bundles) and Theorem 8.2.10
  (the product of distributions and its wave front set).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, Theorem 6.1.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold CompactConvergenceCLM TensorProduct Pointwise

namespace TauCeti.BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [VectorBundle ℂ F' W] [ContMDiffVectorBundle ∞ F' W I]
  {S S' : BundleDistribution I M F V} {T T' : BundleDistribution I M F' W}

/-! ### Hörmander's condition for complex-linear extensions -/

/-- Hörmander's condition for the complex-linear extensions persists under addition in the first
factor. -/
theorem NoOppositeCovectors.extendComplexCLM_add_left
    (h : NoOppositeCovectors (extendComplexCLM S) (extendComplexCLM T))
    (h' : NoOppositeCovectors (extendComplexCLM S') (extendComplexCLM T)) :
    NoOppositeCovectors (extendComplexCLM (S + S'))
      (extendComplexCLM T) :=
  map_add (extendComplexCLM (V := V)) S S' ▸ h.add_left h'

/-- Hörmander's condition for the complex-linear extensions persists under addition in the second
factor. -/
theorem NoOppositeCovectors.extendComplexCLM_add_right
    (h : NoOppositeCovectors (extendComplexCLM S) (extendComplexCLM T))
    (h' : NoOppositeCovectors (extendComplexCLM S) (extendComplexCLM T')) :
    NoOppositeCovectors (extendComplexCLM S)
      (extendComplexCLM (T + T')) :=
  (h.symm.extendComplexCLM_add_left h'.symm).symm

/-- Hörmander's condition for the complex-linear extensions persists under complex multiples of the
first factor. -/
theorem NoOppositeCovectors.extendComplexCLM_constSMulCLM_left
    (h : NoOppositeCovectors (extendComplexCLM S) (extendComplexCLM T)) (c : ℂ) :
    NoOppositeCovectors (extendComplexCLM (constSMulCLM c S))
      (extendComplexCLM T) :=
  extendComplexCLM_constSMulCLM c S ▸ h.smul_left c

/-- Hörmander's condition for the complex-linear extensions persists under complex multiples of the
second factor. -/
theorem NoOppositeCovectors.extendComplexCLM_constSMulCLM_right
    (h : NoOppositeCovectors (extendComplexCLM S) (extendComplexCLM T)) (c : ℂ) :
    NoOppositeCovectors (extendComplexCLM S)
      (extendComplexCLM (constSMulCLM c T)) :=
  (h.symm.extendComplexCLM_constSMulCLM_left c).symm

variable [I.Boundaryless]

/-- Hörmander's condition for the complex-linear extensions passes to finite sums in the first
factor. -/
theorem NoOppositeCovectors.extendComplexCLM_sum_left {ι : Type*} (s : Finset ι)
    {S : ι → BundleDistribution I M F V}
    (h : ∀ i, NoOppositeCovectors (extendComplexCLM (S i)) (extendComplexCLM T)) :
    NoOppositeCovectors (extendComplexCLM (∑ i ∈ s, S i)) (extendComplexCLM T) :=
  (map_sum (extendComplexCLM (V := V)) S s).symm ▸ NoOppositeCovectors.sum_left s h

/-- Hörmander's condition for the complex-linear extensions passes to finite sums in the second
factor. -/
theorem NoOppositeCovectors.extendComplexCLM_sum_right {ι : Type*} (s : Finset ι)
    {T : ι → BundleDistribution I M F' W}
    (h : ∀ i, NoOppositeCovectors (extendComplexCLM S) (extendComplexCLM (T i))) :
    NoOppositeCovectors (extendComplexCLM S) (extendComplexCLM (∑ i ∈ s, T i)) :=
  (NoOppositeCovectors.extendComplexCLM_sum_left s fun i ↦ (h i).symm).symm

variable [LindelofSpace M]

/-- If two distributional sections of complex bundles have no opposite covectors, neither do their
complex-linear extensions, whose wave front sets are smaller. The converse fails. -/
theorem NoOppositeCovectors.extendComplexCLM_extendComplexCLM (h : NoOppositeCovectors S T) :
    NoOppositeCovectors (extendComplexCLM S) (extendComplexCLM T) :=
  noOppositeCovectors_iff.2 fun x ξ hξ hξ' ↦ noOppositeCovectors_iff.1 h x ξ
    (waveFrontSet_extendComplexCLM_subset S hξ) (waveFrontSet_extendComplexCLM_subset T hξ')

variable [MeasurableSpace E] [BorelSpace E]
  [∀ x, TopologicalSpace (V x ⊗[ℝ] W x)] [∀ x, IsModuleTopology ℝ (V x ⊗[ℝ] W x)]
  [∀ x, TopologicalSpace (V x ⊗[ℂ] W x)] [∀ x, IsModuleTopology ℂ (V x ⊗[ℂ] W x)]

/-! ### Complex scalars through the quotient map -/

section Quotient

variable {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
  {S : BundleDistribution I M F V 𝕜} {T : BundleDistribution I M F' W 𝕜}

/-- In the complex tensor product, complex scalars acting on the fibres pull out of the first
factor: `q ((c S) T) = c q (S T)`. -/
theorem mapCLM_tensorToComplexCLM_mapCLM_fiberSMulCLM_left (h : NoOppositeCovectors S T) (c : ℂ)
    (h' : NoOppositeCovectors (mapCLM (contMDiff_fiberSMulCLM F V c) S) T) :
    mapCLM contMDiff_tensorToComplexCLM
        ((mapCLM (contMDiff_fiberSMulCLM F V c) S).bundleProduct T h') =
      mapCLM (contMDiff_fiberSMulCLM (ProjectiveTensor ℂ F F') (fun x ↦ V x ⊗[ℂ] W x) c)
        (mapCLM contMDiff_tensorToComplexCLM (S.bundleProduct T h)) := by
  rw [bundleProduct_mapCLM_left h, mapCLM_comp, mapCLM_comp]
  exact mapCLM_congr _ _ (fun x ↦ ContinuousLinearMap.coe_injective <|
    TensorProduct.ext' fun v w ↦ by simp [TensorProduct.smul_tmul']) _

/-- In the complex tensor product, complex scalars acting on the fibres pull out of the second
factor: `q (S (c T)) = c q (S T)`. -/
theorem mapCLM_tensorToComplexCLM_mapCLM_fiberSMulCLM_right (h : NoOppositeCovectors S T) (c : ℂ)
    (h' : NoOppositeCovectors S (mapCLM (contMDiff_fiberSMulCLM F' W c) T)) :
    mapCLM contMDiff_tensorToComplexCLM
        (S.bundleProduct (mapCLM (contMDiff_fiberSMulCLM F' W c) T) h') =
      mapCLM (contMDiff_fiberSMulCLM (ProjectiveTensor ℂ F F') (fun x ↦ V x ⊗[ℂ] W x) c)
        (mapCLM contMDiff_tensorToComplexCLM (S.bundleProduct T h)) := by
  rw [bundleProduct_mapCLM_right h, mapCLM_comp, mapCLM_comp]
  exact mapCLM_congr _ _ (fun x ↦ ContinuousLinearMap.coe_injective <|
    TensorProduct.ext' fun v w ↦ by simp) _

end Quotient

/-! ### The product -/

variable (S T) in
/-- **The product of distributional sections of complex bundles** (Hörmander I, Theorem 8.2.10, for
distributional sections of complex vector bundles). Let `S` and `T` be distributional sections of
complex vector bundles `V` and `W` such that no covector `(x, ξ)` of the wave front set of the
complex-linear extension `S_ℂ` has its opposite `(x, -ξ)` in the wave front set of `T_ℂ`. Then
`S T` is the distributional section of the complex tensor product bundle `V ⊗_ℂ W` with
complex-linear extension `½ q (S_ℂ T_ℂ)`, for the quotient map `q : v ⊗ w ↦ v ⊗ w` from the real to
the complex tensor product (`TauCeti.BundleDistribution.extendComplexCLM_bundleProductComplex`). If
`S` and `T` themselves have no opposite covectors, it is the image `q (S T)` of their product as
distributional sections of real bundles
(`TauCeti.BundleDistribution.bundleProductComplex_eq_mapCLM_bundleProduct`). -/
def bundleProductComplex
    (h : NoOppositeCovectors (extendComplexCLM S) (extendComplexCLM T)) :
    BundleDistribution I M (ProjectiveTensor ℂ F F') (fun x ↦ V x ⊗[ℂ] W x) :=
  Complex.reCLM.postcompCompactConvergenceCLM _
    ((2⁻¹ : ℂ) • mapCLM contMDiff_tensorToComplexCLM (bundleProduct _ _ h))

/-- The product depends only on the distributional sections, not on the proof that their
complex-linear extensions have no opposite covectors: a rewriting rule for its factors. -/
theorem bundleProductComplex_congr {S₁ : BundleDistribution I M F V}
    {T₁ : BundleDistribution I M F' W} (hS : S = S₁) (hT : T = T₁)
    (h : NoOppositeCovectors (extendComplexCLM S) (extendComplexCLM T)) :
    S.bundleProductComplex T h = S₁.bundleProductComplex T₁ (hS ▸ hT ▸ h) := by
  subst hS hT
  rfl

variable (h : NoOppositeCovectors (extendComplexCLM S) (extendComplexCLM T))

/-- **The complex-linear extension of a product** is `(S T)_ℂ = ½ q (S_ℂ T_ℂ)`, for the quotient map
`q : v ⊗ w ↦ v ⊗ w` from the real to the complex tensor product. This determines `S T`
(`TauCeti.BundleDistribution.extendComplexCLM_injective`). -/
theorem extendComplexCLM_bundleProductComplex :
    extendComplexCLM (S.bundleProductComplex T h) =
      (2⁻¹ : ℂ) • mapCLM contMDiff_tensorToComplexCLM (bundleProduct _ _ h) := by
  refine (eq_extendComplexCLM fun τ ↦ ?_).symm
  -- Multiplication by `i` on the fibres pulls out of the first factor `S_ℂ`, where it is
  -- multiplication of the values by `i`.
  have hI := mapCLM_tensorToComplexCLM_mapCLM_fiberSMulCLM_left h Complex.I
    (h.mapCLM_left (contMDiff_fiberSMulCLM F V Complex.I))
  rw [bundleProduct_congr (mapCLM_fiberSMulCLM_extendComplexCLM _ S) rfl, bundleProduct_smul_left h,
    mapCLM_smul] at hI
  have hτ := DFunLike.congr_fun hI τ
  rw [mapCLM_apply (contMDiff_fiberSMulCLM _ _ _), _root_.smul_apply, smul_eq_mul] at hτ
  rw [_root_.smul_apply, _root_.smul_apply, ← hτ, smul_eq_mul, smul_eq_mul]
  ring

/-- Expanding the first factor: `q ((A - i (i A)) B) = R - i (i R)` for `R = q (A B)`. -/
private theorem mapCLM_bundleProduct_add_smul_left {A : BundleDistribution I M F V ℂ}
    {B : BundleDistribution I M F' W ℂ} (h : NoOppositeCovectors A B)
    (h' : NoOppositeCovectors
      (A + (-Complex.I) • mapCLM (contMDiff_fiberSMulCLM F V Complex.I) A) B) :
    mapCLM contMDiff_tensorToComplexCLM (bundleProduct _ _ h') =
      mapCLM contMDiff_tensorToComplexCLM (A.bundleProduct B h) +
        (-Complex.I) • mapCLM
          (contMDiff_fiberSMulCLM (ProjectiveTensor ℂ F F') (fun x ↦ V x ⊗[ℂ] W x) Complex.I)
            (mapCLM contMDiff_tensorToComplexCLM (A.bundleProduct B h)) := by
  have hI := h.mapCLM_left (contMDiff_fiberSMulCLM F V Complex.I)
  rw [bundleProduct_add_left h (hI.smul_left _), bundleProduct_smul_left hI, map_add, mapCLM_smul,
    mapCLM_tensorToComplexCLM_mapCLM_fiberSMulCLM_left h]

/-- Expanding the second factor: `q (A (B - i (i B))) = R - i (i R)` for `R = q (A B)`. -/
private theorem mapCLM_bundleProduct_add_smul_right {A : BundleDistribution I M F V ℂ}
    {B : BundleDistribution I M F' W ℂ} (h : NoOppositeCovectors A B)
    (h' : NoOppositeCovectors A
      (B + (-Complex.I) • mapCLM (contMDiff_fiberSMulCLM F' W Complex.I) B)) :
    mapCLM contMDiff_tensorToComplexCLM (bundleProduct _ _ h') =
      mapCLM contMDiff_tensorToComplexCLM (A.bundleProduct B h) +
        (-Complex.I) • mapCLM
          (contMDiff_fiberSMulCLM (ProjectiveTensor ℂ F F') (fun x ↦ V x ⊗[ℂ] W x) Complex.I)
            (mapCLM contMDiff_tensorToComplexCLM (A.bundleProduct B h)) := by
  have hI := h.mapCLM_right (contMDiff_fiberSMulCLM F' W Complex.I)
  rw [bundleProduct_add_right h (hI.smul_right _), bundleProduct_smul_right hI, map_add,
    mapCLM_smul, mapCLM_tensorToComplexCLM_mapCLM_fiberSMulCLM_right h]

omit h in
/-- **Comparison with the product for real bundles.** If the distributional sections `S` and `T`
themselves have no opposite covectors, then their product is the image of their product as
distributional sections of real bundles under the quotient map from the real to the complex tensor
product. -/
theorem bundleProductComplex_eq_mapCLM_bundleProduct (h : NoOppositeCovectors S T) :
    S.bundleProductComplex T h.extendComplexCLM_extendComplexCLM =
      mapCLM contMDiff_tensorToComplexCLM (S.bundleProduct T h) := by
  have h₀ : NoOppositeCovectors
      (((algebraMapCLM ℝ ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ S)
      (((algebraMapCLM ℝ ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ T) :=
    noOppositeCovectors_algebraMap_postcomp_iff.2 h
  have hT : NoOppositeCovectors
      (((algebraMapCLM ℝ ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ S)
      (extendComplexCLM T) :=
    noOppositeCovectors_iff.2 fun x ξ hξ hξ' ↦ noOppositeCovectors_iff.1 h x ξ
      (BundleTest.waveFrontSet_algebraMap_postcomp (𝕜' := ℂ) S ▸ hξ)
      (waveFrontSet_extendComplexCLM_subset T hξ')
  refine extendComplexCLM_injective ?_
  -- Let `R = (q (S T))_ℂ`. Expanding `T_ℂ = T - i (i T)` gives `q (S T_ℂ) = R`, and expanding
  -- `S_ℂ` in the same way gives `q (S_ℂ T_ℂ) = R - i (i R) = 2 R`.
  have hR : mapCLM contMDiff_tensorToComplexCLM (bundleProduct _ _ hT) =
      extendComplexCLM (mapCLM contMDiff_tensorToComplexCLM (S.bundleProduct T h)) := by
    rw [bundleProduct_congr rfl (extendComplexCLM_eq_add_smul_mapCLM T) hT,
      mapCLM_bundleProduct_add_smul_right h₀, bundleProduct_algebraMap_postcomp h,
      mapCLM_postcomp, extendComplexCLM_eq_add_smul_mapCLM (mapCLM _ _)]
  rw [extendComplexCLM_bundleProductComplex,
    bundleProduct_congr (extendComplexCLM_eq_add_smul_mapCLM S) rfl,
    mapCLM_bundleProduct_add_smul_left hT, hR, two_inv_smul_extendComplexCLM_add_smul_mapCLM]

/-! ### Complex bilinearity -/

/-- The product is additive in the first factor. -/
theorem bundleProductComplex_add_left
    (h' : NoOppositeCovectors (extendComplexCLM S') (extendComplexCLM T)) :
    (S + S').bundleProductComplex T (h.extendComplexCLM_add_left h') =
      S.bundleProductComplex T h + S'.bundleProductComplex T h' := by
  refine extendComplexCLM_injective ?_
  rw [map_add, extendComplexCLM_bundleProductComplex, extendComplexCLM_bundleProductComplex,
    extendComplexCLM_bundleProductComplex, bundleProduct_congr (map_add extendComplexCLM S S') rfl,
    bundleProduct_add_left h h', map_add, smul_add]

/-- The product is additive in the second factor. -/
theorem bundleProductComplex_add_right
    (h' : NoOppositeCovectors (extendComplexCLM S) (extendComplexCLM T')) :
    S.bundleProductComplex (T + T') (h.extendComplexCLM_add_right h') =
      S.bundleProductComplex T h + S.bundleProductComplex T' h' := by
  refine extendComplexCLM_injective ?_
  rw [map_add, extendComplexCLM_bundleProductComplex, extendComplexCLM_bundleProductComplex,
    extendComplexCLM_bundleProductComplex, bundleProduct_congr rfl (map_add extendComplexCLM T T'),
    bundleProduct_add_right h h', map_add, smul_add]

/-- The product is complex-homogeneous in the first factor. -/
theorem bundleProductComplex_constSMulCLM_left (c : ℂ) :
    (constSMulCLM c S).bundleProductComplex T (h.extendComplexCLM_constSMulCLM_left c) =
      constSMulCLM c (S.bundleProductComplex T h) := by
  refine extendComplexCLM_injective ?_
  rw [extendComplexCLM_constSMulCLM, extendComplexCLM_bundleProductComplex,
    extendComplexCLM_bundleProductComplex,
    bundleProduct_congr (extendComplexCLM_constSMulCLM c S) rfl, bundleProduct_smul_left h,
    mapCLM_smul, smul_comm]

/-- The product is complex-homogeneous in the second factor. -/
theorem bundleProductComplex_constSMulCLM_right (c : ℂ) :
    S.bundleProductComplex (constSMulCLM c T) (h.extendComplexCLM_constSMulCLM_right c) =
      constSMulCLM c (S.bundleProductComplex T h) := by
  refine extendComplexCLM_injective ?_
  rw [extendComplexCLM_constSMulCLM, extendComplexCLM_bundleProductComplex,
    extendComplexCLM_bundleProductComplex,
    bundleProduct_congr rfl (extendComplexCLM_constSMulCLM c T), bundleProduct_smul_right h,
    mapCLM_smul, smul_comm]

omit h in
/-- The product is additive over finite sums in the first factor. -/
theorem bundleProductComplex_sum_left {ι : Type*} (s : Finset ι)
    (S : ι → BundleDistribution I M F V)
    (h : ∀ i, NoOppositeCovectors (extendComplexCLM (S i)) (extendComplexCLM T)) :
    (∑ i ∈ s, S i).bundleProductComplex T (NoOppositeCovectors.extendComplexCLM_sum_left s h) =
      ∑ i ∈ s, (S i).bundleProductComplex T (h i) := by
  refine extendComplexCLM_injective ?_
  rw [extendComplexCLM_bundleProductComplex,
    bundleProduct_congr (map_sum extendComplexCLM S s) rfl, bundleProduct_sum_left s _ h]
  simp only [map_sum, Finset.smul_sum, extendComplexCLM_bundleProductComplex]

omit h in
/-- The product is additive over finite sums in the second factor. -/
theorem bundleProductComplex_sum_right {ι : Type*} (s : Finset ι)
    (T : ι → BundleDistribution I M F' W)
    (h : ∀ i, NoOppositeCovectors (extendComplexCLM S) (extendComplexCLM (T i))) :
    S.bundleProductComplex (∑ i ∈ s, T i) (NoOppositeCovectors.extendComplexCLM_sum_right s h) =
      ∑ i ∈ s, S.bundleProductComplex (T i) (h i) := by
  refine extendComplexCLM_injective ?_
  rw [extendComplexCLM_bundleProductComplex,
    bundleProduct_congr rfl (map_sum extendComplexCLM T s), bundleProduct_sum_right s _ h]
  simp only [map_sum, Finset.smul_sum, extendComplexCLM_bundleProductComplex]

omit h in
/-- The product with zero on the left vanishes. -/
@[simp]
theorem bundleProductComplex_zero_left
    (h : NoOppositeCovectors (extendComplexCLM (0 : BundleDistribution I M F V))
      (extendComplexCLM T)) :
    bundleProductComplex 0 T h = 0 := by
  refine extendComplexCLM_injective ?_
  rw [extendComplexCLM_bundleProductComplex, bundleProduct_congr
      (map_zero (extendComplexCLM : BundleDistribution I M F V →L[ℝ] _)) rfl,
    bundleProduct_zero_left, map_zero]
  exact (smul_zero _).trans (map_zero extendComplexCLM).symm

omit h in
/-- The product with zero on the right vanishes. -/
@[simp]
theorem bundleProductComplex_zero_right
    (h : NoOppositeCovectors (extendComplexCLM S)
      (extendComplexCLM (0 : BundleDistribution I M F' W))) :
    S.bundleProductComplex 0 h = 0 := by
  refine extendComplexCLM_injective ?_
  rw [extendComplexCLM_bundleProductComplex, bundleProduct_congr rfl
      (map_zero (extendComplexCLM : BundleDistribution I M F' W →L[ℝ] _)),
    bundleProduct_zero_right, map_zero]
  exact (smul_zero _).trans (map_zero extendComplexCLM).symm

/-! ### The wave front set of the product -/

/-- **The one-sided bound for the wave front set of a product** (Hörmander I, Theorem 8.2.10, for
distributional sections of complex vector bundles). Every covector `(x, ζ)` of the wave front set of
the complex-linear extension of `S T` is a sum `ζ = ξ + η`, where `ξ` is `0` or a covector of
`WF(S_ℂ)` at `x`, and `η` is `0` or a covector of `WF(T_ℂ)` at `x`. -/
theorem waveFrontSet_extendComplexCLM_bundleProductComplex_subset :
    BundleTest.waveFrontSet I (extendComplexCLM (S.bundleProductComplex T h)) ⊆
      {p | p.snd ∈ insert 0
          {ξ | TotalSpace.mk p.proj ξ ∈ BundleTest.waveFrontSet I (extendComplexCLM S)} +
        insert 0
          {η | TotalSpace.mk p.proj η ∈ BundleTest.waveFrontSet I (extendComplexCLM T)}} := by
  rw [extendComplexCLM_bundleProductComplex]
  exact (BundleTest.waveFrontSet_smul_subset _ _).trans <| (waveFrontSet_mapCLM_subset _ _).trans <|
    waveFrontSet_bundleProduct_subset h

/-- **The one-sided bound in a fixed cone.** If `WF(S_ℂ) ⊆ Γ₁` and `WF(T_ℂ) ⊆ Γ₂`, then the wave
front set of the complex-linear extension of the product lies in the cone `productCone Γ₁ Γ₂`. -/
theorem waveFrontSet_extendComplexCLM_bundleProductComplex_subset_productCone
    {Γ₁ Γ₂ : Set (CotangentBundle I M)}
    (hS : BundleTest.waveFrontSet I (extendComplexCLM S) ⊆ Γ₁)
    (hT : BundleTest.waveFrontSet I (extendComplexCLM T) ⊆ Γ₂) :
    BundleTest.waveFrontSet I (extendComplexCLM (S.bundleProductComplex T h)) ⊆
      productCone Γ₁ Γ₂ := by
  rw [extendComplexCLM_bundleProductComplex]
  exact (BundleTest.waveFrontSet_smul_subset _ _).trans <| (waveFrontSet_mapCLM_subset _ _).trans <|
    waveFrontSet_bundleProduct_subset_productCone h hS hT

/-- **The singular support of a product** lies in the union of those of its factors. -/
theorem singularSupport_bundleProductComplex_subset :
    BundleTest.singularSupport I (S.bundleProductComplex T h) ⊆
      BundleTest.singularSupport I S ∪ BundleTest.singularSupport I T := by
  rw [← singularSupport_extendComplexCLM, ← singularSupport_extendComplexCLM S,
    ← singularSupport_extendComplexCLM T, extendComplexCLM_bundleProductComplex]
  refine Subset.trans ?_ (singularSupport_bundleProduct_subset h)
  rw [← BundleTest.proj_image_waveFrontSet, ← BundleTest.proj_image_waveFrontSet]
  exact image_mono <| (BundleTest.waveFrontSet_smul_subset _ _).trans
    (waveFrontSet_mapCLM_subset _ _)

/-! ### Products with smooth sections -/

section OfSection

variable [SigmaCompactSpace M]

omit h in
/-- **The product with a smooth section.** The product of a smooth section `u` of `V`, viewed as a
distributional section, with a distributional section `T` of `W` is `u ⊗ T`, the image of `T` under
the bundle map `w ↦ u x ⊗ w` into the complex tensor product. -/
@[simp]
theorem ofSection_bundleProductComplex (u : Cₛ^∞⟮I; F, V⟯)
    (h : NoOppositeCovectors (extendComplexCLM (ofSection I F u)) (extendComplexCLM T)) :
    (ofSection I F u).bundleProductComplex T h =
      mapCLM (contMDiff_tensorToComplexCLM.clm_bundle_comp
        ((contMDiff_bundleTmul (IB := I) (n := ∞) (E₁ := V) (E₂ := W)).clm_bundle_apply
          u.contMDiff)) T := by
  rw [bundleProductComplex_eq_mapCLM_bundleProduct
    (noOppositeCovectors_of_waveFrontSet_eq_empty_left
      (waveFrontSet_ofSection_eq_empty u.contMDiff) T), ofSection_bundleProduct,
    mapCLM_comp]

omit h in
/-- **The product with a smooth section, on the right.** The product of a distributional section `S`
of `V` with a smooth section `u` of `W`, viewed as a distributional section, is `S ⊗ u`, the image
of `S` under the bundle map `v ↦ v ⊗ u x` into the complex tensor product. -/
@[simp]
theorem bundleProductComplex_ofSection (u : Cₛ^∞⟮I; F', W⟯)
    (h : NoOppositeCovectors (extendComplexCLM S) (extendComplexCLM (ofSection I F' u))) :
    S.bundleProductComplex (ofSection I F' u) h =
      mapCLM (contMDiff_tensorToComplexCLM.clm_bundle_comp
        (contMDiff_bundleTmulRight (V := V) u.contMDiff)) S := by
  rw [bundleProductComplex_eq_mapCLM_bundleProduct
    (noOppositeCovectors_of_waveFrontSet_eq_empty_right
      (waveFrontSet_ofSection_eq_empty u.contMDiff) S), bundleProduct_ofSection,
    mapCLM_comp]

omit h in
/-- **The product extends the tensor product of smooth sections**: the product of smooth sections
`u` of `V` and `v` of `W`, viewed as distributional sections, is the smooth section `u ⊗ v` of the
complex tensor product. -/
theorem ofSection_bundleProductComplex_ofSection (u : Cₛ^∞⟮I; F, V⟯) (v : Cₛ^∞⟮I; F', W⟯)
    (h : NoOppositeCovectors (extendComplexCLM (ofSection I F u))
      (extendComplexCLM (ofSection I F' v))) :
    (ofSection I F u).bundleProductComplex (ofSection I F' v) h =
      ofSection I (ProjectiveTensor ℂ F F') (fun x ↦ u x ⊗ₜ[ℂ] v x) := by
  rw [ofSection_bundleProductComplex,
    mapCLM_ofSection _ (v.contMDiff.continuous.locallyIntegrableSection I)]
  simp [bundleTmul_apply]

end OfSection

end TauCeti.BundleDistribution
