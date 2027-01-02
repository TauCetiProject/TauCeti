/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ConstSMul
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ExternalTensor
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ExternalTensor.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.Complex

/-!
# External tensor products of functionals on the tests of complex bundles

Let `V → M` and `W → N` be finite-rank smooth complex vector bundles over boundaryless Hausdorff
`σ`-compact real manifolds. Real functionals `S` on the bundle tests of `V` and `T` on those of `W`
are, for dual bundles `V = B*` and `W = C*`, the distribution densities with values in `B` and `C`.
Such a functional `T` is the real part of exactly one complex-linear functional,
`T_ℂ t = T t - i T (i t)` (`CompactConvergenceCLM.extendComplexCLM`).

The external tensor product `S ⊠ T` of `TauCeti.BundleTest.externalTensorProduct` treats `V` and `W`
as real bundles and is a functional on the tests of the bundle with fibre `V x ⊗[ℝ] W y`. This file
constructs the **complex external tensor product** `S ⊠_ℂ T`
(`TauCeti.BundleTest.externalTensorProductComplex`), a real functional on the tests of the complex
external tensor product bundle, with fibre `V x ⊗[ℂ] W y`. It is determined by

`(S ⊠_ℂ T)_ℂ (s ⊠ t) = S_ℂ s * T_ℂ t`

(`TauCeti.BundleTest.extendComplexCLM_externalTensorProductComplex_externalTensorComplex`), which
for the real functional itself reads

`(S ⊠_ℂ T) (s ⊠ t) = S s * T t - S (i s) * T (i t)`

(`TauCeti.BundleTest.externalTensorProductComplex_externalTensorComplex`,
`TauCeti.BundleTest.eq_externalTensorProductComplex_iff`). It is the functional
`2 (S ⊠ T) ∘ σ`, for the right inverse `σ (v ⊗ w) = (v ⊗ w - (i v) ⊗ (i w)) / 2` of the quotient map
from the real to the complex tensor product (`TauCeti.BundleTest.externalTensorOfComplexCLM`).

The complex external tensor product is complex-bilinear, for the action of a complex number `c` on
functionals by `(c T) t = T (c t)` (`CompactConvergenceCLM.precompSMulCLM`), and its support is
`supp S × supp T` (`TauCeti.BundleTest.dsupport_externalTensorProductComplex`).

For distributional sections of `V` and `W` the corresponding construction is
`TauCeti.BundleDistribution.externalTensorProductComplex`.

## Main declarations

* `TauCeti.BundleTest.externalTensorProductComplex`: the complex external tensor product.
* `TauCeti.BundleTest.extendComplexCLM_externalTensorProductComplex_externalTensorComplex`:
  `(S ⊠_ℂ T)_ℂ (s ⊠ t) = S_ℂ s * T_ℂ t`.
* `TauCeti.BundleTest.precomp_extendComplexCLM_externalTensorProductComplex`:
  `(S ⊠_ℂ T)_ℂ ∘ q = S_ℂ ⊠ T_ℂ`, for the quotient map `q` from the real to the complex external
  tensor product.
* `TauCeti.BundleTest.eq_externalTensorProductComplex_iff`,
  `TauCeti.BundleTest.eq_externalTensorProductComplex_iff_extendComplexCLM`: uniqueness.
* `TauCeti.BundleTest.dsupport_externalTensorProductComplex`: its support.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 5.1.1 (the tensor product of distributions) and §6.3 (distributions with
  values in complex vector bundles).
* C. Brouder, N. V. Dang and F. Hélein, *Continuity of the fundamental operations on
  distributions having a specified wave front set (with a counter example by Semyon Alesker)*,
  Studia Math. 232 (2016), arXiv:1409.7662v2, Theorem 4.6 (tensor products of distributions).
-/

public noncomputable section

open Bundle Set CompactConvergenceCLM
open scoped ContDiff Manifold CompactConvergenceCLM TensorProduct

namespace TauCeti.BundleTest

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)]
  [∀ y, IsScalarTower ℝ ℂ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [VectorBundle ℂ F' W] [ContMDiffVectorBundle ∞ F' W J]

/-- The **complex external tensor product** `S ⊠_ℂ T` of real functionals `S` on the bundle tests of
a complex bundle `V` over `M` and `T` on those of a complex bundle `W` over `N`: the real functional
on the bundle tests of the complex external tensor product `V ⊠ W` over `M × N` whose complex-linear
extension is `s ⊠ t ↦ S_ℂ s * T_ℂ t`
(`TauCeti.BundleTest.extendComplexCLM_externalTensorProductComplex_externalTensorComplex`). It is
`2 (S ⊠ T) ∘ σ`, where `S ⊠ T` is the external tensor product over `ℝ` and
`σ (v ⊗ w) = (v ⊗ w - (i v) ⊗ (i w)) / 2`. -/
def externalTensorProductComplex (S : BundleTest I F V →L_c[ℝ] ℝ)
    (T : BundleTest J F' W →L_c[ℝ] ℝ) :
    BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) →L_c[ℝ] ℝ :=
  (2 : ℝ) • externalTensorOfComplexCLM.precompCompactConvergenceCLM ℝ (externalTensorProduct S T)

/-- The defining formula of `TauCeti.BundleTest.externalTensorProductComplex`. -/
theorem externalTensorProductComplex_eq_smul_precomp (S : BundleTest I F V →L_c[ℝ] ℝ)
    (T : BundleTest J F' W →L_c[ℝ] ℝ) :
    externalTensorProductComplex S T =
      (2 : ℝ) • externalTensorOfComplexCLM.precompCompactConvergenceCLM ℝ
        (externalTensorProduct S T) :=
  (rfl)

/-- The complex external tensor product pairs with a test `Φ` as `2 (S ⊠ T)` does with its lift to
the real external tensor product bundle. -/
theorem externalTensorProductComplex_apply (S : BundleTest I F V →L_c[ℝ] ℝ)
    (T : BundleTest J F' W →L_c[ℝ] ℝ)
    (Φ : BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W)) :
    externalTensorProductComplex S T Φ =
      2 * externalTensorProduct S T (externalTensorOfComplexCLM Φ) := by
  rw [externalTensorProductComplex_eq_smul_precomp, _root_.smul_apply,
    ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply, smul_eq_mul]

/-- The complex external tensor product pairs with a complex external tensor product of bundle tests
as `(S ⊠_ℂ T) (s ⊠ t) = S s * T t - S (i s) * T (i t)`. -/
@[simp]
theorem externalTensorProductComplex_externalTensorComplex (S : BundleTest I F V →L_c[ℝ] ℝ)
    (T : BundleTest J F' W →L_c[ℝ] ℝ) (s : BundleTest I F V) (t : BundleTest J F' W) :
    externalTensorProductComplex S T (s.externalTensorComplex t) =
      S s * T t - S (Complex.I • s) * T (Complex.I • t) := by
  rw [externalTensorProductComplex_apply, externalTensorOfComplexCLM_externalTensorComplex,
    map_smul, map_sub, externalTensorProduct_externalTensor, externalTensorProduct_externalTensor,
    smul_eq_mul, mul_inv_cancel_left₀ two_ne_zero]

/-- **The complex-linear extension of a complex external tensor product** pairs with a complex
external tensor product of bundle tests as `(S ⊠_ℂ T)_ℂ (s ⊠ t) = S_ℂ s * T_ℂ t`. -/
theorem extendComplexCLM_externalTensorProductComplex_externalTensorComplex
    (S : BundleTest I F V →L_c[ℝ] ℝ) (T : BundleTest J F' W →L_c[ℝ] ℝ) (s : BundleTest I F V)
    (t : BundleTest J F' W) :
    extendComplexCLM (externalTensorProductComplex S T) (s.externalTensorComplex t) =
      extendComplexCLM S s * extendComplexCLM T t := by
  have h : Complex.I • Complex.I • s = -s := by rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [extendComplexCLM_apply, ← smul_externalTensorComplex,
    externalTensorProductComplex_externalTensorComplex,
    externalTensorProductComplex_externalTensorComplex, h, map_neg, extendComplexCLM_apply,
    extendComplexCLM_apply]
  push_cast
  linear_combination (-(S (Complex.I • s) * T (Complex.I • t) : ℂ)) * Complex.I_mul_I

/-- **The complex-linear extension on the real external tensor product.** Transposing `(S ⊠_ℂ T)_ℂ`
by the quotient map from the real to the complex external tensor product gives the external tensor
product over `ℝ` of the complex-valued functionals `S_ℂ` and `T_ℂ`. -/
theorem precomp_extendComplexCLM_externalTensorProductComplex (S : BundleTest I F V →L_c[ℝ] ℝ)
    (T : BundleTest J F' W →L_c[ℝ] ℝ) :
    externalTensorToComplexCLM.precompCompactConvergenceCLM ℂ
        (extendComplexCLM (externalTensorProductComplex S T)) =
      externalTensorProduct (extendComplexCLM S) (extendComplexCLM T) :=
  eq_externalTensorProduct_iff.2 fun s t ↦ by
    rw [ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply,
      externalTensorToComplexCLM_externalTensor,
      extendComplexCLM_externalTensorProductComplex_externalTensorComplex]

/-- **Uniqueness of the complex external tensor product.** A real functional on the bundle tests of
`V ⊠ W` is `S ⊠_ℂ T` exactly when it pairs with every `s ⊠ t` as
`S s * T t - S (i s) * T (i t)`. -/
theorem eq_externalTensorProductComplex_iff {S : BundleTest I F V →L_c[ℝ] ℝ}
    {T : BundleTest J F' W →L_c[ℝ] ℝ}
    {K : BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) →L_c[ℝ] ℝ} :
    K = externalTensorProductComplex S T ↔ ∀ s t, K (s.externalTensorComplex t) =
      S s * T t - S (Complex.I • s) * T (Complex.I • t) :=
  ⟨fun h ↦ h ▸ externalTensorProductComplex_externalTensorComplex S T, fun h ↦
    ext_externalTensorComplex_real fun s t ↦
      (h s t).trans (externalTensorProductComplex_externalTensorComplex S T s t).symm⟩

/-- **Uniqueness of the complex external tensor product, for complex-linear functionals.** A real
functional `K` on the bundle tests of `V ⊠ W` is `S ⊠_ℂ T` exactly when its complex-linear extension
pairs with every `s ⊠ t` as `S_ℂ s * T_ℂ t`. -/
theorem eq_externalTensorProductComplex_iff_extendComplexCLM {S : BundleTest I F V →L_c[ℝ] ℝ}
    {T : BundleTest J F' W →L_c[ℝ] ℝ}
    {K : BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) →L_c[ℝ] ℝ} :
    K = externalTensorProductComplex S T ↔ ∀ s t, extendComplexCLM K (s.externalTensorComplex t) =
      extendComplexCLM S s * extendComplexCLM T t :=
  ⟨fun h ↦ h ▸ extendComplexCLM_externalTensorProductComplex_externalTensorComplex S T, fun h ↦
    extendComplexCLM_injective <| ext_externalTensorComplex_real fun s t ↦ (h s t).trans
      (extendComplexCLM_externalTensorProductComplex_externalTensorComplex S T s t).symm⟩

/-! ### Complex bilinearity -/

section Bilinear

variable (S S' : BundleTest I F V →L_c[ℝ] ℝ) (T T' : BundleTest J F' W →L_c[ℝ] ℝ)

/-- The complex external tensor product with the zero functional on the left vanishes. -/
@[simp]
theorem zero_externalTensorProductComplex :
    externalTensorProductComplex (0 : BundleTest I F V →L_c[ℝ] ℝ) T = 0 :=
  (eq_externalTensorProductComplex_iff.2 fun s t ↦ by simp).symm

/-- The complex external tensor product with the zero functional on the right vanishes. -/
@[simp]
theorem externalTensorProductComplex_zero :
    externalTensorProductComplex S (0 : BundleTest J F' W →L_c[ℝ] ℝ) = 0 :=
  (eq_externalTensorProductComplex_iff.2 fun s t ↦ by simp).symm

/-- The complex external tensor product is additive in its first factor. -/
@[simp]
theorem add_externalTensorProductComplex :
    externalTensorProductComplex (S + S') T =
      externalTensorProductComplex S T + externalTensorProductComplex S' T :=
  (eq_externalTensorProductComplex_iff.2 fun s t ↦ by simp; ring).symm

/-- The complex external tensor product is additive in its second factor. -/
@[simp]
theorem externalTensorProductComplex_add :
    externalTensorProductComplex S (T + T') =
      externalTensorProductComplex S T + externalTensorProductComplex S T' :=
  (eq_externalTensorProductComplex_iff.2 fun s t ↦ by simp; ring).symm

/-- The complex external tensor product is complex-homogeneous in its first factor:
`(c S) ⊠_ℂ T = c (S ⊠_ℂ T)`, where `c S` is the functional `s ↦ S (c s)`. -/
@[simp]
theorem precompSMulCLM_externalTensorProductComplex (c : ℂ) :
    externalTensorProductComplex (precompSMulCLM (RingHom.id ℝ) ℝ c S) T =
      precompSMulCLM (RingHom.id ℝ) ℝ c (externalTensorProductComplex S T) :=
  (eq_externalTensorProductComplex_iff.2 fun s t ↦ by
    rw [precompSMulCLM_apply, ← smul_externalTensorComplex,
      externalTensorProductComplex_externalTensorComplex, precompSMulCLM_apply,
      precompSMulCLM_apply, smul_comm c Complex.I s]).symm

/-- The complex external tensor product is complex-homogeneous in its second factor:
`S ⊠_ℂ (c T) = c (S ⊠_ℂ T)`, where `c T` is the functional `t ↦ T (c t)`. -/
@[simp]
theorem externalTensorProductComplex_precompSMulCLM (c : ℂ) :
    externalTensorProductComplex S (precompSMulCLM (RingHom.id ℝ) ℝ c T) =
      precompSMulCLM (RingHom.id ℝ) ℝ c (externalTensorProductComplex S T) :=
  (eq_externalTensorProductComplex_iff.2 fun s t ↦ by
    rw [precompSMulCLM_apply, ← externalTensorComplex_smul,
      externalTensorProductComplex_externalTensorComplex, precompSMulCLM_apply,
      precompSMulCLM_apply, smul_comm c Complex.I t]).symm

/-- The complex external tensor product is homogeneous in its first factor for real scalars acting
on the values. -/
@[simp]
theorem smul_externalTensorProductComplex (a : ℝ) :
    externalTensorProductComplex (a • S) T = a • externalTensorProductComplex S T :=
  (eq_externalTensorProductComplex_iff.2 fun s t ↦ by simp; ring).symm

/-- The complex external tensor product is homogeneous in its second factor for real scalars acting
on the values. -/
@[simp]
theorem externalTensorProductComplex_smul (a : ℝ) :
    externalTensorProductComplex S (a • T) = a • externalTensorProductComplex S T :=
  (eq_externalTensorProductComplex_iff.2 fun s t ↦ by simp; ring).symm

end Bilinear

/-! ### Point masses -/

/-- **The complex external tensor product of point masses** `δ_x ℓ` and `δ_y ℓ'` is the point mass
at `(x, y)` with the real functional `v ⊗ w ↦ ℓ v * ℓ' w - ℓ (i v) * ℓ' (i w)` on the fibre
`V x ⊗[ℂ] W y`. -/
@[simp]
theorem externalTensorProductComplex_delta (x : M) (y : N) (ℓ : V x →L[ℝ] ℝ) (ℓ' : W y →L[ℝ] ℝ) :
    externalTensorProductComplex (delta (I := I) (F := F) x ℓ) (delta (I := J) (F := F') y ℓ') =
      delta (I := I.prod J) (F := ProjectiveTensor ℂ F F') (x, y)
        ((2 : ℝ) • ExternalTensor.liftMul ℓ ℓ' ∘L
          TauCeti.externalTensorOfComplexCLM V W (x, y)) := by
  ext Φ
  rw [externalTensorProductComplex_apply, externalTensorProduct_delta, delta_apply, delta_apply,
    externalTensorOfComplexCLM_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    TauCeti.externalTensorOfComplexCLM_apply, smul_eq_mul]

/-! ### Supports -/

/-- **The support of a complex external tensor product** is the product of the supports:
`supp (S ⊠_ℂ T) = supp S × supp T`. -/
theorem dsupport_externalTensorProductComplex (S : BundleTest I F V →L_c[ℝ] ℝ)
    (T : BundleTest J F' W →L_c[ℝ] ℝ) :
    dsupport (externalTensorProductComplex S T) = dsupport S ×ˢ dsupport T := by
  refine Subset.antisymm ?_ ?_
  · rw [externalTensorProductComplex_eq_smul_precomp, FunLike.coe_smul,
      externalTensorOfComplexCLM_eq_mapCLM]
    exact (dsupport_smul_subset _ _).trans <|
      (dsupport_precompCompactConvergenceCLM_mapCLM_subset _ _ _).trans
        (dsupport_externalTensorProduct_subset S T)
  · -- The functional `S_ℂ ⊠ T_ℂ` has support `supp S × supp T`, and is `(S ⊠_ℂ T)_ℂ ∘ q`.
    rw [← dsupport_extendComplexCLM S, ← dsupport_extendComplexCLM T,
      ← dsupport_extendComplexCLM (externalTensorProductComplex S T),
      ← dsupport_externalTensorProduct, ← precomp_extendComplexCLM_externalTensorProductComplex,
      show ⇑(externalTensorToComplexCLM.precompCompactConvergenceCLM ℂ
        (extendComplexCLM (externalTensorProductComplex S T))) =
          ⇑(extendComplexCLM (externalTensorProductComplex S T)) ∘ ⇑externalTensorToComplexCLM from
        funext (ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply _ _)]
    refine dsupport_comp_subset_dsupport _ fun Φ ↦ closure_mono fun p hp hΦ ↦ hp ?_
    rw [externalTensorToComplexCLM_apply, hΦ, map_zero]

end TauCeti.BundleTest
