/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.RealToComplex
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ExternalTensor

/-!
# Complex external tensor products of bundle tests

Let `V → M` and `W → N` be finite-rank complex vector bundles over real manifolds. The complex
external tensor product of a bundle test `s` of `V` and a bundle test `t` of `W` is the bundle test

`(s ⊠ t)(x, y) = s x ⊗ t y`

of the complex external tensor product bundle `V ⊠ W` over `M × N`, with fibre `V x ⊗[ℂ] W y` over
`(x, y)` (`TauCeti.BundleTest.externalTensorComplex`). It is complex-bilinear
(`TauCeti.BundleTest.externalTensorComplexₗ`) and supported in the product of the supports
(`TauCeti.BundleTest.tsupport_externalTensorComplex_subset`). This part of the file needs no
smoothness of the bundles.

For smooth bundles, the quotient maps `V x ⊗[ℝ] W y → V x ⊗[ℂ] W y` form a smooth bundle map, which
acts on bundle tests (`TauCeti.BundleTest.externalTensorToComplexCLM`) and sends the real external
tensor product of `s` and `t` to the complex one. Its smooth right inverse
`v ⊗ w ↦ (v ⊗ w - (i v) ⊗ (i w)) / 2` also acts on bundle tests
(`TauCeti.BundleTest.externalTensorOfComplexCLM`), so the quotient map is surjective on them. Since
the real external tensor product is continuous in each factor, so is the complex one.

## Main declarations

* `TauCeti.BundleTest.externalTensorComplex`: the complex external tensor product of bundle tests,
  with its complex-bilinear form `TauCeti.BundleTest.externalTensorComplexₗ`.
* `TauCeti.BundleTest.externalTensorToComplexCLM`, `TauCeti.BundleTest.externalTensorOfComplexCLM`:
  the quotient map from the bundle tests of the real external tensor product to those of the complex
  one, and its right inverse.
* `TauCeti.BundleTest.externalTensorComplexRightCLM`,
  `TauCeti.BundleTest.externalTensorComplexLeftCLM`: the complex external tensor product with a
  fixed test on the right or on the left, as continuous complex-linear maps.
-/

public section

noncomputable section

open Bundle ContMDiffSection
open scoped Manifold ContDiff TensorProduct

namespace TauCeti.BundleTest

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)]
  [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [VectorBundle ℂ F' W]

/-! ### Complex external tensor products of bundle tests -/

/-- The **complex external tensor product** `(s ⊠ t)(x, y) = s x ⊗ t y` of a bundle test `s` of the
complex vector bundle `V` over `M` and a bundle test `t` of the complex vector bundle `W` over `N`,
a bundle test of `V ⊠ W` over `M × N`. -/
def externalTensorComplex (s : BundleTest I F V) (t : BundleTest J F' W) :
    BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) :=
  ofCompactlySupported _ _ _
    ⟨((ofCompactlySupported I F V).symm s).val.externalTensorComplex
        ((ofCompactlySupported J F' W).symm t).val,
      mem_compactlySupported.2 <|
        (s.isCompact_tsupport.prod t.isCompact_tsupport).of_isClosed_subset
        (ContMDiffSection.isClosed_tsupport _) (by
          simpa only [tsupport_def] using
            ContMDiffSection.tsupport_externalTensorComplex_subset _ _)⟩

/-- The complex external tensor product of bundle tests is `(s ⊠ t)(x, y) = s x ⊗ t y`. -/
@[simp]
theorem externalTensorComplex_apply (s : BundleTest I F V) (t : BundleTest J F' W) (p : M × N) :
    s.externalTensorComplex t p = (s p.1 ⊗ₜ[ℂ] t p.2 : ExternalTensor ℂ V W p) := by
  rw [externalTensorComplex, coe_ofCompactlySupported, ContMDiffSection.externalTensorComplex_apply]

/-- The closed support of `s ⊠ t` lies in the product of the closed supports of `s` and `t`. -/
theorem tsupport_externalTensorComplex_subset (s : BundleTest I F V) (t : BundleTest J F' W) :
    closure {p | s.externalTensorComplex t p ≠ 0} ⊆
      closure {x | s x ≠ 0} ×ˢ closure {y | t y ≠ 0} := by
  rw [externalTensorComplex, coe_ofCompactlySupported]
  simpa only [tsupport_def] using ContMDiffSection.tsupport_externalTensorComplex_subset _ _

/-- The complex external tensor product with the zero test on the left vanishes. -/
@[simp]
theorem zero_externalTensorComplex (t : BundleTest J F' W) :
    (0 : BundleTest I F V).externalTensorComplex t = 0 :=
  BundleTest.ext fun p ↦ by
    simp only [externalTensorComplex_apply, zero_apply, ExternalTensor.zero_tmul]

/-- The complex external tensor product with the zero test on the right vanishes. -/
@[simp]
theorem externalTensorComplex_zero (s : BundleTest I F V) :
    s.externalTensorComplex (0 : BundleTest J F' W) = 0 :=
  BundleTest.ext fun p ↦ by
    simp only [externalTensorComplex_apply, zero_apply, ExternalTensor.tmul_zero]

/-- The complex external tensor product of bundle tests is additive in its first factor. -/
theorem add_externalTensorComplex (s s' : BundleTest I F V) (t : BundleTest J F' W) :
    (s + s').externalTensorComplex t = s.externalTensorComplex t + s'.externalTensorComplex t :=
  BundleTest.ext fun p ↦ by
    simp only [externalTensorComplex_apply, add_apply, ExternalTensor.add_tmul]

/-- The complex external tensor product of bundle tests is additive in its second factor. -/
theorem externalTensorComplex_add (s : BundleTest I F V) (t t' : BundleTest J F' W) :
    s.externalTensorComplex (t + t') = s.externalTensorComplex t + s.externalTensorComplex t' :=
  BundleTest.ext fun p ↦ by
    simp only [externalTensorComplex_apply, add_apply, ExternalTensor.tmul_add]

/-- The complex external tensor product of bundle tests is complex-homogeneous in its first
factor. -/
theorem smul_externalTensorComplex (c : ℂ) (s : BundleTest I F V) (t : BundleTest J F' W) :
    (c • s).externalTensorComplex t = c • s.externalTensorComplex t :=
  BundleTest.ext fun p ↦ by
    simp only [externalTensorComplex_apply, smul_apply_of_normedAlgebra, ExternalTensor.smul_tmul']

/-- The complex external tensor product of bundle tests is complex-homogeneous in its second
factor. -/
theorem externalTensorComplex_smul (c : ℂ) (s : BundleTest I F V) (t : BundleTest J F' W) :
    s.externalTensorComplex (c • t) = c • s.externalTensorComplex t :=
  BundleTest.ext fun p ↦ by
    simp only [externalTensorComplex_apply, smul_apply_of_normedAlgebra, ExternalTensor.tmul_smul]

/-- The complex external tensor product of bundle tests, as a complex-bilinear map. -/
def externalTensorComplexₗ :
    BundleTest I F V →ₗ[ℂ] BundleTest J F' W →ₗ[ℂ]
      BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) :=
  LinearMap.mk₂ ℂ externalTensorComplex add_externalTensorComplex smul_externalTensorComplex
    externalTensorComplex_add externalTensorComplex_smul

/-- The bilinear map `externalTensorComplexₗ` sends `s` and `t` to `s ⊠ t`. -/
@[simp]
theorem externalTensorComplexₗ_apply (s : BundleTest I F V) (t : BundleTest J F' W) :
    externalTensorComplexₗ s t = s.externalTensorComplex t :=
  (rfl)

/-! ### From real to complex external tensor products -/

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold J ∞ N]
  [∀ y, IsScalarTower ℝ ℂ (W y)] [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ F' W J]

/-- The quotient map from the bundle tests of the real external tensor product of two complex
vector bundles to those of the complex one, `Φ ↦ (p ↦ q (Φ p))` for the fibrewise quotient map
`q (v ⊗ w) = v ⊗ w` (`TauCeti.externalTensorToComplexCLM`). -/
def externalTensorToComplexCLM :
    BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L[ℝ]
      BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) :=
  mapCLM (fun p ↦ (TauCeti.externalTensorToComplexCLM V W p).toLinearMap)
    (((contMDiff_externalTensorToComplexCLM (I := I.prod J) (V := V) (W := W) (F := F)
      (F' := F')).comp (contMDiff_proj _)).clm_bundle_apply contMDiff_id)

/-- The defining formula of `TauCeti.BundleTest.externalTensorToComplexCLM`. -/
theorem externalTensorToComplexCLM_eq_mapCLM :
    (externalTensorToComplexCLM :
      BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L[ℝ] _) =
      mapCLM (fun p ↦ (TauCeti.externalTensorToComplexCLM V W p).toLinearMap)
        (((contMDiff_externalTensorToComplexCLM (I := I.prod J) (V := V) (W := W) (F := F)
          (F' := F')).comp (contMDiff_proj _)).clm_bundle_apply contMDiff_id) :=
  (rfl)

/-- The quotient map acts on bundle tests fibrewise. -/
@[simp]
theorem externalTensorToComplexCLM_apply
    (Φ : BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W)) (p : M × N) :
    externalTensorToComplexCLM Φ p = TauCeti.externalTensorToComplexCLM V W p (Φ p) :=
  mapCLM_apply ..

/-- The map from the bundle tests of the complex external tensor product of two complex vector
bundles to those of the real one, `Φ ↦ (p ↦ σ (Φ p))` for the fibrewise map
`σ (v ⊗ w) = (v ⊗ w - (i v) ⊗ (i w)) / 2` (`TauCeti.externalTensorOfComplex`). It is a right inverse
of the quotient map (`TauCeti.BundleTest.externalTensorToComplexCLM_externalTensorOfComplexCLM`). -/
def externalTensorOfComplexCLM :
    BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) →L[ℝ]
      BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) :=
  mapCLM (externalTensorOfComplex V W) contMDiff_externalTensorOfComplex

/-- The defining formula of `TauCeti.BundleTest.externalTensorOfComplexCLM`. -/
theorem externalTensorOfComplexCLM_eq_mapCLM :
    (externalTensorOfComplexCLM :
      BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) →L[ℝ] _) =
      mapCLM (externalTensorOfComplex V W) contMDiff_externalTensorOfComplex :=
  (rfl)

/-- The right inverse of the quotient map acts on bundle tests fibrewise. -/
@[simp]
theorem externalTensorOfComplexCLM_apply
    (Φ : BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W)) (p : M × N) :
    externalTensorOfComplexCLM Φ p = externalTensorOfComplex V W p (Φ p) :=
  mapCLM_apply ..

/-- Every bundle test of the complex external tensor product is the image of its lift to the real
one. -/
@[simp]
theorem externalTensorToComplexCLM_externalTensorOfComplexCLM
    (Φ : BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W)) :
    externalTensorToComplexCLM (externalTensorOfComplexCLM Φ) = Φ :=
  BundleTest.ext fun p ↦ by simp

/-- The quotient map from the bundle tests of the real external tensor product to those of the
complex one is surjective. -/
theorem externalTensorToComplexCLM_surjective :
    Function.Surjective (externalTensorToComplexCLM :
      BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) → _) :=
  Function.RightInverse.surjective externalTensorToComplexCLM_externalTensorOfComplexCLM

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]

/-- The quotient map sends the real external tensor product of two bundle tests to the complex
one. -/
@[simp]
theorem externalTensorToComplexCLM_externalTensor (s : BundleTest I F V) (t : BundleTest J F' W) :
    externalTensorToComplexCLM (s.externalTensor t) = s.externalTensorComplex t :=
  BundleTest.ext fun p ↦ by
    rw [externalTensorToComplexCLM_apply, externalTensor_apply, externalTensorToComplexCLM_tmul,
      externalTensorComplex_apply]

/-- The lift of `s ⊠ t` to the real external tensor product is `(s ⊠ t - (i s) ⊠ (i t)) / 2`. -/
theorem externalTensorOfComplexCLM_externalTensorComplex (s : BundleTest I F V)
    (t : BundleTest J F' W) :
    externalTensorOfComplexCLM (s.externalTensorComplex t) =
      (2⁻¹ : ℝ) • (s.externalTensor t - (Complex.I • s).externalTensor (Complex.I • t)) :=
  BundleTest.ext fun p ↦ by
    simp only [externalTensorOfComplexCLM_apply, externalTensorComplex_apply,
      externalTensorOfComplex_tmul, smul_apply, sub_apply, externalTensor_apply,
      smul_apply_of_normedAlgebra]

/-! ### Continuity in each factor -/

/-- The complex external tensor product `s ↦ s ⊠ t` with a fixed bundle test `t` of `W`, a
continuous complex-linear map from the bundle tests of `V` to those of `V ⊠ W`. -/
def externalTensorComplexRightCLM (t : BundleTest J F' W) :
    BundleTest I F V →L[ℂ]
      BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) where
  toLinearMap := externalTensorComplexₗ.flip t
  cont := (externalTensorToComplexCLM (I := I) (J := J) (F := F) (F' := F') (V := V) (W := W) ∘L
    externalTensorRightCLM (I := I) (F := F) (V := V) t).continuous.congr fun s ↦ by
    simp only [ContinuousLinearMap.comp_apply, externalTensorRightCLM_apply,
      externalTensorToComplexCLM_externalTensor, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
      LinearMap.flip_apply, externalTensorComplexₗ_apply]

/-- The map `externalTensorComplexRightCLM t` sends `s` to `s ⊠ t`. -/
@[simp]
theorem externalTensorComplexRightCLM_apply (t : BundleTest J F' W) (s : BundleTest I F V) :
    externalTensorComplexRightCLM t s = s.externalTensorComplex t :=
  (rfl)

/-- The complex external tensor product `t ↦ s ⊠ t` with a fixed bundle test `s` of `V`, a
continuous complex-linear map from the bundle tests of `W` to those of `V ⊠ W`. -/
def externalTensorComplexLeftCLM (s : BundleTest I F V) :
    BundleTest J F' W →L[ℂ]
      BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) where
  toLinearMap := externalTensorComplexₗ s
  cont := (externalTensorToComplexCLM (I := I) (J := J) (F := F) (F' := F') (V := V) (W := W) ∘L
    externalTensorLeftCLM (J := J) (G := F') (W := W) s).continuous.congr fun t ↦ by
    simp only [ContinuousLinearMap.comp_apply, externalTensorLeftCLM_apply,
      externalTensorToComplexCLM_externalTensor, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
      externalTensorComplexₗ_apply]

/-- The map `externalTensorComplexLeftCLM s` sends `t` to `s ⊠ t`. -/
@[simp]
theorem externalTensorComplexLeftCLM_apply (s : BundleTest I F V) (t : BundleTest J F' W) :
    externalTensorComplexLeftCLM s t = s.externalTensorComplex t :=
  (rfl)

end TauCeti.BundleTest
