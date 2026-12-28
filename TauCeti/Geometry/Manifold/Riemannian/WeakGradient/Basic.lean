/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Initial.Basic
public import TauCeti.MeasureTheory.Function.LpSection.Dense
import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Support.Tangent

/-!
# The weak gradient of a square-integrable function on a Riemannian manifold

Let `M` be a smooth Riemannian manifold without boundary, Hausdorff and σ-compact, with its
Riemannian volume `dV`; it need be neither compact, connected nor complete. This file defines the
gradient of a complex function in the sense of distributions as a closed operator between Hilbert
spaces, defined on those square-integrable functions whose weak gradient is square-integrable.

The metric identifies the cotangent bundle isometrically with the tangent bundle, and the
differential `du` with the gradient `∇u`. So the Hilbert space `L²(T*M ⊗ ℂ)` of complex covector
fields is represented by complex vector fields `G = G₁ + i G₂`, with `G₁` and `G₂` in the real
Hilbert space `L²(TM)` (`TauCeti.Manifold.L2VectorField I M`): it is the complexification
`TauCeti.Manifold.L2ComplexVectorField I M`, with `‖G‖² = ‖G₁‖² + ‖G₂‖²`.

A field `G` is the weak gradient of `u ∈ L²(M; ℂ)` when

`∫ (div X) u dV = - ∫ ⟨X, G⟩ dV`

for every compactly supported smooth real vector field `X`. These fields are dense in `L²(TM)`, so
`G` is unique, and `u ↦ G` is a partial operator `TauCeti.Manifold.weakGradient I M`. It is closed,
since each of the equations is preserved by limits in `L²`.

A `C¹` function with square-integrable gradient has its gradient as weak gradient
(`TauCeti.Manifold.mem_graph_weakGradient_of_contMDiff`), by the divergence theorem, so the domain
contains the test functions and is dense. For a test function `φ` and `u` in the domain,

`⟪∇φ, ∇u⟫ = ⟪Δφ, u⟫`

(`TauCeti.Manifold.inner_testGradient_weakGradient`), where `Δ = -div grad`.

On an oriented manifold, `TauCeti.L2Form.weakExtDeriv` is the corresponding operator on real
differential forms. The gradient used here needs no orientation and acts on complex functions.

## Main definitions

* `TauCeti.Manifold.L2VectorField I M` and `TauCeti.Manifold.L2ComplexVectorField I M`: the real
  and complex Hilbert spaces of square-integrable vector fields.
* `TauCeti.Manifold.vectorFieldToL2 I M`: the class of a compactly supported smooth vector field.
* `TauCeti.Manifold.weakGradient I M`: the weak gradient, a partial operator on `L²(M; ℂ)`.
* `TauCeti.Manifold.testGradient I M`: the gradient of a test function, in `L²`.

## Main results

* `TauCeti.Manifold.mem_graph_weakGradient_iff` and
  `TauCeti.Manifold.mem_graph_weakGradient_iff_integral`: the defining equations.
* `TauCeti.Manifold.isClosed_weakGradient`, `TauCeti.Manifold.dense_domain_weakGradient`.
* `TauCeti.Manifold.weakGradient_toL2`: the weak gradient of a test function.
* `TauCeti.Manifold.inner_testGradient`: `⟪∇u, ∇v⟫ = ∫ ⟨du, dv⟩_g dV` for test functions.
* `TauCeti.Manifold.inner_testGradient_weakGradient`: Green's formula against a test function.

## References

* A. Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced
  Mathematics 47 (2009), Chapter 4.
-/

public section

noncomputable section

open Bundle MeasureTheory WithLp
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### Square-integrable vector fields -/

/-- The real Hilbert space `L²(TM)` of square-integrable vector fields on a Riemannian manifold,
for the Riemannian volume, modulo equality almost everywhere. -/
abbrev L2VectorField : Type _ :=
  haveI := I.secondCountableTopology
  haveI := ChartedSpace.secondCountable_of_sigmaCompact H M
  LpSection ℝ E (fun x : M ↦ TangentSpace I x) 2 (riemannianVolume I M)

/-- The complex Hilbert space `L²(TM ⊗ ℂ)` of square-integrable complex vector fields
`G = G₁ + i G₂`, as the complexification of the real Hilbert space `L²(TM)`, with
`‖G‖² = ‖G₁‖² + ‖G₂‖²`. The metric identifies it with the space `L²(T*M ⊗ ℂ)` of complex covector
fields. -/
abbrev L2ComplexVectorField : Type _ := WithLp 2 (Complexification (L2VectorField I M))

/-- The class in `L²(TM)` of a compactly supported smooth vector field, as a real-linear map. -/
def vectorFieldToL2 :
    ContMDiffSection.compactlySupported I E ∞ (fun x : M ↦ TangentSpace I x) →ₗ[ℝ]
      L2VectorField I M :=
  haveI := I.secondCountableTopology
  haveI := ChartedSpace.secondCountable_of_sigmaCompact H M
  { LpSection.ofCompactlySupported (F := E) (E := fun x : M ↦ TangentSpace I x) (n := ∞) ℝ I 2
      (riemannianVolume I M) with
    map_smul' := fun c X ↦ by
      have h := LpSection.ofCompactlySupported_smul (𝕜 := ℝ) (I := I) (F := E)
        (E := fun x : M ↦ TangentSpace I x) (n := ∞) (p := 2) (μ := riemannianVolume I M)
      simpa only [RCLike.ofReal_real_eq_id, id_eq, RingHom.id_apply, ZeroHom.toFun_eq_coe,
        AddMonoidHom.toZeroHom_coe] using h c X }

/-- As a function, `vectorFieldToL2 I M` is `LpSection.ofCompactlySupported` for the Riemannian
volume. -/
theorem coe_vectorFieldToL2 :
    haveI := I.secondCountableTopology
    haveI := ChartedSpace.secondCountable_of_sigmaCompact H M
    ⇑(vectorFieldToL2 I M) = LpSection.ofCompactlySupported (F := E)
      (E := fun x : M ↦ TangentSpace I x) (n := ∞) ℝ I 2 (riemannianVolume I M) :=
  (rfl)

variable {I M}

/-- The class of a compactly supported smooth vector field is almost everywhere equal to it. -/
theorem coeFn_vectorFieldToL2
    (X : ContMDiffSection.compactlySupported I E ∞ (fun x : M ↦ TangentSpace I x)) :
    ∀ᵐ x ∂riemannianVolume I M, vectorFieldToL2 I M X x = X.val x := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have h := LpSection.coeFn_ofCompactlySupported (𝕜 := ℝ) (I := I) (F := E)
    (E := fun x : M ↦ TangentSpace I x) (n := ∞) (p := 2) (μ := riemannianVolume I M)
  rw [coe_vectorFieldToL2]
  exact h X

/-- The inner product of the classes of two compactly supported smooth vector fields. -/
theorem inner_vectorFieldToL2
    (X Y : ContMDiffSection.compactlySupported I E ∞ (fun x : M ↦ TangentSpace I x)) :
    ⟪vectorFieldToL2 I M X, vectorFieldToL2 I M Y⟫_ℝ =
      ∫ x, ⟪X.val x, Y.val x⟫_ℝ ∂riemannianVolume I M := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have h := LpSection.inner_ofCompactlySupported (𝕜 := ℝ) (I := I) (F := E)
    (E := fun x : M ↦ TangentSpace I x) (n := ∞) (μ := riemannianVolume I M)
  rw [coe_vectorFieldToL2]
  exact h X Y

/-- Compactly supported smooth vector fields are dense in `L²(TM)`. -/
theorem denseRange_vectorFieldToL2 [T2Space M] : DenseRange (vectorFieldToL2 I M) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  rw [coe_vectorFieldToL2]
  exact LpSection.denseRange_ofCompactlySupported (𝕜 := ℝ) (I := I) (F := E)
    (E := fun x : M ↦ TangentSpace I x) (p := 2) (μ := riemannianVolume I M) ENNReal.ofNat_ne_top

/-- The inner product of the class of a compactly supported smooth vector field with an element of
`L²(TM)`. -/
theorem inner_vectorFieldToL2_left
    (X : ContMDiffSection.compactlySupported I E ∞ (fun x : M ↦ TangentSpace I x))
    (G : L2VectorField I M) :
    ⟪vectorFieldToL2 I M X, G⟫_ℝ = ∫ x, ⟪X.val x, G x⟫_ℝ ∂riemannianVolume I M := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  rw [LpSection.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_vectorFieldToL2 X] with x hx
  rw [hx]

/-- The inner product of two square-integrable complex vector fields, as an integral of the
sesquilinear extension of the metric. -/
theorem inner_l2ComplexVectorField (G K : L2ComplexVectorField I M) :
    ⟪G, K⟫_ℂ = ∫ x, (((⟪G.ofLp.re x, K.ofLp.re x⟫_ℝ + ⟪G.ofLp.im x, K.ofLp.im x⟫_ℝ : ℝ) : ℂ) +
      Complex.I * ((⟪G.ofLp.re x, K.ofLp.im x⟫_ℝ - ⟪G.ofLp.im x, K.ofLp.re x⟫_ℝ : ℝ) : ℂ))
        ∂riemannianVolume I M := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have h₁ := LpSection.integrable_inner (𝕜 := ℝ) G.ofLp.re K.ofLp.re
  have h₂ := LpSection.integrable_inner (𝕜 := ℝ) G.ofLp.im K.ofLp.im
  have h₃ := LpSection.integrable_inner (𝕜 := ℝ) G.ofLp.re K.ofLp.im
  have h₄ := LpSection.integrable_inner (𝕜 := ℝ) G.ofLp.im K.ofLp.re
  rw [integral_add (h₁.add h₂).ofReal ((h₃.sub h₄).ofReal.const_mul _), integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal, integral_add h₁ h₂, integral_sub h₃ h₄]
  simp only [← LpSection.inner_def]
  apply Complex.ext <;> simp

/-! ### Gradients of test functions -/

/-- The real part of a test function, as a smooth function. -/
private def reMap (u : LieTestFunction I M) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ (u x).re, Complex.reCLM.contDiff.comp_contMDiff u.contMDiff⟩

/-- The imaginary part of a test function, as a smooth function. -/
private def imMap (u : LieTestFunction I M) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ (u x).im, Complex.imCLM.contDiff.comp_contMDiff u.contMDiff⟩

/-- The gradient of the real part of a test function. -/
private def reGradientField (u : LieTestFunction I M) :
    ContMDiffSection.compactlySupported I E ∞ (fun x : M ↦ TangentSpace I x) :=
  compactlySupportedGradient (reMap u)
    (u.hasCompactSupport.comp_left (g := Complex.re) Complex.zero_re)

/-- The gradient of the imaginary part of a test function. -/
private def imGradientField (u : LieTestFunction I M) :
    ContMDiffSection.compactlySupported I E ∞ (fun x : M ↦ TangentSpace I x) :=
  compactlySupportedGradient (imMap u)
    (u.hasCompactSupport.comp_left (g := Complex.im) Complex.zero_im)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] in
private theorem reMap_apply (u : LieTestFunction I M) (x : M) : reMap u x = (u x).re := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] in
private theorem imMap_apply (u : LieTestFunction I M) (x : M) : imMap u x = (u x).im := rfl

omit [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem coe_reGradientField (u : LieTestFunction I M) :
    (reGradientField u : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) = smoothGradient I M (reMap u) :=
  coe_compactlySupportedGradient _ _

omit [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem coe_imGradientField (u : LieTestFunction I M) :
    (imGradientField u : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) = smoothGradient I M (imMap u) :=
  coe_compactlySupportedGradient _ _

omit [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem reGradientField_apply (u : LieTestFunction I M) (x : M) :
    (reGradientField u).val x = mgradient I (fun y ↦ (u y).re) x :=
  compactlySupportedGradient_apply _ _ x

omit [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem imGradientField_apply (u : LieTestFunction I M) (x : M) :
    (imGradientField u).val x = mgradient I (fun y ↦ (u y).im) x :=
  compactlySupportedGradient_apply _ _ x

omit [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem reGradientField_add (u v : LieTestFunction I M) :
    reGradientField (u + v) = reGradientField u + reGradientField v := by
  have h : reMap (u + v) = reMap u + reMap v := ContMDiffMap.ext fun x ↦ by simp [reMap_apply]
  refine Subtype.ext ?_
  rw [Submodule.coe_add, coe_reGradientField, coe_reGradientField, coe_reGradientField, h, map_add]

omit [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem imGradientField_add (u v : LieTestFunction I M) :
    imGradientField (u + v) = imGradientField u + imGradientField v := by
  have h : imMap (u + v) = imMap u + imMap v := ContMDiffMap.ext fun x ↦ by simp [imMap_apply]
  refine Subtype.ext ?_
  rw [Submodule.coe_add, coe_imGradientField, coe_imGradientField, coe_imGradientField, h, map_add]

omit [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem reGradientField_smul (c : ℂ) (u : LieTestFunction I M) :
    reGradientField (c • u) = c.re • reGradientField u - c.im • imGradientField u := by
  have h : reMap (c • u) = c.re • reMap u - c.im • imMap u :=
    ContMDiffMap.ext fun x ↦ by simp [reMap_apply, imMap_apply]
  refine Subtype.ext ?_
  rw [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul, coe_reGradientField,
    coe_reGradientField, coe_imGradientField, h, map_sub, map_smul, map_smul]

omit [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem imGradientField_smul (c : ℂ) (u : LieTestFunction I M) :
    imGradientField (c • u) = c.re • imGradientField u + c.im • reGradientField u := by
  have h : imMap (c • u) = c.re • imMap u + c.im • reMap u :=
    ContMDiffMap.ext fun x ↦ by simp [reMap_apply, imMap_apply]
  refine Subtype.ext ?_
  rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, coe_imGradientField,
    coe_imGradientField, coe_reGradientField, h, map_add, map_smul, map_smul]

variable (I M) in
/-- The gradient `∇ Re u + i ∇ Im u` of a test function `u`, in `L²(TM ⊗ ℂ)`, as a complex-linear
map. -/
def testGradient : LieTestFunction I M →ₗ[ℂ] L2ComplexVectorField I M where
  toFun u :=
    toLp 2 ⟨vectorFieldToL2 I M (reGradientField u), vectorFieldToL2 I M (imGradientField u)⟩
  map_add' u v := by
    refine ofLp_injective 2 (Complexification.ext ?_ ?_)
    · simp [reGradientField_add]
    · simp [imGradientField_add]
  map_smul' c u := by
    refine ofLp_injective 2 (Complexification.ext ?_ ?_)
    · simp [reGradientField_smul]
    · simp [imGradientField_smul, add_comm]

/-- The real part of `testGradient I M u`, as an element of `L²(TM)`. -/
private theorem ofLp_re_testGradient (u : LieTestFunction I M) :
    (testGradient I M u).ofLp.re = vectorFieldToL2 I M (reGradientField u) := rfl

/-- The imaginary part of `testGradient I M u`, as an element of `L²(TM)`. -/
private theorem ofLp_im_testGradient (u : LieTestFunction I M) :
    (testGradient I M u).ofLp.im = vectorFieldToL2 I M (imGradientField u) := rfl

/-- The real part of `testGradient I M u` is the gradient of the real part of `u`. -/
theorem coeFn_re_testGradient (u : LieTestFunction I M) :
    ∀ᵐ x ∂riemannianVolume I M,
      (testGradient I M u).ofLp.re x = mgradient I (fun y ↦ (u y).re) x := by
  filter_upwards [coeFn_vectorFieldToL2 (reGradientField u)] with x hx
  rw [ofLp_re_testGradient, hx, reGradientField_apply]

/-- The imaginary part of `testGradient I M u` is the gradient of the imaginary part of `u`. -/
theorem coeFn_im_testGradient (u : LieTestFunction I M) :
    ∀ᵐ x ∂riemannianVolume I M,
      (testGradient I M u).ofLp.im x = mgradient I (fun y ↦ (u y).im) x := by
  filter_upwards [coeFn_vectorFieldToL2 (imGradientField u)] with x hx
  rw [ofLp_im_testGradient, hx, imGradientField_apply]

/-- The `L²` inner product of the gradients of two test functions is the Dirichlet form
`∫ ⟨du, dv⟩_g dV`. -/
theorem inner_testGradient (u v : LieTestFunction I M) :
    ⟪testGradient I M u, testGradient I M v⟫_ℂ =
      ∫ x, gradientPairing I u v x ∂riemannianVolume I M := by
  rw [inner_l2ComplexVectorField]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_re_testGradient u, coeFn_im_testGradient u, coeFn_re_testGradient v,
    coeFn_im_testGradient v] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, gradientPairing_def]

/-! ### The weak gradient -/

/-- The divergence of a compactly supported smooth vector field, as a test function. -/
def testDivergence
    (X : ContMDiffSection.compactlySupported I E ∞ (fun x : M ↦ TangentSpace I x)) :
    LieTestFunction I M :=
  ⟨fun x ↦ (divergence I (fun y ↦ X.val y) x : ℂ),
    Complex.ofRealCLM.contDiff.comp_contMDiff X.val.contMDiff_divergence,
    ((ContMDiffSection.hasCompactSupport_of_mem_compactlySupported X.property).divergence
      I).comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero⟩

omit [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- `testDivergence X` is the divergence of `X`. -/
@[simp]
theorem testDivergence_apply
    (X : ContMDiffSection.compactlySupported I E ∞ (fun x : M ↦ TangentSpace I x)) (x : M) :
    testDivergence X x = (divergence I (fun y ↦ X.val y) x : ℂ) :=
  (rfl)

variable (I M) in
/-- The pairs `(u, G)` for which `G` is a weak gradient of `u`: `∫ (div X) u dV = - ∫ ⟨X, G⟩ dV` for
every compactly supported smooth vector field `X`. -/
private def weakGradientGraph :
    Submodule ℂ (Lp ℂ 2 (riemannianVolume I M) × L2ComplexVectorField I M) where
  carrier := {p | ∀ X : ContMDiffSection.compactlySupported I E ∞ (fun x : M ↦ TangentSpace I x),
    ⟪LieTestFunction.toL2 (riemannianVolume I M) (testDivergence X), p.1⟫_ℂ +
      ⟪toLp 2 (Complexification.ofReal (vectorFieldToL2 I M X)), p.2⟫_ℂ = 0}
  zero_mem' X := by simp
  add_mem' {p q} hp hq X := by
    rw [Prod.fst_add, Prod.snd_add, inner_add_right, inner_add_right]
    linear_combination hp X + hq X
  smul_mem' c p hp X := by
    rw [Prod.smul_fst, Prod.smul_snd, inner_smul_right, inner_smul_right, ← mul_add, hp X,
      mul_zero]

/-- The weak gradient is unique: compactly supported smooth vector fields are dense. -/
private theorem snd_eq_zero_of_mem_weakGradientGraph [T2Space M]
    (p : Lp ℂ 2 (riemannianVolume I M) × L2ComplexVectorField I M)
    (hp : p ∈ weakGradientGraph I M) (h : p.1 = 0) : p.2 = 0 := by
  have hX X : ⟪toLp 2 (Complexification.ofReal (vectorFieldToL2 I M X)), p.2⟫_ℂ = 0 := by
    simpa [h] using hp X
  refine ofLp_injective 2 (Complexification.ext ?_ ?_)
  · refine denseRange_vectorFieldToL2.eq_zero_of_inner_right (𝕜 := ℝ) fun X ↦ ?_
    simpa using congrArg Complex.re (hX X)
  · refine denseRange_vectorFieldToL2.eq_zero_of_inner_right (𝕜 := ℝ) fun X ↦ ?_
    simpa using congrArg Complex.im (hX X)

variable (I M) in
/-- **The weak gradient** on a Riemannian manifold: the partial operator from `L²(M; ℂ)` to the
complex vector fields `L²(TM ⊗ ℂ)` that is defined at `u` when there is a square-integrable field
`G` with `∫ (div X) u dV = - ∫ ⟨X, G⟩ dV` for every compactly supported smooth vector field `X`,
and then takes the value `G`. The metric identifies `G` with the distributional differential of
`u`. -/
def weakGradient :
    Lp ℂ 2 (riemannianVolume I M) →ₗ.[ℂ] L2ComplexVectorField I M :=
  (weakGradientGraph I M).toLinearPMap

variable [T2Space M]

private theorem graph_weakGradient : (weakGradient I M).graph = weakGradientGraph I M :=
  Submodule.toLinearPMap_graph_eq _ snd_eq_zero_of_mem_weakGradientGraph

/-- **The weak gradient**: `G` is the weak gradient of `u` exactly when `⟪div X, u⟫ = -⟪X, G⟫` for
every compactly supported smooth vector field `X`. -/
theorem mem_graph_weakGradient_iff {u : Lp ℂ 2 (riemannianVolume I M)}
    {G : L2ComplexVectorField I M} :
    (u, G) ∈ (weakGradient I M).graph ↔
      ∀ X : ContMDiffSection.compactlySupported I E ∞ (fun x : M ↦ TangentSpace I x),
        ⟪LieTestFunction.toL2 (riemannianVolume I M) (testDivergence X), u⟫_ℂ =
          -⟪toLp 2 (Complexification.ofReal (vectorFieldToL2 I M X)), G⟫_ℂ := by
  rw [graph_weakGradient]
  exact forall_congr' fun X ↦ add_eq_zero_iff_eq_neg

/-- **The weak gradient in terms of integrals**: `G = G₁ + i G₂` is the weak gradient of `u` exactly
when `∫ (div X) u dV = -(∫ ⟨X, G₁⟩ dV + i ∫ ⟨X, G₂⟩ dV)` for every compactly supported smooth
vector field `X`. -/
theorem mem_graph_weakGradient_iff_integral {u : Lp ℂ 2 (riemannianVolume I M)}
    {G : L2ComplexVectorField I M} :
    (u, G) ∈ (weakGradient I M).graph ↔
      ∀ X : ContMDiffSection.compactlySupported I E ∞ (fun x : M ↦ TangentSpace I x),
        ∫ x, (divergence I (fun y ↦ X.val y) x : ℂ) * u x ∂riemannianVolume I M =
          -((∫ x, ⟪X.val x, G.ofLp.re x⟫_ℝ ∂riemannianVolume I M : ℝ) +
            Complex.I * (∫ x, ⟪X.val x, G.ofLp.im x⟫_ℝ ∂riemannianVolume I M : ℝ)) := by
  rw [mem_graph_weakGradient_iff]
  refine forall_congr' fun X ↦ ?_
  have h : ⟪toLp 2 (Complexification.ofReal (vectorFieldToL2 I M X)), G⟫_ℂ =
      (∫ x, ⟪X.val x, G.ofLp.re x⟫_ℝ ∂riemannianVolume I M : ℝ) +
        Complex.I * (∫ x, ⟪X.val x, G.ofLp.im x⟫_ℝ ∂riemannianVolume I M : ℝ) := by
    rw [← inner_vectorFieldToL2_left, ← inner_vectorFieldToL2_left]
    apply Complex.ext <;> simp
  have hu : ⟪LieTestFunction.toL2 (riemannianVolume I M) (testDivergence X), u⟫_ℂ =
      ∫ x, (divergence I (fun y ↦ X.val y) x : ℂ) * u x ∂riemannianVolume I M := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [LieTestFunction.coeFn_toL2 (riemannianVolume I M) (testDivergence X)] with x hx
    rw [hx, RCLike.inner_apply, testDivergence_apply, Complex.conj_ofReal, mul_comm]
  rw [hu, h]

/-- **The weak gradient is a closed operator.** -/
theorem isClosed_weakGradient : (weakGradient I M).IsClosed := by
  have h : ((weakGradient I M).graph : Set (Lp ℂ 2 (riemannianVolume I M) × _)) =
      ⋂ X : ContMDiffSection.compactlySupported I E ∞ (fun x : M ↦ TangentSpace I x),
        {p | ⟪LieTestFunction.toL2 (riemannianVolume I M) (testDivergence X), p.1⟫_ℂ =
          -⟪toLp 2 (Complexification.ofReal (vectorFieldToL2 I M X)), p.2⟫_ℂ} := by
    ext ⟨u, G⟩
    simp only [SetLike.mem_coe, mem_graph_weakGradient_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [LinearPMap.IsClosed, h]
  exact isClosed_iInter fun X ↦ isClosed_eq (by fun_prop) (by fun_prop)

/-! ### Continuously differentiable functions -/

/-- **The gradient of a `C¹` function is its weak gradient** when both are square-integrable: this
is the divergence theorem for `u X`. -/
theorem mem_graph_weakGradient_of_contMDiff [I.Boundaryless] {u : M → ℂ}
    (hu : ContMDiff I 𝓘(ℝ, ℂ) 1 u) {f : Lp ℂ 2 (riemannianVolume I M)}
    (hf : f =ᵐ[riemannianVolume I M] u) {G : L2ComplexVectorField I M}
    (hre : ∀ᵐ x ∂riemannianVolume I M, G.ofLp.re x = mgradient I (fun y ↦ (u y).re) x)
    (him : ∀ᵐ x ∂riemannianVolume I M, G.ofLp.im x = mgradient I (fun y ↦ (u y).im) x) :
    (f, G) ∈ (weakGradient I M).graph := by
  rw [mem_graph_weakGradient_iff_integral]
  intro X
  have hure : ContMDiff I 𝓘(ℝ) 1 fun y ↦ (u y).re := Complex.reCLM.contDiff.comp_contMDiff hu
  have huim : ContMDiff I 𝓘(ℝ) 1 fun y ↦ (u y).im := Complex.imCLM.contDiff.comp_contMDiff hu
  have hXc : HasCompactSupport (β := E) fun y ↦ X.val y :=
    ContMDiffSection.hasCompactSupport_of_mem_compactlySupported X.property
  have hX : ContMDiff I I.tangent 1 fun x ↦ (⟨x, X.val x⟩ : TangentBundle I M) :=
    X.val.contMDiff.of_le (by simp)
  -- The divergence theorem for a real function `w` and a field `W` equal to `∇w` almost everywhere.
  have key {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) 1 w) {W : L2VectorField I M}
      (hW : ∀ᵐ x ∂riemannianVolume I M, W x = mgradient I w x) :
      ∫ x, divergence I (fun y ↦ X.val y) x * w x ∂riemannianVolume I M =
        -∫ x, ⟪X.val x, W x⟫_ℝ ∂riemannianVolume I M := by
    have h := integral_mul_divergence_of_hasCompactSupport_right hw hX hXc
    simp only [mul_comm (w _)] at h
    rw [h]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hW] with x hx
    rw [hx, inner_mgradient_right]
  have hdiv : Continuous (divergence I fun y ↦ X.val y) := X.val.contMDiff_divergence.continuous
  have hint : Integrable (fun x ↦ (divergence I (fun y ↦ X.val y) x : ℂ) * u x)
      (riemannianVolume I M) :=
    ((Complex.continuous_ofReal.comp hdiv).mul hu.continuous).integrable_of_hasCompactSupport
      ((testDivergence X).hasCompactSupport.mul_right)
  have hcongr : ∫ x, (divergence I (fun y ↦ X.val y) x : ℂ) * f x ∂riemannianVolume I M =
      ∫ x, (divergence I (fun y ↦ X.val y) x : ℂ) * u x ∂riemannianVolume I M := by
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [hx]
  rw [hcongr]
  apply Complex.ext
  · rw [← RCLike.re_to_complex, ← integral_re hint]
    simpa using key hure hre
  · rw [← RCLike.im_to_complex, ← integral_im hint]
    simpa using key huim him

/-- **A constant function has weak gradient zero** on a manifold of finite volume. -/
theorem const_mem_graph_weakGradient [I.Boundaryless] [IsFiniteMeasure (riemannianVolume I M)]
    (c : ℂ) : (Lp.const 2 (riemannianVolume I M) c, 0) ∈ (weakGradient I M).graph := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have h (a : ℝ) : ∀ᵐ x ∂riemannianVolume I M,
      (0 : L2VectorField I M) x = mgradient I (fun _ : M ↦ a) x := by
    filter_upwards [LpSection.coeFn_zero (𝕜 := ℝ) (F := E) (E := fun x : M ↦ TangentSpace I x)
      (p := 2) (μ := riemannianVolume I M)] with x hx
    rw [hx, mgradient_const, Pi.zero_apply]
  refine mem_graph_weakGradient_of_contMDiff (u := fun _ ↦ c) contMDiff_const
    (Lp.coeFn_const 2 _ c) ?_ ?_
  · rw [ofLp_zero, Complexification.zero_re]
    exact h c.re
  · rw [ofLp_zero, Complexification.zero_im]
    exact h c.im

/-! ### Test functions -/

/-- **Green's formula against a test function**: `⟪∇φ, ∇u⟫ = ⟪Δφ, u⟫` for a test function `φ` and
`u` with a square-integrable weak gradient, where `Δ = -div grad`. -/
theorem inner_testGradient_weakGradient (φ : LieTestFunction I M) (u : (weakGradient I M).domain) :
    ⟪testGradient I M φ, weakGradient I M u⟫_ℂ =
      ⟪LieTestFunction.toL2 (riemannianVolume I M) (testNegLaplacian I M φ),
        (u : Lp ℂ 2 (riemannianVolume I M))⟫_ℂ := by
  have h := mem_graph_weakGradient_iff.1 ((weakGradient I M).mem_graph u)
  have hgrad : testGradient I M φ =
      toLp 2 (Complexification.ofReal (vectorFieldToL2 I M (reGradientField φ))) +
        Complex.I • toLp 2 (Complexification.ofReal (vectorFieldToL2 I M (imGradientField φ))) := by
    refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
      simp [ofLp_re_testGradient, ofLp_im_testGradient]
  have hlap : testNegLaplacian I M φ =
      -(testDivergence (reGradientField φ) + Complex.I • testDivergence (imGradientField φ)) := by
    refine LieTestFunction.ext fun x ↦ ?_
    have hre : divergence I (fun y ↦ (reGradientField φ).val y) x =
        laplaceBeltrami I (fun y ↦ (φ y).re) x := by
      rw [funext (reGradientField_apply φ), laplaceBeltrami_def]
    have him : divergence I (fun y ↦ (imGradientField φ).val y) x =
        laplaceBeltrami I (fun y ↦ (φ y).im) x := by
      rw [funext (imGradientField_apply φ), laplaceBeltrami_def]
    have h : (-(testDivergence (reGradientField φ) +
        Complex.I • testDivergence (imGradientField φ)) : LieTestFunction I M) x =
          -(testDivergence (reGradientField φ) x +
            Complex.I * testDivergence (imGradientField φ) x) := by simp
    rw [h, coe_testNegLaplacian, complexNegLaplacian_def, testDivergence_apply,
      testDivergence_apply, hre, him]
  rw [hgrad, hlap]
  simp only [map_neg, map_add, map_smul, inner_neg_left, inner_add_left, inner_smul_left, h]
  ring

variable [I.Boundaryless]

/-- The pair of the class of a test function and its gradient lies on the graph of the weak
gradient. -/
theorem toL2_testGradient_mem_graph_weakGradient (u : LieTestFunction I M) :
    (LieTestFunction.toL2 (riemannianVolume I M) u, testGradient I M u) ∈
      (weakGradient I M).graph :=
  mem_graph_weakGradient_of_contMDiff (u.contMDiff.of_le (by simp))
    (LieTestFunction.coeFn_toL2 _ u) (coeFn_re_testGradient u) (coeFn_im_testGradient u)

/-- The class of a test function has a weak gradient. -/
theorem toL2_mem_domain_weakGradient (u : LieTestFunction I M) :
    LieTestFunction.toL2 (riemannianVolume I M) u ∈ (weakGradient I M).domain :=
  LinearPMap.mem_domain_of_mem_graph (toL2_testGradient_mem_graph_weakGradient u)

/-- The weak gradient of a test function is its gradient. -/
@[simp]
theorem weakGradient_toL2 (u : LieTestFunction I M)
    (hu : LieTestFunction.toL2 (riemannianVolume I M) u ∈ (weakGradient I M).domain) :
    weakGradient I M ⟨LieTestFunction.toL2 (riemannianVolume I M) u, hu⟩ = testGradient I M u :=
  (weakGradient I M).mem_graph_snd_inj (LinearPMap.mem_graph _ _)
    (toL2_testGradient_mem_graph_weakGradient u) rfl

/-- The domain of the initial Laplacian, the space of classes of test functions, lies in the
domain of the weak gradient. -/
theorem domain_initialNegLaplacian_le_domain_weakGradient :
    (initialNegLaplacian I M).domain ≤ (weakGradient I M).domain := fun _ hf ↦ by
  obtain ⟨u, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 hf
  exact toL2_mem_domain_weakGradient u

/-- The weak gradient is densely defined. -/
theorem dense_domain_weakGradient :
    Dense ((weakGradient I M).domain : Set (Lp ℂ 2 (riemannianVolume I M))) :=
  dense_domain_initialNegLaplacian.mono domain_initialNegLaplacian_le_domain_weakGradient

end TauCeti.Manifold
