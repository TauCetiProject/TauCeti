/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
public import TauCeti.LinearAlgebra.BilinearForm.Complexification
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section

/-!
# The Hermitian metric of the complexification of a Riemannian bundle

Let `E` be a real `C^n` vector bundle with a `C^n` Riemannian metric `g`, and `ℂ ⊗ E` its
complexification, with fibres `ℂ ⊗[ℝ] E x` (`TauCeti.instContMDiffVectorBundleComplexification`).
Writing a vector of `ℂ ⊗[ℝ] E x` as `s + i t` with real part `s` and imaginary part `t`, the
formula

`g_ℂ(s + i t, s' + i t') = g(s, s') + g(t, t')`

defines a `C^n` Riemannian metric on `ℂ ⊗ E`
(`Bundle.ContMDiffRiemannianMetric.complexification`). It restricts to `g` on real vectors and
makes the real and the imaginary vectors orthogonal. It is invariant under multiplication by `i`,
which sends `s + i t` to `-t + i s`
(`Bundle.ContMDiffRiemannianMetric.complexification_inner_smul_I`), so it is the real part of a
Hermitian metric on the complex fibres `ℂ ⊗[ℝ] E x`
(`Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace`, an instance of
`Bundle.ContMDiffRiemannianMetric.complexInnerProductSpace`),

`⟪s + i t, s' + i t'⟫ = g(s, s') + g(t, t') + i (g(s, t') - g(t, s'))`

(`Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace_inner`). On pure tensors
`⟪z ⊗ v, w ⊗ u⟫ = conj z * w * g(v, u)`, so in every fibre the Hermitian metric is the
sesquilinear complexification `LinearMap.BilinForm.sesqComplexification` of `g`
(`complexificationInnerProductSpace_inner_eq_sesqComplexification`), and its norm
(`Bundle.ContMDiffRiemannianMetric.complexificationNormedAddCommGroup`) satisfies
`‖s + i t‖² = g(s, s) + g(t, t)`
(`Bundle.ContMDiffRiemannianMetric.complexificationNormedAddCommGroup_norm_sq`).

This is the Hermitian structure on the complexification of a real bundle, such as the bundle
`ℂ ⊗ Λᵏ T*M` of complex-valued differential forms with the metric induced by a Riemannian metric
on `M`, on which complex-linear operators like the complexified exterior derivative are studied
with `L²` methods.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.complexification`: the metric
  `g_ℂ(s + i t, s' + i t') = g(s, s') + g(t, t')` on `ℂ ⊗ E`.
* `Bundle.ContMDiffRiemannianMetric.complexificationNormedAddCommGroup`,
  `Bundle.ContMDiffRiemannianMetric.complexificationRealInnerProductSpace`,
  `Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace`: the norm, the real inner
  product and the Hermitian inner product it puts on the fibres `ℂ ⊗[ℝ] E x`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.complexification_inner_smul_I`: `g_ℂ` is invariant under
  multiplication by `i`.
* `Bundle.ContMDiffRiemannianMetric.isContMDiffRiemannianBundle_complexification`: with these
  real inner products, `ℂ ⊗ E` is a `C^n` Riemannian bundle.
* `Bundle.ContMDiffRiemannianMetric.isContMDiffRiemannianBundle_rclikeToReal_complexification`:
  the same with the real structures of the fibres read off their Hermitian metrics.
* `Bundle.ContMDiffRiemannianMetric.continuousFiberNorm_complexification`: its norm is continuous on
  the total space of `ℂ ⊗ E`.
* `Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace_inner`: the Hermitian metric
  in terms of real and imaginary parts.
* `Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace_inner_eq_complexification`:
  the Hermitian metric is `⟪v, w⟫ = g_ℂ(v, w) + i g_ℂ(i v, w)`.
* `Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace_inner_tmul_tmul`,
  `complexificationInnerProductSpace_inner_eq_sesqComplexification`: it is the sesquilinear
  complexification of `g`.
* `Bundle.ContMDiffRiemannianMetric.re_inner_complexificationInnerProductSpace`: the real part of
  the Hermitian metric is the complexified metric.
* `Bundle.ContMDiffRiemannianMetric.isContMDiffRiemannianBundle_rclikeToReal_complexification`:
  with the real parts of the Hermitian metric, `ℂ ⊗ E` is a `C^n` Riemannian bundle.
* `Bundle.ContMDiffRiemannianMetric.continuousFiberNorm_complexification`: the norm of the
  complexified metric is continuous on the total space.
* `Bundle.ContMDiffRiemannianMetric.complexificationNormedAddCommGroup_norm_sq`:
  `‖s + i t‖² = g(s, s) + g(t, t)`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Springer (2005), §1.2 (the complexification
  of a real Euclidean vector space and its Hermitian structure).
* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 3rd ed., World Scientific (2020),
  §2.2 (metrics on vector bundles).
-/

public noncomputable section

open Bundle TauCeti
open scoped Manifold ContDiff TensorProduct ComplexConjugate

namespace Bundle.ContMDiffRiemannianMetric

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]

/-- **The complexification of a Riemannian metric.** The metric
`g_ℂ(s + i t, s' + i t') = g(s, s') + g(t, t')` on the complexification `ℂ ⊗ E` of a real bundle
with metric `g`, in terms of the real and imaginary parts of vectors of `ℂ ⊗[ℝ] E x`. -/
def complexification (g : ContMDiffRiemannianMetric IB n F E) :
    ContMDiffRiemannianMetric IB n (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) := by
  let : ∀ x, IsNormableSpace ℝ (E x) := fun x ↦
    (VectorBundle.continuousLinearEquivAt ℝ F E x).isNormableSpace
  let : ∀ x, IsNormableSpace ℝ (ℂ ⊗[ℝ] E x) := fun x ↦
    (VectorBundle.continuousLinearEquivAt ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x)
      x).isNormableSpace
  let inner : ∀ x, (ℂ ⊗[ℝ] E x) →L[ℝ] (ℂ ⊗[ℝ] E x) →L[ℝ] ℝ := fun x ↦
    (g.inner x).bilinearComp (realPartCLM (E x)) (realPartCLM (E x)) +
      (g.inner x).bilinearComp (imaginaryPartCLM (E x)) (imaginaryPartCLM (E x))
  have hinner (x : B) (v : ℂ ⊗[ℝ] E x) : inner x v v =
      g.inner x (realPart (E x) v) (realPart (E x) v) +
        g.inner x (imaginaryPart (E x) v) (imaginaryPart (E x) v) := by
    simp [inner]
  have hnn (x : B) (u : E x) : 0 ≤ g.inner x u u := g.toRiemannianMetric.inner_self_nonneg x u
  refine
    { inner := inner
      symm := fun x v w ↦ by
        simp [inner, g.symm x (realPart (E x) v), g.symm x (imaginaryPart (E x) v)]
      pos := fun x v hv ↦ ?_
      isVonNBounded := fun x ↦ ?_
      contMDiff := ?_ }
  · rw [hinner]
    have hre := hnn x (realPart (E x) v)
    have him := hnn x (imaginaryPart (E x) v)
    by_cases h : realPart (E x) v = 0
    · have h' : imaginaryPart (E x) v ≠ 0 := fun h' ↦
        hv (complexification_ext (by simpa using h) (by simpa using h'))
      linarith [g.pos x _ h']
    · linarith [g.pos x _ h]
  · -- The unit set lies in `1 ⊗ U + i ⊗ U` for the unit set `U` of `g`.
    refine (((g.isVonNBounded x).image (oneTmulCLM (E x))).add
      ((g.isVonNBounded x).image (ITmulCLM (E x)))).subset fun v hv ↦ ?_
    simp only [Set.mem_ofPred_eq, hinner] at hv
    have hre := hnn x (realPart (E x) v)
    have him := hnn x (imaginaryPart (E x) v)
    refine ⟨_, ⟨realPart (E x) v, by simp only [Set.mem_ofPred_eq]; linarith, rfl⟩,
      _, ⟨imaginaryPart (E x) v, by simp only [Set.mem_ofPred_eq]; linarith, rfl⟩, ?_⟩
    simp
  · exact (ContMDiff.bilinearComp_bundle g.contMDiff contMDiff_realPartCLM_bundle).add_section
      (ContMDiff.bilinearComp_bundle g.contMDiff contMDiff_imaginaryPartCLM_bundle)

/-- The complexified metric is `g(s, s') + g(t, t')` on vectors with real parts `s`, `s'` and
imaginary parts `t`, `t'`. -/
@[simp]
theorem complexification_inner (g : ContMDiffRiemannianMetric IB n F E) (x : B)
    (v w : ℂ ⊗[ℝ] E x) :
    g.complexification.inner x v w =
      g.inner x (realPart (E x) v) (realPart (E x) w) +
        g.inner x (imaginaryPart (E x) v) (imaginaryPart (E x) w) := by
  simp [complexification]

/-- On pure tensors the complexified metric is `g_ℂ(z ⊗ v, w ⊗ u) = re (conj z * w) * g(v, u)`.
-/
theorem complexification_inner_tmul_tmul (g : ContMDiffRiemannianMetric IB n F E) (x : B)
    (z w : ℂ) (v u : E x) :
    g.complexification.inner x (z ⊗ₜ[ℝ] v) (w ⊗ₜ[ℝ] u) = (conj z * w).re * g.inner x v u := by
  simp only [complexification_inner, realPart_tmul, imaginaryPart_tmul, map_smul,
    smul_apply, smul_eq_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **The complexified metric is invariant under multiplication by `i`**, which sends `s + i t`
to `-t + i s`. -/
theorem complexification_inner_smul_I (g : ContMDiffRiemannianMetric IB n F E) (x : B)
    (v w : ℂ ⊗[ℝ] E x) :
    g.complexification.inner x (Complex.I • v) (Complex.I • w) =
      g.complexification.inner x v w := by
  simp only [complexification_inner, realPart_smul, imaginaryPart_smul, Complex.I_re,
    Complex.I_im, zero_smul, one_smul, zero_sub, zero_add, map_neg,
    neg_apply, neg_neg]
  ring

/-! ### The Hermitian metric -/

/-- The norm `‖s + i t‖ = √(g(s, s) + g(t, t))` of the complexified metric on a fibre
`ℂ ⊗[ℝ] E x` of the complexification. It is the norm that the complexified metric installs
through `Bundle.RiemannianBundle`, and induces the topology of the fibre. -/
-- This is the body of the scoped fibre norm of `Bundle.RiemannianBundle`, written out because
-- instance search cannot find that norm: `?V ?b =?= ℂ ⊗[ℝ] E x` does not unify `?V` with the
-- complexified bundle. It agrees definitionally with that norm, which
-- `Bundle.ContMDiffRiemannianMetric.complexInnerProductSpace` uses.
@[expose, implicit_reducible]
def complexificationNormedAddCommGroup (g : ContMDiffRiemannianMetric IB n F E) (x : B) :
    NormedAddCommGroup (ℂ ⊗[ℝ] E x) :=
  (g.complexification.toRiemannianMetric.toCore x).toNormedAddCommGroupOfTopology
    (g.complexification.toRiemannianMetric.continuousAt x)
    (g.complexification.toRiemannianMetric.isVonNBounded x)

/-- The real inner product of the complexified metric on a fibre `ℂ ⊗[ℝ] E x` of the
complexification, `⟪s + i t, s' + i t'⟫ = g(s, s') + g(t, t')`
(`Bundle.ContMDiffRiemannianMetric.complexificationRealInnerProductSpace_inner`). It is the real
part of `Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace`, and its real module
structure is that of `ℂ ⊗[ℝ] E x`. -/
@[expose, implicit_reducible]
def complexificationRealInnerProductSpace (g : ContMDiffRiemannianMetric IB n F E) (x : B) :
    letI := g.complexificationNormedAddCommGroup x
    InnerProductSpace ℝ (ℂ ⊗[ℝ] E x) :=
  .ofCoreOfTopology (g.complexification.toRiemannianMetric.toCore x)
    (g.complexification.toRiemannianMetric.continuousAt x)
    (g.complexification.toRiemannianMetric.isVonNBounded x)

/-- The real inner product of the complexification is the complexified metric. -/
@[simp]
theorem complexificationRealInnerProductSpace_inner (g : ContMDiffRiemannianMetric IB n F E)
    (x : B) (v w : ℂ ⊗[ℝ] E x) :
    letI := g.complexificationNormedAddCommGroup x
    letI := g.complexificationRealInnerProductSpace x
    Inner.inner ℝ v w = g.complexification.inner x v w := by
  rfl

/-- The real module structure of the real inner product of the complexification is that of
`ℂ ⊗[ℝ] E x`. -/
@[simp]
theorem complexificationRealInnerProductSpace_toModule (g : ContMDiffRiemannianMetric IB n F E)
    (x : B) :
    letI := g.complexificationNormedAddCommGroup x
    (g.complexificationRealInnerProductSpace x).toNormedSpace.toModule =
      (inferInstance : Module ℝ (ℂ ⊗[ℝ] E x)) := by
  rfl

/-- With the real inner products of `complexificationRealInnerProductSpace` on its fibres, the
complexification of a bundle with a `C^n` Riemannian metric is a `C^n` Riemannian bundle. -/
theorem isContMDiffRiemannianBundle_complexification (g : ContMDiffRiemannianMetric IB n F E) :
    letI : ∀ x, NormedAddCommGroup (ℂ ⊗[ℝ] E x) := g.complexificationNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℝ (ℂ ⊗[ℝ] E x) := g.complexificationRealInnerProductSpace
    IsContMDiffRiemannianBundle IB n (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) :=
  letI : ∀ x, NormedAddCommGroup (ℂ ⊗[ℝ] E x) := g.complexificationNormedAddCommGroup
  letI : ∀ x, InnerProductSpace ℝ (ℂ ⊗[ℝ] E x) := g.complexificationRealInnerProductSpace
  ⟨⟨g.complexification.inner, g.complexification.contMDiff, fun x v w ↦
    g.complexificationRealInnerProductSpace_inner x v w⟩⟩

/-- The norm `‖s + i t‖ = √(g(s, s) + g(t, t))` of the complexified metric is continuous on the
total space of `ℂ ⊗ E`, as is the norm of any continuous Riemannian metric. This is the continuity
of the fibre norm that the `L²` theory of sections of `ℂ ⊗ E` needs. -/
theorem continuousFiberNorm_complexification (g : ContMDiffRiemannianMetric IB n F E) :
    letI : ∀ x, NormedAddCommGroup (ℂ ⊗[ℝ] E x) := g.complexificationNormedAddCommGroup
    ContinuousFiberNorm (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x :=
  letI : ∀ x, NormedAddCommGroup (ℂ ⊗[ℝ] E x) := g.complexificationNormedAddCommGroup
  letI : ∀ x, InnerProductSpace ℝ (ℂ ⊗[ℝ] E x) := g.complexificationRealInnerProductSpace
  have := g.isContMDiffRiemannianBundle_complexification
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := IB) (n := n)
    (F := Complexification F) (V := fun x ↦ ℂ ⊗[ℝ] E x)
  inferInstance

/-- **The Hermitian metric of the complexification**: the complex inner product on a fibre
`ℂ ⊗[ℝ] E x` whose real part is the complexified metric,
`⟪s + i t, s' + i t'⟫ = g(s, s') + g(t, t') + i (g(s, t') - g(t, s'))`
(`Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace_inner`). Its complex module
structure is that of `ℂ ⊗[ℝ] E x`. -/
@[expose, implicit_reducible]
def complexificationInnerProductSpace (g : ContMDiffRiemannianMetric IB n F E) (x : B) :
    letI := g.complexificationNormedAddCommGroup x
    InnerProductSpace ℂ (ℂ ⊗[ℝ] E x) :=
  letI : RiemannianBundle (fun x ↦ ℂ ⊗[ℝ] E x) := ⟨g.complexification.toRiemannianMetric⟩
  g.complexification.complexInnerProductSpace g.complexification_inner_smul_I x

/-- The complex module structure of the Hermitian metric of the complexification is that of
`ℂ ⊗[ℝ] E x`. -/
@[simp]
theorem complexificationInnerProductSpace_toModule (g : ContMDiffRiemannianMetric IB n F E)
    (x : B) :
    letI := g.complexificationNormedAddCommGroup x
    (g.complexificationInnerProductSpace x).toNormedSpace.toModule =
      (inferInstance : Module ℂ (ℂ ⊗[ℝ] E x)) := by
  rfl

/-- The Hermitian metric of the complexification is `⟪v, w⟫ = g_ℂ(v, w) + i g_ℂ(i v, w)` in terms of
the complexified metric `g_ℂ`. -/
theorem complexificationInnerProductSpace_inner_eq_complexification
    (g : ContMDiffRiemannianMetric IB n F E) (x : B) (v w : ℂ ⊗[ℝ] E x) :
    letI := g.complexificationNormedAddCommGroup x
    letI := g.complexificationInnerProductSpace x
    Inner.inner ℂ v w =
      (g.complexification.inner x v w : ℂ) +
        Complex.I * (g.complexification.inner x (Complex.I • v) w : ℂ) :=
  g.complexification.complexInnerProductSpace_inner g.complexification_inner_smul_I x v w

/-- **The Hermitian metric of the complexification is `C^n`** in the sense of complex bundles: when
the real structure of each fibre `ℂ ⊗[ℝ] E x` is read off its Hermitian metric
(`NormedSpace.complexToReal`, `InnerProductSpace.rclikeToReal`), the complexification of a bundle
with a `C^n` Riemannian metric is a `C^n` Riemannian bundle. This is the form in which the elliptic
theory of complex bundles takes the metric. -/
theorem isContMDiffRiemannianBundle_rclikeToReal_complexification
    (g : ContMDiffRiemannianMetric IB n F E) :
    letI := g.complexificationNormedAddCommGroup
    letI := g.complexificationInnerProductSpace
    letI : ∀ x, Module ℝ (ℂ ⊗[ℝ] E x) := fun x ↦
      (NormedSpace.complexToReal (E := ℂ ⊗[ℝ] E x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (ℂ ⊗[ℝ] E x)
    IsContMDiffRiemannianBundle IB n (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) := by
  let := g.complexificationNormedAddCommGroup
  let := g.complexificationInnerProductSpace
  let : ∀ x, Module ℝ (ℂ ⊗[ℝ] E x) := fun x ↦
    (NormedSpace.complexToReal (E := ℂ ⊗[ℝ] E x)).toModule
  have : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (ℂ ⊗[ℝ] E x)
  refine ⟨⟨g.complexification.inner, g.complexification.contMDiff, fun x v w ↦ ?_⟩⟩
  rw [real_inner_eq_re_inner ℂ, g.complexificationInnerProductSpace_inner_eq_complexification]
  simp only [RCLike.re_to_complex, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_self, add_zero]
  -- the two sides differ only in the real module structure of the fibre, read off its complex
  -- structure on the left, which is the one of `ℂ ⊗[ℝ] E x` definitionally
  rfl

/-- **The Hermitian metric of the complexification** is
`⟪s + i t, s' + i t'⟫ = g(s, s') + g(t, t') + i (g(s, t') - g(t, s'))`. -/
theorem complexificationInnerProductSpace_inner (g : ContMDiffRiemannianMetric IB n F E)
    (x : B) (v w : ℂ ⊗[ℝ] E x) :
    letI := g.complexificationNormedAddCommGroup x
    letI := g.complexificationInnerProductSpace x
    Inner.inner ℂ v w =
      ((g.inner x (realPart (E x) v) (realPart (E x) w) +
          g.inner x (imaginaryPart (E x) v) (imaginaryPart (E x) w) : ℝ) : ℂ) +
        Complex.I * ((g.inner x (realPart (E x) v) (imaginaryPart (E x) w) -
          g.inner x (imaginaryPart (E x) v) (realPart (E x) w) : ℝ) : ℂ) := by
  refine (g.complexificationInnerProductSpace_inner_eq_complexification x v w).trans ?_
  simp only [complexification_inner, realPart_smul, imaginaryPart_smul, Complex.I_re, Complex.I_im,
    zero_smul, one_smul, zero_sub, zero_add, map_neg, neg_apply]
  push_cast
  ring

/-- On pure tensors the Hermitian metric of the complexification is
`⟪z ⊗ v, w ⊗ u⟫ = conj z * w * g(v, u)`. -/
@[simp]
theorem complexificationInnerProductSpace_inner_tmul_tmul (g : ContMDiffRiemannianMetric IB n F E)
    (x : B) (z w : ℂ) (v u : E x) :
    letI := g.complexificationNormedAddCommGroup x
    letI := g.complexificationInnerProductSpace x
    Inner.inner ℂ (z ⊗ₜ[ℝ] v) (w ⊗ₜ[ℝ] u) = conj z * w * (g.inner x v u : ℂ) := by
  refine (g.complexificationInnerProductSpace_inner x _ _).trans ?_
  simp only [realPart_tmul, imaginaryPart_tmul, map_smul, smul_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

/-- **The Hermitian metric of the complexification is the sesquilinear complexification of `g`**
(`LinearMap.BilinForm.sesqComplexification`) in every fibre. -/
theorem complexificationInnerProductSpace_inner_eq_sesqComplexification
    (g : ContMDiffRiemannianMetric IB n F E) (x : B) (v w : ℂ ⊗[ℝ] E x) :
    letI := g.complexificationNormedAddCommGroup x
    letI := g.complexificationInnerProductSpace x
    Inner.inner ℂ v w = LinearMap.BilinForm.sesqComplexification (g.inner x).toLinearMap₁₂ v w := by
  let := g.complexificationNormedAddCommGroup x
  let := g.complexificationInnerProductSpace x
  induction v using TensorProduct.inductionOn with
  | add v₁ v₂ h₁ h₂ => rw [inner_add_left, h₁, h₂, map_add, LinearMap.add_apply]
  | tmul z v =>
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ h₁ h₂ => rw [inner_add_right, h₁, h₂, map_add]
    | tmul w u =>
      rw [complexificationInnerProductSpace_inner_tmul_tmul,
        LinearMap.BilinForm.sesqComplexification_tmul_tmul,
        ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]

/-- The real part of the Hermitian metric of the complexification is the complexified metric,
`Re ⟪v, w⟫ = g_ℂ(v, w)`. -/
@[simp]
theorem re_inner_complexificationInnerProductSpace (g : ContMDiffRiemannianMetric IB n F E)
    (x : B) (v w : ℂ ⊗[ℝ] E x) :
    letI := g.complexificationNormedAddCommGroup x
    letI := g.complexificationInnerProductSpace x
    (Inner.inner ℂ v w).re = g.complexification.inner x v w := by
  rw [complexificationInnerProductSpace_inner_eq_complexification]
  simp

/-- With the real parts `Re ⟪v, w⟫` of its Hermitian metric on the fibres
(`InnerProductSpace.rclikeToReal`), the complexification of a bundle with a `C^n` Riemannian metric
is a `C^n` Riemannian bundle, since these real parts are the complexified metric. -/
theorem isContMDiffRiemannianBundle_rclikeToReal_complexification
    (g : ContMDiffRiemannianMetric IB n F E) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : B) : Module ℝ (ℂ ⊗[ℝ] E x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] E x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) :=
      instVectorBundleRealComplexification F E
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (ℂ ⊗[ℝ] E x)
    IsContMDiffRiemannianBundle IB n (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) :=
  letI := fun x ↦ g.complexificationNormedAddCommGroup x
  letI := fun x ↦ g.complexificationInnerProductSpace x
  letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
  letI (x : B) : Module ℝ (ℂ ⊗[ℝ] E x) :=
    (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] E x)).toModule
  haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) :=
    instVectorBundleRealComplexification F E
  letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (ℂ ⊗[ℝ] E x)
  ⟨⟨g.complexification.inner, g.complexification.contMDiff, fun x v w ↦
    (real_inner_eq_re_inner ℂ v w).trans (g.re_inner_complexificationInnerProductSpace x v w)⟩⟩

/-- The norm of the complexified metric is continuous on the total space of the
complexification. -/
theorem continuousFiberNorm_complexification (g : ContMDiffRiemannianMetric IB n F E) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    ContinuousFiberNorm (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) := by
  let := fun x ↦ g.complexificationNormedAddCommGroup x
  let := fun x ↦ g.complexificationRealInnerProductSpace x
  have := g.isContMDiffRiemannianBundle_complexification.toIsContinuousRiemannianBundle
  infer_instance

/-- The norm of the complexified metric is `‖s + i t‖² = g(s, s) + g(t, t)`. -/
theorem complexificationNormedAddCommGroup_norm_sq (g : ContMDiffRiemannianMetric IB n F E)
    (x : B) (v : ℂ ⊗[ℝ] E x) :
    letI := g.complexificationNormedAddCommGroup x
    ‖v‖ ^ 2 =
      g.inner x (realPart (E x) v) (realPart (E x) v) +
        g.inner x (imaginaryPart (E x) v) (imaginaryPart (E x) v) :=
  (g.complexification.norm_sq x v).trans (g.complexification_inner x v v)

end Bundle.ContMDiffRiemannianMetric
