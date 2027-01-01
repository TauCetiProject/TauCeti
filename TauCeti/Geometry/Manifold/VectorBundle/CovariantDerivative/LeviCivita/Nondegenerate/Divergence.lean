/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Trace.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Divergence
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Conformal
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Leibniz
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.SMul
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.LinearAlgebra.BilinearForm.Trace.Scaling
import TauCeti.Topology.Algebra.Module.BilinearForm.Trace

/-!
# Traces and divergences of bilinear tensors for nondegenerate metrics

Let `g` be a nondegenerate metric of any signature on a manifold and let `∇` be a connection on its
tangent bundle. For a field `b` of bilinear forms, the divergence is the field of covectors

`(div b)(w) = tr_g ((u, v) ↦ (∇_v b)(u, w))`,

which is `∑ i, ε_i (∇_{e_i} b)(e_i, w)` in a `g`-orthonormal basis with `ε_i = g(e_i, e_i)`. If `∇`
is compatible with `g` and `b` is differentiable, then the trace with respect to `g` commutes with
covariant differentiation, `d (tr_g b) = tr_g (∇b)`, and `div (b - f g) = div b - df` for a
differentiable function `f`.

## Main definitions and results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `divergenceBilinearTensor`, `divergenceBilinearTensor_apply`: the divergence of a field of
  bilinear forms, and its defining formula.
* `divergenceBilinearTensor_apply_eq_sum_dualBasis`, `divergenceBilinearTensor_apply_eq_sum_div`:
  its values in a basis and the dual basis, and in an orthogonal basis.
* `divergenceBilinearTensor_congr`, `divergenceBilinearTensor_congr_of_eventuallyEq`: the
  divergence at a point depends only on the connection on vector fields differentiable there, and on
  the field near that point.
* `divergenceBilinearTensor_const_smul`, `divergenceBilinearTensor_add`,
  `divergenceBilinearTensor_sub`: compatibility with constant scaling, and with sums and differences
  of differentiable fields.
* `divergenceBilinearTensor_rescale`: for a fixed connection, the metric `f g` has divergence
  `f⁻¹ div b`.
* `contMDiff_divergenceBilinearTensor`: the divergence of a smooth field is a smooth covector field.
* `divergenceBilinearTensor_eq_of_apply_eq_inner`, `divergenceBilinearTensor_ofRiemannianBundle`:
  agreement with the Riemannian divergence.
* `IsMetricCompatible.mvfderiv_traceOf`: `d (tr_g b) = tr_g (∇b)`.
* `IsMetricCompatible.divergenceBilinearTensor_smul_self`,
  `IsMetricCompatible.divergenceBilinearTensor_sub_smul`: `div (f g) = df` and
  `div (b - f g) = div b - df`.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapters 2 and 3.
-/

public section

open Bundle FiberBundle Module
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  (b : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) {x : M}

/-! ### The divergence -/

/-- The **divergence of a field of bilinear forms** `b` with respect to a nondegenerate metric `g`:
the covector `w ↦ tr_g ((u, v) ↦ (∇_v b)(u, w))`, contracting the direction of differentiation
against the first argument of `b`. -/
def divergenceBilinearTensor (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap <| (g x).toBilinForm.traceOf (g.nondegenerate x) <|
    LinearMap.lflip.toLinearMap ∘ₗ
      (ContinuousLinearMap.toLinearMap₁₂ (cov.derivBilinearTensor b x)).compr₂
        (ContinuousLinearMap.coeLM ℝ)

/-- For a basis `e` with `g`-dual basis `e'`, so that `g(e'_i, e_j) = δ_ij`, the divergence of `b`
is `(div b)(w) = ∑ i, (∇_{e_i} b)(e'_i, w)`. -/
theorem divergenceBilinearTensor_apply_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℝ (TangentSpace I x)) (w : TangentSpace I x) :
    g.divergenceBilinearTensor cov b x w = ∑ i, cov.derivBilinearTensor b x
      ((g x).toBilinForm.dualBasis (g.nondegenerate x) e i) w (e i) := by
  rw [divergenceBilinearTensor, LinearMap.BilinForm.traceOf_eq_sum_dualBasis _ _ _ e,
    LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply]
  simp [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]

/-- The defining formula of the divergence, `(div b)(w) = tr_g ((u, v) ↦ (∇_v b)(u, w))`. -/
theorem divergenceBilinearTensor_apply (w : TangentSpace I x) :
    g.divergenceBilinearTensor cov b x w = (g x).toBilinForm.traceOf (g.nondegenerate x)
      (ContinuousLinearMap.coeLM ℝ ∘ₗ
        (ContinuousLinearMap.toLinearMap₁₂ (cov.derivBilinearTensor b x)).flip w) := by
  classical
  let e := finBasis ℝ (TangentSpace I x)
  simp [g.divergenceBilinearTensor_apply_eq_sum_dualBasis cov b e,
    LinearMap.BilinForm.traceOf_eq_sum_dualBasis _ _ _ e,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]

/-- In a `g`-orthogonal basis, `(div b)(w) = ∑ i, (∇_{e_i} b)(e_i, w) / g(e_i, e_i)`. -/
theorem divergenceBilinearTensor_apply_eq_sum_div {ι : Type*} [Fintype ι]
    (e : Basis ι ℝ (TangentSpace I x)) (he : (g x).toBilinForm.IsOrthoᵢ e)
    (w : TangentSpace I x) :
    g.divergenceBilinearTensor cov b x w =
      ∑ i, cov.derivBilinearTensor b x (e i) w (e i) / g x (e i) (e i) := by
  rw [divergenceBilinearTensor, LinearMap.BilinForm.traceOf_eq_sum_inv_smul _ _ _ e he,
    LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply]
  simp [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, inv_mul_eq_div]

/-- The divergence at `x` depends only on the values at `x` of the connection on vector fields
differentiable there. -/
theorem divergenceBilinearTensor_congr
    {cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (h : ∀ ⦃Y : Π y : M, TangentSpace I y⦄, MDiffAt (T% Y) x → cov Y x = cov' Y x) :
    g.divergenceBilinearTensor cov b x = g.divergenceBilinearTensor cov' b x := by
  rw [divergenceBilinearTensor, divergenceBilinearTensor, cov.derivBilinearTensor_congr h]

variable {b} in
/-- The divergence of a field of bilinear forms at `x` depends only on the field near `x`. -/
theorem divergenceBilinearTensor_congr_of_eventuallyEq
    {b' : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : ∀ᶠ y in 𝓝 x, b y = b' y) :
    g.divergenceBilinearTensor cov b x = g.divergenceBilinearTensor cov b' x := by
  rw [divergenceBilinearTensor, divergenceBilinearTensor,
    cov.derivBilinearTensor_congr_of_eventuallyEq h]

/-- The divergence of `b` vanishes at a point where `b` is parallel. -/
theorem divergenceBilinearTensor_eq_zero_of_derivBilinearTensor_eq_zero
    (h : cov.derivBilinearTensor b x = 0) : g.divergenceBilinearTensor cov b x = 0 := by
  classical
  ext w
  simp [g.divergenceBilinearTensor_apply_eq_sum_dualBasis cov b (finBasis ℝ (TangentSpace I x)), h]

/-- The zero field of bilinear forms has zero divergence. -/
@[simp]
theorem divergenceBilinearTensor_zero :
    g.divergenceBilinearTensor cov
      (0 : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x = 0 :=
  g.divergenceBilinearTensor_eq_zero_of_derivBilinearTensor_eq_zero cov 0
    cov.derivBilinearTensor_zero

/-- The divergence of a field of bilinear forms commutes with constant real scaling. -/
@[simp]
theorem divergenceBilinearTensor_const_smul (c : ℝ) :
    g.divergenceBilinearTensor cov (c • b) x = c • g.divergenceBilinearTensor cov b x := by
  classical
  ext w
  simp [g.divergenceBilinearTensor_apply_eq_sum_dualBasis cov _ (finBasis ℝ (TangentSpace I x)),
    Finset.mul_sum]

variable {b} in
/-- The divergence of a sum of two differentiable fields of bilinear forms is the sum of their
divergences. -/
theorem divergenceBilinearTensor_add
    {b' : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x)
    (hb' : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b' y (σ y) (τ y)) x) :
    g.divergenceBilinearTensor cov (fun y ↦ b y + b' y) x =
      g.divergenceBilinearTensor cov b x + g.divergenceBilinearTensor cov b' x := by
  classical
  ext w
  simp [g.divergenceBilinearTensor_apply_eq_sum_dualBasis cov _ (finBasis ℝ (TangentSpace I x)),
    cov.derivBilinearTensor_add_apply hb hb', Finset.sum_add_distrib]

variable {b} in
/-- The divergence of a difference of two differentiable fields of bilinear forms is the difference
of their divergences. -/
theorem divergenceBilinearTensor_sub
    {b' : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x)
    (hb' : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b' y (σ y) (τ y)) x) :
    g.divergenceBilinearTensor cov (fun y ↦ b y - b' y) x =
      g.divergenceBilinearTensor cov b x - g.divergenceBilinearTensor cov b' x := by
  classical
  ext w
  simp [g.divergenceBilinearTensor_apply_eq_sum_dualBasis cov _ (finBasis ℝ (TangentSpace I x)),
    cov.derivBilinearTensor_sub_apply hb hb']

/-- For a fixed connection, multiplying the metric by a nowhere vanishing function `f` divides the
divergence of a field of bilinear forms by `f`. For constant `f` the two metrics have the same
Levi-Civita connections. -/
@[simp]
theorem divergenceBilinearTensor_rescale (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) k f)
    (hf0 : ∀ x, f x ≠ 0) (x : M) :
    (g.rescale f hf hf0).divergenceBilinearTensor cov b x =
      (f x)⁻¹ • g.divergenceBilinearTensor cov b x := by
  ext w
  have hnd : (f x • (g x).toBilinForm).Nondegenerate := by
    rw [← g.toBilinForm_rescale f hf hf0]
    exact (g.rescale f hf hf0).nondegenerate x
  rw [smul_apply, divergenceBilinearTensor_apply, divergenceBilinearTensor_apply]
  simp only [toBilinForm_rescale]
  exact LinearMap.BilinForm.traceOf_smul_left (g.nondegenerate x) hnd _

variable {b} in
/-- The divergence of a smooth field of bilinear forms, for a smooth connection and a smooth
metric, is a smooth covector field. -/
theorem contMDiff_divergenceBilinearTensor [T2Space M] (hk : ∞ ≤ k)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (b x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        (g.divergenceBilinearTensor cov b x)) := by
  refine (contMDiff_hom_iff (W := Bundle.Trivial M ℝ) _).2 fun W hW ↦
    Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, ?_⟩
  simp only [divergenceBilinearTensor_apply]
  -- The contracted form `(u, v) ↦ (∇_v b)(u, W)` is smooth because its values on smooth fields are.
  let C (y : M) : LinearMap.BilinForm ℝ (TangentSpace I y) :=
    ContinuousLinearMap.coeLM ℝ ∘ₗ
      (ContinuousLinearMap.toLinearMap₁₂ (cov.derivBilinearTensor b y)).flip (W y)
  have hC : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
        (C x).toContinuousBilinearMap) := by
    refine (contMDiff_hom_iff _).2 fun U hU ↦ (contMDiff_hom_iff (W := Bundle.Trivial M ℝ) _).2
      fun X hX ↦ Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, ?_⟩
    exact cov.contMDiff_derivBilinearTensor_apply (n := ∞) hb hU hW hX
  simpa only [LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap] using
    g.contMDiff_traceOf hk hC

/-- With respect to the inner product of a Riemannian bundle, the divergence is
`CovariantDerivative.divergenceBilinearTensor`. -/
theorem divergenceBilinearTensor_eq_of_apply_eq_inner
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ v w : TangentSpace I x, g x v w = inner ℝ v w) :
    g.divergenceBilinearTensor cov b x = cov.divergenceBilinearTensor b x := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  ext w
  rw [cov.divergenceBilinearTensor_apply_eq_sum b e,
    g.divergenceBilinearTensor_apply_eq_sum_div cov b e.toBasis
      (LinearMap.isOrthoᵢ_def.2 fun i j hij ↦ ?_)]
  · simp [hg]
  · simpa [hg] using e.inner_eq_zero hij

/-- The divergence with respect to the metric of a Riemannian bundle, regarded as a nondegenerate
metric, is the Riemannian divergence `CovariantDerivative.divergenceBilinearTensor`. -/
@[simp]
theorem divergenceBilinearTensor_ofRiemannianBundle
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    (ofRiemannianBundle I M).divergenceBilinearTensor cov b = cov.divergenceBilinearTensor b :=
  funext fun x ↦
    divergenceBilinearTensor_eq_of_apply_eq_inner _ cov b (ofRiemannianBundle_apply I M x)

/-! ### Traces of bilinear tensors -/

variable {g cov b}

/-- **The trace commutes with covariant differentiation.** For a connection compatible with a
nondegenerate metric `g` and a differentiable field `b` of bilinear forms, `d (tr_g b)` is the trace
of `∇b` over the two arguments of `b`. -/
theorem IsMetricCompatible.mvfderiv_traceOf (hcov : g.IsMetricCompatible cov) (hk : k ≠ 0)
    (hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x) :
    mvfderiv I (fun y ↦ (g y).toBilinForm.traceOf (g.nondegenerate y) (b y).toBilinForm) x =
      (g x).toBilinForm.traceOf (g.nondegenerate x)
        (ContinuousLinearMap.toLinearMap₁₂ (cov.derivBilinearTensor b x)) := by
  -- `A = g⁻¹ b` is the endomorphism field with `g(A u, w) = b(u, w)`.
  let A : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y := fun y ↦ (g y).inverse ∘L b y
  have hgA (y : M) (u w : TangentSpace I y) : g y (A y u) w = b y u w := by
    simpa only [A, ContinuousLinearMap.comp_apply] using
      g.isStrong.apply_inverse_apply y (b y u) w
  have hA : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y)) x :=
    (g.isStrong.contMDiff_inverse.mdifferentiable hk x).clm_bundle_comp
      (mdifferentiableAt_bilinearField_of_apply₂ hb)
  ext v
  simp only [← ContinuousLinearMap.traceCLM_inverse_comp_eq_traceOf, traceCLM_apply]
  refine (cov.mvfderiv_trace_eq_trace_hom hA v).trans ?_
  have key (u w : TangentSpace I x) :
      g x (cov.hom cov A x v u) w = cov.derivBilinearTensor b x u w v := by
    have hu := mdifferentiableAt_extend I E u
    have hw := mdifferentiableAt_extend I E w
    have h₁ := cov.hom_apply cov hA hu v
    have h₂ := cov.derivBilinearTensor_apply hb hu hw v
    have h₃ := hcov.mvfderiv_eq (hA.clm_bundle_apply hu) hw v
    simp only [hgA, extend_apply_self] at h₁ h₂ h₃
    rw [h₁, h₂, h₃, map_sub, _root_.sub_apply, hgA]
    ring
  rw [← (g x).toBilinForm.traceOf_eq_trace (g.nondegenerate x)
    (C := (ContinuousLinearMap.toLinearMap₁₂ (cov.derivBilinearTensor b x)).compr₂
      (LinearMap.applyₗ v ∘ₗ ContinuousLinearMap.coeLM ℝ)) (S := (cov.hom cov A x v).toLinearMap)
    (fun u w ↦ by
      simpa only [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.coe_coe,
        LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
        ContinuousLinearMap.coeLM_apply,
        ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] using key u w),
    LinearMap.BilinForm.traceOf_compr₂, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
    ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe]

/-! ### Function multiples of the metric -/

/-- For a connection compatible with `g` and a differentiable function `f`,
`(∇_v (f g))(u, w) = df(v) g(u, w)`. -/
theorem IsMetricCompatible.derivBilinearTensor_smul_self_apply (hcov : g.IsMetricCompatible cov)
    (hk : k ≠ 0) {f : M → ℝ} (hf : MDiffAt f x) (u w v : TangentSpace I x) :
    cov.derivBilinearTensor (fun y ↦ f y • g y) x u w v = mvfderiv I f x v * g x u w := by
  rw [cov.derivBilinearTensor_smul_apply hf (fun _ _ ↦ g.mdifferentiableAt_apply hk),
    (isMetricCompatible_iff_derivBilinearTensor_eq_zero hk).1 hcov x]
  simp

/-- For a connection compatible with `g` and a differentiable function `f`, `div (f g) = df`. -/
theorem IsMetricCompatible.divergenceBilinearTensor_smul_self (hcov : g.IsMetricCompatible cov)
    (hk : k ≠ 0) {f : M → ℝ} (hf : MDiffAt f x) :
    g.divergenceBilinearTensor cov (fun y ↦ f y • g y) x = mvfderiv I f x := by
  classical
  let e := finBasis ℝ (TangentSpace I x)
  ext w
  rw [g.divergenceBilinearTensor_apply_eq_sum_dualBasis cov _ e]
  simp only [hcov.derivBilinearTensor_smul_self_apply hk hf]
  -- The coefficients `g(e'_i, w)` expand `w` in the basis `e`.
  conv_rhs => rw [← LinearMap.BilinForm.sum_apply_dualBasis_smul (g.nondegenerate x) e w]
  simp [mul_comm]

/-- For a connection compatible with `g`, a differentiable function `f` and a differentiable field
`b` of bilinear forms, `div (b - f g) = div b - df`. -/
theorem IsMetricCompatible.divergenceBilinearTensor_sub_smul (hcov : g.IsMetricCompatible cov)
    (hk : k ≠ 0) {f : M → ℝ} (hf : MDiffAt f x)
    (hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x) :
    g.divergenceBilinearTensor cov (fun y ↦ b y - f y • g y) x =
      g.divergenceBilinearTensor cov b x - mvfderiv I f x := by
  rw [g.divergenceBilinearTensor_sub cov hb
      (fun σ τ hσ hτ ↦ by
        simpa only [_root_.smul_apply, smul_eq_mul, Pi.mul_def] using
          hf.mul (g.mdifferentiableAt_apply hk hσ hτ)),
    hcov.divergenceBilinearTensor_smul_self hk hf]

end TauCeti.Manifold.ContMDiffNondegenerateMetric
