/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.DeSitter
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Hyperboloid
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Hypersurface
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Quadric
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.ModelSpace
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# The sphere, the hyperboloid, de Sitter space, and the axes of Minkowski space

The Gauss equation of `TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Gauss`
gives the curvature of the three model hyperquadrics, in every dimension:

* the unit sphere in a Euclidean space has constant curvature `1`;
* the hyperboloid `{-t² + ‖x‖² = -1}` in Minkowski space, a spacelike hypersurface with timelike
  normal, has constant curvature `-1`;
* de Sitter space `{-t² + ‖x‖² = 1}`, a timelike hypersurface with spacelike normal, has constant
  curvature `1`.

In dimension two these are the surfaces of curvature `1`, `-1` and `1` in `ℝ³` and `ℝ^{1,2}`. The
sign of the curvature is that of the square of the unit normal, and not of the ambient signature.

In Minkowski space `ℝ × V`, the space axis `{t = 0}` has signature `(dim V, 0)` and the time axis
`{x = 0}` has signature `(0, 1)`. For `V = ℝ` these are the lines of signature `(1, 0)` and `(0, 1)`
in the Minkowski plane `ℝ^{1,1}`. Both have vanishing second fundamental form.
-/

public section

open Bundle CovariantDerivative Module QuadraticForm TauCeti TauCeti.Manifold
open TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped ContDiff Manifold Topology InnerProductSpace

namespace TauCeti.Examples.NondegenerateImmersion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Hyperquadrics -/

private theorem minkowskiMetric_apply_eq_lorentzForm [FiniteDimensional ℝ V] (p : ℝ × V)
    (v w : TangentSpace 𝓘(ℝ, ℝ × V) p) :
    (minkowskiMetric V ∞).val p v w = lorentzForm (E := V) v w := by
  rw [LorentzianMetric.val_apply]
  exact (minkowskiMetric_apply_eq_inner p v w).trans
    ((neg_add_eq_sub _ _).trans (lorentzForm_apply (E := V) v w).symm)

/-- Constant curvature of a hyperquadric, for a smooth Levi-Civita connection of a metric which is
induced from a constant metric. -/
private theorem curvatureTensor_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {k : ℕ∞ω}
    {gM : ContMDiffNondegenerateMetric (I := I) (M := M) k}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : gM.IsLeviCivitaConnection cov)
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, F)) (M := F) ∞) {b : F →L[ℝ] F →L[ℝ] ℝ}
    (hb : ∀ (p : F) (v w : TangentSpace 𝓘(ℝ, F) p), g p v w = b v w)
    (hdim : finrank ℝ E + 1 = finrank ℝ F) {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hgM : ∀ y (v w : TangentSpace I y),
      gM y v w = g (f y) (mfderiv I 𝓘(ℝ, F) f y v) (mfderiv I 𝓘(ℝ, F) f y w))
    {ε : ℝ} (hε : ε ^ 2 = 1) (hfε : ∀ y, b (f y) (f y) = ε) (x : M) (u v w : TangentSpace I x) :
    cov.curvatureTensor x u v w = ε • (gM x v w • u - gM x u w • v) := by
  have hN := g.isLeviCivitaConnection_leviCivitaConnection
  have := hN.contMDiffCovariantDerivative (n := ∞) le_rfl (by simp)
  exact hcov.curvatureTensor_eq_of_eventually_apply_self_eq hN (by simp) hb hdim
    ((hf x).of_le (by norm_cast))
    (.of_forall fun y ↦ by ext v w; rw [hgM, inducedFormL_apply]) hε (.of_forall hfε) u v w

/-- **The unit sphere** `Sⁿ` in a Euclidean space of dimension `n + 1`, with its round metric, has
constant curvature `1`: the Gauss equation with `ε = 1` recovers
`TauCeti.curvatureTensor_sphere`. -/
example [FiniteDimensional ℝ V] {n : ℕ} [Fact (finrank ℝ V = n + 1)]
    {cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (fun x : Metric.sphere (0 : V) 1 ↦ TangentSpace (𝓡 n) x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : (sphereRoundMetric (E := V) (n := n)).toNondegenerateMetric.IsLeviCivitaConnection cov)
    (x : Metric.sphere (0 : V) 1) (u v w : TangentSpace (𝓡 n) x) :
    cov.curvatureTensor x u v w =
      sphereRoundMetric.inner x v w • u - sphereRoundMetric.inner x u w • v := by
  have h := curvatureTensor_eq hcov
    (.const (innerSL ℝ) ⟨fun v w ↦ by simp [real_inner_comm]⟩
      ⟨fun v h ↦ inner_self_eq_zero.1 (h v), fun v h ↦ inner_self_eq_zero.1 (h v)⟩)
    (fun _ v w ↦ const_apply _ _ _ _ v w)
    (by rw [finrank_euclideanSpace_fin, (Fact.out : finrank ℝ V = n + 1)])
    contMDiff_coe_sphere (fun y v w ↦ ?_) (ε := 1) (by norm_num) (fun y ↦ ?_) x u v w
  · simpa using h
  · rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, sphereRoundMetric_inner]
    -- `mvfderiv` is `mfderiv` followed by the identity of `V`, and the metric is the inner product.
    exact (const_apply (innerSL ℝ) _ _ _ _ _).symm
  · exact (real_inner_self_eq_norm_sq _).trans (by rw [norm_eq_of_mem_sphere, one_pow])

/-- **The hyperboloid** `{-t² + ‖x‖² = -1}` in Minkowski space, parametrized as a graph over `V`,
has constant curvature `-1`: the Gauss equation with `ε = -1` recovers
`TauCeti.Manifold.curvatureTensor_hyperboloidGraphMetric`. -/
example [FiniteDimensional ℝ V]
    {cov : CovariantDerivative 𝓘(ℝ, V) V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : (hyperboloidGraphMetric V).toNondegenerateMetric.IsLeviCivitaConnection cov)
    (x : V) (u v w : TangentSpace 𝓘(ℝ, V) x) :
    cov.curvatureTensor x u v w =
      -((hyperboloidGraphMetric V).inner x v w • u -
        (hyperboloidGraphMetric V).inner x u w • v) := by
  have h := curvatureTensor_eq hcov (minkowskiMetric V ∞).val (b := lorentzForm)
    minkowskiMetric_apply_eq_lorentzForm (by simp [add_comm])
    (f := fun y : V ↦ (Hyperboloid.parametrization y : ℝ × V))
    Hyperboloid.contDiff_parametrization.contMDiff (fun y v w ↦ ?_) (ε := -1) (by norm_num)
    (fun y ↦ ?_) x u v w
  · simpa using h
  · rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      hyperboloidGraphMetric_inner_eq_lorentzForm, minkowskiMetric_apply_eq_lorentzForm,
      mfderiv_eq_fderiv]
    rfl
  · simp only [lorentzForm_apply, Hyperboloid.coe_parametrization, real_inner_self_eq_norm_sq]
    rw [Real.mul_self_sqrt (by positivity)]
    ring

/-- **De Sitter space** `{-t² + ‖x‖² = 1}` in Minkowski space has constant curvature `1`. -/
theorem curvatureTensor_deSitter [FiniteDimensional ℝ V] {n : ℕ} [Fact (finrank ℝ V = n + 1)]
    {cov : CovariantDerivative (𝓘(ℝ).prod (𝓡 n)) (ℝ × EuclideanSpace ℝ (Fin n))
      (fun p : ℝ × Metric.sphere (0 : V) 1 ↦ TangentSpace (𝓘(ℝ).prod (𝓡 n)) p)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : (deSitterMetric V n ∞).val.IsLeviCivitaConnection cov)
    (p : ℝ × Metric.sphere (0 : V) 1) (u v w : TangentSpace (𝓘(ℝ).prod (𝓡 n)) p) :
    cov.curvatureTensor p u v w =
      deSitterMetric V n ∞ p v w • u - deSitterMetric V n ∞ p u w • v := by
  have h := curvatureTensor_eq hcov (minkowskiMetric V ∞).val (b := lorentzForm)
    minkowskiMetric_apply_eq_lorentzForm
    (by simp [(Fact.out : finrank ℝ V = n + 1), add_comm, add_left_comm])
    contMDiff_deSitterToMinkowski
    (fun y v w ↦ by
      rw [LorentzianMetric.val_apply, LorentzianMetric.val_apply,
        minkowskiMetric_mfderiv_deSitterToMinkowski]) (ε := 1) (by norm_num)
    (fun y ↦ ?_) p u v w
  · simpa using h
  · have hy : ⟪(y.2 : V), y.2⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    simp only [lorentzForm_apply, deSitterToMinkowski_apply, real_inner_smul_left,
      real_inner_smul_right, hy]
    linear_combination Real.cosh_sq y.1

/-! ### The axes of Minkowski space -/

section Axes

variable [FiniteDimensional ℝ V]

/-- The form induced on the time axis `{x = 0}`, as the image of `t ↦ (t, 0)`, is `-dt²`. -/
theorem inducedForm_timeAxis (t : ℝ) (a b : TangentSpace 𝓘(ℝ, ℝ) t) :
    (minkowskiMetric V ∞).val.inducedForm 𝓘(ℝ, ℝ) (ContinuousLinearMap.inl ℝ ℝ V) t a b =
      -(NormedSpace.fromTangentSpace t a * NormedSpace.fromTangentSpace t b) := by
  rw [inducedForm_apply, minkowskiMetric_apply_eq_lorentzForm, mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  -- The identifications of the tangent spaces with `ℝ` and `ℝ × V` are the identity.
  change lorentzForm (E := V) (NormedSpace.fromTangentSpace t a, 0)
    (NormedSpace.fromTangentSpace t b, 0) = _
  rw [lorentzForm_apply, inner_zero_left, zero_sub]

/-- The form induced on the space axis `{t = 0}`, as the image of `x ↦ (0, x)`, is the inner
product. -/
theorem inducedForm_spaceAxis (x : V) (v w : TangentSpace 𝓘(ℝ, V) x) :
    (minkowskiMetric V ∞).val.inducedForm 𝓘(ℝ, V) (ContinuousLinearMap.inr ℝ ℝ V) x v w =
      ⟪NormedSpace.fromTangentSpace x v, NormedSpace.fromTangentSpace x w⟫_ℝ := by
  rw [inducedForm_apply, minkowskiMetric_apply_eq_lorentzForm, mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  -- The identifications of the tangent spaces with `V` and `ℝ × V` are the identity.
  change lorentzForm (E := V) (0, NormedSpace.fromTangentSpace x v)
    (0, NormedSpace.fromTangentSpace x w) = _
  rw [lorentzForm_apply, zero_mul, sub_zero]

/-- The time axis has signature `(0, 1)`. -/
theorem signature_timeAxis (t : ℝ) :
    (sigPos ((minkowskiMetric V ∞).val.inducedForm 𝓘(ℝ, ℝ)
        (ContinuousLinearMap.inl ℝ ℝ V) t).toQuadraticMap,
      sigNeg ((minkowskiMetric V ∞).val.inducedForm 𝓘(ℝ, ℝ)
        (ContinuousLinearMap.inl ℝ ℝ V) t).toQuadraticMap) = (0, 1) := by
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℝ) t) := inferInstanceAs (FiniteDimensional ℝ ℝ)
  have h : (-((minkowskiMetric V ∞).val.inducedForm 𝓘(ℝ, ℝ)
      (ContinuousLinearMap.inl ℝ ℝ V) t).toQuadraticMap).PosDef := fun a ha ↦ by
    rw [neg_apply, LinearMap.BilinMap.toQuadraticMap_apply, inducedForm_timeAxis, neg_neg]
    exact mul_self_pos.2 ha
  have h1 := sigNeg_eq_zero_of_posDef h
  have h2 := sigPos_eq_finrank_of_posDef h
  rw [sigNeg_neg] at h1
  rw [sigPos_neg, finrank_tangentSpace, finrank_self] at h2
  rw [h1, h2]

/-- The space axis has signature `(dim V, 0)`. -/
theorem signature_spaceAxis (x : V) :
    (sigPos ((minkowskiMetric V ∞).val.inducedForm 𝓘(ℝ, V)
        (ContinuousLinearMap.inr ℝ ℝ V) x).toQuadraticMap,
      sigNeg ((minkowskiMetric V ∞).val.inducedForm 𝓘(ℝ, V)
        (ContinuousLinearMap.inr ℝ ℝ V) x).toQuadraticMap) = (finrank ℝ V, 0) := by
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, V) x) := inferInstanceAs (FiniteDimensional ℝ V)
  have h : ((minkowskiMetric V ∞).val.inducedForm 𝓘(ℝ, V)
      (ContinuousLinearMap.inr ℝ ℝ V) x).toQuadraticMap.PosDef := fun v hv ↦ by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, inducedForm_spaceAxis]
    exact real_inner_self_pos.2 hv
  rw [sigNeg_eq_zero_of_posDef h, sigPos_eq_finrank_of_posDef h, finrank_tangentSpace]

/-- The normal space of the space axis has signature `(0, 1)`, by additivity of signatures: with
`signature_spaceAxis` it adds up to the signature `(dim V, 1)` of Minkowski space. -/
example (x : V) :
    (sigPos (((minkowskiMetric V ∞).val (ContinuousLinearMap.inr ℝ ℝ V x)).toBilinForm.restrict
        ((minkowskiMetric V ∞).val.normalSpace 𝓘(ℝ, V)
          (ContinuousLinearMap.inr ℝ ℝ V) x)).toQuadraticMap,
      sigNeg (((minkowskiMetric V ∞).val (ContinuousLinearMap.inr ℝ ℝ V x)).toBilinForm.restrict
        ((minkowskiMetric V ∞).val.normalSpace 𝓘(ℝ, V)
          (ContinuousLinearMap.inr ℝ ℝ V) x)).toQuadraticMap) = (0, 1) := by
  have hx : ((minkowskiMetric V ∞).val.inducedFormL 𝓘(ℝ, V)
      (ContinuousLinearMap.inr ℝ ℝ V) x).IsInvertible := by
    refine isInvertible_inducedFormL_iff.2
      ((isSymm_inducedForm ..).isRefl.nondegenerate_iff_separatingLeft.2 fun v hv ↦ ?_)
    exact inner_self_eq_zero.1 ((inducedForm_spaceAxis x v v).symm.trans (hv v))
  have h := signature_eq_add hx
  rw [signature_spaceAxis, signature_minkowskiMetric] at h
  exact add_left_cancel (h.symm.trans (Prod.ext (add_zero _).symm (zero_add _).symm))

/-- The space axis has vanishing second fundamental form for its constant unit normal `∂_t`. -/
theorem scalarSecondFundamentalForm_spaceAxis
    {cov : CovariantDerivative 𝓘(ℝ, ℝ × V) (ℝ × V) (fun p : ℝ × V ↦ TangentSpace 𝓘(ℝ, ℝ × V) p)}
    (hcov : (minkowskiMetric V ∞).val.IsLeviCivitaConnection cov) (x : V) :
    (minkowskiMetric V ∞).val.scalarSecondFundamentalForm 𝓘(ℝ, V) cov
      (ContinuousLinearMap.inr ℝ ℝ V)
      (fun _ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ × V) _).symm (1, 0)) x = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  rw [scalarSecondFundamentalForm_apply,
    hcov.alongMap_const_of_forall_apply_eq minkowskiMetric_apply_eq_lorentzForm
      (ContinuousLinearMap.differentiableAt _).mdifferentiableAt, zero_apply, map_zero, zero_apply,
    zero_apply, zero_apply]

/-- The time axis has vanishing second fundamental form for every constant normal `(0, n)`. -/
theorem scalarSecondFundamentalForm_timeAxis
    {cov : CovariantDerivative 𝓘(ℝ, ℝ × V) (ℝ × V) (fun p : ℝ × V ↦ TangentSpace 𝓘(ℝ, ℝ × V) p)}
    (hcov : (minkowskiMetric V ∞).val.IsLeviCivitaConnection cov) (n : V) (t : ℝ) :
    (minkowskiMetric V ∞).val.scalarSecondFundamentalForm 𝓘(ℝ, ℝ) cov
      (ContinuousLinearMap.inl ℝ ℝ V)
      (fun _ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ × V) _).symm (0, n)) t = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  rw [scalarSecondFundamentalForm_apply,
    hcov.alongMap_const_of_forall_apply_eq minkowskiMetric_apply_eq_lorentzForm
      (ContinuousLinearMap.differentiableAt _).mdifferentiableAt, zero_apply, map_zero, zero_apply,
    zero_apply, zero_apply]

end Axes

end TauCeti.Examples.NondegenerateImmersion
