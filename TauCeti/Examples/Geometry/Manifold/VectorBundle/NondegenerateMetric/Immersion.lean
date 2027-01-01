/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.DeSitter.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Hyperboloid
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Sectional
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Hypersurface
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Flat
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Quadric
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.ModelSpace

/-!
# The sphere, the hyperboloid, de Sitter space, and the axes of Minkowski space

The Gauss equation for hyperquadrics gives the sectional curvature of the three models, in every
dimension:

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

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ∞ω}

/-! ### Hyperquadrics -/

private theorem minkowskiMetric_apply_eq_lorentzForm [FiniteDimensional ℝ V] (p : ℝ × V)
    (v w : TangentSpace 𝓘(ℝ, ℝ × V) p) :
    (minkowskiMetric V k).val p v w = lorentzForm (E := V) v w := by
  rw [LorentzianMetric.val_apply]
  exact (minkowskiMetric_apply_eq_inner p v w).trans
    ((neg_add_eq_sub _ _).trans (lorentzForm_apply (E := V) v w).symm)

/-- **The unit sphere** `Sⁿ` in a Euclidean space of dimension `n + 1`, with its round metric, has
constant sectional curvature `1`: the Gauss equation with `ε = 1`. -/
example [FiniteDimensional ℝ V] {n : ℕ} [Fact (finrank ℝ V = n + 1)]
    {cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (fun x : Metric.sphere (0 : V) 1 ↦ TangentSpace (𝓡 n) x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : (sphereRoundMetric (E := V) (n := n)).toNondegenerateMetric.IsLeviCivitaConnection
      cov) :
    (sphereRoundMetric (E := V) (n := n)).toNondegenerateMetric.HasConstantSectionalCurvature
      cov 1 := by
  refine (hasConstantSectionalCurvature_def _ _ _).2 fun x ↦
    hcov.hasSectionalCurvatureAt_of_eventually_apply_self_eq (k := ∞) (b := innerSL ℝ)
      (g := .const (innerSL ℝ) ⟨fun v w ↦ by simp [real_inner_comm]⟩
        ⟨fun v h ↦ inner_self_eq_zero.1 (h v), fun v h ↦ inner_self_eq_zero.1 (h v)⟩)
      (fun _ v w ↦ const_apply _ _ _ _ v w)
      (by rw [finrank_euclideanSpace_fin, (Fact.out : finrank ℝ V = n + 1)])
      (contMDiff_coe_sphere x) (.of_forall fun y ↦ ?_) (by norm_num) (.of_forall fun y ↦ ?_)
  · ext v w
    rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, sphereRoundMetric_inner,
      inducedFormL_apply]
    -- `mvfderiv` is `mfderiv` followed by the identity of `V`, and the metric is the inner product.
    exact (const_apply (innerSL ℝ) _ _ _ _ _).symm
  · exact (real_inner_self_eq_norm_sq _).trans (by rw [norm_eq_of_mem_sphere, one_pow])

/-- **The hyperboloid** `{-t² + ‖x‖² = -1}` in Minkowski space, parametrized as a graph over `V`,
has constant sectional curvature `-1`: the Gauss equation with `ε = -1`. -/
example [FiniteDimensional ℝ V]
    {cov : CovariantDerivative 𝓘(ℝ, V) V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : (hyperboloidGraphMetric V).toNondegenerateMetric.IsLeviCivitaConnection cov) :
    (hyperboloidGraphMetric V).toNondegenerateMetric.HasConstantSectionalCurvature cov (-1) := by
  refine (hasConstantSectionalCurvature_def _ _ _).2 fun x ↦
    hcov.hasSectionalCurvatureAt_of_eventually_apply_self_eq (g := (minkowskiMetric V ∞).val)
      (b := lorentzForm) (f := fun y : V ↦ (Hyperboloid.parametrization y : ℝ × V))
      minkowskiMetric_apply_eq_lorentzForm (by simp [add_comm])
      (Hyperboloid.contDiff_parametrization.contMDiff x) (.of_forall fun y ↦ ?_) (by norm_num)
      (.of_forall fun y ↦ ?_)
  · ext v w
    rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      hyperboloidGraphMetric_inner_eq_lorentzForm, inducedFormL_apply,
      minkowskiMetric_apply_eq_lorentzForm, mfderiv_eq_fderiv]
    -- The identification of the tangent space of `V` with `V` is the identity.
    rfl
  · simp only [lorentzForm_apply, Hyperboloid.coe_parametrization, real_inner_self_eq_norm_sq]
    rw [Real.mul_self_sqrt (by positivity)]
    ring

/-- **De Sitter space** `{-t² + ‖x‖² = 1}` in Minkowski space has constant sectional curvature `1`:
the Gauss equation with `ε = 1`. -/
example [FiniteDimensional ℝ V] {n : ℕ} [Fact (finrank ℝ V = n + 1)]
    {cov : CovariantDerivative (𝓘(ℝ).prod (𝓡 n)) (ℝ × EuclideanSpace ℝ (Fin n))
      (fun p : ℝ × Metric.sphere (0 : V) 1 ↦ TangentSpace (𝓘(ℝ).prod (𝓡 n)) p)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : (deSitterMetric V n k).val.IsLeviCivitaConnection cov) :
    (deSitterMetric V n k).val.HasConstantSectionalCurvature cov 1 := by
  refine (hasConstantSectionalCurvature_def _ _ _).2 fun p ↦
    hcov.hasSectionalCurvatureAt_of_eventually_apply_self_eq (g := (minkowskiMetric V k).val)
      (b := lorentzForm) minkowskiMetric_apply_eq_lorentzForm
      (by simp [(Fact.out : finrank ℝ V = n + 1), add_comm, add_left_comm])
      (contMDiff_deSitterToMinkowski p) (.of_forall fun y ↦ ?_) (by norm_num)
      (.of_forall fun y ↦ ?_)
  · ext v w
    rw [inducedFormL_apply, LorentzianMetric.val_apply, LorentzianMetric.val_apply,
      minkowskiMetric_mfderiv_deSitterToMinkowski]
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
    (minkowskiMetric V k).val.inducedForm 𝓘(ℝ, ℝ) (ContinuousLinearMap.inl ℝ ℝ V) t a b =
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
    (minkowskiMetric V k).val.inducedForm 𝓘(ℝ, V) (ContinuousLinearMap.inr ℝ ℝ V) x v w =
      ⟪NormedSpace.fromTangentSpace x v, NormedSpace.fromTangentSpace x w⟫_ℝ := by
  rw [inducedForm_apply, minkowskiMetric_apply_eq_lorentzForm, mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  -- The identifications of the tangent spaces with `V` and `ℝ × V` are the identity.
  change lorentzForm (E := V) (0, NormedSpace.fromTangentSpace x v)
    (0, NormedSpace.fromTangentSpace x w) = _
  rw [lorentzForm_apply, zero_mul, sub_zero]

/-- The time axis has signature `(0, 1)`. -/
theorem signature_timeAxis (t : ℝ) :
    (sigPos ((minkowskiMetric V k).val.inducedForm 𝓘(ℝ, ℝ)
        (ContinuousLinearMap.inl ℝ ℝ V) t).toQuadraticMap,
      sigNeg ((minkowskiMetric V k).val.inducedForm 𝓘(ℝ, ℝ)
        (ContinuousLinearMap.inl ℝ ℝ V) t).toQuadraticMap) = (0, 1) := by
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℝ) t) := inferInstanceAs (FiniteDimensional ℝ ℝ)
  have h : (-((minkowskiMetric V k).val.inducedForm 𝓘(ℝ, ℝ)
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
    (sigPos ((minkowskiMetric V k).val.inducedForm 𝓘(ℝ, V)
        (ContinuousLinearMap.inr ℝ ℝ V) x).toQuadraticMap,
      sigNeg ((minkowskiMetric V k).val.inducedForm 𝓘(ℝ, V)
        (ContinuousLinearMap.inr ℝ ℝ V) x).toQuadraticMap) = (finrank ℝ V, 0) := by
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, V) x) := inferInstanceAs (FiniteDimensional ℝ V)
  have h : ((minkowskiMetric V k).val.inducedForm 𝓘(ℝ, V)
      (ContinuousLinearMap.inr ℝ ℝ V) x).toQuadraticMap.PosDef := fun v hv ↦ by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, inducedForm_spaceAxis]
    exact real_inner_self_pos.2 hv
  rw [sigNeg_eq_zero_of_posDef h, sigPos_eq_finrank_of_posDef h, finrank_tangentSpace]

/-- The normal space of the space axis has signature `(0, 1)`, by additivity of signatures: with
`signature_spaceAxis` it adds up to the signature `(dim V, 1)` of Minkowski space. -/
example (x : V) :
    (sigPos (((minkowskiMetric V k).val (ContinuousLinearMap.inr ℝ ℝ V x)).toBilinForm.restrict
        ((minkowskiMetric V k).val.orthogonalNormalSpace 𝓘(ℝ, V)
          (ContinuousLinearMap.inr ℝ ℝ V) x)).toQuadraticMap,
      sigNeg (((minkowskiMetric V k).val (ContinuousLinearMap.inr ℝ ℝ V x)).toBilinForm.restrict
        ((minkowskiMetric V k).val.orthogonalNormalSpace 𝓘(ℝ, V)
          (ContinuousLinearMap.inr ℝ ℝ V) x)).toQuadraticMap) = (0, 1) := by
  have hx : ((minkowskiMetric V k).val.inducedFormL 𝓘(ℝ, V)
      (ContinuousLinearMap.inr ℝ ℝ V) x).IsInvertible := by
    refine isInvertible_inducedFormL_iff.2
      ((isSymm_inducedForm ..).isRefl.nondegenerate_iff_separatingLeft.2 fun v hv ↦ ?_)
    exact inner_self_eq_zero.1 ((inducedForm_spaceAxis x v v).symm.trans (hv v))
  have h := signature_eq_add hx
  rw [signature_spaceAxis, signature_minkowskiMetric] at h
  exact add_left_cancel (h.symm.trans (Prod.ext (add_zero _).symm (zero_add _).symm))

/-- The vector `∂_t` is a unit normal of the space axis, of sign `ε = -1`. -/
example (x : V) :
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ContinuousLinearMap.inr ℝ ℝ V x)).symm (1, 0) ∈
        (minkowskiMetric V k).val.orthogonalNormalSpace 𝓘(ℝ, V) (ContinuousLinearMap.inr ℝ ℝ V) x ∧
      (minkowskiMetric V k).val (ContinuousLinearMap.inr ℝ ℝ V x)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) _).symm (1, 0))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) _).symm (1, 0)) = -1 := by
  -- Below, the identifications of the tangent spaces with the model spaces are the identity.
  refine ⟨mem_orthogonalNormalSpace_iff.2 fun v ↦ ?_, ?_⟩ <;>
    rw [minkowskiMetric_apply_eq_lorentzForm]
  · rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    change lorentzForm (E := V) (1, 0) (0, NormedSpace.fromTangentSpace x v) = 0
    simp [lorentzForm_apply]
  · change lorentzForm (E := V) (1, 0) (1, 0) = -1
    simp [lorentzForm_apply]

/-- A unit vector `n` of `V` gives a unit normal `(0, n)` of the time axis, of sign `ε = 1`. -/
example (n : V) (hn : ‖n‖ = 1) (t : ℝ) :
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ContinuousLinearMap.inl ℝ ℝ V t)).symm (0, n) ∈
        (minkowskiMetric V k).val.orthogonalNormalSpace 𝓘(ℝ, ℝ) (ContinuousLinearMap.inl ℝ ℝ V) t ∧
      (minkowskiMetric V k).val (ContinuousLinearMap.inl ℝ ℝ V t)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) _).symm (0, n))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) _).symm (0, n)) = 1 := by
  -- Below, the identifications of the tangent spaces with the model spaces are the identity.
  refine ⟨mem_orthogonalNormalSpace_iff.2 fun v ↦ ?_, ?_⟩ <;>
    rw [minkowskiMetric_apply_eq_lorentzForm]
  · rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    change lorentzForm (E := V) (0, n) (NormedSpace.fromTangentSpace t v, 0) = 0
    simp [lorentzForm_apply]
  · change lorentzForm (E := V) (0, n) (0, n) = 1
    simp [lorentzForm_apply, hn]

/-- The space axis has vanishing second fundamental form for its constant unit normal `∂_t`. -/
theorem scalarSecondFundamentalForm_spaceAxis
    {cov : CovariantDerivative 𝓘(ℝ, ℝ × V) (ℝ × V) (fun p : ℝ × V ↦ TangentSpace 𝓘(ℝ, ℝ × V) p)}
    (hcov : (minkowskiMetric V k).val.IsLeviCivitaConnection cov) (x : V) :
    (minkowskiMetric V k).val.scalarSecondFundamentalForm 𝓘(ℝ, V) cov
      (ContinuousLinearMap.inr ℝ ℝ V)
      (fun _ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).symm (1, 0)) x = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  rw [scalarSecondFundamentalForm_apply, cov.alongMap_const_of_eq_fderiv
    (fun _ _ v hV ↦ leviCivita_minkowskiMetric_eq_fderiv hcov hV v)]
  simp only [zero_apply, map_zero]

/-- The time axis has vanishing second fundamental form for every constant normal `(0, n)`. -/
theorem scalarSecondFundamentalForm_timeAxis
    {cov : CovariantDerivative 𝓘(ℝ, ℝ × V) (ℝ × V) (fun p : ℝ × V ↦ TangentSpace 𝓘(ℝ, ℝ × V) p)}
    (hcov : (minkowskiMetric V k).val.IsLeviCivitaConnection cov) (n : V) (t : ℝ) :
    (minkowskiMetric V k).val.scalarSecondFundamentalForm 𝓘(ℝ, ℝ) cov
      (ContinuousLinearMap.inl ℝ ℝ V)
      (fun _ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).symm (0, n)) t = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  rw [scalarSecondFundamentalForm_apply, cov.alongMap_const_of_eq_fderiv
    (fun _ _ v hV ↦ leviCivita_minkowskiMetric_eq_fderiv hcov hV v)]
  simp only [zero_apply, map_zero]

end Axes

end TauCeti.Examples.NondegenerateImmersion
