/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Riccardo Brasca
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import TauCeti.Analysis.InnerProductSpace.Calculus
public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The gradient on a normed space

On a flat inner product space with its standard Riemannian metric, the manifold gradient agrees
with Mathlib's `gradient`; the squared norm therefore has the expected radial gradient `2x`, of
length `2 ‖x‖`, the squared distance `‖x - c‖²` to a point `c` has gradient `2 (x - c)`, of length
`2 ‖x - c‖`, the negated squared norm has gradient `-2x`, the negated squared distance has
gradient `-2 (x - c)`, the squared norm of an orthogonal projection `P` has gradient `2 P x`, the
quadratic form `x ↦ ⟪A x, x⟫` of a symmetric `A` has gradient `2 A x`, of length `2 ‖A x‖`, and
the linear functional `x ↦ ⟪e, x⟫` has gradient `e`, of length `‖e‖`. The unit gradient of the
squared norm is the radial field `x / ‖x‖`. A linear field `x ↦ A x` with a Lyapunov form `S` is
gradient-like for `⟪S x, x⟫ / 2`
(`LinearMap.IsSymmetric.exists_pos_forall_mul_le_mvfderiv_inner_apply_self_div_two`).
For an arbitrary Riemannian metric on a normed space, the gradient is read in linear coordinates
through its pairing with constant vectors, and its squared length is `|dφ|² = dφ(g⁻¹ dφ)` for the
metric coefficient field `g`.

Every nonzero continuous linear functional has nonzero gradient for any positive Riemannian
metric. In particular, the first-coordinate function has nonzero gradient, whose normalization
gives the inward unit normal of a linear boundary chart. These nonvanishing results are ported
from Riccardo Brasca's original `ForTauCeti` formalization.

The standard metric is analytic (`IsContMDiffRiemannianBundle.vectorSpace`). On a finite-dimensional
real inner product space, suppose `γ` solves `γ' = -∇ f (γ)` on an open interval around `0`.
If `f` is `C²` at every point of `γ` on that interval, then `γ` agrees there with the maximal
integral curve of `-grad f` through `γ 0`
(`TauCeti.Manifold.eqOn_maximalIntegralCurve_neg_mgradient_of_hasDerivAt`).
-/

public section

open Bundle Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold

open Riemannian.Tensor

/-- On a flat inner product space with its standard Riemannian metric, the manifold gradient is
Mathlib's `gradient`. -/
theorem mgradient_eq_gradient {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : F → ℝ) (x : F) :
    let _ : RiemannianBundle (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
      ⟨(riemannianMetricVectorSpace F).toRiemannianMetric⟩
    mgradient 𝓘(ℝ, F) f x = gradient f x := by
  dsimp only
  apply (NormedSpace.fromTangentSpace x).injective
  apply ext_inner_right ℝ
  intro v
  calc
    inner ℝ (NormedSpace.fromTangentSpace x (mgradient 𝓘(ℝ, F) f x)) v =
      inner ℝ (mgradient 𝓘(ℝ, F) f x) ((NormedSpace.fromTangentSpace x).symm v) := by
        simpa using (inner_tangentSpace_vectorSpace (mgradient 𝓘(ℝ, F) f x)
          ((NormedSpace.fromTangentSpace x).symm v)).symm
    _ = inner ℝ (gradient f x) v := by
      rw [inner_mgradient, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
      rw [mvfderiv_eq_fderiv]
      simp

/-- If the installed fibre metric is the standard one, the manifold gradient is Mathlib's
`gradient`. This transports `mgradient_eq_gradient` along an equality of fibre metrics, such as
`toRiemannianMetric_ofLE`, which cannot be rewritten inside the instance-dependent arguments. -/
theorem mgradient_eq_gradient_of_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [inst : RiemannianBundle (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    (hg : RiemannianBundle.g = (riemannianMetricVectorSpace F).toRiemannianMetric)
    (f : F → ℝ) (x : F) :
    mgradient 𝓘(ℝ, F) f x = gradient f x := by
  obtain ⟨_⟩ := inst
  subst hg
  exact mgradient_eq_gradient f x

/-- If the installed fibre metric is the standard one, the manifold gradient has the norm of
Mathlib's `gradient`. The norm on the tangent space is itself induced by the installed metric, so
this is transported along `hg` together with `mgradient_eq_gradient_of_eq`. -/
theorem norm_mgradient_eq_norm_gradient_of_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [inst : RiemannianBundle (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    (hg : RiemannianBundle.g = (riemannianMetricVectorSpace F).toRiemannianMetric)
    (f : F → ℝ) (x : F) :
    ‖mgradient 𝓘(ℝ, F) f x‖ = ‖gradient f x‖ := by
  rw [mgradient_eq_gradient_of_eq hg]
  obtain ⟨_⟩ := inst
  subst hg
  exact norm_tangentSpace_vectorSpace

/-- In the standard flat metric, the gradient of `f` has the length of the Fréchet derivative. -/
theorem norm_mgradient_eq_norm_fderiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : F → ℝ) (x : F) :
    ‖mgradient 𝓘(ℝ, F) f x‖ = ‖fderiv ℝ f x‖ :=
  (norm_mgradient_eq_norm_gradient_of_eq rfl f x).trans (norm_gradient_eq_norm_fderiv f x)

/-- In the standard flat metric, the gradient of the linear functional `x ↦ ⟪e, x⟫`, read in `F`,
is `e`. -/
@[simp]
theorem fromTangentSpace_mgradient_inner_const_left_model_space {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (e x : F) :
    NormedSpace.fromTangentSpace x (mgradient 𝓘(ℝ, F) (fun y : F ↦ inner ℝ e y) x) = e := by
  rw [mgradient_eq_gradient_of_eq rfl, gradient_inner_const_left]
  exact NormedSpace.fromTangentSpace_apply _ _

/-- In the standard flat metric, the gradient of the linear functional `x ↦ ⟪e, x⟫` has length
`‖e‖`. -/
theorem norm_mgradient_inner_const_left_model_space {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (e x : F) :
    ‖mgradient 𝓘(ℝ, F) (fun y : F ↦ inner ℝ e y) x‖ = ‖e‖ := by
  rw [norm_tangentSpace_vectorSpace, fromTangentSpace_mgradient_inner_const_left_model_space]

/-- In the standard flat metric, the gradient of `x ↦ ‖P x‖²` for the orthogonal projection `P`
onto `K`, read in `F`, is `2 P x`. -/
theorem _root_.Submodule.fromTangentSpace_mgradient_norm_sq_starProjection {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (K : Submodule ℝ F)
    (x : F) :
    NormedSpace.fromTangentSpace x
        (mgradient 𝓘(ℝ, F) (fun y : F ↦ ‖K.starProjection y‖ ^ (2 : ℕ)) x) =
      (2 : ℝ) • K.starProjection x := by
  rw [mgradient_eq_gradient_of_eq rfl, (K.hasGradientAt_norm_sq_starProjection x).gradient]
  exact NormedSpace.fromTangentSpace_apply _ _

/-- In the standard flat metric, the gradient of `x ↦ ⟪A x, x⟫` for a symmetric `A`, read in `F`,
is `2 A x`. -/
theorem _root_.LinearMap.IsSymmetric.fromTangentSpace_mgradient_inner_apply_self_model_space
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {A : F →L[ℝ] F} (hA : (A : F →ₗ[ℝ] F).IsSymmetric) (x : F) :
    NormedSpace.fromTangentSpace x (mgradient 𝓘(ℝ, F) (fun y : F ↦ inner ℝ (A y) y) x) =
      (2 : ℝ) • A x := by
  rw [mgradient_eq_gradient_of_eq rfl, (hA.hasGradientAt_inner_apply_self x).gradient]
  exact NormedSpace.fromTangentSpace_apply _ _

/-- In the standard flat metric, the gradient of `x ↦ ⟪A x, x⟫` for a symmetric `A` has length
`2 ‖A x‖`. -/
theorem _root_.LinearMap.IsSymmetric.norm_mgradient_inner_apply_self_model_space {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {A : F →L[ℝ] F}
    (hA : (A : F →ₗ[ℝ] F).IsSymmetric) (x : F) :
    ‖mgradient 𝓘(ℝ, F) (fun y : F ↦ inner ℝ (A y) y) x‖ = 2 * ‖A x‖ := by
  rw [norm_tangentSpace_vectorSpace, hA.fromTangentSpace_mgradient_inner_apply_self_model_space,
    norm_smul, Real.norm_two]

/-- **A linear field with a Lyapunov form is gradient-like in the flat metric.** Let `S` be
symmetric and `c ‖v‖² ≤ ⟪S (A v), v⟫` for all `v`, with `c > 0`. Then the field `Z x = A x`
satisfies `dφ(Z) ≥ δ (|Z|² + |dφ|²)` for the quadratic function `φ x = ⟪S x, x⟫ / 2` and some
`δ > 0`. -/
theorem _root_.LinearMap.IsSymmetric.exists_pos_forall_mul_le_mvfderiv_inner_apply_self_div_two
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {S A : F →L[ℝ] F} (hS : (S : F →ₗ[ℝ] F).IsSymmetric) {c : ℝ} (hc : 0 < c)
    (hcS : ∀ v, c * ‖v‖ ^ 2 ≤ inner ℝ (S (A v)) v) {Z : (x : F) → TangentSpace 𝓘(ℝ, F) x}
    (hZA : ∀ x, NormedSpace.fromTangentSpace x (Z x) = A x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : F,
      δ * (‖Z x‖ ^ 2 + ‖mvfderiv 𝓘(ℝ, F) (fun y : F ↦ inner ℝ (S y) y / 2) x‖ ^ 2) ≤
        mvfderiv 𝓘(ℝ, F) (fun y : F ↦ inner ℝ (S y) y / 2) x (Z x) := by
  refine ⟨c / (‖A‖ ^ 2 + ‖S‖ ^ 2 + 1), by positivity, fun x ↦ ?_⟩
  have hZ : ‖Z x‖ ≤ ‖A‖ * ‖x‖ := by
    rw [norm_tangentSpace_vectorSpace, hZA]
    exact A.le_opNorm x
  have hφ : ‖mvfderiv 𝓘(ℝ, F) (fun y : F ↦ inner ℝ (S y) y / 2) x‖ ≤ ‖S‖ * ‖x‖ := by
    rw [← norm_mgradient_eq_norm_mvfderiv, norm_mgradient_eq_norm_gradient_of_eq rfl,
      hS.gradient_inner_apply_self_div_two]
    exact S.le_opNorm x
  calc c / (‖A‖ ^ 2 + ‖S‖ ^ 2 + 1) *
        (‖Z x‖ ^ 2 + ‖mvfderiv 𝓘(ℝ, F) (fun y : F ↦ inner ℝ (S y) y / 2) x‖ ^ 2)
      ≤ c / (‖A‖ ^ 2 + ‖S‖ ^ 2 + 1) * ((‖A‖ * ‖x‖) ^ 2 + (‖S‖ * ‖x‖) ^ 2) := by gcongr
    _ = c * ‖x‖ ^ 2 * ((‖A‖ ^ 2 + ‖S‖ ^ 2) / (‖A‖ ^ 2 + ‖S‖ ^ 2 + 1)) := by ring
    _ ≤ c * ‖x‖ ^ 2 := by
      refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 ?_)
      linarith
    _ ≤ inner ℝ (S (A x)) x := hcS x
    _ = mvfderiv 𝓘(ℝ, F) (fun y : F ↦ inner ℝ (S y) y / 2) x (Z x) := by
      rw [mvfderiv_eq_fderiv, (hS.hasGradientAt_inner_apply_self_div_two x).hasFDerivAt.fderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hZA,
        InnerProductSpace.toDual_apply_apply, hS.apply_clm, real_inner_comm]

/-- The gradient of the squared norm in the standard flat metric is the radial vector field: read
in `F` through `NormedSpace.fromTangentSpace`, it is `2 • x`.

Source: `Mathlib.Analysis.InnerProductSpace.Calculus.fderiv_norm_sq_apply`.
-/
@[simp]
theorem fromTangentSpace_mgradient_norm_sq_model_space {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (x : F) :
    let _ : RiemannianBundle (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
      ⟨(riemannianMetricVectorSpace F).toRiemannianMetric⟩
    NormedSpace.fromTangentSpace x (mgradient 𝓘(ℝ, F) (fun y : F ↦ ‖y‖ ^ 2) x) = (2 : ℝ) • x := by
  simpa [Submodule.starProjection_top] using
    (⊤ : Submodule ℝ F).fromTangentSpace_mgradient_norm_sq_starProjection x

/-- In the standard flat metric, the gradient of the squared norm has length `2 ‖x‖`. -/
theorem norm_mgradient_norm_sq_model_space {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (x : F) :
    let _ : RiemannianBundle (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
      ⟨(riemannianMetricVectorSpace F).toRiemannianMetric⟩
    ‖mgradient 𝓘(ℝ, F) (fun y : F ↦ ‖y‖ ^ 2) x‖ = 2 * ‖x‖ := by
  dsimp only
  rw [norm_tangentSpace_vectorSpace, fromTangentSpace_mgradient_norm_sq_model_space, norm_smul,
    Real.norm_two]

/-- In the standard flat metric, the unit gradient of the squared norm, read in `F`, is
`x / ‖x‖`. -/
theorem fromTangentSpace_normalize_mgradient_norm_sq_model_space {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (x : F) :
    NormedSpace.fromTangentSpace x
        (NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun y : F ↦ ‖y‖ ^ (2 : ℕ)) x)) =
      NormedSpace.normalize x := by
  rw [fromTangentSpace_normalize, fromTangentSpace_mgradient_norm_sq_model_space,
    NormedSpace.normalize_smul_of_pos two_pos]

/-- In the standard flat metric, the gradient of the squared distance to `c`, read in `F`, is
`2 (x - c)`. -/
@[simp]
theorem fromTangentSpace_mgradient_norm_sub_sq_model_space {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (c x : F) :
    NormedSpace.fromTangentSpace x (mgradient 𝓘(ℝ, F) (fun y : F ↦ ‖y - c‖ ^ (2 : ℕ)) x) =
      (2 : ℝ) • (x - c) := by
  rw [mgradient_eq_gradient_of_eq rfl, gradient_norm_sq_sub]
  exact NormedSpace.fromTangentSpace_apply _ _

/-- In the standard flat metric, the gradient of the squared distance to `c` has length
`2 ‖x - c‖`. -/
theorem norm_mgradient_norm_sub_sq_model_space {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (c x : F) :
    ‖mgradient 𝓘(ℝ, F) (fun y : F ↦ ‖y - c‖ ^ (2 : ℕ)) x‖ = 2 * ‖x - c‖ := by
  rw [norm_tangentSpace_vectorSpace, fromTangentSpace_mgradient_norm_sub_sq_model_space,
    norm_smul, Real.norm_two]

/-- The gradient of the negated squared norm in the standard flat metric is `-2x`. -/
@[simp]
theorem mgradient_neg_norm_sq_model_space {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (x : F) :
    let _ : RiemannianBundle (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
      ⟨(riemannianMetricVectorSpace F).toRiemannianMetric⟩
    mgradient 𝓘(ℝ, F) (fun y : F ↦ -‖y‖ ^ 2) x = -((2 : ℝ) • x) := by
  dsimp only
  rw [← Pi.neg_def, mgradient_neg]
  -- The radial vector `2 • x` lies in `TangentSpace 𝓘(ℝ, F) x`, which is `F` by definition.
  exact congrArg Neg.neg (fromTangentSpace_mgradient_norm_sq_model_space x)

/-- The gradient of the negated squared norm in the standard flat metric has length `2 ‖x‖`. -/
theorem norm_mgradient_neg_norm_sq_model_space {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (x : F) :
    let _ : RiemannianBundle (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
      ⟨(riemannianMetricVectorSpace F).toRiemannianMetric⟩
    ‖mgradient 𝓘(ℝ, F) (fun y : F ↦ -‖y‖ ^ 2) x‖ = 2 * ‖x‖ := by
  dsimp only
  rw [← Pi.neg_def, mgradient_neg, norm_neg, norm_mgradient_norm_sq_model_space]

/-- In the standard flat metric, the gradient of the negated squared distance to `c`, read in `F`,
is `-2 (x - c)`. -/
@[simp]
theorem fromTangentSpace_mgradient_neg_norm_sub_sq_model_space {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (c x : F) :
    NormedSpace.fromTangentSpace x (mgradient 𝓘(ℝ, F) (fun y : F ↦ -‖y - c‖ ^ (2 : ℕ)) x) =
      -((2 : ℝ) • (x - c)) := by
  rw [← Pi.neg_def, mgradient_neg, map_neg, fromTangentSpace_mgradient_norm_sub_sq_model_space]

/-- In the standard flat metric, the gradient of the negated squared distance to `c` has length
`2 ‖x - c‖`. -/
theorem norm_mgradient_neg_norm_sub_sq_model_space {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (c x : F) :
    ‖mgradient 𝓘(ℝ, F) (fun y : F ↦ -‖y - c‖ ^ (2 : ℕ)) x‖ = 2 * ‖x - c‖ := by
  rw [← Pi.neg_def, mgradient_neg, norm_neg, norm_mgradient_norm_sub_sq_model_space]

/-- A genuine nonzero linear defining functional has nonzero native metric gradient. -/
theorem _root_.ContinuousLinearMap.mgradient_ne_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [RiemannianBundle (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    (L : F →L[ℝ] ℝ) (hL : L ≠ 0) (x : F) :
    mgradient 𝓘(ℝ, F) L x ≠ 0 := by
  intro hz
  apply hL
  ext v
  have hd := mgradient_eq_zero_iff.mp hz
  have he := congrArg
    (fun A : TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ ↦
      A ((NormedSpace.fromTangentSpace x).symm v)) hd
  rw [zero_apply] at he
  have hval : mvfderiv 𝓘(ℝ, F) L x
      ((NormedSpace.fromTangentSpace x).symm v) = L v := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  exact hval.symm.trans he

/-- The actual normal-coordinate differential has nonzero native gradient in every
positive Riemannian metric. -/
theorem mgradient_fst_ne_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G]
    [RiemannianBundle (fun x : ℝ × G ↦ TangentSpace 𝓘(ℝ, ℝ × G) x)] (x : ℝ × G) :
    mgradient 𝓘(ℝ, ℝ × G) (Prod.fst : ℝ × G → ℝ) x ≠ 0 := by
  apply (ContinuousLinearMap.fst ℝ ℝ G).mgradient_ne_zero ?_ x
  intro hzero
  have he := congrArg (fun A : (ℝ × G) →L[ℝ] ℝ ↦ A (1, 0)) hzero
  simp only [ContinuousLinearMap.coe_fst', zero_apply] at he
  exact one_ne_zero he

/-- On a normed space with any Riemannian metric, pairing the gradient with a constant vector `v`
gives the Fréchet derivative in the direction `v`. -/
theorem inner_mgradient_model_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [RiemannianBundle (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    (f : F → ℝ) (x v : F) :
    inner ℝ (mgradient 𝓘(ℝ, F) f x) ((tangentSpaceCastModel 𝓘(ℝ, F) x).symm v) =
      fderiv ℝ f x v := by
  rw [inner_mgradient, mvfderiv_eq_fderiv]
  -- `NormedSpace.fromTangentSpace x` is `tangentSpaceCastModel 𝓘(ℝ, F) x` by definition.
  simp [NormedSpace.fromTangentSpace]

/-- On a normed space whose Riemannian metric at `x` is the bilinear form `g x` in linear
coordinates, the squared length of the gradient is `|df|² = df(g⁻¹ df)`. -/
theorem norm_mgradient_sq_model_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [RiemannianBundle (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    {g : F → F →L[ℝ] F →L[ℝ] ℝ} {x : F}
    (hg : ∀ v w : TangentSpace 𝓘(ℝ, F) x, inner ℝ v w =
      g x (tangentSpaceCastModel 𝓘(ℝ, F) x v) (tangentSpaceCastModel 𝓘(ℝ, F) x w))
    (f : F → ℝ) :
    ‖mgradient 𝓘(ℝ, F) f x‖ ^ 2 = fderiv ℝ f x ((g x).inverse (fderiv ℝ f x)) := by
  have hinv : (g x).IsInvertible := ContinuousLinearMap.isInvertible_of_pos fun v hv ↦ by
    have h := hg ((tangentSpaceCastModel 𝓘(ℝ, F) x).symm v)
      ((tangentSpaceCastModel 𝓘(ℝ, F) x).symm v)
    simp only [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h ▸ real_inner_self_pos.2 (by simpa using hv)
  have h : g x (tangentSpaceCastModel 𝓘(ℝ, F) x (mgradient 𝓘(ℝ, F) f x)) = fderiv ℝ f x := by
    ext v
    rw [← inner_mgradient_model_space f x v, hg]
    simp
  rw [← h, hinv.inverse_apply_self, ← real_inner_self_eq_norm_sq, hg]

/-- **Negative gradient trajectories of a flat space.** On a finite-dimensional real inner product
space with its standard metric, let `γ` solve `γ' = -∇ f (γ)` on an open interval around `0`.
If `f` is `C²` at the points of `γ` on this interval, then `γ` agrees there with the maximal
integral curve of `-grad f` through `γ 0`. -/
theorem eqOn_maximalIntegralCurve_neg_mgradient_of_hasDerivAt {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f : F → ℝ} {γ : ℝ → F} {a b : ℝ}
    (hf : ∀ t ∈ Ioo a b, ContDiffAt ℝ 2 f (γ t)) (h0 : (0 : ℝ) ∈ Ioo a b)
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (-gradient f (γ t)) t) :
    EqOn (maximalIntegralCurve (-mgradient 𝓘(ℝ, F) f) (γ 0)) γ (Ioo a b) := by
  refine IsMIntegralCurveOn.eqOn_maximalIntegralCurve
    ?_ (fun t ht ↦ (hf t ht).contMDiffAt.neg_mgradient_one) h0 rfl
  rw [isMIntegralCurveOn_iff_isIntegralCurveOn]
  intro t ht
  -- The tangent space of `F` at `γ t` is `F` itself, with the same negation.
  exact (hγ t ht).hasDerivWithinAt.congr_deriv
    (congrArg (fun w : F ↦ -w) (mgradient_eq_gradient_of_eq rfl f (γ t))).symm

end TauCeti.Manifold
