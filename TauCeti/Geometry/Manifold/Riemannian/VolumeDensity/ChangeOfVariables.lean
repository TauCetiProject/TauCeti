/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ExtChartAt.EuclideanCoordinates
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import Mathlib.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Matrix.Determinant.Sqrt
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.Polish
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Gram
import TauCeti.MeasureTheory.Covering.DisjointCover
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Measure.ChangeOfVariables

/-!
# Change of variables for the Riemannian volume

Let `f : F → M` be a map from a finite-dimensional real vector space to a Riemannian manifold and
let `b` be a basis of `F`. The Riemannian Jacobian `TauCeti.riemannianJacobian b f x` is the square
root of the Gram determinant `det ⟪df_x (b i), df_x (b j)⟫` in the metric at `f x`. It is the
density of the pulled back Riemannian volume with respect to `b.addHaar`, the Haar measure giving
the parallelepiped spanned by `b` measure one. A change of basis multiplies the Jacobian and the
Haar measure by inverse factors, so the weighted coordinate measure does not depend on `b`. For an
orthonormal basis of an inner product space the Jacobian is Mathlib's `LinearMap.normDet` of the
differential. The Jacobian is positive where the differential is injective, and for a `C^m`
metric it is a `C^m` function on an open set where a `C^(m+1)` map has injective differentials.

If `f` is injective and differentiable on a measurable set `s` whose image is measurable and lies
in a preferred chart, then `∫⁻ y in f '' s, φ y ∂vol = ∫⁻ x in s, J_b f x * φ (f x) ∂b.addHaar`.
The global formula holds for any measurable injective carrier, assuming differentiability at
every point of the carrier, and for arbitrary nonnegative weights. It applies to measurable
subdomains such as truncated strips even when the map is not injective on an open neighborhood.
It also identifies the pushforward of the Jacobian-weighted coordinate measure.

For maps differentiable at every point of the carrier, the Bochner formula and its
integrability equivalence allow weights in any real normed space. The integrand need not be
measurable or integrable for the integral equality. Specializations cover partial diffeomorphisms
and local diffeomorphisms injective on measurable carriers, at any regularity `n ≠ 0`.

The space `F` and the model space of `M` may differ, provided they have the same dimension. No
orientation is used, and `M` may have boundary or corners, except in
`TauCeti.exists_euclidean_parametrization_of_subset_chart`.

## Main definitions

* `TauCeti.riemannianJacobian`: the Riemannian Jacobian of a map from a vector space with a basis.

## Main results

* `TauCeti.det_gram_mfderiv_pos`, `TauCeti.riemannianJacobian_pos`: the Gram determinant and the
  Jacobian are positive where the differential is injective.
* `TauCeti.contDiffOn_riemannianJacobian`: the Jacobian of a `C^(m+1)` map with injective
  differentials is `C^m` for a `C^m` metric.
* `Bundle.ContMDiffRiemannianMetric.riemannianJacobian_eq_sqrt_det_chartMetric`: compute the
  Jacobian from the derivative in a target chart and the metric coefficients in that chart.
* `Bundle.ContMDiffRiemannianMetric.riemannianJacobian_eq_abs_pow_mul_sqrt_det`: factor a scalar
  from the chart derivative before computing the Jacobian.
* `TauCeti.riemannianJacobian_unique`: for a basis consisting of a single vector, the Jacobian is
  the norm of the image of that vector under the differential.
* `TauCeti.riemannianJacobian_changeBasis`: a change of basis multiplies the Jacobian by the
  absolute value of its determinant.
* `Module.Basis.riemannianJacobian_postcomp_le`: for `f` differentiable at `x` and `g`
  differentiable at `f x`, an outer differential of norm at most `C` bounds the Jacobian of
  `g ∘ f` at `x` by `C ^ dim V` times the Jacobian of `f` at `x`.
* `Module.Basis.riemannianJacobian_postcomp_of_inner_mfderiv`: composition on the outside with a map
  whose differential preserves inner products does not change the Jacobian.
* `TauCeti.riemannianJacobian_eq_normDet`: for an orthonormal basis, the Jacobian is the norm
  determinant of the differential.
* `TauCeti.riemannianJacobian_eq_sqrt_pow_of_inner_mfderiv`: for an orthonormal basis, the
  Jacobian of a map whose differential multiplies inner products by `c` is `√c ^ n`.
* `TauCeti.setLIntegral_riemannianJacobian_changeBasis`: the Jacobian-weighted coordinate integral
  does not depend on the basis.
* `Module.Basis.setLIntegral_riemannianVolume_image_of_injOn`: nonnegative change of variables
  on a measurable injective carrier, without measurability assumptions on the weight.
* `Module.Basis.map_withDensity_riemannianJacobian_of_injOn` and
  `Module.Basis.restrict_map_withDensity_riemannianJacobian_of_injOn`: the corresponding
  pushforward identities for the map and its subtype restriction.
* `TauCeti.exists_euclidean_parametrization_of_subset_chart`: on a manifold without boundary, a
  measurable subset of a chart source is parametrized by a subset of a Euclidean space through
  `TauCeti.Manifold.chartInvMap`, with its volume as an integral of the Jacobian.
* `Module.Basis.measurable_restrict_riemannianJacobian` and
  `Module.Basis.aemeasurable_riemannianJacobian`: measurability of the Jacobian restricted to a
  carrier of pointwise continuity, and almost everywhere measurability for any source measure.
* `Module.Basis.setIntegral_riemannianVolume_image_of_injOn` and
  `Module.Basis.integrableOn_riemannianVolume_image_iff_of_injOn`: Bochner change of variables
  and integrability on measurable injective carriers of pointwise differentiable maps.
* `PartialDiffeomorph.map_withDensity_riemannianJacobian` and
  `PartialDiffeomorph.setLIntegral_riemannianVolume_eq`: the measure and nonnegative integral
  specializations to partial diffeomorphisms.
* `PartialDiffeomorph.setIntegral_riemannianVolume_eq` and
  `PartialDiffeomorph.integrableOn_riemannianVolume_iff`: Bochner integral and integrability
  formulas for partial diffeomorphisms.
* `IsLocalDiffeomorphOn.map_withDensity_riemannianJacobian`,
  `IsLocalDiffeomorphOn.setLIntegral_riemannianVolume_image`,
  `IsLocalDiffeomorphOn.setIntegral_riemannianVolume_image` and
  `IsLocalDiffeomorphOn.integrableOn_riemannianVolume_image_iff`: the corresponding formulas
  for local diffeomorphisms injective on measurable sets.

The measurable-carrier change of variables and the subtype-pushforward proofs for Bochner
integration and integrability follow Sébastien Gouëzel's development in
`Mathlib.MeasureTheory.Function.Jacobian`, following Fremlin, *Measure Theory*, Vol. 2.
The central Euclidean results used or followed are
`MeasureTheory.aemeasurable_ofReal_abs_det_fderivWithin`,
`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`,
`MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar`,
`MeasureTheory.restrict_map_withDensity_abs_det_fderiv_eq_addHaar`,
`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`, and
`MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul`.
Measurability in arbitrary dimensions uses `measurable_fderiv_apply_const` from
`Mathlib.Analysis.Calculus.FDeriv.Measurable` by Sébastien Gouëzel and Yury Kudryashov.

## References

* D. H. Fremlin, *Measure Theory*, Vol. 2.
* Sébastien Gouëzel, `Mathlib.MeasureTheory.Function.Jacobian`.

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 2.
-/

open Bundle FiberBundle MeasureTheory Set Riemannian.Tensor
open scoped ENNReal InnerProductSpace Manifold ContDiff

public noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

section Jacobian

/-- The **Riemannian Jacobian** of `f : F → M` at `x` with respect to a basis `b` of `F`: the
square root of the Gram determinant of the vectors `mfderiv f x (b i)` in the Riemannian metric
at `f x`. It is the density of the pulled back Riemannian volume with respect to `b.addHaar`. -/
def riemannianJacobian (b : Module.Basis ι ℝ F) (f : F → M) (x : F) : ℝ :=
  Real.sqrt (Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, F) I f x (b i))).det

/-- The coordinate formula for the Riemannian Jacobian. -/
theorem riemannianJacobian_eq_sqrt_det_gram (b : Module.Basis ι ℝ F) (f : F → M) (x : F) :
    riemannianJacobian (I := I) b f x =
      Real.sqrt (Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, F) I f x (b i))).det :=
  (rfl)

/-- For an explicitly supplied target metric `g`, the Jacobian of a parametrization is the
square root of the determinant of the matrix of `g`-pairings of the images of the basis vectors
under the differential. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.riemannianJacobian_eq_sqrt_det_inner
    {E F H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {n : ℕ∞ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (b : Module.Basis ι ℝ F) (f : F → M) (x : F) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
     riemannianJacobian (I := I) b f x) =
      Real.sqrt (Matrix.of fun i j ↦
        g.inner (f x) (mfderiv 𝓘(ℝ, F) I f x (b i)) (mfderiv 𝓘(ℝ, F) I f x (b j))).det := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let v (i : ι) := mfderiv 𝓘(ℝ, F) I f x (b i)
  exact (riemannianJacobian_eq_sqrt_det_gram (I := I) b f x).trans
    (congrArg (fun A : Matrix ι ι ℝ ↦ Real.sqrt A.det) (g.gram_eq_matrix_inner (f x) v))

/-- For a continuous map at `z` with `f z` in the chart at `x`, compute the Riemannian Jacobian
from the value `D` of `fderiv` of its chart expression. The matrix pairs the images of the
domain basis vectors under `D` using the target metric in that chart at `f z`. This includes
the nondifferentiable case, where `fderiv` is zero. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.riemannianJacobian_eq_sqrt_det_chartMetric
    {E F H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {n : ℕ∞ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (b : Module.Basis ι ℝ F) {x : M} {f : F → M} {z : F} {D : F →L[ℝ] E}
    (hf : ContinuousAt f z) (hx : f z ∈ (extChartAt I x).source)
    (hD : fderiv ℝ (extChartAt I x ∘ f) z = D) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
     riemannianJacobian (I := I) b f z) =
      Real.sqrt (Matrix.of fun i j ↦ g.toNondegenerateMetric.chartMetric x
        (extChartAt I x (f z)) (D (b i)) (D (b j))).det := by
  have hbase : f z ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  have hd (v : F) : (trivializationAt E (TangentSpace I) x).symmL ℝ (f z) (D v) =
      mfderiv 𝓘(ℝ, F) I f z v := by
    rw [← hD, hf.symmL_fderiv_extChartAt_comp_apply hx]
  rw [g.riemannianJacobian_eq_sqrt_det_inner]
  congr 1
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, g.toNondegenerateMetric.chartMetric_extChartAt_apply hx,
    ← Trivialization.symmL_apply (R := ℝ) _ hbase,
    ← Trivialization.symmL_apply (R := ℝ) _ hbase, g.toNondegenerateMetric_apply, hd, hd]

/-- If `fderiv` of the chart expression equals `s • D`, the Riemannian Jacobian is `|s| ^ dim` times
the square root of the determinant of the chart Gram matrix `A` of `D`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.riemannianJacobian_eq_abs_pow_mul_sqrt_det
    {E F H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {n : ℕ∞ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (b : Module.Basis ι ℝ F) {x : M} {f : F → M} {z : F} {D : F →L[ℝ] E} {s : ℝ}
    (hf : ContinuousAt f z) (hx : f z ∈ (extChartAt I x).source)
    (hD : fderiv ℝ (extChartAt I x ∘ f) z = s • D) {A : Matrix ι ι ℝ}
    (hA : ∀ i j, A i j = g.toNondegenerateMetric.chartMetric x (extChartAt I x (f z))
      (D (b i)) (D (b j))) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
     riemannianJacobian (I := I) b f z) = |s| ^ Fintype.card ι * Real.sqrt A.det := by
  rw [g.riemannianJacobian_eq_sqrt_det_chartMetric b hf hx hD]
  have hmat :
      (Matrix.of fun i j ↦ g.toNondegenerateMetric.chartMetric x (extChartAt I x (f z))
        ((s • D) (b i)) ((s • D) (b j))) = (s ^ 2) • A := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, hA, smul_apply]
    rw [ContinuousLinearMap.map_smul₂, map_smul]
    simp only [smul_eq_mul, pow_two, mul_assoc]
  rw [hmat, Matrix.sqrt_det_smul A (sq_nonneg s), Real.sqrt_sq_eq_abs]

/-- The Riemannian Jacobian is nonnegative. -/
theorem riemannianJacobian_nonneg (b : Module.Basis ι ℝ F) (f : F → M) (x : F) :
    0 ≤ riemannianJacobian (I := I) b f x :=
  Real.sqrt_nonneg _

/-- The Riemannian Jacobian vanishes where the differential vanishes, for a basis indexed by a
nonempty type. -/
theorem riemannianJacobian_eq_zero_of_mfderiv_eq_zero [Nonempty ι] (b : Module.Basis ι ℝ F)
    {f : F → M} {x : F} (hf : mfderiv 𝓘(ℝ, F) I f x = 0) :
    riemannianJacobian (I := I) b f x = 0 := by
  have hv (i : ι) : mfderiv 𝓘(ℝ, F) I f x (b i) = 0 :=
    (DFunLike.congr_fun hf (b i)).trans (zero_apply _)
  have hgram : Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, F) I f x (b i)) = 0 := by
    ext i j
    rw [Matrix.gram_apply, hv, inner_zero_left, Matrix.zero_apply]
  rw [riemannianJacobian_eq_sqrt_det_gram, hgram, Matrix.det_zero, Real.sqrt_zero]

/-- The Riemannian Jacobian vanishes where the map is not differentiable, for a basis indexed by a
nonempty type. -/
theorem riemannianJacobian_eq_zero_of_not_mdifferentiableAt [Nonempty ι] (b : Module.Basis ι ℝ F)
    {f : F → M} {x : F} (hf : ¬MDifferentiableAt 𝓘(ℝ, F) I f x) :
    riemannianJacobian (I := I) b f x = 0 :=
  riemannianJacobian_eq_zero_of_mfderiv_eq_zero b (mfderiv_zero_of_not_mdifferentiableAt hf)

/-- The Gram determinant of the vectors `df_x (b i)` is positive where the differential is
injective: these vectors are then linearly independent, so their Gram matrix is positive
definite. -/
theorem det_gram_mfderiv_pos (b : Module.Basis ι ℝ F) {f : F → M} {x : F}
    (hf : Function.Injective (mfderiv 𝓘(ℝ, F) I f x)) :
    0 < (Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, F) I f x (b i))).det :=
  (Matrix.posDef_gram_of_linearIndependent
    (b.linearIndependent.map' (mfderiv 𝓘(ℝ, F) I f x).toLinearMap
      (LinearMap.ker_eq_bot.2 hf))).det_pos

/-- The Riemannian Jacobian is positive where the differential is injective. -/
theorem riemannianJacobian_pos (b : Module.Basis ι ℝ F) {f : F → M} {x : F}
    (hf : Function.Injective (mfderiv 𝓘(ℝ, F) I f x)) :
    0 < riemannianJacobian (I := I) b f x := by
  rw [riemannianJacobian_eq_sqrt_det_gram]
  exact Real.sqrt_pos.2 (det_gram_mfderiv_pos b hf)

/-- Relabeling the basis leaves the Riemannian Jacobian unchanged. -/
@[simp]
theorem riemannianJacobian_reindex (b : Module.Basis ι ℝ F) (e : ι ≃ ι') (f : F → M) (x : F) :
    riemannianJacobian (I := I) (b.reindex e) f x = riemannianJacobian (I := I) b f x := by
  rw [riemannianJacobian_eq_sqrt_det_gram, riemannianJacobian_eq_sqrt_det_gram]
  congr 1
  have hm : Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, F) I f x ((b.reindex e) i)) =
      (Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, F) I f x (b i))).submatrix e.symm e.symm := by
    ext i j
    simp only [Matrix.gram_apply, Matrix.submatrix_apply, Module.Basis.reindex_apply]
  rw [hm, Matrix.det_submatrix_equiv_self]

/-- With respect to a basis consisting of a single vector, the Riemannian Jacobian is the norm of
the image of that vector under the differential. -/
theorem riemannianJacobian_unique [Unique ι] (b : Module.Basis ι ℝ F) (f : F → M) (x : F) :
    riemannianJacobian (I := I) b f x = ‖mfderiv 𝓘(ℝ, F) I f x (b default)‖ := by
  rw [riemannianJacobian_eq_sqrt_det_gram, Matrix.det_unique, Matrix.gram_apply]
  exact (norm_eq_sqrt_real_inner _).symm

/-- A change of basis multiplies the Riemannian Jacobian by the absolute value of the
determinant of the change of basis. -/
theorem riemannianJacobian_changeBasis (b c : Module.Basis ι ℝ F) (f : F → M) (x : F) :
    riemannianJacobian (I := I) c f x = |b.det c| * riemannianJacobian (I := I) b f x := by
  let D : F →L[ℝ] TangentSpace I (f x) := mfderiv 𝓘(ℝ, F) I f x
  let B := LinearMap.BilinForm.comp (innerₗ (TangentSpace I (f x))) D.toLinearMap D.toLinearMap
  have hgram (a : Module.Basis ι ℝ F) :
      Matrix.gram ℝ (fun i ↦ D (a i)) = LinearMap.BilinForm.toMatrix a B := by
    ext i j
    simp [B, Matrix.gram_apply, LinearMap.BilinForm.toMatrix_apply]
  have hdet : (LinearMap.BilinForm.toMatrix c B).det =
      (b.det c) ^ 2 * (LinearMap.BilinForm.toMatrix b B).det := by
    rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c B,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Module.Basis.det_apply]
    ring
  rw [riemannianJacobian_eq_sqrt_det_gram, riemannianJacobian_eq_sqrt_det_gram]
  -- `D` is `mfderiv 𝓘(ℝ, F) I f x` with its domain `TangentSpace 𝓘(ℝ, F) x` read as `F`. Mathlib
  -- implements this identification definitionally, so no rewrite lemma restates the Gram matrices
  -- in terms of `D`, and `rw [hgram]` cannot see through the two domain types.
  change Real.sqrt (Matrix.gram ℝ (fun i ↦ D (c i))).det =
    |b.det c| * Real.sqrt (Matrix.gram ℝ (fun i ↦ D (b i))).det
  rw [hgram, hgram, hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Precomposing with a continuous linear equivalence `A` transports the Riemannian Jacobian to
the image of the basis under `A`. -/
theorem riemannianJacobian_comp_continuousLinearEquiv {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (A : G ≃L[ℝ] F) (b : Module.Basis ι ℝ G) {f : F → M} {x : G}
    (hf : MDifferentiableAt 𝓘(ℝ, F) I f (A x)) :
    riemannianJacobian (I := I) b (f ∘ A) x =
      riemannianJacobian (I := I) (b.map A.toLinearEquiv) f (A x) := by
  rw [riemannianJacobian_eq_sqrt_det_gram, riemannianJacobian_eq_sqrt_det_gram]
  congr 2
  ext i j
  rw [Matrix.gram_apply, Matrix.gram_apply,
    (hf.hasMFDerivAt.comp x A.hasFDerivAt.hasMFDerivAt).mfderiv]
  -- The composite acts on `TangentSpace 𝓘(ℝ, G) x`, which Mathlib identifies with `G` only
  -- definitionally, so `ContinuousLinearMap.comp_apply` does not match; evaluate it by `change`.
  change ⟪mfderiv 𝓘(ℝ, F) I f (A x) (A (b i)),
    mfderiv 𝓘(ℝ, F) I f (A x) (A (b j))⟫_ℝ = _
  simp only [Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv]

/-- The Riemannian Jacobian at `x` only depends on the germ of the map at `x`. -/
theorem _root_.Filter.EventuallyEq.riemannianJacobian_eq {f g : F → M} {x : F}
    (h : f =ᶠ[nhds x] g) (b : Module.Basis ι ℝ F) :
    riemannianJacobian (I := I) b f x = riemannianJacobian (I := I) b g x := by
  rw [riemannianJacobian_eq_sqrt_det_gram, riemannianJacobian_eq_sqrt_det_gram, h.mfderiv_eq,
    h.eq_of_nhds]
  -- `Filter.EventuallyEq.mfderiv_eq` inserts `tangentSpaceCast`, now between the tangent spaces at
  -- one point; Mathlib defines it as the identity and states no lemma evaluating it.
  rfl

/-- For an orthonormal basis of an inner product space, the Riemannian Jacobian is the norm
determinant of the differential. -/
theorem riemannianJacobian_eq_normDet {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (b : OrthonormalBasis ι ℝ V) (f : V → M) (x : V) :
    riemannianJacobian (I := I) b.toBasis f x =
      LinearMap.normDet (U := V) (mfderiv 𝓘(ℝ, V) I f x).toLinearMap := by
  have h := LinearMap.normDet_sq_eq_det_gram (U := V) (mfderiv 𝓘(ℝ, V) I f x).toLinearMap b
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h
  refine Eq.trans ?_ (Real.sqrt_sq (LinearMap.normDet_nonneg (U := V) _))
  rw [h, riemannianJacobian_eq_sqrt_det_gram, OrthonormalBasis.coe_toBasis]
  rfl

/-- If `f` is differentiable at `x` and `g` is differentiable at `f x` with differential norm at
most `C`, the Jacobian of `g ∘ f` is at most `C ^ dim V` times the Jacobian of `f` at `x`, in any
basis of the source.

This is the arbitrary-dimensional version of
[`m67_area_density_comp_le`](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/RicciFlow/Extinction/Width/Transport/Event/Area.lean#L71). -/
theorem _root_.Module.Basis.riemannianJacobian_postcomp_le {V E' H' N : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
    (b : Module.Basis ι ℝ V) {f : V → M} {g : M → N} {x : V}
    (hf : MDifferentiableAt 𝓘(ℝ, V) I f x) (hg : MDifferentiableAt I J g (f x))
    {C : ℝ} (hC : ‖mfderiv I J g (f x)‖ ≤ C) :
    riemannianJacobian (I := J) b (g ∘ f) x ≤
      C ^ Module.finrank ℝ V * riemannianJacobian (I := I) b f x := by
  let : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  let e : Fin (Module.finrank ℝ V) ≃ ι := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin, Module.finrank_eq_card_basis b])
  let u := (stdOrthonormalBasis ℝ V).reindex e
  have hu : riemannianJacobian (I := J) u.toBasis (g ∘ f) x ≤
      C ^ Module.finrank ℝ V * riemannianJacobian (I := I) u.toBasis f x := by
    rw [riemannianJacobian_eq_normDet, riemannianJacobian_eq_normDet, mfderiv_comp x hg hf,
      ContinuousLinearMap.toLinearMap_comp]
    exact LinearMap.normDet_comp_le_of_norm_le _ _ hC
  rw [riemannianJacobian_changeBasis u.toBasis b, riemannianJacobian_changeBasis u.toBasis b,
    mul_left_comm (C ^ Module.finrank ℝ V)]
  exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)

/-- Composition on the outside with a map `f` whose tangent map preserves the inner products does
not change the Riemannian Jacobian. -/
theorem _root_.Module.Basis.riemannianJacobian_postcomp_of_inner_mfderiv {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (b : Module.Basis ι ℝ F) {f : M → N} {g : F → M} {y : F}
    (hg : MDifferentiableAt 𝓘(ℝ, F) I g y)
    (hinner : ∀ v w : TangentSpace I (g y),
      ⟪mfderiv I J f (g y) v, mfderiv I J f (g y) w⟫_ℝ = ⟪v, w⟫_ℝ) :
    riemannianJacobian (I := J) b (f ∘ g) y = riemannianJacobian (I := I) b g y := by
  have hf : MDifferentiableAt I J f (g y) := mdifferentiableAt_of_inner_mfderiv fun v ↦ hinner v v
  simp only [riemannianJacobian_eq_sqrt_det_gram]
  congr 2
  ext i j
  rw [Matrix.gram_apply, Matrix.gram_apply, mfderiv_comp y hf hg]
  exact hinner _ _

/-- **The Riemannian Jacobian of a conformal map.** If the differential of `f` at `x` multiplies
the inner product of an inner product space by a factor `c`, then the Riemannian Jacobian of `f`
at `x`, for an orthonormal basis, is `√c ^ n`, where `n` is the dimension. -/
theorem riemannianJacobian_eq_sqrt_pow_of_inner_mfderiv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : OrthonormalBasis ι ℝ V) {f : V → M} {x : V} {c : ℝ}
    (hf : ∀ a a' : V, ⟪mfderiv 𝓘(ℝ, V) I f x a, mfderiv 𝓘(ℝ, V) I f x a'⟫_ℝ = c * ⟪a, a'⟫_ℝ) :
    riemannianJacobian (I := I) b.toBasis f x = Real.sqrt c ^ Fintype.card ι := by
  have hgram : Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, V) I f x (b.toBasis i)) =
      c • (1 : Matrix ι ι ℝ) := by
    ext i j
    rw [Matrix.gram_apply, OrthonormalBasis.coe_toBasis, hf, orthonormal_iff_ite.1 b.orthonormal,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [riemannianJacobian_eq_sqrt_det_gram, hgram, Matrix.det_smul, Matrix.det_one, mul_one]
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · simp
  -- The factor is nonnegative, since it is the squared length of the image of a unit vector.
  have hc : 0 ≤ c := by
    have h := hf (b i) (b i)
    rw [real_inner_self_eq_norm_sq (b i), b.orthonormal.1 i, one_pow, mul_one] at h
    exact h ▸ real_inner_self_nonneg
  rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg c) _), ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt hc]

end Jacobian

section Integral

variable [MeasurableSpace F] [BorelSpace F]

/-- The Jacobian-weighted coordinate integral does not depend on the basis, when it is taken
against the Haar measure of the same basis. The weight need not be measurable. -/
theorem setLIntegral_riemannianJacobian_changeBasis (b c : Module.Basis ι ℝ F) (f : F → M)
    (s : Set F) (φ : F → ℝ≥0∞) :
    ∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b f x) * φ x ∂b.addHaar =
      ∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) c f x) * φ x ∂c.addHaar := by
  have : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  have hd : b.det c ≠ 0 := (b.isUnit_det c).ne_zero
  have hμ : c.addHaar = (|b.det c|⁻¹).toNNReal • b.addHaar := by
    rw [Module.Basis.addHaar_eq_iff, smul_apply, Module.Basis.coe_parallelepiped,
      Measure.addHaar_parallelepiped, ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal.eq_1,
      ← ENNReal.ofReal_mul (by positivity)]
    simp [hd]
  rw [hμ, Measure.restrict_smul, lintegral_smul_measure]
  simp only [riemannianJacobian_changeBasis b c, ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.smul_def, smul_eq_mul,
    ← ENNReal.ofReal.eq_1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  simp [hd]

end Integral

section Chart

variable [IsManifold I 1 M]

section Continuity

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The Riemannian Jacobian of a `C¹` map is continuous on an open set. -/
theorem continuousOn_riemannianJacobian (b : Module.Basis ι ℝ F)
    {f : F → M} {U : Set F} (hf : ContMDiffOn 𝓘(ℝ, F) I 1 f U) (hU : IsOpen U) :
    ContinuousOn (riemannianJacobian (I := I) b f) U := by
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have hgram : ContinuousOn (fun x ↦ Matrix.gram ℝ
      (fun i ↦ mfderiv 𝓘(ℝ, F) I f x (b i))) U :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
      simpa only [Matrix.gram_apply] using
        (hf.contDiffOn_inner_mfderiv (m := 0) (by simp) hU (b i) (b j)).continuousOn
  exact Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn hgram)

end Continuity

/-- **Smoothness of the Riemannian Jacobian.** For a `C^m` metric, the Riemannian Jacobian of a
`C^n` map `f`, with `m + 1 ≤ n`, is `C^m` on an open set where the differentials of `f` are
injective. -/
theorem contDiffOn_riemannianJacobian {m n : ℕ∞ω}
    [IsContMDiffRiemannianBundle I m E (fun x : M ↦ TangentSpace I x)]
    (b : Module.Basis ι ℝ F) {f : F → M} {U : Set F} (hf : ContMDiffOn 𝓘(ℝ, F) I n f U)
    (hmn : m + 1 ≤ n) (hU : IsOpen U)
    (hinj : ∀ x ∈ U, Function.Injective (mfderiv 𝓘(ℝ, F) I f x)) :
    ContDiffOn ℝ m (riemannianJacobian (I := I) b f) U := by
  have hdet : ContDiffOn ℝ m
      (fun x ↦ (Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, F) I f x (b i))).det) U :=
    ContDiffOn.matrix_det fun i j ↦ by
      simpa only [Matrix.gram_apply] using hf.contDiffOn_inner_mfderiv hmn hU (b i) (b j)
  rw [show riemannianJacobian (I := I) b f = fun x ↦
      Real.sqrt (Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, F) I f x (b i))).det from
    funext (riemannianJacobian_eq_sqrt_det_gram b f)]
  exact hdet.sqrt fun x hx ↦ (det_gram_mfderiv_pos b (hinj x hx)).ne'

variable [FiniteDimensional ℝ E]

/-- In the preferred chart at `α`, the Riemannian Jacobian of `f : E → M` in the basis
`Module.finBasis ℝ E` is the absolute determinant of the coordinate derivative of `f` times the
chart volume density at `f x`. -/
theorem riemannianJacobian_finBasis_eq_abs_det_mul_chartVolumeDensity
    {f : E → M} {x : E} {α : M} (hx : f x ∈ (chartAt H α).source) :
    riemannianJacobian (I := I) (Module.finBasis ℝ E) f x =
      |(mfderiv I 𝓘(ℝ, E) (extChartAt I α) (f x) ∘L
        mfderiv 𝓘(ℝ, E) I f x : E →L[ℝ] E).det| *
      chartVolumeDensity (I := I) α (f x) := by
  have hb : (Module.finBasis ℝ E).map (ContinuousLinearEquiv.refl ℝ E).toLinearEquiv =
      (Module.finBasis ℝ E).reindex (Equiv.refl _) := by
    rw [Module.Basis.reindex_refl]
    ext i
    simp only [Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.refl_apply]
  rw [riemannianJacobian_eq_sqrt_det_gram]
  -- Mathlib identifies the tangent space of the model with the model vector space.
  have h := sqrt_det_gram_eq_abs_det_mul_chartVolumeDensity hb hx (mfderiv 𝓘(ℝ, E) I f x)
  rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
    ContinuousLinearMap.id_comp] at h
  -- Read the self-model tangent spaces as model vector spaces in the coordinate maps.
  convert h using 2

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

private theorem setLIntegral_riemannianVolume_image_finBasis_of_subset_chart
    {f : E → M} {s : Set E} {α : M} (hs : MeasurableSet s)
    (himage : MeasurableSet (f '' s)) (hinj : InjOn f s)
    (hmap : MapsTo f s (chartAt H α).source)
    (hf : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ, E) I f x) (φ : M → ℝ≥0∞) :
    ∫⁻ y in f '' s, φ y ∂riemannianVolume I M =
      ∫⁻ x in s, ENNReal.ofReal
        (riemannianJacobian (I := I) (Module.finBasis ℝ E) f x) * φ (f x)
        ∂(Module.finBasis ℝ E).addHaar := by
  let g := extChartAt I α ∘ f
  let D := fun x ↦ (mfderiv I 𝓘(ℝ, E) (extChartAt I α) (f x) ∘L
    mfderiv 𝓘(ℝ, E) I f x : E →L[ℝ] E)
  have hg (x : E) (hx : x ∈ s) : HasFDerivAt g (D x) x := by
    have h := (hf x hx).hasMFDerivAt.hasFDerivAt_extChartAt_comp (hmap hx)
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (hmap hx)] at h
    exact h
  have hinjg : InjOn g s := by
    intro x hx y hy hxy
    apply hinj hx hy
    apply (extChartAt I α).injOn
    · simpa only [extChartAt_source] using hmap hx
    · simpa only [extChartAt_source] using hmap hy
    · exact hxy
  have him : g '' s = extChartAt I α '' (f '' s) := by
    simp only [g, image_image, Function.comp_def]
  rw [setLIntegral_riemannianVolume_of_subset hmap.image_subset himage φ,
    ← him, lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (Module.finBasis ℝ E).addHaar hs (fun x hx ↦ (hg x hx).hasFDerivWithinAt) hinjg]
  apply setLIntegral_congr_fun hs
  intro x hx
  have hx' : f x ∈ (extChartAt I α).source := by
    simpa only [extChartAt_source] using hmap hx
  simp only [g, Function.comp_apply, (extChartAt I α).left_inv hx']
  rw [riemannianJacobian_finBasis_eq_abs_det_mul_chartVolumeDensity (hmap hx),
    ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]

private theorem setLIntegral_riemannianVolume_image_of_subset_chart_of_model
    (b : Module.Basis ι ℝ E)
    {f : E → M} {s : Set E} {α : M} (hs : MeasurableSet s)
    (himage : MeasurableSet (f '' s)) (hinj : InjOn f s)
    (hmap : MapsTo f s (chartAt H α).source)
    (hf : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ, E) I f x) (φ : M → ℝ≥0∞) :
    ∫⁻ y in f '' s, φ y ∂riemannianVolume I M =
      ∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b f x) * φ (f x) ∂b.addHaar := by
  rw [setLIntegral_riemannianVolume_image_finBasis_of_subset_chart hs himage hinj hmap hf φ]
  let e : ι ≃ Fin (Module.finrank ℝ E) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  simpa only [Module.Basis.addHaar_reindex, riemannianJacobian_reindex, Function.comp_apply] using
    setLIntegral_riemannianJacobian_changeBasis (Module.finBasis ℝ E) (b.reindex e) f s (φ ∘ f)

variable [MeasurableSpace F] [BorelSpace F]

/-- **Change of variables** for the Riemannian volume, for an injective differentiable map `f`
whose image lies in a preferred chart: the integral of `φ` over `f '' s` is the integral over `s`
of `φ ∘ f` weighted by the Riemannian Jacobian, against the Haar measure of the same basis. The
weight `φ` need not be measurable. -/
private theorem setLIntegral_riemannianVolume_image_of_subset_chart
    (b : Module.Basis ι ℝ F) (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    {f : F → M} {s : Set F} {α : M} (hs : MeasurableSet s)
    (himage : MeasurableSet (f '' s)) (hinj : InjOn f s)
    (hmap : MapsTo f s (chartAt H α).source)
    (hf : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ, F) I f x) (φ : M → ℝ≥0∞) :
    ∫⁻ y in f '' s, φ y ∂riemannianVolume I M =
      ∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b f x) * φ (f x) ∂b.addHaar := by
  have : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  let A : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq hdim.symm
  let c := b.map A.symm.toLinearEquiv
  have hcb : c.map A.toLinearEquiv = b := by
    ext i
    simp [c, Module.Basis.map_apply]
  have hμ : Measure.map A c.addHaar = b.addHaar := by
    rw [Module.Basis.map_addHaar, hcb]
  have him : (f ∘ A) '' (A ⁻¹' s) = f '' s := by
    rw [image_comp, image_preimage_eq _ A.surjective]
  have hcov := setLIntegral_riemannianVolume_image_of_subset_chart_of_model c
    (hs.preimage A.continuous.measurable) (him ▸ himage)
    (hinj.comp A.injective.injOn (fun _ hx ↦ hx))
    (fun x hx ↦ hmap hx) (fun x hx ↦ (hf (A x) hx).comp x A.differentiableAt.mdifferentiableAt) φ
  rw [him] at hcov
  have hA : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding
  have hpres : MeasurePreserving A c.addHaar b.addHaar := ⟨A.continuous.measurable, hμ⟩
  rw [hcov, ← hpres.setLIntegral_comp_preimage_emb hA]
  apply setLIntegral_congr_fun (hs.preimage A.continuous.measurable)
  intro x hx
  simp only [Function.comp_apply]
  rw [riemannianJacobian_comp_continuousLinearEquiv A c (hf _ hx), hcb]

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace F] [BorelSpace F] in
private theorem gram_mfderiv_eq_chart_matrix (b : Module.Basis ι ℝ F)
    {f : F → M} {x : F} {α : M} (hc : ContinuousAt f x)
    (hx : f x ∈ (chartAt H α).source) :
    Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, F) I f x (b i)) =
      (LinearMap.toMatrix b (Module.finBasis ℝ E)
        (fderiv ℝ (extChartAt I α ∘ f) x).toLinearMap).transpose *
      chartGramMatrix (I := I) α (f x) *
      LinearMap.toMatrix b (Module.finBasis ℝ E)
        (fderiv ℝ (extChartAt I α ∘ f) x).toLinearMap := by
  have hα : f x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  let bα := (trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hα
  let D : F →L[ℝ] TangentSpace I (f x) := mfderiv 𝓘(ℝ, F) I f x
  have hmat : LinearMap.toMatrix b bα D.toLinearMap =
      LinearMap.toMatrix b (Module.finBasis ℝ E)
        (fderiv ℝ (extChartAt I α ∘ f) x).toLinearMap := by
    ext k i
    simp only [LinearMap.toMatrix_apply, bα, Trivialization.basisAt,
      Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      Trivialization.linearEquivAt_apply]
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hα,
      TangentBundle.continuousLinearMapAt_trivializationAt hx]
    -- `mfderiv` uses tangent spaces of `F` and `E`; the coordinate equality reads them as
    -- the normed spaces themselves, so transport it through the basis coordinates directly.
    exact congrArg (fun v : E ↦ (Module.finBasis ℝ E).repr v k)
      (hc.fderiv_extChartAt_comp_apply (by simpa only [extChartAt_source] using hx) (b i)).symm
  have hgram : Matrix.gram ℝ (fun i ↦ D (b i)) = LinearMap.BilinForm.toMatrix b
      (LinearMap.BilinForm.comp (innerₗ (TangentSpace I (f x))) D.toLinearMap D.toLinearMap) := by
    ext i j
    simp [Matrix.gram_apply, LinearMap.BilinForm.toMatrix_apply]
  -- Read the source tangent space as `F` so the matrix identity matches `D`.
  change Matrix.gram ℝ (fun i ↦ D (b i)) = _
  rw [hgram, LinearMap.BilinForm.toMatrix_comp bα b, hmat,
    ← chartGramMatrix_eq_toMatrix α hα]

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [BorelSpace F] in
private theorem measurable_restrict_riemannianJacobian_of_subset_chart [OpensMeasurableSpace F]
    (b : Module.Basis ι ℝ F) {f : F → M} {s : Set F} {α : M}
    (hf : ∀ x ∈ s, ContinuousAt f x) (hmap : MapsTo f s (chartAt H α).source) :
    Measurable (s.domRestrict (riemannianJacobian (I := I) b f)) := by
  have : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  have : IsManifold I (0 + 1) M := by
    simpa using (inferInstance : IsManifold I 1 M)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  let T := fun x : F ↦ LinearMap.toMatrix b (Module.finBasis ℝ E)
    (fderiv ℝ (extChartAt I α ∘ f) x).toLinearMap
  have hT (k i) : Measurable (fun x : s ↦ T x k i) := by
    simp only [T, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
    exact ((Module.finBasis ℝ E).coord k).continuous_of_finiteDimensional.measurable.comp
      ((measurable_fderiv_apply_const ℝ (extChartAt I α ∘ f) (b i)).comp
        measurable_subtypeVal)
  have hG (k l) : Measurable (fun x : s ↦ chartGramMatrix (I := I) α (f x) k l) := by
    apply Continuous.measurable
    apply ((contMDiffOn_chartGramMatrix_entry (I := I) (n := 0) α k l).continuousOn.comp
      (fun x hx ↦ (hf x hx).continuousWithinAt) (fun x hx ↦ ?_)).domRestrict
    simpa only [TangentBundle.trivializationAt_baseSet] using hmap hx
  have hmat : Measurable
      (fun x : s ↦ (T x).transpose * chartGramMatrix (I := I) α (f x) * T x) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun k _ ↦
      (Finset.measurable_sum _ fun l _ ↦ (hT l i).mul (hG l k)).mul (hT k j)
  have heq : s.domRestrict (riemannianJacobian (I := I) b f) =
      fun x : s ↦ Real.sqrt ((T x).transpose * chartGramMatrix (I := I) α (f x) * T x).det := by
    funext x
    rw [Set.domRestrict_apply, riemannianJacobian_eq_sqrt_det_gram,
      gram_mfderiv_eq_chart_matrix b (hf x x.property) (hmap x.property)]
  rw [heq]
  exact (continuous_id.matrix_det.measurable.comp hmat).sqrt

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [BorelSpace F] in
/-- The Jacobian restricted to a carrier of pointwise continuity is measurable, with no
restriction on the dimensions of the source and target model. -/
theorem _root_.Module.Basis.measurable_restrict_riemannianJacobian [OpensMeasurableSpace F]
    (b : Module.Basis ι ℝ F) {f : F → M} {s : Set F}
    (hf : ∀ x ∈ s, ContinuousAt f x) :
    Measurable (s.domRestrict (riemannianJacobian (I := I) b f)) := by
  have : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  have hc : ContinuousOn f s := fun x hx ↦ (hf x hx).continuousWithinAt
  obtain ⟨t, ht, -, hcover⟩ :=
    ((HereditarilyLindelofSpace.isLindelof s).image_of_continuousOn hc).elim_nhds_subcover
      (fun x : M ↦ (chartAt H x).source) fun x _ ↦ chart_source_mem_nhds H x
  have : Countable t := ht.to_subtype
  let a := fun α : t ↦ (s.domRestrict f) ⁻¹' (chartAt H α.val).source
  have ha (α : t) : MeasurableSet (a α) :=
    ((chartAt H α.val).open_source.preimage hc.domRestrict).measurableSet
  intro A hA
  have hpre : (s.domRestrict (riemannianJacobian (I := I) b f)) ⁻¹' A =
      ⋃ α : t, a α ∩ (s.domRestrict (riemannianJacobian (I := I) b f)) ⁻¹' A := by
    ext x
    obtain ⟨α, hα, hxα⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem f x.property))
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun hx ↦ ⟨⟨α, hα⟩, hxα, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
  rw [hpre]
  apply MeasurableSet.iUnion
  intro α
  have hm := measurable_restrict_riemannianJacobian_of_subset_chart (I := I) b (f := f) (α := α.val)
    (s := f ⁻¹' (chartAt H α.val).source ∩ s)
    (fun x hx ↦ hf x hx.2) (fun _ hx ↦ hx.1)
  let j : a α → ↥(f ⁻¹' (chartAt H α.val).source ∩ s) :=
    fun x ↦ ⟨x.val.val, x.property, x.val.property⟩
  have hj : Measurable j :=
    (measurable_subtypeVal.comp measurable_subtypeVal).subtype_mk
  -- Specify the subtype map so elaboration does not unfold the Jacobian to infer it.
  have hm' : Measurable (fun x : a α ↦ riemannianJacobian (I := I) b f x.val.val) :=
    hm.comp (f := j) hj
  rw [← Subtype.image_preimage_coe]
  exact (MeasurableEmbedding.subtypeVal (ha α)).measurableSet_image.mpr (hm' hA)

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [BorelSpace F] in
/-- The Jacobian is almost everywhere measurable on a measurable carrier of pointwise
continuity, for any source measure and without an equal-dimension assumption. -/
theorem _root_.Module.Basis.aemeasurable_riemannianJacobian [OpensMeasurableSpace F]
    (b : Module.Basis ι ℝ F) {f : F → M} {s : Set F} {μ : Measure F}
    (hs : MeasurableSet s) (hf : ∀ x ∈ s, ContinuousAt f x) :
    AEMeasurable (riemannianJacobian (I := I) b f) (μ.restrict s) :=
  aemeasurable_restrict_of_measurable_subtype hs (b.measurable_restrict_riemannianJacobian hf)

/-- Change of variables for an injective map differentiable at every point of a measurable
carrier. The nonnegative weight need not be measurable, and the manifold need not be Hausdorff. -/
theorem _root_.Module.Basis.setLIntegral_riemannianVolume_image_of_injOn
    (b : Module.Basis ι ℝ F) (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    {f : F → M} {s : Set F} (hs : MeasurableSet s) (hinj : InjOn f s)
    (hf : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ, F) I f x) (φ : M → ℝ≥0∞) :
    ∫⁻ y in f '' s, φ y ∂riemannianVolume I M =
      ∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b f x) * φ (f x) ∂b.addHaar := by
  have : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  have hc : ContinuousOn f s := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have : T2Space H := I.isClosedEmbedding.isEmbedding.t2Space
  have himage {a : Set F} (ha : MeasurableSet a) (has : a ⊆ s) :
      MeasurableSet (f '' a) :=
    ha.image_of_continuousOn_injOn_chartedSpace F H (hc.mono has) (hinj.mono has)
  -- Partition the target into disjoint measurable chart pieces and pull them back to the carrier.
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_lindelof H M
  obtain ⟨d, hd, hddisj, hcover, hsub⟩ :=
    exists_disjoint_measurableSet_cover_of_mem_nhds (S := univ) ⟨f 0, mem_univ _⟩ isLindelof_univ
      (fun x : M ↦ (chartAt H x).source) (fun x _ ↦ chart_source_mem_nhds H x)
      (fun x _ ↦ (chartAt H x).open_source.measurableSet)
  choose c _ hcsub using hsub
  let a := fun n ↦ f ⁻¹' d n ∩ s
  have ha (n : ℕ) : MeasurableSet (a n) := by
    exact hc.measurableSet_preimage_inter hs (hd n)
  have has (n : ℕ) : a n ⊆ s := inter_subset_right
  have hmap (n : ℕ) : MapsTo f (a n) (chartAt H (c n)).source :=
    fun _ hx ↦ hcsub n hx.1
  have hdisj : Pairwise (fun i j ↦ Disjoint (a i) (a j)) := fun i j hij ↦
    ((hddisj hij).preimage f).mono
      inter_subset_left inter_subset_left
  have himdisj : Pairwise (fun i j ↦ Disjoint (f '' a i) (f '' a j)) := fun i j hij ↦
    (hddisj hij).mono
      (image_subset_iff.mpr fun _ hx ↦ hx.1) (image_subset_iff.mpr fun _ hx ↦ hx.1)
  have hUnion : ⋃ n, a n = s := by
    have hcover' : ⋃ n, d n = univ := eq_univ_of_univ_subset hcover
    simp only [a, ← iUnion_inter, ← preimage_iUnion, hcover', preimage_univ, univ_inter]
  -- Sum the single-chart formula over the partition, allowing arbitrary nonnegative weights.
  calc
    _ = ∫⁻ y in ⋃ n, f '' a n, φ y ∂riemannianVolume I M := by
      rw [← image_iUnion, hUnion]
    _ = ∑' n, ∫⁻ y in f '' a n, φ y ∂riemannianVolume I M :=
      lintegral_iUnion (fun n ↦ himage (ha n) (has n)) himdisj φ
    _ = ∑' n, ∫⁻ x in a n,
        ENNReal.ofReal (riemannianJacobian (I := I) b f x) * φ (f x) ∂b.addHaar :=
      tsum_congr fun n ↦ setLIntegral_riemannianVolume_image_of_subset_chart b hdim (ha n)
        (himage (ha n) (has n)) (hinj.mono (has n)) (hmap n)
        (fun x hx ↦ hf x (has n hx)) φ
    _ = _ := by rw [← lintegral_iUnion ha hdisj, hUnion]

omit [BorelSpace F] [MeasurableSpace F] in
/-- **Parametrization of a chart domain by a Euclidean space.** A measurable subset `u` of a chart
source of a manifold without boundary is the image of a measurable set `s ⊆ ℝ^m`, `m = dim M`, under
the inverse chart map `TauCeti.Manifold.chartInvMap`, which is injective on `s`, and `C¹` with
invertible differential on an open set `O ⊇ s`. The Riemannian volume of `u` is the integral over
`s` of the Jacobian of this map. -/
theorem exists_euclidean_parametrization_of_subset_chart [I.Boundaryless] {α : M} {u : Set M}
    (hu : MeasurableSet u) (huα : u ⊆ (chartAt H α).source) :
    ∃ O s : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      IsOpen O ∧ MeasurableSet s ∧ s ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I 1
        (Manifold.chartInvMap (I := I) α) O ∧
      (∀ y ∈ O, (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I
        (Manifold.chartInvMap (I := I) α) y).IsInvertible) ∧
      InjOn (Manifold.chartInvMap (I := I) α) s ∧ Manifold.chartInvMap (I := I) α '' s = u ∧
      riemannianVolume I M u = ∫⁻ y in s, ENNReal.ofReal (riemannianJacobian (I := I)
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
        (Manifold.chartInvMap (I := I) α) y) := by
  -- `chartInvMap α = e⁻¹ ∘ L` and `s = L⁻¹ (e '' u)`, where `e` is the chart at `α` and `L` is the
  -- linear isomorphism from the Euclidean space given by a basis of `E`.
  let P := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let L : P ≃L[ℝ] E := (Module.finBasis ℝ E).euclideanEquivL.symm
  let e := extChartAt I α
  let g : P → M := Manifold.chartInvMap (I := I) α
  have hg : g = e.symm ∘ L := funext (Manifold.chartInvMap_apply α)
  let O : Set P := L ⁻¹' e.target
  let s : Set P := L ⁻¹' (e '' u)
  have hue : u ⊆ e.source := by rwa [extChartAt_source]
  have hsO : s ⊆ O := by
    rintro y ⟨z, hz, hzy⟩
    exact mem_preimage.2 (hzy ▸ e.map_source (hue hz))
  have hs : MeasurableSet s := (hu.image_extChartAt α hue).preimage L.continuous.measurable
  have hgs : g '' s = u := by
    rw [hg, image_comp, image_preimage_eq _ L.surjective]
    exact e.symm_image_image_of_subset_source hue
  have hginj : InjOn g s := by
    rw [hg]
    exact fun y hy y' hy' h ↦ L.injective (e.symm.injOn (hsO hy) (hsO hy') h)
  have hgD (y : P) (hy : y ∈ O) : (mfderiv 𝓘(ℝ, P) I g y).IsInvertible := by
    rw [hg]
    refine isInvertible_mfderiv_comp (isInvertible_mfderiv_extChartAt_symm hy) ?_
    rw [L.hasFDerivAt.hasMFDerivAt.mfderiv]
    exact ⟨L, rfl⟩
  let b := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  have hvol := b.toBasis.setLIntegral_riemannianVolume_image_of_injOn (I := I) (by simp) hs hginj
    (fun y hy ↦ mdifferentiableAt_of_isInvertible_mfderiv (hgD y (hsO hy))) (fun _ ↦ 1)
  simp only [lintegral_one, Measure.restrict_apply_univ, mul_one, b.addHaar_eq_volume, hgs] at hvol
  exact ⟨O, s, (isOpen_extChartAt_target α).preimage L.continuous, hs, hsO,
    Manifold.contMDiffOn_chartInvMap α fun _ hy ↦ hy, hgD, hginj, hgs, hvol⟩

/-- An injective map differentiable at every point of a measurable carrier pushes its
Jacobian-weighted coordinate measure to Riemannian volume restricted to its image. -/
theorem _root_.Module.Basis.map_withDensity_riemannianJacobian_of_injOn
    (b : Module.Basis ι ℝ F) (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    {f : F → M} {s : Set F} (hs : MeasurableSet s) (hinj : InjOn f s)
    (hf : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ, F) I f x) :
    Measure.map f ((b.addHaar.restrict s).withDensity
      (fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I) b f x))) =
      (riemannianVolume I M).restrict (f '' s) := by
  have hc : ContinuousOn f s := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  refine Measure.map_withDensity_eq_restrict_image _ _ hs hc.domRestrict.measurable
    fun t ht hts ↦ ?_
  simpa only [lintegral_one, Measure.restrict_apply_univ, mul_one] using
    b.setLIntegral_riemannianVolume_image_of_injOn hdim ht (hinj.mono hts)
      (fun x hx ↦ hf x (hts hx)) (fun _ ↦ 1)

/-- The subtype restriction of an injective differentiable map pushes the Jacobian-weighted
coordinate measure to Riemannian volume on its image. -/
theorem _root_.Module.Basis.restrict_map_withDensity_riemannianJacobian_of_injOn
    (b : Module.Basis ι ℝ F) (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    {f : F → M} {s : Set F} (hs : MeasurableSet s) (hinj : InjOn f s)
    (hf : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ, F) I f x) :
    Measure.map (s.domRestrict f)
      ((b.addHaar.withDensity (fun x ↦ ENNReal.ofReal
        (riemannianJacobian (I := I) b f x))).comap (Subtype.val : s → F)) =
      (riemannianVolume I M).restrict (f '' s) := by
  have hc : ContinuousOn f s := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  rw [Measure.map_domRestrict_comap_withDensity _ hs hc.domRestrict.measurable,
    b.map_withDensity_riemannianJacobian_of_injOn hdim hs hinj hf]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Bochner change of variables on a measurable injective carrier for a map differentiable
at every point of the carrier. The integrand need not be measurable or integrable. -/
theorem _root_.Module.Basis.setIntegral_riemannianVolume_image_of_injOn
    (b : Module.Basis ι ℝ F) (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    {f : F → M} {s : Set F} (hs : MeasurableSet s) (hinj : InjOn f s)
    (hf : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ, F) I f x) (φ : M → G) :
    ∫ y in f '' s, φ y ∂riemannianVolume I M =
      ∫ x in s, riemannianJacobian (I := I) b f x • φ (f x) ∂b.addHaar := by
  have : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  have : T2Space H := I.isClosedEmbedding.isEmbedding.t2Space
  have hc : ContinuousOn f s := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have he := hc.measurableEmbedding_chartedSpace F H hs hinj
  have hρ := (b.aemeasurable_riemannianJacobian (I := I) (μ := b.addHaar) hs
    (fun x hx ↦ (hf x hx).continuousAt)).ennreal_ofReal
  simpa only [ENNReal.toReal_ofReal (riemannianJacobian_nonneg b f _)] using
    setIntegral_image_eq_of_map_withDensity hs he hρ
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
      (b.map_withDensity_riemannianJacobian_of_injOn hdim hs hinj hf) φ

/-- Integrability on an injective image of a measurable carrier is equivalent to integrability
of the Jacobian-weighted pullback, for a map differentiable at every point of the carrier. -/
theorem _root_.Module.Basis.integrableOn_riemannianVolume_image_iff_of_injOn
    (b : Module.Basis ι ℝ F) (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    {f : F → M} {s : Set F} (hs : MeasurableSet s) (hinj : InjOn f s)
    (hf : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ, F) I f x) (φ : M → G) :
    IntegrableOn φ (f '' s) (riemannianVolume I M) ↔
      IntegrableOn (fun x ↦ riemannianJacobian (I := I) b f x • φ (f x)) s b.addHaar := by
  have : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  have : T2Space H := I.isClosedEmbedding.isEmbedding.t2Space
  have hc : ContinuousOn f s := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have he := hc.measurableEmbedding_chartedSpace F H hs hinj
  have hρ := (b.aemeasurable_riemannianJacobian (I := I) (μ := b.addHaar) hs
    (fun x hx ↦ (hf x hx).continuousAt)).ennreal_ofReal
  simpa only [ENNReal.toReal_ofReal (riemannianJacobian_nonneg b f _)] using
    integrableOn_image_iff_of_map_withDensity hs he hρ
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
      (b.map_withDensity_riemannianJacobian_of_injOn hdim hs hinj hf) φ

/-- An injective local diffeomorphism on a measurable carrier pushes its Jacobian-weighted
coordinate measure to Riemannian volume on its image. -/
theorem _root_.IsLocalDiffeomorphOn.map_withDensity_riemannianJacobian
    {n : ℕ∞ω} {g : F → M} {s : Set F} (hg : IsLocalDiffeomorphOn 𝓘(ℝ, F) I n g s)
    (hn : n ≠ 0) (hs : MeasurableSet s) (hinj : InjOn g s) (b : Module.Basis ι ℝ F) :
    Measure.map g ((b.addHaar.restrict s).withDensity
      (fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I) b g x))) =
      (riemannianVolume I M).restrict (g '' s) := by
  obtain rfl | ⟨x, hx⟩ := s.eq_empty_or_nonempty
  · simp
  have hdim := (hg ⟨x, hx⟩).finrank_eq hn
  exact b.map_withDensity_riemannianJacobian_of_injOn hdim hs hinj
    (fun x hx ↦ (hg ⟨x, hx⟩).mdifferentiableAt hn)

/-- Nonnegative change of variables for an injective local diffeomorphism on a measurable
carrier. The weight need not be measurable. -/
theorem _root_.IsLocalDiffeomorphOn.setLIntegral_riemannianVolume_image
    {n : ℕ∞ω} {g : F → M} {s : Set F} (hg : IsLocalDiffeomorphOn 𝓘(ℝ, F) I n g s)
    (hn : n ≠ 0) (hs : MeasurableSet s) (hinj : InjOn g s) (b : Module.Basis ι ℝ F)
    (φ : M → ℝ≥0∞) :
    ∫⁻ y in g '' s, φ y ∂riemannianVolume I M =
      ∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b g x) * φ (g x) ∂b.addHaar := by
  obtain rfl | ⟨x, hx⟩ := s.eq_empty_or_nonempty
  · simp
  have hdim := (hg ⟨x, hx⟩).finrank_eq hn
  exact b.setLIntegral_riemannianVolume_image_of_injOn hdim hs hinj
    (fun x hx ↦ (hg ⟨x, hx⟩).mdifferentiableAt hn) φ

/-- Bochner change of variables for an injective local diffeomorphism on a measurable carrier.
The integrand need not be measurable or integrable. -/
theorem _root_.IsLocalDiffeomorphOn.setIntegral_riemannianVolume_image
    {n : ℕ∞ω} {g : F → M} {s : Set F} (hg : IsLocalDiffeomorphOn 𝓘(ℝ, F) I n g s)
    (hn : n ≠ 0) (hs : MeasurableSet s) (hinj : InjOn g s) (b : Module.Basis ι ℝ F)
    (φ : M → G) :
    ∫ y in g '' s, φ y ∂riemannianVolume I M =
      ∫ x in s, riemannianJacobian (I := I) b g x • φ (g x) ∂b.addHaar := by
  obtain rfl | ⟨x, hx⟩ := s.eq_empty_or_nonempty
  · simp
  have hdim := (hg ⟨x, hx⟩).finrank_eq hn
  exact b.setIntegral_riemannianVolume_image_of_injOn hdim hs hinj
    (fun x hx ↦ (hg ⟨x, hx⟩).mdifferentiableAt hn) φ

/-- Integrability over the image of an injective local diffeomorphism on a measurable carrier
is equivalent to integrability of its Jacobian-weighted pullback. -/
theorem _root_.IsLocalDiffeomorphOn.integrableOn_riemannianVolume_image_iff
    {n : ℕ∞ω} {g : F → M} {s : Set F} (hg : IsLocalDiffeomorphOn 𝓘(ℝ, F) I n g s)
    (hn : n ≠ 0) (hs : MeasurableSet s) (hinj : InjOn g s) (b : Module.Basis ι ℝ F)
    (φ : M → G) :
    IntegrableOn φ (g '' s) (riemannianVolume I M) ↔
      IntegrableOn (fun x ↦ riemannianJacobian (I := I) b g x • φ (g x)) s b.addHaar := by
  obtain rfl | ⟨x, hx⟩ := s.eq_empty_or_nonempty
  · simp
  have hdim := (hg ⟨x, hx⟩).finrank_eq hn
  exact b.integrableOn_riemannianVolume_image_iff_of_injOn hdim hs hinj
    (fun x hx ↦ (hg ⟨x, hx⟩).mdifferentiableAt hn) φ

/-- A `C^n` partial diffeomorphism, with `n ≠ 0`, carries the Jacobian-weighted coordinate measure
on its source to Riemannian volume restricted to its target. -/
theorem _root_.PartialDiffeomorph.map_withDensity_riemannianJacobian
    {n : ℕ∞ω} (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M n) (hn : n ≠ 0)
    (b : Module.Basis ι ℝ F) :
    Measure.map Φ ((b.addHaar.restrict Φ.source).withDensity
      (fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I) b Φ x))) =
      (riemannianVolume I M).restrict Φ.target := by
  simpa only [Φ.toPartialEquiv.image_source_eq_target] using
    IsLocalDiffeomorphOn.map_withDensity_riemannianJacobian
      (fun x ↦ Φ.isLocalDiffeomorphAt 𝓘(ℝ, F) I n x.property) hn Φ.open_source.measurableSet
      Φ.toPartialEquiv.injOn b

/-- Change of variables over the target of a `C^n` partial diffeomorphism, with `n ≠ 0`, for
arbitrary nonnegative weights. -/
theorem _root_.PartialDiffeomorph.setLIntegral_riemannianVolume_eq
    {n : ℕ∞ω} (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M n) (hn : n ≠ 0)
    (b : Module.Basis ι ℝ F) (φ : M → ℝ≥0∞) :
    ∫⁻ y in Φ.target, φ y ∂riemannianVolume I M =
      ∫⁻ x in Φ.source, ENNReal.ofReal (riemannianJacobian (I := I) b Φ x) * φ (Φ x)
        ∂b.addHaar := by
  simpa only [Φ.toPartialEquiv.image_source_eq_target] using
    IsLocalDiffeomorphOn.setLIntegral_riemannianVolume_image
      (fun x ↦ Φ.isLocalDiffeomorphAt 𝓘(ℝ, F) I n x.property) hn Φ.open_source.measurableSet
      Φ.toPartialEquiv.injOn b φ

/-- Bochner change of variables over the target of a `C^n` partial diffeomorphism, for `n ≠ 0`.
No measurability or integrability assumption on the integrand is needed. -/
theorem _root_.PartialDiffeomorph.setIntegral_riemannianVolume_eq
    {n : ℕ∞ω} (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M n) (hn : n ≠ 0)
    (b : Module.Basis ι ℝ F) (φ : M → G) :
    ∫ y in Φ.target, φ y ∂riemannianVolume I M =
      ∫ x in Φ.source, riemannianJacobian (I := I) b Φ x • φ (Φ x) ∂b.addHaar := by
  simpa only [Φ.toPartialEquiv.image_source_eq_target] using
    IsLocalDiffeomorphOn.setIntegral_riemannianVolume_image
      (fun x ↦ Φ.isLocalDiffeomorphAt 𝓘(ℝ, F) I n x.property) hn Φ.open_source.measurableSet
      Φ.toPartialEquiv.injOn b φ

/-- Integrability on the target of a `C^n` partial diffeomorphism, for `n ≠ 0`, is equivalent
to integrability of the Jacobian-weighted pullback on its source. -/
theorem _root_.PartialDiffeomorph.integrableOn_riemannianVolume_iff
    {n : ℕ∞ω} (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M n) (hn : n ≠ 0)
    (b : Module.Basis ι ℝ F) (φ : M → G) :
    IntegrableOn φ Φ.target (riemannianVolume I M) ↔
      IntegrableOn (fun x ↦ riemannianJacobian (I := I) b Φ x • φ (Φ x)) Φ.source b.addHaar := by
  simpa only [Φ.toPartialEquiv.image_source_eq_target] using
    IsLocalDiffeomorphOn.integrableOn_riemannianVolume_image_iff
      (fun x ↦ Φ.isLocalDiffeomorphAt 𝓘(ℝ, F) I n x.property) hn Φ.open_source.measurableSet
      Φ.toPartialEquiv.injOn b φ

end Chart

end TauCeti
