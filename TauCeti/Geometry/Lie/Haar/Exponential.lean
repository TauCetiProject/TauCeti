/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
public import TauCeti.Geometry.Lie.Exponential.Derivative.Formula
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Analytic
import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Manifold.Polish
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.Haar
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
import TauCeti.MeasureTheory.Measure.ChangeOfVariables

/-!
# Haar measure in exponential coordinates

Let `G` be a finite-dimensional real Lie group modelled on `E`, its Lie algebra, with tangent-space
exponential `exp = mulInvariantExp`. The **exponential density** is

`j x = |det ((1 - exp (-ad x)) / ad x)|`

(`TauCeti.exponentialDensity`), where the quotient is the entire operator series
`oneSubExpNegDivSelf ℝ (ad x)`, so no inverse of `ad x` is needed; `j 0 = 1`, and `j` is smooth
wherever it does not vanish, in particular near `0`. It is the density of Haar measure in
exponential coordinates, `dg (exp x) = j x dx`. Precisely, when `G` is Lindelöf, for every additive
Haar measure `dx` on `E` there is a left Haar measure `μ` on `G` such that for every measurable set
`s ⊆ E` on which `exp` is injective, `exp` carries the measure `j x dx` on `s` to `μ` restricted to
`exp '' s` (`TauCeti.exists_isHaarMeasure_map_withDensity_exponentialDensity`), and, when `G` is
second countable, every left Haar measure is a positive multiple of this one on such images
(`TauCeti.exists_pos_map_withDensity_exponentialDensity`). In integral form,
`∫ g in exp '' s, f g ∂μ = ∫ x in s, j x • f (exp x) ∂dx`
(`TauCeti.setIntegral_image_mulInvariantExp`): the function on `G` attached to a density `φ` on the
Lie algebra is `φ / j` in exponential coordinates.

For a basis `b` of `E`, the Haar measure is the Riemannian volume of the left-invariant metric in
which the left-invariant vector fields of `b` are orthonormal
(`TauCeti.isHaarMeasure_riemannianVolume_of_inner_mfderiv_mul_left`). The differential of `exp` at
`x` is left translation by `exp x` after `(1 - exp (-ad x)) / ad x`
(`TauCeti.Lie.mfderiv_mulInvariantExp_apply`), so the Gram matrix of the images of `b` is
`Mᵀ M`, with `M` the matrix of `(1 - exp (-ad x)) / ad x` in `b`, and the Riemannian Jacobian of
`exp` is `j` (`TauCeti.riemannianJacobian_mulInvariantExp`). The Riemannian change of variables
then gives the pushforward formula for every such metric
(`TauCeti.map_withDensity_exponentialDensity_eq_riemannianVolume_restrict_image`).

The reflection formula `exp a * φ a = φ (-a)` of `φ a = (1 - exp (-a)) / a`, together with
`Ad (exp x) = exp (ad x)`, gives `j (-x) = |det Ad (exp x)| * j x`
(`TauCeti.exponentialDensity_neg`). On a unimodular group a Haar measure is invariant under
conjugation by `g`, which is the linear map `Ad g` in exponential coordinates, so by the linear
change of variables `|det Ad g| * j (Ad g y) = j y` near `0`, and `|det Ad g| = 1` at `y = 0`
(`TauCeti.abs_det_tangentAd_of_isMulRightInvariant`). Hence `j` is even
(`TauCeti.exponentialDensity_neg_of_isMulRightInvariant`).

## Main definitions

* `TauCeti.exponentialDensity I G`: the exponential density
  `j x = |det ((1 - exp (-ad x)) / ad x)|`.

## Main results

* `TauCeti.exponentialDensity_zero`, `TauCeti.continuous_exponentialDensity`,
  `TauCeti.contDiffAt_exponentialDensity`, `TauCeti.eventually_pos_exponentialDensity`: `j 0 = 1`,
  `j` is continuous and smooth where it does not vanish, and `j > 0` near `0`.
* `TauCeti.exponentialDensity_neg`: the reflection formula `j (-x) = |det Ad (exp x)| * j x`.
* `TauCeti.riemannianJacobian_mulInvariantExp`: for a metric in which the left-invariant vector
  fields of a basis `b` of `E` are orthonormal, the Riemannian Jacobian of `exp` in `b` is `j`.
* `TauCeti.map_withDensity_exponentialDensity_eq_riemannianVolume_restrict_image`: for such a
  metric, `exp` carries `j x dx` on an injectivity set `s`, with `dx` the Haar measure of `b`, to
  Riemannian volume restricted to `exp '' s`.
* `TauCeti.exists_isHaarMeasure_map_withDensity_exponentialDensity` and
  `TauCeti.exists_pos_map_withDensity_exponentialDensity`: Haar measure in exponential
  coordinates is `j x dx`, exactly for one left Haar measure and up to a positive factor for every
  other.
* `TauCeti.setIntegral_image_mulInvariantExp`: the corresponding change of variables for Bochner
  integrals.
* `TauCeti.abs_det_tangentAd_of_isMulRightInvariant` and
  `TauCeti.exponentialDensity_neg_of_isMulRightInvariant`: on a unimodular group,
  `|det Ad g| = 1` for every `g` and `j` is even.

## References

* P. D. Nelson, A. Venkatesh, *The orbit method and analysis of automorphic forms*, Acta Math.
  226 (2021), §1.14 and §4.1.
* S. Helgason, *Groups and Geometric Analysis*, Academic Press (1984), Chapter I, for Haar
  measure in exponential coordinates.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Pointwise Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

section Density

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

variable (I G) in
/-- The **exponential density** `j x = |det ((1 - exp (-ad x)) / ad x)|` of a Lie group `G`
modelled on `E`, with `ad` the adjoint action of the tangent Lie algebra `GroupLieAlgebra I G`
written as an operator on the model space and the quotient read as the entire series
`oneSubExpNegDivSelf`. It is the density of Haar measure in exponential coordinates
(`TauCeti.exists_isHaarMeasure_map_withDensity_exponentialDensity`). -/
def exponentialDensity (x : E) : ℝ :=
  |(oneSubExpNegDivSelf ℝ ((Module.End.toContinuousLinearMap E)
    ((groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)).conj
      (LieAlgebra.ad ℝ (GroupLieAlgebra I G) x)))).det|

/-- Unfolding the exponential density. -/
theorem exponentialDensity_def (x : E) :
    exponentialDensity I G x =
      |(oneSubExpNegDivSelf ℝ ((Module.End.toContinuousLinearMap E)
        ((groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)).conj
          (LieAlgebra.ad ℝ (GroupLieAlgebra I G) x)))).det| :=
  (rfl)

variable (I G) in
/-- The adjoint action `x ↦ ad x` of the tangent Lie algebra, as a continuous linear map into the
operators on the model space. The tangent Lie algebra `GroupLieAlgebra I G` is definitionally the
model space `E`, and `groupLieAlgebraEquivModelVectorSpace` is the identity of `E`, so `ad x` acts
on `E` itself; the proofs below use this identification through `adModelSpace_apply`. -/
private def adModelSpace : E →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    ((Module.End.toContinuousLinearMap E).toLinearMap ∘ₗ
      (groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)).conj.toLinearMap ∘ₗ
      (LieAlgebra.ad ℝ (GroupLieAlgebra I G) : GroupLieAlgebra I G →ₗ[ℝ] _))

/-- Evaluating `adModelSpace`: the operator `ad x` read on the model space. -/
private theorem adModelSpace_apply (x : E) :
    adModelSpace I G x = (Module.End.toContinuousLinearMap E)
      ((groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)).conj
        (LieAlgebra.ad ℝ (GroupLieAlgebra I G) x)) :=
  (rfl)

/-- The exponential density in terms of `adModelSpace`. -/
private theorem exponentialDensity_eq_adModelSpace (x : E) :
    exponentialDensity I G x = |(oneSubExpNegDivSelf ℝ (adModelSpace I G x)).det| := by
  rw [exponentialDensity_def, adModelSpace_apply]

/-- The exponential density is `1` at the origin. -/
@[simp]
theorem exponentialDensity_zero : exponentialDensity I G (0 : E) = 1 := by
  rw [exponentialDensity_eq_adModelSpace, map_zero, oneSubExpNegDivSelf_zero,
    ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_one, map_one, abs_one]

/-- The exponential density is nonnegative. -/
theorem exponentialDensity_nonneg (x : E) : 0 ≤ exponentialDensity I G x :=
  abs_nonneg _

/-- The determinant inside the exponential density is a smooth function on the model space. -/
private theorem contDiff_det_oneSubExpNegDivSelf_adModelSpace {n : ℕ∞ω} :
    ContDiff ℝ n fun x : E ↦ (oneSubExpNegDivSelf ℝ (adModelSpace I G x)).det :=
  ContinuousLinearMap.contDiff_det.comp
    (contDiff_oneSubExpNegDivSelf.comp (adModelSpace I G).contDiff)

/-- The exponential density is continuous. -/
@[fun_prop]
theorem continuous_exponentialDensity : Continuous (exponentialDensity I G) := by
  simp_rw [funext (exponentialDensity_eq_adModelSpace (I := I) (G := G))]
  exact (contDiff_det_oneSubExpNegDivSelf_adModelSpace (n := 0)).continuous.abs

/-- The exponential density is smooth at every point where it does not vanish. -/
theorem contDiffAt_exponentialDensity {n : ℕ∞} {x : E} (hx : exponentialDensity I G x ≠ 0) :
    ContDiffAt ℝ n (exponentialDensity I G) x := by
  simp_rw [funext (exponentialDensity_eq_adModelSpace (I := I) (G := G))] at hx ⊢
  exact (contDiffAt_abs (abs_ne_zero.1 hx)).comp x
    contDiff_det_oneSubExpNegDivSelf_adModelSpace.contDiffAt

/-- The exponential density is smooth at the origin. -/
theorem contDiffAt_exponentialDensity_zero {n : ℕ∞} :
    ContDiffAt ℝ n (exponentialDensity I G) (0 : E) :=
  contDiffAt_exponentialDensity (by simp)

/-- The exponential density is positive near the origin. -/
theorem eventually_pos_exponentialDensity :
    ∀ᶠ x in 𝓝 (0 : E), 0 < exponentialDensity I G x :=
  continuousAt_const.eventually_lt continuous_exponentialDensity.continuousAt (by simp)

/-- **Reflection formula** for the exponential density: `j (-x) = |det Ad (exp x)| * j x`. -/
theorem exponentialDensity_neg [T2Space G] [BoundarylessManifold I G] (x : E) :
    exponentialDensity I G (-x) =
      |LinearMap.det
        (Lie.tangentAd (I := I) (mulInvariantExp (I := I) (G := G) x)).toLinearEquiv.toLinearMap| *
        exponentialDensity I G x := by
  -- `Ad (exp x) = exp (ad x)`, read on the model space through `adModelSpace_apply`.
  have hdet : LinearMap.det
      (Lie.tangentAd (I := I) (mulInvariantExp (I := I) (G := G) x)).toLinearEquiv.toLinearMap =
      (NormedSpace.exp (adModelSpace I G x)).det := by
    congr 1
    exact LinearMap.ext fun y ↦ Lie.tangentAd_mulInvariantExp_apply (I := I) (G := G) x y
  rw [exponentialDensity_eq_adModelSpace, exponentialDensity_eq_adModelSpace, map_neg,
    ← exp_mul_oneSubExpNegDivSelf, hdet, ContinuousLinearMap.det, ContinuousLinearMap.det,
    ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_mul, map_mul, abs_mul]

end Density

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G] [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι]

/-- For a Riemannian metric on `G` and a basis `b` of `E` whose left-invariant vector fields are
orthonormal at every point, the Riemannian Jacobian of the exponential in the basis `b` is the
exponential density. -/
theorem riemannianJacobian_mulInvariantExp [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (hb : ∀ g : G, Orthonormal ℝ fun i ↦ mulInvariantVectorField (I := I) (b i) g) (x : E) :
    riemannianJacobian (I := I) b (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) x =
      exponentialDensity I G x := by
  let T : E →L[ℝ] E := oneSubExpNegDivSelf ℝ (adModelSpace I G x)
  let M := LinearMap.toMatrix b b T.toLinearMap
  let X : E ≃L[ℝ] TangentSpace I (mulInvariantExp (I := I) (G := G) x) :=
    mulInvariantVectorFieldEquiv I (mulInvariantExp (I := I) (G := G) x)
  -- The differential sends `b i` to the left-invariant field of `T (b i)`, whose coordinates in
  -- the orthonormal fields of `b` form the `i`-th column of the matrix of `T`.
  have hv (i : ι) :
      mfderiv 𝓘(ℝ, E) I (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) x (b i) =
        ∑ k, M k i •
          mulInvariantVectorField (I := I) (b k) (mulInvariantExp (I := I) (G := G) x) := by
    have hX (v : E) : mulInvariantVectorField (I := I) v (mulInvariantExp (I := I) (G := G) x) =
        X v :=
      (mulInvariantVectorFieldEquiv_apply _ v).symm
    rw [Lie.mfderiv_mulInvariantExp_apply, ← adModelSpace_apply, hX,
      ← b.sum_repr (oneSubExpNegDivSelf ℝ (adModelSpace I G x) (b i))]
    simp only [map_sum, map_smul, hX, M, LinearMap.toMatrix_apply]
    rfl
  have hgram : Matrix.gram ℝ (fun i ↦
      mfderiv 𝓘(ℝ, E) I (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) x (b i)) =
        M.transpose * M := by
    ext i j
    rw [Matrix.gram_apply, hv, hv, (hb _).inner_sum]
    simp [Matrix.mul_apply]
  rw [riemannianJacobian_eq_sqrt_det_gram, hgram, Matrix.det_mul, Matrix.det_transpose, ← sq,
    Real.sqrt_sq_eq_abs, LinearMap.det_toMatrix, exponentialDensity_eq_adModelSpace]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G] [LindelofSpace G]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]

/-- For a Riemannian metric on `G` and a basis `b` of `E` whose left-invariant vector fields are
orthonormal at every point, the exponential carries the measure `j x dx` on a measurable set `s` on
which it is injective, with `dx` the Haar measure of `b`, to the Riemannian volume restricted to
`exp '' s`. -/
theorem map_withDensity_exponentialDensity_eq_riemannianVolume_restrict_image
    (b : Module.Basis ι ℝ E)
    (hb : ∀ g : G, Orthonormal ℝ fun i ↦ mulInvariantVectorField (I := I) (b i) g)
    {s : Set E} (hs : MeasurableSet s)
    (hinj : InjOn (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) s) :
    Measure.map (fun y : E ↦ mulInvariantExp (I := I) (G := G) y)
        ((b.addHaar.restrict s).withDensity fun x ↦ ENNReal.ofReal (exponentialDensity I G x)) =
      (riemannianVolume I G).restrict
        ((fun y : E ↦ mulInvariantExp (I := I) (G := G) y) '' s) := by
  classical
  simp_rw [← riemannianJacobian_mulInvariantExp b hb]
  exact b.map_withDensity_riemannianJacobian_of_injOn rfl hs hinj
    fun x _ ↦ (contMDiff_mulInvariantExp (I := I) (G := G)).mdifferentiableAt (by simp)

end Volume

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G] [MeasurableSpace G] [BorelSpace G]

/-- **Haar measure in exponential coordinates**, `dg (exp x) = j x dx`: for an additive Haar
measure `dx` on `E`, some left Haar measure `μ` on `G` is such that, on every measurable set `s` on
which the exponential is injective, the exponential carries the measure `j x dx` on `s` to `μ`
restricted to `exp '' s`. -/
theorem exists_isHaarMeasure_map_withDensity_exponentialDensity [LindelofSpace G]
    (lam : Measure E) [lam.IsAddHaarMeasure] :
    ∃ μ : Measure G, μ.IsHaarMeasure ∧ ∀ s : Set E, MeasurableSet s →
      InjOn (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) s →
      Measure.map (fun y : E ↦ mulInvariantExp (I := I) (G := G) y)
          ((lam.restrict s).withDensity fun x ↦ ENNReal.ofReal (exponentialDensity I G x)) =
        μ.restrict ((fun y : E ↦ mulInvariantExp (I := I) (G := G) y) '' s) := by
  -- A basis `b` of `E` and the inner product `B` pulled back from Euclidean space, in which `b` is
  -- orthonormal.
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
    (EuclideanSpace.basisFun _ ℝ).toBasis.map L.symm.toLinearEquiv
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).bilinearComp L.toContinuousLinearMap
    L.toContinuousLinearMap
  have hB (v w : E) : B v w = inner ℝ (L v) (L w) := rfl
  have hsymm (v w : E) : B v w = B w v := by rw [hB, hB, real_inner_comm]
  have hpos (v : E) (hv : v ≠ 0) : 0 < B v v := by
    rw [hB]
    exact real_inner_self_pos.2 (L.map_ne_zero_iff.2 hv)
  -- Take the Riemannian volume of the left-invariant metric extending `B`.
  let metric := leftInvariantMetric (I := I) (G := G) (m := ∞) (n := ∞) (by simp) B hsymm hpos
  let : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle metric
  let : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hbB (i j : Fin (Module.finrank ℝ E)) : B (b i) (b j) =
      inner ℝ (EuclideanSpace.basisFun _ ℝ i) (EuclideanSpace.basisFun _ ℝ j) := by
    simp only [hB, b, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
      ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.apply_symm_apply]
  have hb (g : G) : Orthonormal ℝ fun i ↦ mulInvariantVectorField (I := I) (b i) g := by
    refine orthonormal_iff_ite.2 fun i j ↦ ?_
    rw [← orthonormal_iff_ite.1 (EuclideanSpace.basisFun _ ℝ).orthonormal i j, ← hbB]
    exact leftInvariantMetric_inner_mulInvariantVectorField (I := I) (G := G) (m := ∞) (n := ∞)
      (by simp) B hsymm hpos g (b i) (b j)
  have : (riemannianVolume I G).IsHaarMeasure :=
    isHaarMeasure_riemannianVolume_of_inner_mfderiv_mul_left
      (leftInvariantMetric_inner_mfderiv_mul_left (I := I) (G := G) (m := ∞) (n := ∞) (by simp)
        B hsymm hpos)
  -- `lam` is a positive multiple of the Haar measure of `b`.
  obtain ⟨c, hc, hlam⟩ : ∃ c : NNReal, 0 < c ∧ lam = c • b.addHaar :=
    ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure lam b.addHaar,
      Measure.isAddLeftInvariant_eq_smul lam b.addHaar⟩
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine ⟨c • riemannianVolume I G, Measure.IsHaarMeasure.nnreal_smul _ hc.ne',
    fun s hs hinj ↦ ?_⟩
  rw [hlam, Measure.restrict_smul,
    ← Measure.coe_nnreal_smul, withDensity_smul_measure, Measure.map_smul,
    map_withDensity_exponentialDensity_eq_riemannianVolume_restrict_image b hb hs hinj,
    Measure.coe_nnreal_smul, Measure.restrict_smul]
  exact (contMDiff_mulInvariantExp (I := I) (G := G)).continuous.measurable.aemeasurable

variable [SecondCountableTopology G]

/-- Every left Haar measure `μ` on `G` is, in exponential coordinates, a positive multiple of
`j x dx` for an additive Haar measure `dx` on `E`: for some `c > 0`, on every measurable set `s` on
which the exponential is injective, the exponential carries `j x dx` on `s` to `c • μ` restricted
to `exp '' s`. -/
theorem exists_pos_map_withDensity_exponentialDensity (lam : Measure E) [lam.IsAddHaarMeasure]
    (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ c : NNReal, 0 < c ∧ ∀ s : Set E, MeasurableSet s →
      InjOn (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) s →
      Measure.map (fun y : E ↦ mulInvariantExp (I := I) (G := G) y)
          ((lam.restrict s).withDensity fun x ↦ ENNReal.ofReal (exponentialDensity I G x)) =
        (c • μ).restrict ((fun y : E ↦ mulInvariantExp (I := I) (G := G) y) '' s) := by
  obtain ⟨μ₀, hμ₀, h⟩ :=
    exists_isHaarMeasure_map_withDensity_exponentialDensity (I := I) (G := G) lam
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  refine ⟨Measure.haarScalarFactor μ₀ μ, Measure.haarScalarFactor_pos_of_isHaarMeasure μ₀ μ,
    fun s hs hinj ↦ ?_⟩
  rw [h s hs hinj, ← Measure.isMulLeftInvariant_eq_smul μ₀ μ]

end Haar

section Unimodular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- On a unimodular group, if a linear automorphism `A` of the model space is conjugation by `g` in
exponential coordinates, then `|det A| * j (A y)` and `j y` have the same integral over every
measurable set `t` such that the exponential is injective on `t` and on `A '' t`, since conjugation
preserves Haar measure. -/
private theorem setLIntegral_abs_det_mul_exponentialDensity_comp_eq [MeasurableSpace E]
    [BorelSpace E] (lam : Measure E) [lam.IsAddHaarMeasure] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] {g : G} {A : E ≃L[ℝ] E}
    (hA : ∀ y, mulInvariantExp (I := I) (G := G) (A y) = g * mulInvariantExp (I := I) y * g⁻¹)
    {t : Set E} (ht : MeasurableSet t)
    (hinj : InjOn (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) t)
    (hinjA : InjOn (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) (A '' t)) :
    ∫⁻ y in t, ENNReal.ofReal |(A : E →L[ℝ] E).det| *
        ENNReal.ofReal (exponentialDensity I G (A y)) ∂lam =
      ∫⁻ y in t, ENNReal.ofReal (exponentialDensity I G y) ∂lam := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨c, -, hc⟩ := exists_pos_map_withDensity_exponentialDensity (I := I) lam μ
  have hexp : Continuous (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) :=
    (contMDiff_mulInvariantExp (I := I) (G := G)).continuous
  -- The mass of `exp '' s` is the integral of `j` over `s`.
  have hmass {s : Set E} (hs : MeasurableSet s)
      (hinj : InjOn (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) s) :
      ∫⁻ y in s, ENNReal.ofReal (exponentialDensity I G y) ∂lam =
        (c • μ) ((fun y : E ↦ mulInvariantExp (I := I) (G := G) y) '' s) := by
    simpa [Measure.map_apply hexp.measurable MeasurableSet.univ,
      withDensity_apply _ MeasurableSet.univ] using congrArg (· univ) (hc s hs hinj)
  -- Conjugation by `g` preserves `μ`, and it is `A` in exponential coordinates.
  have hμ (S : Set G) : μ ((fun h ↦ g * h * g⁻¹) '' S) = μ S := by
    rw [Set.image_eq_preimage_of_inverse (f := fun h ↦ g * h * g⁻¹) (g := fun h ↦ g⁻¹ * h * g)
      (fun h ↦ by group) (fun h ↦ by group)]
    exact (measure_preimage_mul μ g⁻¹ ((· * g) ⁻¹' S)).trans (measure_preimage_mul_right μ g S)
  have hconj : (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) '' (A '' t) =
      (fun h ↦ g * h * g⁻¹) '' ((fun y : E ↦ mulInvariantExp (I := I) (G := G) y) '' t) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun y _ ↦ hA y
  rw [← lintegral_image_eq_lintegral_abs_det_fderiv_mul lam ht
      (fun y _ ↦ A.hasFDerivAt.hasFDerivWithinAt) A.injective.injOn
      fun y ↦ ENNReal.ofReal (exponentialDensity I G y),
    hmass (s := A '' t) (A.toHomeomorph.measurableEmbedding.measurableSet_image.2 ht) hinjA,
    hmass ht hinj, hconj, smul_apply, smul_apply, hμ]

/-- On a unimodular group, that is, one with a right-invariant left Haar measure, the adjoint
action of every element has determinant of absolute value `1`. -/
theorem abs_det_tangentAd_of_isMulRightInvariant (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] (g : G) :
    |LinearMap.det (Lie.tangentAd (I := I) g).toLinearEquiv.toLinearMap| = 1 := by
  borelize E
  let lam : Measure E := Measure.addHaar
  -- `Ad g` as a continuous linear automorphism of the model space.
  let A : E ≃L[ℝ] E := Lie.adjointContinuousLinearEquiv (I := I) g
  have hA : LinearMap.det (Lie.tangentAd (I := I) g).toLinearEquiv.toLinearMap =
      (A : E →L[ℝ] E).det := by
    congr 1
    exact LinearMap.ext fun y ↦ (Lie.tangentAd_apply g y).trans
      (by rw [Lie.adjointContinuousLinearMap_eq_coe]; rfl)
  rw [hA]
  -- An open neighbourhood `V` of `0` on which `exp` and `exp ∘ A` are injective.
  obtain ⟨U, hU, hinj⟩ := exists_injOn_mulInvariantExp_modelSpace (I := I) (G := G)
  let V := interior U ∩ A ⁻¹' interior U
  have hV : IsOpen V := isOpen_interior.inter (isOpen_interior.preimage A.continuous)
  have hU0 : (0 : E) ∈ interior U := mem_interior_iff_mem_nhds.2 hU
  have hV0 : (0 : E) ∈ V := ⟨hU0, show A 0 ∈ interior U by rw [map_zero]; exact hU0⟩
  -- So the continuous densities `|det A| * j ∘ A` and `j` agree on `V`, in particular at `0`.
  have hcont : Continuous fun y ↦ ENNReal.ofReal (exponentialDensity I G y) :=
    ENNReal.continuous_ofReal.comp continuous_exponentialDensity
  have hcontA : Continuous fun y ↦ ENNReal.ofReal |(A : E →L[ℝ] E).det| *
      ENNReal.ofReal (exponentialDensity I G (A y)) :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (hcont.comp A.continuous)
  have hae : (fun y ↦ ENNReal.ofReal |(A : E →L[ℝ] E).det| *
      ENNReal.ofReal (exponentialDensity I G (A y))) =ᵐ[lam.restrict V]
      fun y ↦ ENNReal.ofReal (exponentialDensity I G y) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hcontA.measurable hcont.measurable
      fun s hs _ ↦ ?_
    rw [Measure.restrict_restrict hs]
    refine setLIntegral_abs_det_mul_exponentialDensity_comp_eq lam μ
      (fun y ↦ (Lie.conj_mulInvariantExp_eq_adjointContinuousLinearEquiv (I := I) g y).symm)
      (hs.inter hV.measurableSet) (hinj.mono fun y hy ↦ interior_subset hy.2.1)
      (hinj.mono ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact interior_subset hy.2.2
  have h0 := Measure.eqOn_open_of_ae_eq hae hV hcontA.continuousOn hcont.continuousOn hV0
  simp only [map_zero, exponentialDensity_zero, ENNReal.ofReal_one, mul_one] at h0
  exact ENNReal.ofReal_eq_one.1 h0

/-- On a unimodular group, that is, one with a right-invariant left Haar measure, the exponential
density is even: `j (-x) = j x`. -/
theorem exponentialDensity_neg_of_isMulRightInvariant (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] (x : E) :
    exponentialDensity I G (-x) = exponentialDensity I G x := by
  rw [exponentialDensity_neg, abs_det_tangentAd_of_isMulRightInvariant μ, one_mul]

end Unimodular

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G] [MeasurableSpace G] [BorelSpace G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Change of variables in exponential coordinates.** If the exponential carries `j x dx` on a
measurable set `s`, on which it is injective, to `ν` restricted to `exp '' s` (as for a suitably
normalized Haar measure, by `TauCeti.exists_pos_map_withDensity_exponentialDensity`), then
`∫ g in exp '' s, f g ∂ν = ∫ x in s, j x • f (exp x) ∂dx` for every `f`. -/
theorem setIntegral_image_mulInvariantExp {lam : Measure E} {ν : Measure G} {s : Set E}
    (hs : MeasurableSet s) (hinj : InjOn (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) s)
    (hν : Measure.map (fun y : E ↦ mulInvariantExp (I := I) (G := G) y)
        ((lam.restrict s).withDensity fun x ↦ ENNReal.ofReal (exponentialDensity I G x)) =
      ν.restrict ((fun y : E ↦ mulInvariantExp (I := I) (G := G) y) '' s)) (f : G → F) :
    ∫ g in (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) '' s, f g ∂ν =
      ∫ x in s, exponentialDensity I G x • f (mulInvariantExp (I := I) (G := G) x) ∂lam := by
  have : T2Space H := I.isClosedEmbedding.isEmbedding.t2Space
  have he := ((contMDiff_mulInvariantExp (I := I) (G := G)).continuous.continuousOn
    (s := s)).measurableEmbedding_chartedSpace E H hs hinj
  have hρ : AEMeasurable (fun x ↦ ENNReal.ofReal (exponentialDensity I G x)) (lam.restrict s) :=
    continuous_exponentialDensity.measurable.ennreal_ofReal.aemeasurable
  simpa only [ENNReal.toReal_ofReal (exponentialDensity_nonneg _)] using
    setIntegral_image_eq_of_map_withDensity hs he hρ (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
      hν f

end Integral

end TauCeti
