/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Yamabe.Bubble.Basic
public import TauCeti.Analysis.PDE.Yamabe.ConformalLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Volume
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.AlgebraicTopology.Sphere.Zero
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The Yamabe bubbles as stereographic pullbacks of the round sphere

Let `n ≠ 2` and let `U_{t,b}` be the Yamabe bubble of scale `t > 0` centred at `b` on `ℝⁿ`
(`TauCeti.Yamabe.bubble`). This file proves that its Yamabe conformal factor
`U_{t,b} ^ (4 / (n - 2))` is the round metric of the unit sphere `Sⁿ` read in rescaled
stereographic coordinates: if `σ = stereographic' n v` is Mathlib's stereographic chart from a
unit vector `v` and `Φ(x) = σ⁻¹((2 / t) (x - b))`, then for all tangent vectors `a`, `c` at `x`,

`⟪dΦ_x a, dΦ_x c⟫_{Sⁿ} = U_{t,b}(x) ^ (4 / (n - 2)) ⟪a, c⟫`.

In other words, `Φ` is an isometry from `(ℝⁿ, U_{t,b} ^ (4 / (n - 2)) δ)` onto the round sphere
minus the point `v`. Consequently, its Riemannian Jacobian at `x` is the critical power
`U_{t,b}(x) ^ pₙ`, where `pₙ = 2 n / (n - 2)` (`TauCeti.Yamabe.criticalExponent`), and `Φ` pushes
Lebesgue measure weighted by `U_{t,b} ^ pₙ` forward to the Riemannian volume of `Sⁿ \ {v}` — hence
to the full Riemannian volume of `Sⁿ` whenever `n > 0`. In particular, for `n > 0` (`n ≠ 2`),
`u ↦ U_{t,b} · (u ∘ Φ)` preserves critical `|·|^{pₙ}` power integrals between `Sⁿ` and `ℝⁿ`
(giving an `L^{pₙ}` isometry when `n > 2`; at `n = 1`, `p₁ = -2` uses Lean's totalized real
power with `0 ^ (-2 : ℝ) = 0` rather than the ordinary reciprocal-square integrand at zeros). The
scale `2 / t` reflects Mathlib's normalization of `σ`, whose inverse chart alone pulls the round
metric back to `U_{2,0} ^ (4 / (n - 2)) δ`.

This is how integrals over the round sphere, such as the Yamabe quotient of a conformal factor
on `Sⁿ`, become integrals over `ℝⁿ` weighted by bubbles.

## Main results

* `TauCeti.Yamabe.bubbleMetric`, `TauCeti.Yamabe.bubbleMetric_def`,
  `TauCeti.Yamabe.bubbleMetric_inner`, and `TauCeti.Yamabe.conformalLaplacian_bubbleMetric`:
  the bubble conformal metric on `ℝⁿ` and its conformal Laplacian rescaling formula.
* `TauCeti.Yamabe.inner_mfderiv_stereographic'_symm_smul_sub` and
  `TauCeti.Yamabe.isLocalRiemannianIsometry_stereographic'_symm_smul_sub`: the pullback of the
  round metric along `x ↦ σ⁻¹((2 / t) (x - b))` as `U_{t,b} ^ (4 / (n - 2)) δ`, and the local
  Riemannian isometry from `WithMetric (bubbleMetric ht b)` to `Sⁿ`.
* `TauCeti.Yamabe.riemannianJacobian_stereographic'_symm_smul_sub`: the Riemannian Jacobian of
  `x ↦ σ⁻¹((2 / t) (x - b))` is `U_{t,b} ^ pₙ`.
* `TauCeti.Yamabe.map_stereographic'_symm_smul_sub_withDensity_eq_restrict_riemannianVolume` and
  `TauCeti.Yamabe.map_stereographic'_symm_smul_sub_withDensity_eq_riemannianVolume`: rescaled
  stereographic pushforward of `U_{t,b} ^ pₙ dx` onto `Sⁿ \ {v}`, and onto `Sⁿ` for `n > 0`.
* `TauCeti.Yamabe.lintegral_riemannianVolume_sphere_eq_lintegral_bubble_rpow_mul` and
  `TauCeti.Yamabe.integral_riemannianVolume_sphere_eq_integral_bubble_rpow_smul`: for `n ≠ 0` and
  `n ≠ 2`, the stereographic change of variables on the round sphere, for nonnegative and for
  vector-valued functions against `U_{t,b} ^ pₙ dx`.
* `TauCeti.Yamabe.integrable_riemannianVolume_sphere_iff_integrable_bubble_rpow_smul`:
  integrability of `f` on `Sⁿ` is equivalent to integrability of the plain pullback `f ∘ Φ` against
  `U_{t,b} ^ pₙ dx` on `ℝⁿ`.
* `TauCeti.Yamabe.integral_abs_rpow_criticalExponent_sphere_eq_integral_abs_bubble_mul_rpow`:
  for `n > 0` (`n ≠ 2`), the critical power-integral identity equating `∫_{Sⁿ} |u| ^ pₙ dV` with
  `∫_{ℝⁿ} |U_{t,b} · (u ∘ Φ)| ^ pₙ dx` against unweighted Lebesgue measure `dx` (expressing an
  `L^{pₙ}` isometry when `n > 2`; at `n = 1`, `p₁ = -2` uses Lean's totalized real power with
  `0 ^ (-2 : ℝ) = 0` rather than the ordinary reciprocal-square integrand at zeros).

## References

* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), 37–91,
  Section 3.
* T. Aubin, *Problèmes isopérimétriques et espaces de Sobolev*, J. Differential Geom. 11 (1976).
-/

public section

open Bundle InnerProductSpace MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace TauCeti.Yamabe

section BubbleMetric

/-- The bubble conformal metric `U_{t,b} ^ (4 / (n - 2)) δ` on `ℝⁿ`, obtained by rescaling the
Euclidean metric by the Yamabe conformal factor of `TauCeti.Yamabe.bubble`. -/
def bubbleMetric {n : ℕ} {t : ℝ} (ht : 0 < t) (b : EuclideanSpace ℝ (Fin n)) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x) :=
  ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top).rescale
    (fun y ↦ bubble t b y ^ (4 / ((finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) - 2)))
    ((contDiff_bubble t b (m := ∞)).contMDiff.rpow_const_of_ne
      (fun y ↦ (bubble_pos ht b y).ne') _)
    fun y ↦ Real.rpow_pos_of_pos (bubble_pos ht b y) _

/-- Unfolding lemma for `TauCeti.Yamabe.bubbleMetric`. -/
theorem bubbleMetric_def {n : ℕ} {t : ℝ} (ht : 0 < t) (b : EuclideanSpace ℝ (Fin n)) :
    bubbleMetric ht b =
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top).rescale
        (fun y ↦ bubble t b y ^ (4 / ((finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) - 2)))
        ((contDiff_bubble t b (m := ∞)).contMDiff.rpow_const_of_ne
          (fun y ↦ (bubble_pos ht b y).ne') _)
        fun y ↦ Real.rpow_pos_of_pos (bubble_pos ht b y) _ :=
  (rfl)

/-- The bubble conformal metric on `ℝⁿ` is `U_{t,b} ^ (4 / (n - 2))` times the Euclidean inner
product. -/
@[simp]
theorem bubbleMetric_inner {n : ℕ} {t : ℝ} (ht : 0 < t) (b y : EuclideanSpace ℝ (Fin n))
    (v w : TangentSpace (𝓡 n) y) :
    (bubbleMetric ht b).inner y v w =
      bubble t b y ^ (4 / ((n : ℝ) - 2)) * inner ℝ v w := by
  rw [bubbleMetric_def, ContMDiffRiemannianMetric.rescale_inner,
    ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_inner,
    finrank_euclideanSpace_fin, TauCeti.Manifold.inner_tangentSpace_vectorSpace]

/-- For dimension `n ≠ 2` and positive scale `t > 0`, the conformal Laplacian of `bubbleMetric ht b`
at a point `x` where `w` is `C²` is `U_{t,b}(x) ^ (-(n + 2) / (n - 2))` times the Euclidean
conformal Laplacian of `U_{t,b} * w`. -/
theorem conformalLaplacian_bubbleMetric {n : ℕ} (hn : n ≠ 2) {t : ℝ} (ht : 0 < t)
    (b : EuclideanSpace ℝ (Fin n)) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hw : ContMDiffAt (𝓡 n) 𝓘(ℝ) 2 w x) :
    (letI : RiemannianBundle (fun y : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) y) :=
       ⟨(bubbleMetric ht b).toRiemannianMetric⟩;
     conformalLaplacian (𝓡 n) w x) =
      bubble t b x ^ (-((n : ℝ) + 2) / ((n : ℝ) - 2)) *
        (letI : RiemannianBundle (fun y : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) y) :=
           ⟨((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE
             (m := ∞) le_top).toRiemannianMetric⟩;
         conformalLaplacian (𝓡 n) (bubble t b * w) x) := by
  rw [bubbleMetric_def]
  simpa only [finrank_euclideanSpace_fin] using
    conformalLaplacian_rescale _ (by simpa using hn) (bubble_pos ht b) hw

end BubbleMetric

section Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- The derivative of the rescaled inverse stereographic chart `x ↦ σ⁻¹((2 / t) (x - b))`. -/
private theorem hasMFDerivAt_stereographic'_symm_smul_sub (v : sphere (0 : E) 1) (t : ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    HasMFDerivAt (𝓡 n) (𝓡 n) ((stereographic' n v).symm ∘ fun y ↦ (2 / t) • (y - b)) x
      ((mfderiv (𝓡 n) (𝓡 n) (stereographic' n v).symm ((2 / t) • (x - b))).comp
        ((2 / t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) := by
  have hA : HasMFDerivAt (𝓡 n) (𝓡 n) (fun y ↦ (2 / t) • (y - b)) x
      ((2 / t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) :=
    (((hasFDerivAt_id x).sub_const b).const_smul (2 / t)).hasMFDerivAt
  have hsymm : MDifferentiableAt (𝓡 n) (𝓡 n) (stereographic' n v).symm ((2 / t) • (x - b)) :=
    mdifferentiableAt_atlas_symm (e := stereographic' n v) (Exists.intro v rfl) (by simp)
  exact hsymm.hasMFDerivAt.comp x hA

/-- **The bubbles are stereographic pullbacks of the round metric.** In dimension `n ≠ 2`, let
`σ = stereographic' n v` be a stereographic chart of the unit sphere `Sⁿ`. The round metric pulled
back along `x ↦ σ⁻¹((2 / t) (x - b))` is `U_{t,b} ^ (4 / (n - 2))` times the Euclidean metric of
`ℝⁿ`, where `U_{t,b}` is the bubble of scale `t > 0` centred at `b`. -/
theorem inner_mfderiv_stereographic'_symm_smul_sub (hn : n ≠ 2) (v : sphere (0 : E) 1) {t : ℝ}
    (ht : 0 < t) (b x a c : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (mfderiv (𝓡 n) (𝓡 n) ((stereographic' n v).symm ∘ fun y ↦ (2 / t) • (y - b)) x a)
        (mfderiv (𝓡 n) (𝓡 n) ((stereographic' n v).symm ∘ fun y ↦ (2 / t) • (y - b)) x c) =
      bubble t b x ^ (4 / ((n : ℝ) - 2)) * inner ℝ a c := by
  -- The tangent spaces at `x` and at `(2 / t) • (x - b)` are both the model space.
  have hd (d : TangentSpace (𝓡 n) ((2 / t) • (x - b))) :
      mfderiv (𝓡 n) (𝓡 n) ((stereographic' n v).symm ∘ fun y ↦ (2 / t) • (y - b)) x d =
        (2 / t) • mfderiv (𝓡 n) (𝓡 n) (stereographic' n v).symm ((2 / t) • (x - b)) d := by
    rw [(hasMFDerivAt_stereographic'_symm_smul_sub v t b x).mfderiv]
    exact (mfderiv (𝓡 n) (𝓡 n) (stereographic' n v).symm ((2 / t) • (x - b))).map_smul (2 / t) d
  rw [hd a, hd c, real_inner_smul_left, real_inner_smul_right, inner_mfderiv_stereographic'_symm]
  have hU := bubble_rpow_four_div_finrank_sub_two (E := EuclideanSpace ℝ (Fin n))
    (by simpa using hn) ht b x
  rw [finrank_euclideanSpace_fin] at hU
  rw [hU, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp
  ring

/-- **Rescaled inverse stereographic projection is a local Riemannian isometry.** In dimension
`n ≠ 2`, for `t > 0`, `x ↦ σ⁻¹((2 / t) (x - b))` is a smooth local Riemannian isometry from the
metric-indexed copy of `ℝⁿ` carrying the bubble conformal metric `U_{t,b} ^ (4 / (n - 2)) δ` into
the unit round sphere `Sⁿ`. -/
theorem isLocalRiemannianIsometry_stereographic'_symm_smul_sub (hn : n ≠ 2) (v : sphere (0 : E) 1)
    {t : ℝ} (ht : 0 < t) (b : EuclideanSpace ℝ (Fin n)) :
    IsLocalRiemannianIsometry (𝓡 n) (𝓡 n)
      (((stereographic' n v).symm ∘ fun y ↦ (2 / t) • (y - b)) ∘
        (WithMetric.ofWithMetric : WithMetric (bubbleMetric ht b) → _)) := by
  let Φ : EuclideanSpace ℝ (Fin n) → sphere (0 : E) 1 :=
    (stereographic' n v).symm ∘ fun y ↦ (2 / t) • (y - b)
  have hinner (y : WithMetric (bubbleMetric ht b)) (a c : TangentSpace (𝓡 n) y) :
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) (Φ ∘ WithMetric.ofWithMetric) y a)
          (mfderiv (𝓡 n) (𝓡 n) (Φ ∘ WithMetric.ofWithMetric) y c) =
        inner ℝ a c := by
    rw [WithMetric.mfderiv_comp_ofWithMetric Φ y, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, WithMetric.inner_def, bubbleMetric_inner]
    exact inner_mfderiv_stereographic'_symm_smul_sub hn v ht b y.ofWithMetric _ _
  refine
    { contMDiff := (contMDiff_stereographic'_symm_smul_sub v t b).comp
        WithMetric.contMDiff_ofWithMetric
      isInvertible_mfderiv := fun y ↦ ?_
      inner_mfderiv := hinner }
  set L := mfderiv (𝓡 n) (𝓡 n) (Φ ∘ WithMetric.ofWithMetric) y
  have hdim : finrank ℝ (TangentSpace (𝓡 n) y) =
      finrank ℝ (TangentSpace (𝓡 n) ((Φ ∘ WithMetric.ofWithMetric) y)) :=
    (finrank_tangentSpace (I := 𝓡 n) y).trans (finrank_tangentSpace (I := 𝓡 n) _).symm
  exact (L.isInvertible_iff_injective_of_finrank_eq hdim).2
    (L.toLinearMap.isometryOfInner (hinner y)).injective

/-- **The round volume density in stereographic coordinates.** In dimension `n ≠ 2`, the Riemannian
Jacobian of `x ↦ σ⁻¹((2 / t) (x - b))` into the round sphere, for the standard orthonormal basis of
`ℝⁿ`, is the critical power `U_{t,b}(x) ^ pₙ` of the bubble of scale `t > 0` centred at `b`. -/
theorem riemannianJacobian_stereographic'_symm_smul_sub (hn : n ≠ 2) (v : sphere (0 : E) 1)
    {t : ℝ} (ht : 0 < t) (b x : EuclideanSpace ℝ (Fin n)) :
    riemannianJacobian (I := 𝓡 n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        ((stereographic' n v).symm ∘ fun y ↦ (2 / t) • (y - b)) x =
      bubble t b x ^ criticalExponent n := by
  have hn' : finrank ℝ (EuclideanSpace ℝ (Fin n)) ≠ 2 := by simpa using hn
  have hU4 := bubble_rpow_four_div_finrank_sub_two hn' ht b x
  have hUp := bubble_rpow_criticalExponent hn' ht b x
  rw [finrank_euclideanSpace_fin] at hU4 hUp
  rw [riemannianJacobian_eq_sqrt_pow_of_inner_mfderiv _
      (inner_mfderiv_stereographic'_symm_smul_sub hn v ht b x), hU4, Fintype.card_fin,
    Real.sqrt_sq (by positivity), hUp]

end Metric

section Measure

/-- The affine homeomorphism `x ↦ (2 / t) • (x - b)` on `ℝⁿ`. -/
private def bubbleAffineHomeomorph {n : ℕ} {t : ℝ} (ht : 0 < t)
    (b : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  (Homeomorph.subRight b).trans (Homeomorph.smulOfNeZero (2 / t) (by positivity))

private theorem coe_bubbleAffineHomeomorph {n : ℕ} {t : ℝ} (ht : 0 < t)
    (b : EuclideanSpace ℝ (Fin n)) :
    ⇑(bubbleAffineHomeomorph ht b) = fun x ↦ (2 / t) • (x - b) :=
  rfl

/-- Pushing `U_{t,b} ^ pₙ dx` forward along `x ↦ (2 / t) • (x - b)` gives
`(4 / (‖y‖² + 4)) ^ n dy`. -/
private theorem map_smul_sub_withDensity_bubble_rpow_criticalExponent {n : ℕ} (hn : n ≠ 2)
    {t : ℝ} (ht : 0 < t) (b : EuclideanSpace ℝ (Fin n)) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin n) ↦ (2 / t) • (x - b))
        (volume.withDensity fun x : EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (bubble t b x ^ criticalExponent n)) =
      volume.withDensity fun y : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal ((4 / (‖y‖ ^ 2 + 4)) ^ n) := by
  let c : ℝ := 2 / t
  have hc : c ≠ 0 := by positivity
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  have hAlin : (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      c • LinearMap.id :=
    LinearMap.ext fun x ↦ by simp [A, c]
  have hAsymm : ∀ z : EuclideanSpace ℝ (Fin n), A.symm z = c⁻¹ • z := fun z ↦
    A.symm_apply_eq.mpr <| by simp [A, smul_smul, hc]
  have hAfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ (2 / t) • (x - b)) =
      fun x ↦ (-(c • b)) + A x := by
    funext x
    simp [A, c, sub_eq_neg_add]
  rw [hAfun, Measure.map_affine_withDensity volume A (-(c • b))]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hdet : |(LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))⁻¹| =
      (t / 2) ^ n := by
    rw [hAlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      ← inv_pow, abs_pow, abs_of_pos (by positivity : 0 < c⁻¹)]
    simp [c]
  have hsub : A.symm (y - -(c • b)) - b = (t / 2) • y := by
    rw [sub_neg_eq_add, hAsymm, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul,
      add_sub_cancel_right]
    simp [c]
  have hb : bubble t b (A.symm (y - -(c • b))) ^ criticalExponent n =
      (2 / t) ^ n * (4 / (‖y‖ ^ 2 + 4)) ^ n := by
    have hpow := bubble_rpow_criticalExponent (E := EuclideanSpace ℝ (Fin n))
      (by simpa using hn) ht b (A.symm (y - -(c • b)))
    rw [finrank_euclideanSpace_fin, hsub, norm_smul, Real.norm_of_nonneg (by positivity)] at hpow
    rw [hpow, ← mul_pow]
    refine congrArg (fun z : ℝ ↦ z ^ n) ?_
    field_simp
    ring
  rw [← ENNReal.ofReal_mul (abs_nonneg _), hdet, hb, ← mul_assoc, ← mul_pow]
  have hmul : t / 2 * (2 / t) = 1 := by field_simp
  rw [hmul, one_pow, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]
  [LindelofSpace (sphere (0 : E) 1)]
  [MeasurableSpace (sphere (0 : E) 1)] [BorelSpace (sphere (0 : E) 1)]

/-- **Rescaled stereographic pushforward onto the punctured sphere.** In dimension `n ≠ 2`, for
`t > 0`, `x ↦ σ⁻¹((2 / t) (x - b))` pushes Lebesgue measure weighted by `U_{t,b} ^ pₙ` forward to
the Riemannian volume of `Sⁿ` restricted to `{v}ᶜ`. -/
theorem map_stereographic'_symm_smul_sub_withDensity_eq_restrict_riemannianVolume (hn : n ≠ 2)
    (v : sphere (0 : E) 1) {t : ℝ} (ht : 0 < t) (b : EuclideanSpace ℝ (Fin n)) :
    Measure.map ((stereographic' n v).symm ∘ fun x ↦ (2 / t) • (x - b))
        (volume.withDensity fun x : EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (bubble t b x ^ criticalExponent n)) =
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1)).restrict {v}ᶜ := by
  rw [← Measure.map_map
      ((stereographic' n v).symm.isOpenEmbedding (by simp)).measurableEmbedding.measurable
      (f := fun x : EuclideanSpace ℝ (Fin n) ↦ (2 / t) • (x - b)) (by fun_prop),
    map_smul_sub_withDensity_bubble_rpow_criticalExponent hn ht b,
    map_stereographic'_symm_withDensity_eq_restrict_riemannianVolume v]

/-- **Rescaled stereographic pushforward onto the round sphere.** In positive dimension `n ≠ 2`,
for `t > 0`, `x ↦ σ⁻¹((2 / t) (x - b))` pushes Lebesgue measure weighted by `U_{t,b} ^ pₙ` forward
to the full Riemannian volume of `Sⁿ`. -/
theorem map_stereographic'_symm_smul_sub_withDensity_eq_riemannianVolume (hn₀ : 0 < n)
    (hn : n ≠ 2) (v : sphere (0 : E) 1) {t : ℝ} (ht : 0 < t) (b : EuclideanSpace ℝ (Fin n)) :
    Measure.map ((stereographic' n v).symm ∘ fun x ↦ (2 / t) • (x - b))
        (volume.withDensity fun x : EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (bubble t b x ^ criticalExponent n)) =
      riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  rw [← Measure.map_map
      ((stereographic' n v).symm.isOpenEmbedding (by simp)).measurableEmbedding.measurable
      (f := fun x : EuclideanSpace ℝ (Fin n) ↦ (2 / t) • (x - b)) (by fun_prop),
    map_smul_sub_withDensity_bubble_rpow_criticalExponent hn ht b,
    map_stereographic'_symm_withDensity_eq_riemannianVolume hn₀ v]

private theorem measurableEmbedding_stereographic'_symm_smul_sub {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    [MeasurableSpace (sphere (0 : E) 1)] [BorelSpace (sphere (0 : E) 1)]
    (v : sphere (0 : E) 1) {t : ℝ} (ht : 0 < t) (b : EuclideanSpace ℝ (Fin n)) :
    MeasurableEmbedding ((stereographic' n v).symm ∘ fun x ↦ (2 / t) • (x - b)) := by
  rw [← coe_bubbleAffineHomeomorph ht b]
  exact ((stereographic' n v).symm.isOpenEmbedding (by simp)).measurableEmbedding.comp
    (bubbleAffineHomeomorph ht b).measurableEmbedding

private theorem measurable_ofReal_bubble_rpow_criticalExponent {n : ℕ} {t : ℝ} (ht : 0 < t)
    (b : EuclideanSpace ℝ (Fin n)) :
    Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (bubble t b x ^ criticalExponent n) :=
  (((contDiff_bubble t b (m := 0)).continuous.rpow_const fun x ↦
    Or.inl (bubble_pos ht b x).ne').measurable).ennreal_ofReal

/-- **Stereographic change of variables on the round sphere.** In dimension `n ≠ 0, 2`, integrating
a nonnegative function over the round sphere `Sⁿ` is integrating its pullback along
`x ↦ σ⁻¹((2 / t) (x - b))` over `ℝⁿ` against the density `U_{t,b} ^ pₙ`, where `σ` is a
stereographic chart, `t > 0` and `U_{t,b}` is the bubble of scale `t` centred at `b`. The function
need not be measurable. -/
theorem lintegral_riemannianVolume_sphere_eq_lintegral_bubble_rpow_mul (hn₀ : n ≠ 0)
    (hn : n ≠ 2) (v : sphere (0 : E) 1) {t : ℝ} (ht : 0 < t) (b : EuclideanSpace ℝ (Fin n))
    (φ : sphere (0 : E) 1 → ℝ≥0∞) :
    ∫⁻ y, φ y ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      ∫⁻ x, ENNReal.ofReal (bubble t b x ^ criticalExponent n) *
        φ ((stereographic' n v).symm ((2 / t) • (x - b))) := by
  rw [← map_stereographic'_symm_smul_sub_withDensity_eq_riemannianVolume
      (Nat.pos_of_ne_zero hn₀) hn v ht b,
    (measurableEmbedding_stereographic'_symm_smul_sub v ht b).lintegral_map,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (measurable_ofReal_bubble_rpow_criticalExponent ht b)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rfl

/-- **Stereographic change of variables on the round sphere.** In dimension `n ≠ 0, 2`, the
integral of a function over the round sphere `Sⁿ` is the integral of its pullback along
`x ↦ σ⁻¹((2 / t) (x - b))` over `ℝⁿ` against the density `U_{t,b} ^ pₙ`, where `σ` is a
stereographic chart, `t > 0` and `U_{t,b}` is the bubble of scale `t` centred at `b`. The function
need not be measurable or integrable. -/
theorem integral_riemannianVolume_sphere_eq_integral_bubble_rpow_smul {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (hn₀ : n ≠ 0) (hn : n ≠ 2) (v : sphere (0 : E) 1)
    {t : ℝ} (ht : 0 < t) (b : EuclideanSpace ℝ (Fin n)) (φ : sphere (0 : E) 1 → G) :
    ∫ y, φ y ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      ∫ x, bubble t b x ^ criticalExponent n •
        φ ((stereographic' n v).symm ((2 / t) • (x - b))) := by
  rw [← map_stereographic'_symm_smul_sub_withDensity_eq_riemannianVolume
      (Nat.pos_of_ne_zero hn₀) hn v ht b,
    (measurableEmbedding_stereographic'_symm_smul_sub v ht b).integral_map,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_ofReal_bubble_rpow_criticalExponent ht b)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (bubble_pos ht b _).le _)]

/-- **Integrability on `Sⁿ` via a Yamabe bubble.** In dimension `n ≠ 2` (including `n = 0`), for
`t > 0`, a function `f` on `Sⁿ` is integrable for the Riemannian volume if and only if
`x ↦ (U_{t,b}(x) ^ pₙ) • f (σ⁻¹((2 / t) (x - b)))` is Lebesgue integrable on `ℝⁿ`. -/
theorem integrable_riemannianVolume_sphere_iff_integrable_bubble_rpow_smul (hn : n ≠ 2)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : sphere (0 : E) 1) {t : ℝ}
    (ht : 0 < t) (b : EuclideanSpace ℝ (Fin n)) (f : sphere (0 : E) 1 → F) :
    Integrable f (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ↔
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (bubble t b x ^ criticalExponent n) •
          f ((stereographic' n v).symm ((2 / t) • (x - b)))) := by
  rcases n.eq_zero_or_pos with rfl | hn₀
  · have : Finite (sphere (0 : E) 1) := TauCeti.finite_sphere_of_finrank_eq_one Fact.out (0 : E) 1
    exact ⟨fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite⟩
  · rw [← map_stereographic'_symm_smul_sub_withDensity_eq_riemannianVolume hn₀ hn v ht b,
      (measurableEmbedding_stereographic'_symm_smul_sub v ht b).integrable_map_iff,
      integrable_withDensity_iff_integrable_smul'
        (measurable_ofReal_bubble_rpow_criticalExponent ht b)
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [Function.comp_apply,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (bubble_pos ht b _).le _)]

/-- **Critical power-integral identity for the bubble pullback.** In positive dimension `n ≠ 2`,
for `t > 0` and every `u : Sⁿ → ℝ`, the integral of `|u| ^ pₙ` on the unit round sphere equals the
Euclidean integral of `|U_{t,b} · (u ∘ Φ)| ^ pₙ` against unweighted Lebesgue measure `dx`. When
`n > 2` this expresses an `L^{pₙ}` isometry; at `n = 1`, `p₁ = -2` uses Lean's totalized real power
with `0 ^ (-2 : ℝ) = 0` rather than the ordinary reciprocal-square integrand at zeros of `u`. -/
theorem integral_abs_rpow_criticalExponent_sphere_eq_integral_abs_bubble_mul_rpow (hn₀ : 0 < n)
    (hn : n ≠ 2) (v : sphere (0 : E) 1) {t : ℝ} (ht : 0 < t) (b : EuclideanSpace ℝ (Fin n))
    (u : sphere (0 : E) 1 → ℝ) :
    ∫ p, |u p| ^ criticalExponent n ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      ∫ x : EuclideanSpace ℝ (Fin n),
        |bubble t b x *
          u ((stereographic' n v).symm ((2 / t) • (x - b)))| ^ criticalExponent n := by
  rw [integral_riemannianVolume_sphere_eq_integral_bubble_rpow_smul hn₀.ne' hn v ht b]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, abs_mul, abs_of_pos (bubble_pos ht b x),
    Real.mul_rpow (bubble_pos ht b x).le (abs_nonneg _)]

end Measure

end TauCeti.Yamabe
