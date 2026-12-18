/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Strip
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Distortion
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Distance
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Distance
public import TauCeti.Geometry.RicciFlow.ShrinkingCylinder
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Intrinsic distances in round neck coordinates

On a round cylinder strip, the squared intrinsic distance is the sum of the squared axial
displacement and the squared spherical angle multiplied by the square of the sphere radius.
If a neck chart's pullback metric lies between two nonnegative multiples of this model metric,
the same two multiples bound the squared intrinsic distances in the chart's image.

Adapted from [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
and [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle InnerProductGeometry Manifold Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal TauCeti

noncomputable section

namespace TauCeti

local notation "cylFactor" => fun n : ℕ ↦ fun t : ℝ ↦ 2 * ((n : ℝ) - 1) * (1 - t)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

local notation "S" => sphere (0 : E) 1
local notation "P" => ModelWithCorners.prod (𝓡 n) 𝓘(ℝ)

/-- The round cross section of the shrinking cylinder at time `t < 1`, with the spherical
metric multiplied by `2(n-1)(1-t)`. -/
private def roundCrossSectionMetric {t : ℝ} (hscale : 0 < cylFactor n t) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : S ↦ TangentSpace (𝓡 n) x) :=
  ((sphereRoundMetric (E := E)).ofLE le_top).rescale
    (fun _ ↦ cylFactor n t) contMDiff_const (fun _ ↦ hscale)

/-- Squared distance on the round cross section is squared angle times the metric factor. -/
private theorem riemannianEDist_roundCrossSection_sq (hn : 2 ≤ n) {t : ℝ}
    (hscale : 0 < cylFactor n t)
    (p q : S) :
    let g := roundCrossSectionMetric (E := E) hscale
    letI : RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    riemannianEDist (𝓡 n) p q ^ 2 =
      ENNReal.ofReal (cylFactor n t) * (ENNReal.ofReal (angle (p : E) (q : E))) ^ 2 := by
  let g := roundCrossSectionMetric (E := E) hscale
  let c : ℝ≥0 := ⟨Real.sqrt (cylFactor n t), Real.sqrt_nonneg _⟩
  have hcSq : (c : ℝ) ^ 2 = cylFactor n t := Real.sq_sqrt hscale.le
  have hc : c ≠ 0 := NNReal.coe_ne_zero.mp (Real.sqrt_pos.2 hscale).ne'
  have hgg : ∀ x (v : TangentSpace (𝓡 n) x), g.inner x v v = (c : ℝ) ^ 2 * ‖v‖ ^ 2 := by
    intro x v
    dsimp only [g, roundCrossSectionMetric]
    rw [ContMDiffRiemannianMetric.rescale_inner,
      ContMDiffRiemannianMetric.ofLE_inner, hcSq, ← real_inner_self_eq_norm_sq]
    rfl
  have hd := WithMetric.riemannianEDist_toWithMetric_eq_mul hc hgg p q
  rw [g.riemannianEDist_toWithMetric_eq,
    riemannianEDist_sphere (by omega : n ≠ 0) p q] at hd
  dsimp only
  calc
    _ = ((c : ℝ≥0∞) * ENNReal.ofReal (angle (p : E) (q : E))) ^ 2 :=
      congrArg (· ^ 2) hd
    _ = _ := by
      rw [mul_pow, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, hcSq]

/-- In the round model at `t < 1`, intrinsic squared distance on any open strip is the sum
of the scaled angular term and the squared axial displacement. -/
theorem riemannianEDist_shrinkingCylinder_strip_sq (hn : 2 ≤ n) {t : ℝ} (ht : t < 1)
    {l r : ℝ} (p q : prodIooOpens S l r) :
    letI : RiemannianBundle (fun x : S × ℝ ↦ TangentSpace P x) :=
      ⟨(shrinkingCylinderMetric (E := E) hn t).toRiemannianMetric⟩
    riemannianEDist P p q ^ 2 =
      ENNReal.ofReal (cylFactor n t) * (ENNReal.ofReal (angle (p.val.1 : E) (q.val.1 : E))) ^ 2 +
        ‖p.val.2 - q.val.2‖ₑ ^ 2 := by
  have hscale : 0 < cylFactor n t := by
    have hnNat : 1 < n := by omega
    have hn' : (1 : ℝ) < n := by exact_mod_cast hnNat
    positivity
  have hmodel : shrinkingCylinderMetric (E := E) hn t =
      (roundCrossSectionMetric (E := E) hscale).cylinder := by
    ext p v w
    rw [shrinkingCylinderMetric_inner hn ht, ContMDiffRiemannianMetric.cylinder_inner,
      roundCrossSectionMetric, ContMDiffRiemannianMetric.rescale_inner,
      ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner, inner_tangentSpace_sphere]
  rw [hmodel]
  let g := roundCrossSectionMetric (E := E) hscale
  let : RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let := instIsContMDiffRiemannianBundle g
  let := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡 n) (n := ∞) (F := EuclideanSpace ℝ (Fin n)) (V := fun x : S ↦ TangentSpace (𝓡 n) x)
  have h := Manifold.riemannianEDist_prodIoo_sq (I := 𝓡 n) p q
  rw [riemannianEDist_roundCrossSection_sq hn hscale] at h
  have hb :
      (⟨(g.cylinder).toRiemannianMetric⟩ : RiemannianBundle (fun x : S × ℝ ↦ TangentSpace P x)) =
        Manifold.instRiemannianBundleProd (I := 𝓡 n) (J := 𝓘(ℝ)) := by
    apply RiemannianBundle.ext
    intro x v w
    refine (g.cylinder_inner x v w).trans ?_
    rw [Manifold.riemannianBundleProd_g, RiemannianMetric.prodTangentSpace_inner,
      riemannianBundle_g_inner_vectorSpace, riemannianMetricVectorSpace_inner, Real.inner_apply]
    rfl
  dsimp only
  rw [hb]
  exact h

section Neck

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun z : M ↦ TangentSpace J z)]

/-- Quadratic distortion of a round neck chart bounds the squared intrinsic distance in the
neck by the same factors times the explicit squared model distance. The target distance
uses the open neck carrier, so ambient shortcuts outside the neck do not intervene. -/
theorem riemannianEDist_neck_sq_bounds (hn : 2 ≤ n) {t : ℝ} (ht : t < 1)
    {l r : ℝ} (e : PartialDiffeomorph P J (S × ℝ) M 1)
    (he : e.source = (prodIooOpens S l r : Set (S × ℝ)))
    {a b : ℝ≥0}
    (hl : ∀ z ∈ e.source, ∀ v : TangentSpace P z,
      (a : ℝ) ^ 2 * (shrinkingCylinderMetric (E := E) hn t).inner z v v ≤
        inner ℝ (mfderiv P J e z v) (mfderiv P J e z v))
    (hu : ∀ z ∈ e.source, ∀ v : TangentSpace P z,
      inner ℝ (mfderiv P J e z v) (mfderiv P J e z v) ≤
        (b : ℝ) ^ 2 * (shrinkingCylinderMetric (E := E) hn t).inner z v v)
    (x y : Opens.mk e.source e.open_source) :
    let d := ENNReal.ofReal (cylFactor n t) *
      (ENNReal.ofReal (angle (x.val.1 : E) (y.val.1 : E))) ^ 2 + ‖x.val.2 - y.val.2‖ₑ ^ 2
    let d' := riemannianEDist J (e.toDiffeomorphSourceTarget x) (e.toDiffeomorphSourceTarget y)
    (a : ℝ≥0∞) ^ 2 * d ≤ d' ^ 2 ∧ d' ^ 2 ≤ (b : ℝ≥0∞) ^ 2 * d := by
  let g := shrinkingCylinderMetric (E := E) hn t
  let : RiemannianBundle (fun z : S × ℝ ↦ TangentSpace P z) := ⟨g.toRiemannianMetric⟩
  have hb : b ≠ 0 := by
    intro hb
    let v : TangentSpace P x.val := (0, 1)
    have hzero : ‖mfderiv P J e x.val v‖ ^ 2 ≤ 0 := by
      simpa [hb, real_inner_self_eq_norm_sq] using hu x.val x.property v
    have hmv : mfderiv P J e x.val v = 0 := norm_eq_zero.mp ((sq_nonpos_iff _).mp hzero)
    have hv : v = 0 := (e.isInvertible_mfderiv one_ne_zero x.property).injective
      (hmv.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.snd hv)
  have h := e.riemannianEDist_sourceTarget_bounds hb
    (fun z hz v ↦ by rw [g.inner_riemannianBundle]; exact hl z hz v)
    (fun z hz v ↦ by rw [g.inner_riemannianBundle]; exact hu z hz v) x y
  have hd : riemannianEDist P x y ^ 2 = ENNReal.ofReal (cylFactor n t) *
      (ENNReal.ofReal (angle (x.val.1 : E) (y.val.1 : E))) ^ 2 + ‖x.val.2 - y.val.2‖ₑ ^ 2 := by
    have hstrip (U : Opens (S × ℝ)) (hU : U = prodIooOpens S l r) (p q : U) :
        riemannianEDist P p q ^ 2 = ENNReal.ofReal (cylFactor n t) *
        (ENNReal.ofReal (angle (p.val.1 : E) (q.val.1 : E))) ^ 2 + ‖p.val.2 - q.val.2‖ₑ ^ 2 := by
      subst U
      exact riemannianEDist_shrinkingCylinder_strip_sq hn ht p q
    exact hstrip _ (SetLike.coe_injective he) x y
  constructor
  · simpa only [mul_pow, hd] using pow_le_pow_left h.1 2
  · simpa only [mul_pow, hd] using pow_le_pow_left h.2 2

end Neck

end TauCeti
