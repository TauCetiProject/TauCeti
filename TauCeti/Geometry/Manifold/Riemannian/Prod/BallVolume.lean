/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Volume
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.BallVolume
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Rescale
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Prod.Basic

/-!
# Intrinsic ball volumes for Riemannian products

An intrinsic ball in a Riemannian product is contained in the rectangle of the
factor balls. Its volume is therefore bounded above by the product of their volumes.
The rectangle of two balls with radii summing to the given radius gives a lower bound.
The exact volume is an integral over the factor slices of the squared-distance inequality.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold TauCeti

namespace TauCeti

section Product

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]
  [IsContinuousRiemannianBundle F (TangentSpace J : N → Type _)]

/-- The volume of a product ball is bounded by the product of the factor ball volumes
at the same radius. -/
theorem riemannianVolume_riemannianEDist_lt_prod_le (p : M × N) (r : ℝ≥0∞) :
    riemannianVolume (I.prod J) (M × N) {q | riemannianEDist (I.prod J) q p < r} ≤
      riemannianVolume I M {x | riemannianEDist I x p.1 < r} *
        riemannianVolume J N {y | riemannianEDist J y p.2 < r} := by
  rw [riemannianVolume_prod, ← Measure.prod_prod]
  exact measure_mono fun q hq ↦
    ⟨(Manifold.riemannianEDist_fst_le_prod q p).trans_lt hq,
      (Manifold.riemannianEDist_snd_le_prod q p).trans_lt hq⟩

/-- Factor balls with radii summing to the product radius give a lower bound on the
volume of the product ball. -/
theorem le_riemannianVolume_riemannianEDist_lt_prod (p : M × N) (r s : ℝ≥0∞) :
    riemannianVolume I M {x | riemannianEDist I x p.1 < r} *
        riemannianVolume J N {y | riemannianEDist J y p.2 < s} ≤
      riemannianVolume (I.prod J) (M × N) {q | riemannianEDist (I.prod J) q p < r + s} := by
  rw [riemannianVolume_prod, ← Measure.prod_prod]
  exact measure_mono fun q hq ↦
    (Manifold.riemannianEDist_prod_le_add q p).trans_lt (ENNReal.add_lt_add hq.1 hq.2)

/-- The volume of an intrinsic product ball is the integral of the volumes of its factor slices.
At a fixed first coordinate the second coordinate satisfies the squared-distance inequality. -/
theorem riemannianVolume_riemannianEDist_lt_prod_eq_lintegral
    (p : M × N) (r : ℝ≥0∞) :
    riemannianVolume (I.prod J) (M × N) {q | riemannianEDist (I.prod J) q p < r} =
      ∫⁻ x, riemannianVolume J N
        {y | riemannianEDist I x p.1 ^ 2 + riemannianEDist J y p.2 ^ 2 < r ^ 2}
        ∂riemannianVolume I M := by
  have hball : MeasurableSet {q | riemannianEDist (I.prod J) q p < r} := by
    simpa only [riemannianEDist_comm] using
      (Manifold.isOpen_setOfPred_riemannianEDist_lt (I.prod J) p r).measurableSet
  rw [riemannianVolume_prod, Measure.prod_apply hball]
  refine lintegral_congr fun x ↦ congrArg (riemannianVolume J N) ?_
  ext y
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [← Manifold.riemannianEDist_prod_sq (x, y) p]
  exact (ENNReal.pow_lt_pow_left_iff two_ne_zero).symm

end Product

section Real

open WithMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [T3Space M] [SecondCountableTopology M] {n : ℕ∞ω}

local notation "gℝ" => ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  (IB := 𝓘(ℝ)) (n := n) (F := ℝ) (V := (TangentSpace 𝓘(ℝ) : ℝ → Type _))

local instance : IsContinuousRiemannianBundle ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ)) (n := ∞)

/-- The volume of an intrinsic ball in the product with the standard real line is at most
`2r` times the volume of the factor ball of the same radius `r`. -/
theorem riemannianVolume_eball_real_prodTangentSpace_le
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (a : ℝ) (x : M) (r : ℝ) :
    letI : EMetricSpace (WithMetric ((gℝ).prodTangentSpace g)) :=
      .ofRiemannianMetric (𝓘(ℝ).prod I) _
    letI : EMetricSpace (WithMetric g) := .ofRiemannianMetric I _
    riemannianVolume (𝓘(ℝ).prod I) _
        (Metric.eball (toWithMetric ((gℝ).prodTangentSpace g) (a, x)) (ENNReal.ofReal r)) ≤
      ENNReal.ofReal (2 * r) *
        riemannianVolume I _ (Metric.eball (toWithMetric g x) (ENNReal.ofReal r)) := by
  let _ : EMetricSpace (WithMetric ((gℝ).prodTangentSpace g)) :=
    .ofRiemannianMetric (𝓘(ℝ).prod I) _
  let _ : EMetricSpace (WithMetric g) := .ofRiemannianMetric I _
  let Φ := realProdTangentSpaceIsometry g
  have hΦ := Φ.riemannianVolume_riemannianEDist_lt (toWithMetric _ (a, x)) (ENNReal.ofReal r)
  have hle := riemannianVolume_riemannianEDist_lt_prod_le
    (I := 𝓘(ℝ)) (J := I) (a, toWithMetric g x) (ENNReal.ofReal r)
  rw [riemannianVolume_riemannianEDist_lt_real] at hle
  simp only [Φ, realProdTangentSpaceIsometry_apply] at hΦ
  rw [hΦ] at hle
  simpa only [Metric.eball, IsRiemannianManifold.out (I := 𝓘(ℝ).prod I),
    IsRiemannianManifold.out (I := I)] using hle

end Real

end TauCeti

namespace Bundle.ContMDiffRiemannianMetric

open Bundle MeasureTheory Metric Set TauCeti TauCeti.WithMetric

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [SecondCountableTopology M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N] [SecondCountableTopology N]
  {n : ℕ∞ω}

/-- The product of the volumes of two factor balls is a lower bound for the volume of the
ball of the sum of the radii in the product metric. -/
theorem le_riemannianVolume_riemannianEDist_lt_prodTangentSpace
    (g₁ : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (g₂ : ContMDiffRiemannianMetric J n F (TangentSpace J : N → Type _))
    (p : M × N) (r s : ℝ≥0∞) :
    riemannianVolume I (WithMetric g₁)
        {q | riemannianEDist I q (toWithMetric g₁ p.1) < r} *
      riemannianVolume J (WithMetric g₂)
        {q | riemannianEDist J q (toWithMetric g₂ p.2) < s} ≤
    riemannianVolume (I.prod J) (WithMetric (g₁.prodTangentSpace g₂))
        {q | riemannianEDist (I.prod J) q (toWithMetric (g₁.prodTangentSpace g₂) p) < r + s} := by
  let e := prodTangentSpaceIsometry g₁ g₂
  have he := e.riemannianVolume_riemannianEDist_lt (toWithMetric _ p) (r + s)
  have hcenter : e (toWithMetric (g₁.prodTangentSpace g₂) p) =
      (toWithMetric g₁ p.1, toWithMetric g₂ p.2) :=
    (prodTangentSpaceIsometry_apply g₁ g₂ _).trans <|
      congrArg (fun z : M × N ↦ (toWithMetric g₁ z.1, toWithMetric g₂ z.2))
        (ofWithMetric_toWithMetric (g₁.prodTangentSpace g₂) p)
  rw [hcenter] at he
  rw [← he]
  exact le_riemannianVolume_riemannianEDist_lt_prod (I := I) (J := J)
    (toWithMetric g₁ p.1, toWithMetric g₂ p.2) r s

/-- In a cylinder, the volume of an intrinsic ball of radius `r + s` is bounded below by the
base ball volume of radius `r` times the interval length `2s`. -/
theorem le_riemannianVolume_riemannianEDist_lt_cylinder [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (p : M × ℝ) (r : ℝ≥0∞) (s : ℝ) :
    riemannianVolume I (WithMetric g)
        {q | riemannianEDist I q (toWithMetric g p.1) < r} * ENNReal.ofReal (2 * s) ≤
    riemannianVolume (I.prod 𝓘(ℝ)) (WithMetric g.cylinder)
        {q | riemannianEDist (I.prod 𝓘(ℝ)) q (toWithMetric g.cylinder p) <
          r + ENNReal.ofReal s} := by
  let gℓ := (riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top
  let e : RiemannianIsometry 𝓘(ℝ) 𝓘(ℝ) (WithMetric gℓ) ℝ :=
    riemannianIsometryOfInner gℓ fun x v w ↦ by
      rw [ofLE_inner, riemannianMetricVectorSpace_inner, Manifold.inner_tangentSpace_vectorSpace]
  let : IsContinuousRiemannianBundle ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ)) (n := ∞)
  have h := e.riemannianVolume_riemannianEDist_lt (toWithMetric gℓ p.2) (ENNReal.ofReal s)
  simp only [e, riemannianIsometryOfInner_apply,
    riemannianVolume_riemannianEDist_lt_real] at h
  rw [cylinder_eq_prodTangentSpace, h]
  exact g.le_riemannianVolume_riemannianEDist_lt_prodTangentSpace gℓ p r (ENNReal.ofReal s)

/-- A power-law lower bound for base ball volumes gives a cylinder ball-volume bound
after positive constant rescaling. The bound holds at twice the base radius whenever
that radius is at most the original radius limit multiplied by the square root of the scale. -/
theorem le_riemannianVolume_riemannianEDist_lt_rescale_const_cylinder
    [IsManifold I ∞ M] [T3Space M] [LindelofSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {a : ℝ} (ha : 0 < a) {C : ℝ≥0∞} {R : ℝ}
    (hvol : letI : EMetricSpace (WithMetric g) := .ofRiemannianMetric I _
      ∀ x : WithMetric g, ∀ r : ℝ, 0 < r → r ≤ R →
        C * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
          riemannianVolume I _ (Metric.eball x (ENNReal.ofReal r)))
    (p : M × ℝ) {u : ℝ} (hsmall : u ≤ Real.sqrt a * R) :
    let k := (g.rescale (fun _ ↦ a) contMDiff_const (fun _ ↦ ha)).cylinder
    (C * ENNReal.ofReal u ^ Module.finrank ℝ E) * ENNReal.ofReal (2 * u) ≤
      riemannianVolume (I.prod 𝓘(ℝ)) (WithMetric k)
        {q | riemannianEDist (I.prod 𝓘(ℝ)) q (toWithMetric k p) < ENNReal.ofReal (2 * u)} := by
  rcases le_or_gt u 0 with hu | hu
  · have hz : ENNReal.ofReal (2 * u) = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
    simp only [hz, mul_zero, zero_le]
  let g' := g.rescale (fun _ ↦ a) contMDiff_const (fun _ ↦ ha)
  have hbase := g.riemannianVolume_eball_lower_bound_rescale_const ha hvol
    (toWithMetric g' p.1) u hu hsmall
  have hprod := g'.le_riemannianVolume_riemannianEDist_lt_cylinder p (ENNReal.ofReal u) u
  rw [← ENNReal.ofReal_add hu.le hu.le, ← two_mul] at hprod
  exact (mul_le_mul_left hbase (ENNReal.ofReal (2 * u))).trans hprod

end Bundle.ContMDiffRiemannianMetric
