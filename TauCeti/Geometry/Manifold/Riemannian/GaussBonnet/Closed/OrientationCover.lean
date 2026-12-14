/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.GaussBonnet.Closed.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Covering
import TauCeti.Geometry.Manifold.Orientation.Cover.Smooth
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Covering
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Topology.VectorBundle.Orientation.Cover.Quotient

/-!
# The Gauss–Bonnet theorem for closed surfaces, orientable or not

On a closed Riemannian surface `S`, orientable or not, the integral of the Gaussian curvature
`K = Scal / 2` is `2π χ(S)`.

For an oriented surface this is the theorem of the same name in the namespace
`TauCeti.Manifold.Orientation`.
In general, pass to the orientation double cover `p : S' → S`
(`TauCeti.Manifold.OrientationCover`), with the pulled-back metric. The cover is a closed
surface with a canonical orientation, so Gauss–Bonnet holds on it. The projection is a local
isometry, so it preserves scalar curvature, and it is the quotient map of the free action of
`ℤˣ` by the deck involution, so it doubles integrals of pulled-back functions
(`IsQuotientCoveringMap.integral_comp_riemannianVolume`). Its fibres have two points, so it
doubles the Euler characteristic too (`TauCeti.eulerChar_eq_mul_of_isCoveringMap`). Dividing by
two gives the formula on `S`.

## Main results

* `TauCeti.Manifold.integral_scalarCurvature_leviCivitaConnection_div_two_eq_two_pi_mul_eulerChar`:
  on a closed Riemannian surface, `∫ K dA = 2π χ(S)`, with no orientability hypothesis.
* `Bundle.ContMDiffRiemannianMetric.integral_scalarCurvature_eq_four_pi_mul_eulerChar`: the same
  for a smooth metric `g` that is not the installed one, `∫ Scal^g dV_g = 4π χ(S)`, with the volume
  of `g` read on the metric-indexed copy `TauCeti.WithMetric g` of `S`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Springer, 2018, Chapter 9.
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer, 2013, Chapter 15,
  The Orientation Covering.
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Module TauCeti
open scoped ContDiff InnerProductSpace Manifold Real

namespace TauCeti.Manifold

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

local instance instIsContinuousRiemannianBundleOrientationCover (M : Type*) [TopologicalSpace M]
    [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, X) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, X) ∞ X (fun x : M ↦ TangentSpace 𝓘(ℝ, X) x)] :
    IsContinuousRiemannianBundle X (fun x : M ↦ TangentSpace 𝓘(ℝ, X) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, X)) (n := ∞)

variable {S : Type} [TopologicalSpace S] [ChartedSpace X S] [T2Space S]
  [IsManifold 𝓘(ℝ, X) ∞ S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace 𝓘(ℝ, X) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, X) ∞ X (fun x : S ↦ TangentSpace 𝓘(ℝ, X) x)]

/-- **Gauss–Bonnet for closed surfaces.** On a closed Riemannian surface, orientable or not, the
total Gaussian curvature `∫ K dA`, `K = Scal / 2`, is `2π` times the Euler characteristic. -/
theorem integral_scalarCurvature_leviCivitaConnection_div_two_eq_two_pi_mul_eulerChar
    (hX : finrank ℝ X = 2) :
    haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, X)) S
    ∫ x, (leviCivitaConnection 𝓘(ℝ, X) S).scalarCurvature x / 2 ∂riemannianVolume 𝓘(ℝ, X) S =
      2 * π * (eulerChar S : ℝ) := by
  have := FiniteCWType.of_isManifold (I := 𝓘(ℝ, X)) S
  -- The orientation double cover `p : S' → S`, with the pulled-back metric.
  let p : OrientationCover 𝓘(ℝ, X) S → S := VectorBundleOrientationCover.proj
  have hp : IsLocalDiffeomorph 𝓘(ℝ, X) 𝓘(ℝ, X) ∞ p := OrientationCover.isLocalDiffeomorph_proj
  have hinv (y : OrientationCover 𝓘(ℝ, X) S) : (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, X) p y).IsInvertible :=
    (hp y).isInvertible_mfderiv (by simp)
  let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := 𝓘(ℝ, X)) (n := ∞)
    (F := X) (V := fun x : S ↦ TangentSpace 𝓘(ℝ, X) x)
  have hpsmooth : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, X) (∞ + 1) p := OrientationCover.contMDiff_proj
  let g' := g.pullback p hpsmooth fun y ↦ (hinv y).injective
  let _ : RiemannianBundle (fun y : OrientationCover 𝓘(ℝ, X) S ↦ TangentSpace 𝓘(ℝ, X) y) :=
    ⟨g'.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, X) ∞ X
      (fun y : OrientationCover 𝓘(ℝ, X) S ↦ TangentSpace 𝓘(ℝ, X) y) :=
    instIsContMDiffRiemannianBundle g'
  have := FiniteCWType.of_isManifold (I := 𝓘(ℝ, X)) (OrientationCover 𝓘(ℝ, X) S)
  borelize (OrientationCover 𝓘(ℝ, X) S)
  have hloc : IsLocalRiemannianIsometry 𝓘(ℝ, X) 𝓘(ℝ, X) p :=
    { contMDiff := OrientationCover.contMDiff_proj
      isInvertible_mfderiv := hinv
      inner_mfderiv := fun y v w ↦ by
        have h := g.pullback_inner p hpsmooth (fun y ↦ (hinv y).injective) y v w
        rw [ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner] at h
        exact h.symm }
  -- Gauss–Bonnet on the canonically oriented cover.
  let o : Orientation 𝓘(ℝ, X) (OrientationCover 𝓘(ℝ, X) S) (Fin 2) :=
    hX ▸ OrientationCover.canonicalOrientation
  have hGB := o.integral_scalarCurvature_leviCivitaConnection_div_two_eq_two_pi_mul_eulerChar
  -- The projection doubles the integral of a pulled-back function.
  have hq : IsQuotientCoveringMap p ℤˣ :=
    VectorBundleOrientationCover.isQuotientCoveringMap_proj (Fintype.card_fin _)
  have hint := hq.integral_comp_riemannianVolume hloc.inner_mfderiv
    (f := fun x ↦ (leviCivitaConnection 𝓘(ℝ, X) S).scalarCurvature x / 2)
    ((leviCivitaConnection 𝓘(ℝ, X) S).continuous_scalarCurvature.div_const 2).aestronglyMeasurable
  simp only [hloc.scalarCurvature_map] at hint
  -- The projection doubles the Euler characteristic.
  have hχ := eulerChar_eq_mul_of_isCoveringMap (OrientationCover.isCoveringMap_proj 𝓘(ℝ, X) S)
    (fun x ↦ (VectorBundleOrientationCover.finite_fiber (Fintype.card_fin _) x).to_subtype)
    (d := 2) fun x ↦ by
      rw [Nat.card_coe_set_eq, VectorBundleOrientationCover.ncard_fiber (Fintype.card_fin _)]
  rw [hint, hχ, Nat.card_eq_fintype_card, Fintype.card_units_int, two_nsmul] at hGB
  push_cast at hGB
  linarith

end TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti.Manifold

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace X S] [T2Space S]
  [IsManifold 𝓘(ℝ, X) ∞ S] [CompactSpace S]

/-- **Gauss–Bonnet for a smooth metric on a closed surface.** For every smooth Riemannian metric
`g` on a closed surface, orientable or not, `∫ Scal^g dV_g = 4π χ(S)`. -/
theorem integral_scalarCurvature_eq_four_pi_mul_eulerChar
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, X) ∞ X (fun x : S ↦ TangentSpace 𝓘(ℝ, X) x))
    (hX : finrank ℝ X = 2) :
    haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, X)) S
    ∫ x, g.scalarCurvature x.ofWithMetric ∂riemannianVolume 𝓘(ℝ, X) (WithMetric g) =
      4 * π * (eulerChar S : ℝ) := by
  borelize S
  let _ : RiemannianBundle (fun x : S ↦ TangentSpace 𝓘(ℝ, X) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, X) ∞ X (fun x : S ↦ TangentSpace 𝓘(ℝ, X) x) :=
    instIsContMDiffRiemannianBundle g
  have h := integral_scalarCurvature_leviCivitaConnection_div_two_eq_two_pi_mul_eulerChar
    (S := S) hX
  rw [integral_div] at h
  rw [WithMetric.integral_comp_ofWithMetric g g.scalarCurvature]
  simp only [scalarCurvature_def]
  linarith

end Bundle.ContMDiffRiemannianMetric
