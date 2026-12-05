/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Instances.RealProjectiveSpace
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Quotient

/-!
# The round metric on real projective space

The round metric on the unit sphere descends along the antipodal projection. The resulting
metric on real projective space is geodesically complete, with constant curvature tensor of
parameter one and scalar curvature `n (n - 1)` in dimension `n`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 1.
* [LeanEval Poincaré formalization](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Manifold Metric Module
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.RealProjectiveSpace

variable (n : ℕ)

local notation "Ambient" => EuclideanSpace ℝ (Fin (n + 1))

local instance (d : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The round metric on real projective space induced from the unit sphere. -/
def roundMetric :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : RealProjectiveSpace n ↦ TangentSpace (𝓡 n) x) :=
  sphereRoundQuotientMetric (Sphere.inner_mfderiv_intUnits_smul (E := Ambient) (n := n))

/-- The round metric is the canonical Riemannian structure of real projective space. -/
instance instRiemannianBundle :
    RiemannianBundle (fun x : RealProjectiveSpace n ↦ TangentSpace (𝓡 n) x) :=
  ⟨(roundMetric n).toRiemannianMetric⟩

/-- The round metric of real projective space is smooth. -/
instance instIsContMDiffRiemannianBundle :
    IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : RealProjectiveSpace n ↦ TangentSpace (𝓡 n) x) :=
  Bundle.instIsContMDiffRiemannianBundle (roundMetric n)

/-- The standard double covering of real projective space is locally isometric. -/
theorem isLocalRiemannianIsometry_mk : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (mk n) := by
  rw [mk_def]
  exact isLocalRiemannianIsometry_sphereRoundQuotient
    (Sphere.inner_mfderiv_intUnits_smul (E := Ambient) (n := n))

/-- The projective round metric pairs the images of two sphere tangent vectors by their
sphere inner product. -/
@[simp]
theorem roundMetric_inner_mfderiv_mk (x : sphere (0 : Ambient) 1)
    (u v : TangentSpace (𝓡 n) x) :
    (roundMetric n).inner (mk n x) (mfderiv (𝓡 n) (𝓡 n) (mk n) x u)
        (mfderiv (𝓡 n) (𝓡 n) (mk n) x v) = Inner.inner ℝ u v := by
  rw [roundMetric, mk_def]
  exact sphereRoundQuotientMetric_inner_mfderiv
    (Sphere.inner_mfderiv_intUnits_smul (E := Ambient) (n := n)) x u v

/-- Real projective space with its round metric is geodesically complete at every point. -/
theorem isGeodesicallyCompleteAt (x : RealProjectiveSpace n) :
    TauCeti.Manifold.IsGeodesicallyCompleteAt (𝓡 n) (RealProjectiveSpace n) x :=
  isGeodesicallyCompleteAt_sphereRoundQuotientMetric
    (Sphere.inner_mfderiv_intUnits_smul (E := Ambient) (n := n)) x

/-- The round metric on real projective space has constant-curvature tensor with parameter one. -/
theorem isConstantCurvatureTensor_roundMetric : (roundMetric n).IsConstantCurvatureTensor 1 :=
  isConstantCurvatureTensor_sphereRoundQuotientMetric
    (Sphere.inner_mfderiv_intUnits_smul (E := Ambient) (n := n))

/-- The round scalar curvature of `RPⁿ` is `n (n - 1)`. -/
@[simp]
theorem scalarCurvature_roundMetric (x : RealProjectiveSpace n) :
    (roundMetric n).scalarCurvature x = n * ((n : ℝ) - 1) :=
  scalarCurvature_sphereRoundQuotientMetric
    (Sphere.inner_mfderiv_intUnits_smul (E := Ambient) (n := n)) x

end TauCeti.RealProjectiveSpace

end
