/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Instances.Sphere.LineQuotient
public import TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Concordance
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

/-!
# The round metric on the antipodal sphere-line quotient

The simultaneous antipodal and reflection action preserves the round cylinder metric with any
positive constant scale on its sphere factor. The quotient projection is locally isometric.
Both metrics have scalar curvature `n(n-1)/c`, where `c` is the sphere scale.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 9.42.
* [LeanEval Poincaré formalization](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Manifold Metric Module
open TauCeti.Manifold (tangentSpaceProdEquiv mfderiv_prodMap_apply)
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.SphereLineQuotient

variable (n : ℕ)

local notation "Ambient" => EuclideanSpace ℝ (Fin (n + 1))
local notation "S" => sphere (0 : Ambient) 1
local notation "C" => S × ℝ
local notation "P" => ModelWithCorners.prod (𝓡 n) 𝓘(ℝ)

local instance instRiemannianSphereFinrank : Fact (finrank ℝ Ambient = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The cylinder metric on the cover with the round sphere metric scaled by `c`. -/
def coverMetric (c : ℝ) (hc : 0 < c) :
    ContMDiffRiemannianMetric P ∞ (EuclideanSpace ℝ (Fin n) × ℝ)
      (fun p : C ↦ TangentSpace P p) :=
  (((sphereRoundMetric (E := Ambient)).ofLE le_top).rescale
    (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)).cylinder

/-- The cover metric scales the round sphere pairing and adds the ordinary line pairing. -/
@[simp]
theorem coverMetric_inner (c : ℝ) (hc : 0 < c) (p : C) (v w : TangentSpace P p) :
    (coverMetric n c hc).inner p v w =
      c * (sphereRoundMetric (E := Ambient)).inner p.1
          (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2 *
          NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2 := by
  simp only [coverMetric, ContMDiffRiemannianMetric.cylinder_inner,
    ContMDiffRiemannianMetric.rescale_inner, ContMDiffRiemannianMetric.ofLE_inner]

private theorem real_smul_eq_id_or_neg (u : ℤˣ) :
    ((u • ·) : ℝ → ℝ) = id ∨ ((u • ·) : ℝ → ℝ) = -(id : ℝ → ℝ) := by
  obtain rfl | rfl := Int.units_eq_one_or u
  · exact Or.inl (funext fun z ↦ by simp)
  · exact Or.inr (funext fun z ↦ by simp [Units.smul_def])

private theorem inner_mfderiv_real_smul (u : ℤˣ) (z : ℝ)
    (v w : TangentSpace 𝓘(ℝ) z) :
    NormedSpace.fromTangentSpace (u • z) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (u • ·) z v) *
        NormedSpace.fromTangentSpace (u • z) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (u • ·) z w) =
      NormedSpace.fromTangentSpace z v * NormedSpace.fromTangentSpace z w := by
  have hf (a : TangentSpace 𝓘(ℝ) z) :
      NormedSpace.fromTangentSpace (u • z) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (u • ·) z a) =
        fderiv ℝ ((u • ·) : ℝ → ℝ) z (NormedSpace.fromTangentSpace z a) := by
    rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply,
      mvfderiv_eq_fderiv_apply]
    exact congrArg (fderiv ℝ ((u • ·) : ℝ → ℝ) z)
      (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) z a).symm
  rw [hf, hf]
  rcases real_smul_eq_id_or_neg u with h | h
  · rw [h, fderiv_id]
    simp only [ContinuousLinearMap.id_apply]
  · rw [h, fderiv_neg, fderiv_id]
    simp only [neg_apply, ContinuousLinearMap.id_apply, neg_mul_neg]

/-- Integer units preserve the cylinder inner product at every positive sphere scale. -/
theorem coverMetric_inner_mfderiv_smul (c : ℝ) (hc : 0 < c) (u : ℤˣ) (p : C)
    (v w : TangentSpace P p) :
    (coverMetric n c hc).inner (u • p) (mfderiv P P (u • ·) p v)
      (mfderiv P P (u • ·) p w) = (coverMetric n c hc).inner p v w := by
  have hs : MDifferentiableAt (𝓡 n) (𝓡 n) ((u • ·) : S → S) p.1 :=
    (contMDiff_const_smul (I := 𝓡 n) (n := 1) u p.1).mdifferentiableAt one_ne_zero
  have hl : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) ((u • ·) : ℝ → ℝ) p.2 := by
    rcases real_smul_eq_id_or_neg u with h | h
    · rw [h]
      exact differentiableAt_id.mdifferentiableAt
    · rw [h]
      exact differentiableAt_id.neg.mdifferentiableAt
  have h (a : TangentSpace P p) := mfderiv_prodMap_apply hs hl (tangentSpaceProdEquiv p a)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  have hu : ((u • ·) : C → C) = Prod.map (u • ·) (u • ·) :=
    funext fun q ↦ Prod.smul_def u q
  rw [hu, coverMetric_inner, coverMetric_inner, h v, h w, Prod.smul_def u p]
  simp only [ContinuousLinearEquiv.apply_symm_apply, inner_mfderiv_real_smul u p.2,
    sphereRoundMetric_inner]
  rw [← inner_tangentSpace_sphere, ← inner_tangentSpace_sphere, Sphere.inner_mfderiv_intUnits_smul]

/-- Descend the scaled round cylinder metric to the antipodal sphere-line quotient. -/
def metric (c : ℝ) (hc : 0 < c) :
    ContMDiffRiemannianMetric P ∞ (EuclideanSpace ℝ (Fin n) × ℝ)
      (fun p : SphereLineQuotient n ↦ TangentSpace P p) :=
  (coverMetric n c hc).quotient (coverMetric_inner_mfderiv_smul n c hc)

/-- The descended metric pairs the projected tangent vectors by the cylinder metric. -/
@[simp]
theorem metric_inner_mfderiv_mk (c : ℝ) (hc : 0 < c) (p : C) (v w : TangentSpace P p) :
    (metric n c hc).inner (mk n p) (mfderiv P P (mk n) p v) (mfderiv P P (mk n) p w) =
      (coverMetric n c hc).inner p v w := by
  rw [metric, mk_def]
  exact (coverMetric n c hc).quotient_inner_mfderiv
    (coverMetric_inner_mfderiv_smul n c hc) p v w

/-- With the cylinder and descended metrics installed, the covering is a local isometry. -/
theorem isLocalRiemannianIsometry_mk (c : ℝ) (hc : 0 < c) :
    letI : RiemannianBundle (fun p : C ↦ TangentSpace P p) :=
      ⟨(coverMetric n c hc).toRiemannianMetric⟩
    letI : RiemannianBundle (fun p : SphereLineQuotient n ↦ TangentSpace P p) :=
      ⟨(metric n c hc).toRiemannianMetric⟩
    IsLocalRiemannianIsometry P P (mk n) := by
  rw [metric, mk_def]
  exact (coverMetric n c hc).isLocalRiemannianIsometry_quotient
    (coverMetric_inner_mfderiv_smul n c hc)

/-- The cover cylinder with sphere scale `c` has scalar curvature `n(n-1)/c`. -/
theorem scalarCurvature_coverMetric (c : ℝ) (hc : 0 < c) (p : C) :
    (coverMetric n c hc).scalarCurvature p = n * ((n : ℝ) - 1) / c := by
  rw [coverMetric, ContMDiffRiemannianMetric.scalarCurvature_cylinder,
    ContMDiffRiemannianMetric.scalarCurvature_rescale_const _ hc,
    scalarCurvature_sphereRoundMetric_ofLE]
  ring

/-- The descended metric has scalar curvature `n(n-1)/c`. -/
theorem scalarCurvature_metric (c : ℝ) (hc : 0 < c) (q : SphereLineQuotient n) :
    (metric n c hc).scalarCurvature q = n * ((n : ℝ) - 1) / c := by
  obtain ⟨p, rfl⟩ := mk_surjective n q
  rw [metric, mk_def, ContMDiffRiemannianMetric.scalarCurvature_quotient]
  exact scalarCurvature_coverMetric n c hc p

end TauCeti.SphereLineQuotient

end
