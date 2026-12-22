/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.GaussBonnet.Cutoff
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ConnectionForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Density

/-!
# Curvature integrals in surface coordinates

In positively oriented coordinates, the exterior derivative of the connection form of a
positive orthonormal frame integrates to minus the total Gaussian curvature
`K(y) = cov.scalarCurvature y / 2` of the chosen metric connection `cov` over the coordinate
image. For the Levi-Civita connection, this is the Gaussian curvature of the Riemannian surface.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Springer, 2018, Chapter 9.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Set TauCeti
open scoped ContDiff Manifold

namespace IsLocalFrameOn

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : Fin 2 → Π x : M, TangentSpace I x} {u : Set M}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → M}

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  [ContMDiffCovariantDerivative cov ∞]

/-- In positively oriented coordinates on a surface, the exterior derivative of the pulled-back
connection form is minus the Gaussian curvature `cov.scalarCurvature (f x) / 2` of the chosen
metric connection times the Riemannian Jacobian. The Levi-Civita case gives the surface
Gaussian curvature. -/
theorem extDeriv_mpullback_connectionForm_apply_basis
    (o : Manifold.Orientation I M (Fin 2)) (hs : IsLocalFrameOn I E ∞ s u) (hu : IsOpen u)
    (ho : ∀ y ∈ u, Orthonormal ℝ (fun i ↦ s i y))
    (hor : ∀ y ∈ u, riemannianVolumeForm o y ![s 0 y, s 1 y] = 1)
    (hcov : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (b : Module.Basis (Fin 2) ℝ F) {x : F} (hf : ContMDiffAt 𝓘(ℝ, F) I 2 f x)
    (hfu : f x ∈ u)
    (hpos : 0 ≤ riemannianVolumeForm o (f x) (fun i ↦ mfderiv 𝓘(ℝ, F) I f x (b i))) :
    extDeriv (mpullback 𝓘(ℝ, F) I f (hs.connectionForm cov 0 1)) x b =
      -(riemannianJacobian (I := I) b f x * (cov.scalarCurvature (f x) / 2)) := by
  have : ContMDiffCovariantDerivative cov 1 :=
    (inferInstance : ContMDiffCovariantDerivative cov ∞).one_of_contMDiff
  have h := mpullback_apply (I := 𝓘(ℝ, F)) (I' := I)
    f (mextDeriv (hs.connectionForm cov 0 1)) x
    (fun i ↦ b i : Fin 2 → TangentSpace 𝓘(ℝ, F) x)
  rw [← mextDeriv_eq_extDeriv, ← mpullback_mextDeriv_at hf
      (hs.contMDiffAt_connectionForm_of_global (cov := cov) (by simp) hu hfu 0 1)]
  refine h.trans ?_
  rw [hs.mextDeriv_connectionForm_eq_neg_smul_riemannianVolumeForm o hu ho hor hcov hfu,
    smul_apply, smul_eq_mul,
    riemannianJacobian_eq_riemannianVolumeForm_of_nonneg o b f x hpos]
  ring

variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- On a measurable carrier in positively oriented injective surface coordinates, the integral
of the exterior derivative of the frame connection form is minus the integral of the chosen
metric connection's Gaussian curvature `cov.scalarCurvature y / 2`. For the Levi-Civita
connection, the integrand is the Gaussian curvature of the surface. -/
theorem setIntegral_extDeriv_mpullback_connectionForm
    (o : Manifold.Orientation I M (Fin 2)) (hs : IsLocalFrameOn I E ∞ s u) (hu : IsOpen u)
    (ho : ∀ y ∈ u, Orthonormal ℝ (fun i ↦ s i y))
    (hor : ∀ y ∈ u, riemannianVolumeForm o y ![s 0 y, s 1 y] = 1)
    (hcov : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (b : Module.Basis (Fin 2) ℝ F) {t : Set F} (ht : MeasurableSet t) (hinj : InjOn f t)
    (hf : ∀ x ∈ t, ContMDiffAt 𝓘(ℝ, F) I 2 f x) (hfu : MapsTo f t u)
    (hpos : ∀ x ∈ t,
      0 ≤ riemannianVolumeForm o (f x) (fun i ↦ mfderiv 𝓘(ℝ, F) I f x (b i))) :
    (∫ x in t, extDeriv (mpullback 𝓘(ℝ, F) I f (hs.connectionForm cov 0 1)) x b ∂b.addHaar) =
      -(∫ y in f '' t, cov.scalarCurvature y / 2 ∂riemannianVolume I M) := by
  have hdim : Module.finrank ℝ F = Module.finrank ℝ E :=
    (Module.finrank_eq_card_basis b).trans o.card_eq
  rw [b.setIntegral_riemannianVolume_image_of_injOn hdim ht hinj
    (fun x hx ↦ (hf x hx).mdifferentiableAt (by simp)), ← integral_neg]
  refine setIntegral_congr_fun ht fun x hx ↦ ?_
  simpa only [smul_eq_mul] using hs.extDeriv_mpullback_connectionForm_apply_basis
    o hu ho hor hcov b (hf x hx) (hfu hx) (hpos x hx)

end IsLocalFrameOn
