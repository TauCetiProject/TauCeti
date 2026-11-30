/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.PDE.Ellipticity.Integral
import TauCeti.Topology.MetricSpace.Holder

/-!
# Mollified coefficient fields

The mollification `TauCeti.PDE.mollifiedCoeff φ a` of a measurable coefficient field `a` on
`ℝ^{n+1}` by a normalized bump `φ` is taken in the operators on `ℝ^{n+1}` and read back as a
matrix. Since the operators of uniformly elliptic matrices with constants `λ, Λ`, and those within
`δ` of a fixed operator, form closed convex sets, mollification keeps a uniformly elliptic field
uniformly elliptic with the same constants (`TauCeti.PDE.uniformlyEllipticOn_mollifiedCoeff`) and a
field within `δ` of a matrix `A` within `δ` of `A`
(`TauCeti.PDE.norm_matrixBilinearForm_mollifiedCoeff_sub_le`). A mollified field is measurable and
Hölder on bounded sets, and along bumps of radii tending to zero the mollified fields converge to
the field almost everywhere (`TauCeti.PDE.ae_tendsto_mollifiedCoeff`).

These are the smooth approximating coefficients of the `W^{1,p}` regularity theorems for
divergence-form equations, in the interior and up to a flat boundary portion.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Matrix ContinuousLinearMap
open scoped ENNReal NNReal Convolution Topology

namespace TauCeti

namespace PDE

variable {n : ℕ} {lam Lam : ℝ}
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- The mollification of a coefficient field by a normalized bump, taken in the operators on
`ℝ^{n+1}` and read back as a matrix. -/
def mollifiedCoeff (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))))
    (a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun x =>
  (toEuclideanCLM (𝕜 := ℝ)).symm
    ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] fun y => toEuclideanCLM (𝕜 := ℝ) (a y)) x)

/-- The operator of the mollified coefficient field is the mollification of the operators. -/
theorem toEuclideanCLM_mollifiedCoeff
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1)))) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    toEuclideanCLM (𝕜 := ℝ) (mollifiedCoeff φ a x) =
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] fun y => toEuclideanCLM (𝕜 := ℝ) (a y)) x :=
  StarAlgEquiv.apply_symm_apply _ _

/-- Mollification keeps a coefficient field uniformly elliptic with the same constants. -/
theorem uniformlyEllipticOn_mollifiedCoeff (ha : AEStronglyMeasurable a volume)
    (hell : UniformlyEllipticOn univ a lam Lam)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1)))) :
    UniformlyEllipticOn univ (mollifiedCoeff φ a) lam Lam :=
  uniformlyEllipticOn_of_forall_toEuclideanCLM_mem hell.pos hell.le fun x _ => by
    rw [toEuclideanCLM_mollifiedCoeff]
    exact φ.normed_convolution_mem_of_convex (convex_ellipticCLMSet lam Lam)
      (isClosed_ellipticCLMSet lam Lam) (hell.locallyIntegrable_toEuclideanCLM ha)
      (fun y => (toEuclideanCLM_mem_ellipticCLMSet_iff _).2
        ((uniformlyEllipticOn_iff.1 hell).2.2 (mem_univ y))) x

/-- A mollified coefficient field is `α`-Hölder on every bounded set, for every `α ≤ 1`. -/
theorem exists_holderOnWith_mollifiedCoeff (ha : AEStronglyMeasurable a volume)
    (hell : UniformlyEllipticOn univ a lam Lam)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1)))) {α : ℝ≥0} (hα : α ≤ 1)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hS : Bornology.IsBounded S) :
    ∃ K, HolderOnWith K α (fun x => matrixBilinearForm (mollifiedCoeff φ a x)) S := by
  have hsmooth : ContDiff ℝ 1
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] fun y => toEuclideanCLM (𝕜 := ℝ) (a y)) :=
    φ.contDiff_normed_convolution (hell.locallyIntegrable_toEuclideanCLM ha)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_holderOnWith_of_isCompact
    (hsmooth.locallyLipschitz.locallyLipschitzOn (s := univ)) hα hS.isCompact_closure
    (subset_univ _)
  refine ⟨K, fun x hx y hy => ?_⟩
  calc edist (matrixBilinearForm (mollifiedCoeff φ a x)) (matrixBilinearForm (mollifiedCoeff φ a y))
      = edist ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] fun y => toEuclideanCLM (𝕜 := ℝ) (a y)) x)
          ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] fun y => toEuclideanCLM (𝕜 := ℝ) (a y)) y) := by
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
          norm_matrixBilinearForm_sub_eq_norm_toEuclideanCLM_sub, toEuclideanCLM_mollifiedCoeff,
          toEuclideanCLM_mollifiedCoeff]
    _ ≤ _ := hK x (subset_closure hx) y (subset_closure hy)

/-- A mollified coefficient field is measurable. -/
theorem aestronglyMeasurable_mollifiedCoeff (ha : AEStronglyMeasurable a volume)
    (hell : UniformlyEllipticOn univ a lam Lam)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1)))) :
    AEStronglyMeasurable (mollifiedCoeff φ a) volume :=
  Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1
    ((φ.contDiff_normed_convolution (hell.locallyIntegrable_toEuclideanCLM ha)
      (n := 0)).continuous.aestronglyMeasurable.congr
        (ae_of_all _ fun x => (toEuclideanCLM_mollifiedCoeff φ x).symm))

/-- Along bumps whose radii tend to zero, the mollified coefficient fields converge to the field
almost everywhere. -/
theorem ae_tendsto_mollifiedCoeff (ha : AEStronglyMeasurable a volume)
    (hell : UniformlyEllipticOn univ a lam Lam)
    {φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1)))}
    (hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0)) (hφ2 : ∀ k, (φ k).rOut ≤ 2 * (φ k).rIn) :
    ∀ᵐ x, Tendsto (fun k => mollifiedCoeff (φ k) a x) atTop (𝓝 (a x)) := by
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ
    (Eventually.of_forall hφ2) (hell.locallyIntegrable_toEuclideanCLM ha)] with x hx
  have h := (Matrix.continuous_toEuclideanCLM_symm.tendsto _).comp hx
  rw [StarAlgEquiv.symm_apply_apply] at h
  exact h

/-- **Mollified coefficients stay close to a constant matrix.** If the bilinear form of `a` is
within `δ` of that of a matrix `A` everywhere, so is that of every mollification of `a`: the
operators within `δ` of the operator of `A` form a closed convex set. -/
theorem norm_matrixBilinearForm_mollifiedCoeff_sub_le (ha : AEStronglyMeasurable a volume)
    (hell : UniformlyEllipticOn univ a lam Lam) {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {δ : ℝ} (hA : ∀ x, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1)))) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖matrixBilinearForm (mollifiedCoeff φ a x) - matrixBilinearForm A‖ ≤ δ := by
  have h := φ.normed_convolution_mem_of_convex (convex_closedBall (toEuclideanCLM (𝕜 := ℝ) A) δ)
    isClosed_closedBall (hell.locallyIntegrable_toEuclideanCLM ha)
    (fun y => by
      rw [mem_closedBall, dist_eq_norm, ← norm_matrixBilinearForm_sub_eq_norm_toEuclideanCLM_sub]
      exact hA y) x
  rwa [mem_closedBall, dist_eq_norm, ← toEuclideanCLM_mollifiedCoeff,
    ← norm_matrixBilinearForm_sub_eq_norm_toEuclideanCLM_sub] at h

end PDE

end TauCeti
