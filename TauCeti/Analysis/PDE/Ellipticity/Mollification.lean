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
public import Mathlib.Topology.MetricSpace.Holder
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
matrix. Since the operators of uniformly elliptic matrices with constants `λ, Λ` form a closed
convex set, mollification keeps a uniformly elliptic field uniformly elliptic with the same
constants (`TauCeti.PDE.uniformlyEllipticOn_mollifiedCoeff`). A mollified field is measurable,
continuous and Hölder on bounded sets, and along bumps of radii tending to zero the mollified
fields converge to the field almost everywhere (`TauCeti.PDE.ae_tendsto_mollifiedCoeff`).
Locally, mollifying a field of operators at radius `rOut` keeps it elliptic at every point whose
ball of radius `rOut` lies in a measurable set where the field is elliptic
(`ContDiffBump.mul_norm_sq_le_inner_normed_convolution`).

These are the smooth approximating coefficients of the interior and global `W^{1,p}` regularity
theorems for divergence-form equations.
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
      (.of_forall fun y => (toEuclideanCLM_mem_ellipticCLMSet_iff _).2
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

/-- A mollified coefficient field is continuous. -/
theorem continuous_mollifiedCoeff (ha : AEStronglyMeasurable a volume)
    (hell : UniformlyEllipticOn univ a lam Lam)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1)))) :
    Continuous (mollifiedCoeff φ a) :=
  Matrix.continuous_toEuclideanCLM_symm.comp
    (φ.contDiff_normed_convolution (hell.locallyIntegrable_toEuclideanCLM ha) (n := 0)).continuous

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

section Local

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Mollification at radius `rOut` keeps a locally integrable field of operators elliptic with
constant `λ` at every point `y` whose ball `B(y, rOut)` lies in the measurable set `W` where the
field is elliptic. This is a local, operator-valued counterpart of
`TauCeti.PDE.uniformlyEllipticOn_mollifiedCoeff`. -/
theorem _root_.ContDiffBump.mul_norm_sq_le_inner_normed_convolution (φ : ContDiffBump (0 : E))
    {A : E → E →L[ℝ] E} (hA : LocallyIntegrable A μ) {W : Set E} (hW : MeasurableSet W)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {y : E} (hy : ball y φ.rOut ⊆ W)
    (ξ : E) : lam * ‖ξ‖ ^ 2 ≤ ⟪(φ.normed μ ⋆[lsmul ℝ ℝ, μ] A) y ξ, ξ⟫_ℝ := by
  classical
  -- Replace `A` off `W` by `λ I`, which is elliptic with constant `λ` everywhere.
  set A' : E → E →L[ℝ] E := W.piecewise A fun _ => lam • ContinuousLinearMap.id ℝ E
  set S : Set (E →L[ℝ] E) := {M | ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪M ξ, ξ⟫_ℝ}
  have hS : Convex ℝ S := by
    intro M hM M' hM' a b ha hb hab ξ
    have h1 := hM ξ
    have h2 := hM' ξ
    simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left]
    have hl : lam * ‖ξ‖ ^ 2 = a * (lam * ‖ξ‖ ^ 2) + b * (lam * ‖ξ‖ ^ 2) := by
      rw [← add_mul, hab, one_mul]
    rw [hl]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hSc : IsClosed S := by
    simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun ξ => isClosed_le continuous_const
      (((ContinuousLinearMap.apply ℝ E ξ).continuous).inner continuous_const)
  have hloc : LocallyIntegrable A' μ := by
    simp only [A', ← Set.indicator_add_compl_eq_piecewise]
    exact (hA.indicator hW).add ((locallyIntegrable_const _).indicator hW.compl)
  have hmem : ∀ᵐ x ∂μ, A' x ∈ S := ae_of_all _ fun x ξ => by
    by_cases hx : x ∈ W
    · simp only [A', piecewise_eq_of_mem _ _ _ hx]
      exact hell x hx ξ
    · simp only [A', piecewise_eq_of_notMem _ _ _ hx, smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_left, real_inner_self_eq_norm_sq, le_refl]
  rw [φ.normed_convolution_eq_of_eqOn (g₂ := A')
    (fun z hz => (piecewise_eq_of_mem _ _ _ (hy hz)).symm)]
  exact φ.normed_convolution_mem_of_convex hS hSc hloc hmem y ξ

end Local

end PDE

end TauCeti
