/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ChernConnection.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ComplexLinear
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The curvature of a Chern connection has type `(1,1)`

Let `V` be a complex vector bundle with a Hermitian metric over a manifold with an integrable
almost complex structure `j`, and let `∇` be a Chern connection of an operator `D`
(`TauCeti.IsChernConnection`). If every fibre is spanned by the values of sections in the kernel
of `D` near the point, as for the Dolbeault operator of a holomorphic bundle, then the
curvature `R` of `∇` is a two-form of type `(1,1)`:

`R(j u, j v) = R(u, v)`

(`TauCeti.IsChernConnection.curvatureTensor_almostComplex_almostComplex`). A two-form with values in
a complex vector space is of type `(1,1)` exactly when it is invariant under `j`: its
`(2,0)`- and `(0,2)`-parts are the parts on which `j` acts as `-1`.

## The proof

Where `D σ = 0`, the derivative `∇σ` is complex linear in the direction. Differentiating once more
and using `N_j = 0` gives `R(j u, v) + R(u, j v) = i (R(u, v) - R(j u, j v))`, which says that the
`(0,2)`-part of `R` vanishes
(`TauCeti.IsChernConnection.curvatureTensor_almostComplex_add_curvatureTensor_almostComplex`). The
left hand side is a sum of values of `R`, so it is skew-adjoint. Hence `T = R(u, v) - R(j u, j v)`
and `i T` are both skew-adjoint, and `T` commutes with `i`. For a Hermitian metric this makes `i T`
self-adjoint as well, so `T = 0`; the proof below gives `T = 0` for every metric.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter V, (12.1)–(12.4).
-/

public section

open Bundle Filter Module Set VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

namespace IsChernConnection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] {j : SmoothAlmostComplexStructure I M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle 1 F V I] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]
  {D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x} {cov : CovariantDerivative I F V}
  [cov.ContMDiffCovariantDerivative ∞]

/-- **The `(0,2)`-part of the curvature of a Chern connection vanishes** on the value at `x` of a
section which is in the kernel of `D` near `x`, for an integrable almost complex structure `j`. -/
theorem curvatureTensor_almostComplex_add_curvatureTensor_almostComplex
    (h : IsChernConnection j D cov) (hj : j.nijenhuis = 0) {x : M} {σ : Π y : M, V y}
    (hσ : CMDiff ∞ (T% σ)) (h0 : ∀ᶠ y in 𝓝 x, D σ y = 0)
    (u v : TangentSpace I x) :
    cov.curvatureTensor x (j x u) v (σ x) + cov.curvatureTensor x u (j x v) (σ x) =
      Complex.I • (cov.curvatureTensor x u v (σ x) -
        cov.curvatureTensor x (j x u) (j x v) (σ x)) := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hdσ (y : M) : MDiffAt (T% σ) y := hσ.mdifferentiable (by simp) y
  have hJ {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) :
      CMDiff ∞ (T% fun y ↦ j y (Z y)) := j.toEndomorphism.contMDiff.clm_bundle_apply hZ
  have hdZ {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) :
      MDiffAt (T% fun y ↦ cov σ y (Z y)) x :=
    (cov.contMDiff_apply hZ hσ).mdifferentiable (by simp) x
  -- Near `x`, `∇_{j Z} σ = i ∇_Z σ`; differentiate this once more at `x`.
  have hcov {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) :
      cov (fun y ↦ cov σ y (j y (Z y))) x = Complex.I • cov (fun y ↦ cov σ y (Z y)) x := by
    rw [← h.apply_I_smul (hdZ hZ)]
    refine cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq (hdZ (hJ hZ))
      ((hdZ hZ).const_smul_section Complex.I) univ_mem ?_
    filter_upwards [h0] with y hy
    exact h.apply_almostComplex_of_eq_zero (hdσ y) hy (Z y)
  have hd {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) : MDiffAt (T% Z) x :=
    hZ.mdifferentiable (by simp) x
  -- The brackets combine by the vanishing of the Nijenhuis tensor.
  have hbr : cov σ x (mlieBracket I (fun y ↦ j y (X y)) Y x) +
      cov σ x (mlieBracket I X (fun y ↦ j y (Y y)) x) =
      Complex.I • cov σ x (mlieBracket I X Y x) -
        Complex.I • cov σ x (mlieBracket I (fun y ↦ j y (X y)) (fun y ↦ j y (Y y)) x) := by
    rw [(j.nijenhuis_eq_zero_iff.1 hj) (hd hX) (hd hY), map_add, map_add,
      h.apply_almostComplex_of_eq_zero (hdσ x) h0.self_of_nhds,
      h.apply_almostComplex_of_eq_zero (hdσ x) h0.self_of_nhds]
    simp only [smul_add, Complex.I_smul_I_smul]
    abel
  have hR {Z W : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) (hW : CMDiff ∞ (T% W)) :=
    (cov.curvatureTensor_apply x hZ hW hσ).trans
      (cov.curvatureOperator_apply Z W σ x)
  rw [hR hX hY, hR (hJ hX) hY, hR hX (hJ hY), hR (hJ hX) (hJ hY), hcov hX, hcov hY]
  simp only [smul_apply, smul_sub, Complex.I_smul_I_smul]
  linear_combination (norm := module) -hbr

/-- **The curvature of a Chern connection has type `(1,1)`**: `R(j u, j v) = R(u, v)`, for an
integrable almost complex structure `j`, if every vector of the fibre at `x` is the value of a
section which is in the kernel of `D` near `x`. -/
theorem curvatureTensor_almostComplex_almostComplex [IsContMDiffRiemannianBundle I 2 F V]
    (h : IsChernConnection j D cov)
    (hj : j.nijenhuis = 0) {x : M}
    (hker : ∀ w : V x, ∃ σ : Π y : M, V y,
      CMDiff ∞ (T% σ) ∧ (∀ᶠ y in 𝓝 x, D σ y = 0) ∧ σ x = w)
    (u v : TangentSpace I x) :
    cov.curvatureTensor x (j x u) (j x v) = cov.curvatureTensor x u v := by
  -- For `T = R(u, v) - R(j u, j v)`, both `T` and `i T` are skew-adjoint, and `T i = i T`.
  have hS (w : V x) : cov.curvatureTensor x (j x u) v w + cov.curvatureTensor x u (j x v) w =
      Complex.I • (cov.curvatureTensor x u v w - cov.curvatureTensor x (j x u) (j x v) w) := by
    obtain ⟨σ, hσ, h0, rfl⟩ := hker w
    exact h.curvatureTensor_almostComplex_add_curvatureTensor_almostComplex hj hσ h0 u v
  have hRI := cov.curvatureTensor_I_smul h.apply_I_smul x
  have hskew := h.isMetricCompatible.inner_curvatureTensor_eq_neg x
  ext w
  -- So `⟪a, i T w⟫ = ⟪i a, T w⟫` for all `a`; take `a = i T w`.
  set t := cov.curvatureTensor x u v w - cov.curvatureTensor x (j x u) (j x v) w with ht
  have key (a : V x) : inner ℝ a (Complex.I • t) = inner ℝ (Complex.I • a) t := by
    have h₁ := hskew (j x u) v a w
    have h₂ := hskew u (j x v) a w
    have h₃ := hskew u v (Complex.I • a) w
    have h₄ := hskew (j x u) (j x v) (Complex.I • a) w
    have h₅ := congrArg (fun b ↦ inner ℝ b w) (hS a)
    rw [← hS w, ht, inner_add_right, inner_sub_right]
    simp only [hRI] at h₃ h₄
    simp only [inner_add_left, smul_sub, inner_sub_left] at h₅
    linarith
  have hw := key (Complex.I • t)
  rw [Complex.I_smul_I_smul, inner_neg_left] at hw
  have h0 : inner ℝ t t = 0 :=
    le_antisymm (by linarith [real_inner_self_nonneg (x := Complex.I • t)]) real_inner_self_nonneg
  exact (sub_eq_zero.1 (inner_self_eq_zero.1 h0)).symm

end IsChernConnection

end TauCeti
