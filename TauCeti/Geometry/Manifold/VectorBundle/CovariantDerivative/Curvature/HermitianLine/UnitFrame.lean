/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic

/-!
# A Hermitian line in a unit frame

Let `(V, J, ∇)` be a Hermitian line (`CovariantDerivative.IsHermitianLine`) and `e` a section of
length one on an open set. There `(e, J e)` is an orthonormal frame, and the coordinate
`⟪e, σ⟫ + i ⟪J e, σ⟫` (`TauCeti.frameCoord`) identifies `V` with the trivial complex line. This file
computes `∇` in this trivialization: with the phase form `θ(v) = ⟪J e, ∇_v e⟫` of `e`
(`CovariantDerivative.phaseForm`),

* `∇_v e = θ(v) J e` (`CovariantDerivative.IsHermitianLine.apply_eq_phaseForm_smul`);
* the coordinate of `∇_v σ` is `(d + i θ)(v)` applied to the coordinate of `σ`
  (`CovariantDerivative.IsHermitianLine.frameCoord_apply_eq_mvfderiv_add`).

So a unit frame turns a unitary connection on a complex line into the connection `d + i θ` with a
real connection form `θ`, whose exterior derivative is the curvature form of `∇`
(`CovariantDerivative.IsHermitianLine.lineCurvatureForm_eq_mextDeriv`). Statements about pairs
`(θ, z)` of a real one-form and a complex function on a coordinate domain apply in this way to
sections of Hermitian lines over manifolds.

Where `e` is parallel, `θ = 0` and the coordinates of `∇σ` are the derivatives of the coordinates of
`σ`; see also
`CovariantDerivative.IsHermitianLine.apply_eq_mvfderiv_inner_smul_add_of_cov_eq_zero`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience,
  1963, Chapter III, §1 (the connection form in a local frame).
-/

public section

open Bundle Filter TauCeti
open scoped ContDiff Manifold Topology

namespace CovariantDerivative.IsHermitianLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} {J : Π x : M, V x →L[ℝ] V x}

/-- The coordinate of a smooth section of a Hermitian line in a smooth frame is a smooth complex
function. -/
theorem contMDiff_frameCoord (hL : cov.IsHermitianLine J) {e σ : Π x : M, V x}
    (he : CMDiff ∞ (T% e)) (hσ : CMDiff ∞ (T% σ)) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y ↦ frameCoord (J y) (e y) (σ y) := by
  have h₁ : ContMDiff I 𝓘(ℝ) ∞ fun y ↦ inner ℝ (e y) (σ y) := he.inner_bundle hσ
  have h₂ : ContMDiff I 𝓘(ℝ) ∞ fun y ↦ inner ℝ (J y (e y)) (σ y) :=
    (hL.contMDiff.clm_bundle_apply he).inner_bundle hσ
  exact (Complex.equivRealProdCLM.symm.toContinuousLinearMap.contMDiff.comp
    (h₁.prodMk_space h₂)).congr fun y ↦ by
      simp [frameCoord_def, Complex.equivRealProdCLM_symm_apply]

/-- **The derivative of a unit section of a Hermitian line** is `∇_v e = θ(v) J e` for the phase
form `θ` of `e`: the component of `∇_v e` along `e` vanishes because `e` has constant length. -/
theorem apply_eq_phaseForm_smul (hL : cov.IsHermitianLine J) {e : Π x : M, V x} {x : M}
    (he : MDiffAt (T% e) x) (he₁ : ∀ᶠ y in 𝓝 x, ‖e y‖ = 1) (v : TangentSpace I x) :
    cov e x v = cov.phaseForm J e x v • J x (e x) := by
  have h : inner ℝ (cov e x v) (e x) = (0 : ℝ) :=
    hL.isMetricCompatible.inner_apply_self_eq_zero_of_eventuallyEq_const he (c := 1)
      (he₁.mono fun y hy ↦ by simp [hy]) v
  rw [(orthonormal_self_apply_of_skew_of_sq_neg_id (hL.inner_apply_left x) (hL.apply_apply x)
    he₁.self_of_nhds).eq_inner_smul_add_inner_smul (hL.finrank_fiber x) (cov e x v),
    real_inner_comm, h, zero_smul, zero_add, phaseForm_apply]

/-- **A unitary connection in a unit frame is `d + i θ`.** Let `e` be a section of a Hermitian line
of length one near `x`, with phase form `θ`, and write `z = ⟪e, σ⟫ + i ⟪J e, σ⟫` for the coordinate
of a section `σ` in the frame `e`. Then the coordinate of `∇_v σ` is `dz(v) + i θ(v) z` at `x`. -/
theorem frameCoord_apply_eq_mvfderiv_add (hL : cov.IsHermitianLine J) {e σ : Π x : M, V x}
    {x : M} (he : MDiffAt (T% e) x) (hσ : MDiffAt (T% σ) x) (he₁ : ∀ᶠ y in 𝓝 x, ‖e y‖ = 1)
    (v : TangentSpace I x) :
    frameCoord (J x) (e x) (cov σ x v) =
      mvfderiv I (fun y ↦ frameCoord (J y) (e y) (σ y)) x v +
        cov.phaseForm J e x v * (Complex.I * frameCoord (J x) (e x) (σ x)) := by
  have hJe : MDiffAt (T% (fun y ↦ J y (e y))) x :=
    ((hL.contMDiff x).mdifferentiableAt (by simp)).clm_bundle_apply he
  have h₁ := hL.isMetricCompatible.mvfderiv_inner_eq (fun _ ↦ v) he hσ
  have h₂ := hL.isMetricCompatible.mvfderiv_inner_eq (fun _ ↦ v) hJe hσ
  beta_reduce at h₁ h₂
  rw [hL.apply_comm he, hL.apply_eq_phaseForm_smul he he₁, map_smul, hL.apply_apply,
    real_inner_smul_left, inner_neg_left] at h₂
  rw [hL.apply_eq_phaseForm_smul he he₁, real_inner_smul_left] at h₁
  -- The real and imaginary parts of the coordinate are the two inner products.
  have hz : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ frameCoord (J y) (e y) (σ y)) x := by
    have h := Complex.equivRealProdCLM.symm.toContinuousLinearMap.mdifferentiableAt.comp x
      ((he.inner_bundle hσ).prodMk_space (hJe.inner_bundle hσ))
    exact h.congr_of_eventuallyEq (.of_forall fun y ↦ by
      simp [frameCoord_def, Complex.equivRealProdCLM_symm_apply])
  have hre := Complex.reCLM.mvfderiv_comp_apply hz v
  have him := Complex.imCLM.mvfderiv_comp_apply hz v
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply, re_frameCoord,
    im_frameCoord] at hre him
  apply Complex.ext
  · simp [← hre, h₁]
  · simp [← him, h₂]

end CovariantDerivative.IsHermitianLine
