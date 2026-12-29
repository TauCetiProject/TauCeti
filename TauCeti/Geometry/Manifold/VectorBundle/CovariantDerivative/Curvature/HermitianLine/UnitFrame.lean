/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# A Hermitian line in a unit frame

Let `(V, J, ∇)` be a Hermitian line (`CovariantDerivative.IsHermitianLine`) and `e` a section of
length one on an open set. There `(e, J e)` is an orthonormal frame, and the coordinate
`⟪e, σ⟫ + i ⟪J e, σ⟫` (`TauCeti.frameCoord`) identifies `V` with the trivial complex line. This file
computes `∇` in this trivialization: with the phase form `θ(v) = ⟪J e, ∇_v e⟫` of `e`
(`CovariantDerivative.phaseForm`),

* `∇_v e = θ(v) J e` (`CovariantDerivative.IsHermitianLine.apply_eq_phaseForm_smul`);
* the coordinate of `∇_v σ` is `(d + i θ)(v)` applied to the coordinate of `σ`
  (`CovariantDerivative.IsHermitianLine.frameCoord_apply_eq_mvfderiv_add`);
* along a map `D` from a normed space, the coordinate of `∇_{dD(ξ)} σ` is `(d + i D^*θ)(ξ)` applied
  to the coordinate of `σ ∘ D`
  (`CovariantDerivative.IsHermitianLine.frameCoord_apply_mfderiv_eq_fderiv_add`);
* along a map `D` from a normed space, `d(D^*θ)` is the pullback of the curvature form of `∇`
  (`CovariantDerivative.IsHermitianLine.extDeriv_mpullback_eq_lineCurvatureForm`).

The regularity of the coordinate function needs no connection: it is as smooth as `J`, `e` and `σ`
(`ContMDiffAt.frameCoord`, `ContMDiff.frameCoord`, `MDifferentiableAt.frameCoord`).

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

section FrameCoord

/-! ### Regularity of frame coordinates -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {J : Π x : M, V x →L[ℝ] V x} {e σ : Π x : M, V x} {x : M}

/-- For a field `J` of endomorphisms of a Riemannian vector bundle, the coordinate of a section `σ`
in the frame `(e, J e)` is `C^n` at every point where `J`, `e` and `σ` are. -/
theorem ContMDiffAt.frameCoord {n : ℕ∞ω} [IsContMDiffRiemannianBundle I n F V]
    (hJ : ContMDiffAt I (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)) x)
    (he : CMDiffAt n (T% e) x) (hσ : CMDiffAt n (T% σ) x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) n (fun y ↦ TauCeti.frameCoord (J y) (e y) (σ y)) x := by
  have h₁ : ContMDiffAt I 𝓘(ℝ) n (fun y ↦ inner ℝ (e y) (σ y)) x := he.inner_bundle hσ
  have h₂ : ContMDiffAt I 𝓘(ℝ) n (fun y ↦ inner ℝ (J y (e y)) (σ y)) x :=
    (hJ.clm_bundle_apply he).inner_bundle hσ
  exact (Complex.equivRealProdCLM.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp x
    (h₁.prodMk_space h₂)).congr_of_eventuallyEq (.of_forall fun y ↦ by
      simp [frameCoord_def, Complex.equivRealProdCLM_symm_apply])

/-- For a `C^n` field `J` of endomorphisms of a Riemannian vector bundle, the coordinate of a `C^n`
section `σ` in the frame `(e, J e)` of a `C^n` section `e` is a `C^n` complex function. -/
theorem ContMDiff.frameCoord {n : ℕ∞ω} [IsContMDiffRiemannianBundle I n F V]
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (he : CMDiff n (T% e)) (hσ : CMDiff n (T% σ)) :
    ContMDiff I 𝓘(ℝ, ℂ) n fun y ↦ TauCeti.frameCoord (J y) (e y) (σ y) :=
  fun x ↦ (hJ x).frameCoord (he x) (hσ x)

/-- For a field `J` of endomorphisms of a Riemannian vector bundle, the coordinate of a section `σ`
in the frame `(e, J e)` is differentiable at every point where `J`, `e` and `σ` are. -/
theorem MDifferentiableAt.frameCoord [IsContMDiffRiemannianBundle I 1 F V]
    (hJ : MDifferentiableAt I (I.prod 𝓘(ℝ, F →L[ℝ] F))
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)) x)
    (he : MDiffAt (T% e) x) (hσ : MDiffAt (T% σ) x) :
    MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ TauCeti.frameCoord (J y) (e y) (σ y)) x :=
  (Complex.equivRealProdCLM.symm.toContinuousLinearMap.mdifferentiableAt.comp x
    ((he.inner_bundle hσ).prodMk_space ((hJ.clm_bundle_apply he).inner_bundle hσ)))
      |>.congr_of_eventuallyEq
        (.of_forall fun y ↦ by simp [frameCoord_def, Complex.equivRealProdCLM_symm_apply])

end FrameCoord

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

/-- **The derivative of a unit section of a Hermitian line** is `∇_v e = θ(v) J e` for the phase
form `θ` of `e`: the component of `∇_v e` along `e` vanishes because `e` has constant length. -/
theorem apply_eq_phaseForm_smul (hL : cov.IsHermitianLine J) {e : Π x : M, V x} {x : M}
    (he : MDiffAt (T% e) x) (he₁ : ∀ᶠ y in 𝓝 x, ‖e y‖ = 1) (v : TangentSpace I x) :
    cov e x v = cov.phaseForm J e x v • J x (e x) := by
  have h : inner ℝ (cov e x v) (e x) = (0 : ℝ) :=
    hL.isMetricCompatible.inner_apply_self_eq_zero_of_eventually_norm_eq_one he he₁ v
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
  have hz := ((hL.contMDiff x).mdifferentiableAt (by simp)).frameCoord he hσ
  have hre := Complex.reCLM.mvfderiv_comp_apply hz v
  have him := Complex.imCLM.mvfderiv_comp_apply hz v
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply, re_frameCoord,
    im_frameCoord] at hre him
  apply Complex.ext
  · simp [← hre, h₁]
  · simp [← him, h₂]

/-- **A unitary connection along a map, in a unit frame.** Let `D` be a map from a normed space,
differentiable at `w`, and let `e` be a section of a Hermitian line of length one near `D w`, with
phase form `θ` at `D w`. The coordinate of `∇_{dD(ξ)} σ` in the frame `e` is
`dz(ξ) + i (D^*θ)(ξ) z` for the coordinate `z` of `σ ∘ D`: the connection `d + i D^*θ` on the
trivial line computes the pullback of `∇`. -/
theorem frameCoord_apply_mfderiv_eq_fderiv_add (hL : cov.IsHermitianLine J) {e σ : Π x : M, V x}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {D : E' → M} {w : E'}
    (he : MDiffAt (T% e) (D w)) (hσ : MDiffAt (T% σ) (D w)) (he₁ : ∀ᶠ y in 𝓝 (D w), ‖e y‖ = 1)
    (θ : RoughForm I M ℝ 1)
    (hθ : ∀ v : TangentSpace I (D w), θ (D w) ![v] = cov.phaseForm J e (D w) v)
    (hD : MDifferentiableAt 𝓘(ℝ, E') I D w) (ξ : E') :
    frameCoord (J (D w)) (e (D w)) (cov σ (D w) (mfderiv 𝓘(ℝ, E') I D w ξ)) =
      fderiv ℝ (fun w ↦ frameCoord (J (D w)) (e (D w)) (σ (D w))) w ξ +
        mpullback 𝓘(ℝ, E') I D θ w ![ξ] *
          (Complex.I * frameCoord (J (D w)) (e (D w)) (σ (D w))) := by
  have hd : fderiv ℝ (fun w ↦ frameCoord (J (D w)) (e (D w)) (σ (D w))) w ξ =
      mvfderiv I (fun y ↦ frameCoord (J y) (e y) (σ y)) (D w) (mfderiv 𝓘(ℝ, E') I D w ξ) := by
    have hz := ((hL.contMDiff (D w)).mdifferentiableAt (by simp)).frameCoord he hσ
    refine Eq.trans ?_ (mvfderiv_comp_apply w hz hD ξ)
    -- Mathlib identifies the tangent spaces of `E'` definitionally with `E'`.
    rw [mvfderiv_eq_fderiv]
    rfl
  rw [hL.frameCoord_apply_eq_mvfderiv_add he hσ he₁, hd,
    (mpullback_apply_one D θ w ξ).trans (hθ _)]

/-- **The curvature form pulled back along a map, in a unit frame.** Let `e` be a section of a
Hermitian line of length one on an open set `U`, with phase form `θ`, and let `D` be a map from a
normed space, `C²` at a point `w` with `D w ∈ U`. The exterior derivative of the pulled-back
connection form `D^*θ` at `w` is the pullback of the curvature form. -/
theorem extDeriv_mpullback_eq_lineCurvatureForm [ContMDiffCovariantDerivative cov ∞]
    [FiniteDimensional ℝ E] [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hL : cov.IsHermitianLine J) {e : Π x : M, V x} (he : CMDiff ∞ (T% e)) {U : Set M}
    (hU : IsOpen U) (he₁ : ∀ y ∈ U, ‖e y‖ = 1) (θ : SmoothForm I M ℝ 1)
    (hθ : ∀ x (v : TangentSpace I x), θ.val x ![v] = cov.phaseForm J e x v) {D : E' → M} {w : E'}
    (hD : ContMDiffAt 𝓘(ℝ, E') I 2 D w) (hDU : D w ∈ U) (v₁ v₂ : E') :
    extDeriv (mpullback 𝓘(ℝ, E') I D θ.val) w ![v₁, v₂] =
      cov.lineCurvatureForm J (D w) ![mfderiv 𝓘(ℝ, E') I D w v₁, mfderiv 𝓘(ℝ, E') I D w v₂] := by
  have h := extDerivWithin_mpullbackWithin (φ := θ.val) hD.contMDiffWithinAt uniqueDiffOn_univ
    (by simp) (Set.mem_univ w) ((θ.contMDiff _).mdifferentiableAt (by simp))
  rw [mpullbackWithin_univ, mpullbackWithin_univ] at h
  rw [(congrFun (extDerivWithin_univ _) w).symm.trans h,
    hL.lineCurvatureForm_eq_mextDeriv he hU he₁ θ hθ hDU]
  exact mpullback_apply_pair D (mextDeriv θ.val) w v₁ v₂

end CovariantDerivative.IsHermitianLine
