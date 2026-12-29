/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.CutoffCurrent
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.DBar
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import TauCeti.Geometry.Symplectic.Manifold.UnitaryDarboux
import TauCeti.Analysis.Complex.Wirtinger.Similarity.Hurwitz
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.PDE.SeibergWitten.HolomorphicGauge
import TauCeti.Analysis.PDE.SeibergWitten.RadialGauge
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.UnitFrame
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection.Contractible
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis

/-!
# Slicing by nearly pseudoholomorphic discs

Let `M` be a closed four-manifold with an orthogonal almost complex structure `J` whose Kähler form
is closed, and let `(V, J_V)` be a Hermitian line over `M`. At a large parameter `r`, a solution of
the Seiberg–Witten equations gives a unitary connection `∇` on `V` with curvature `O(r)` and a
section `α` with `|∇α| = O(√r)`, while `∂bar_∇ α` is only `O(1)`: at the scale `1 / √r` the section
is nearly holomorphic. This file reduces questions about `α` on balls of radius `O(1 / √r)` to
functions of one complex variable, by restricting `α` to discs.

* **Discs.** Any two points at distance at most `R σ`, with `σ` small, lie on a disc of size `σ`
  whose differential fails to be complex linear only by `O(σ²)`
  (`TauCeti.SeibergWitten.exists_forall_exists_disc_norm_mfderiv_sub_le`). The discs are complex
  lines in unitary Darboux charts, so no pseudoholomorphic curves have to be constructed.
* **Restriction.** In a unit frame along a disc of size `1 / √r`, the section `α` becomes a function
  `f` and `∇` a connection form with curvature `O(1)`. The `∂bar` operator of the pullback applied
  to `f` is `O(1 / √r)`: both `∂bar_∇ α` and the failure of complex linearity contribute at this
  order.
* **Radial gauge.** On a disc a connection form with curvature `O(1)` is `O(1)` after a change of
  gauge, so `f` satisfies a Cauchy–Riemann equation with bounded coefficients and a small error.
  Hurwitz's theorem for such functions
  (`TauCeti.exists_forall_norm_le_of_norm_conjWirtingerDeriv_sub_mul_le`) applies.

The conclusion is that a section which is very small at `z` and has no zero within `ρ / √r` of `z`
is small on the whole ball of radius `R / √r` about `z`, for any prescribed `R`.

## Main results

* `TauCeti.SeibergWitten.exists_forall_norm_le_of_norm_covariantDBar_le`: the statement for a
  connection form with bounded curvature on a disc.
* `TauCeti.SeibergWitten.exists_forall_exists_disc_norm_mfderiv_sub_le`: nearly pseudoholomorphic
  discs through nearby points.
* `TauCeti.SeibergWitten.exists_forall_norm_le_of_forall_mem_ball_ne_zero`: the statement on balls
  of radius `R / √r` in a closed four-manifold.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4.
-/

public section

open Bundle Complex CovariantDerivative Filter Metric Module Set
open scoped ContDiff Manifold NNReal RealInnerProductSpace Topology

noncomputable section

namespace TauCeti.SeibergWitten

/-- **A nearly holomorphic section with bounded curvature.** Given radii `R' < R` and `ρ > 0`,
bounds `C` and `M`, and `δ > 0`, there is `ε > 0` with the following property. Let `b` be a `C²`
connection form on the disc `|z| < R` with `‖db‖ ≤ C` and `f` a `C¹` section with `‖f‖ ≤ M` and
`‖∂bar_a f (1)‖ ≤ ε` for `a = i b`. If `f` has no zeros on `|z| < ρ` and `‖f 0‖ ≤ ε`, then
`‖f‖ ≤ δ` on `|z| ≤ R'`.

No bound on `b` itself is needed: in the radial gauge `b` is bounded by its curvature. -/
theorem exists_forall_norm_le_of_norm_covariantDBar_le {R R' ρ : ℝ} (C M : ℝ) {δ : ℝ}
    (hR' : R' < R) (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (b : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) (f : ℂ → ℂ), ContDiffOn ℝ 2 b (ball 0 R) →
      ContDiffOn ℝ 1 f (ball 0 R) → (∀ z ∈ ball 0 R, ‖extDeriv b z‖ ≤ C) →
      (∀ z ∈ ball 0 R, ‖f z‖ ≤ M) →
      (∀ z ∈ ball 0 R, ‖covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b f z 1‖ ≤ ε) →
      (∀ z ∈ ball 0 ρ, f z ≠ 0) → ‖f 0‖ ≤ ε → ∀ z ∈ closedBall 0 R', ‖f z‖ ≤ δ := by
  obtain ⟨ε, hε, h⟩ :=
    exists_forall_norm_le_of_norm_conjWirtingerDeriv_sub_mul_le (C * R) M hR' hρ hδ
  refine ⟨ε, hε, fun b f hb hf hC hM hfε hne hf₀ z hz ↦ ?_⟩
  have hR : 0 < R := (dist_nonneg.trans (mem_closedBall.1 hz)).trans_lt hR'
  have hs : StarConvex ℝ (0 : ℂ) (ball 0 R) := (convex_ball 0 R).starConvex (mem_ball_self hR)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_ball_self hR))
  have hb₁ : ContDiffOn ℝ 1 b (ball 0 R) := hb.of_le (by norm_num)
  -- Pass to the radial gauge, where the connection form is `c`, with `‖c‖ ≤ C R`.
  set c := poincareHomotopy 0 (extDeriv b)
  set u : ℂ → ℂ := fun w ↦ cexp (radialPhase 0 b w * I)
  have hu (w : ℂ) : ‖u w‖ = 1 := norm_exp_ofReal_mul_I _
  have hu₁ : ContDiffOn ℝ 1 u (ball 0 R) :=
    ((ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_radialPhase hs isOpen_ball hb₁)).mul
      contDiffOn_const).cexp
  have hc : ContDiffOn ℝ 1 c (ball 0 R) := hs.contDiffOn_poincareHomotopy isOpen_ball
    (contDiffOn_extDeriv hb isOpen_ball (by norm_num))
  have hcC (w : ℂ) (hw : w ∈ ball 0 R) : ‖c w‖ ≤ C * R := by
    refine (norm_poincareHomotopy_le (n := 1) (B := C) fun y hy ↦
      hC y (hs.segment_subset hw hy)).trans ?_
    have hw' : ‖w - 0‖ ≤ R := by simpa using (mem_ball_zero_iff.1 hw).le
    calc C * ‖w - 0‖ / ((1 : ℕ) + 1) ≤ C * ‖w - 0‖ := div_le_self (by positivity) (by simp)
      _ ≤ C * R := by gcongr
  have hdbar (w : ℂ) (hw : w ∈ ball 0 R) : conjWirtingerDeriv (fun w ↦ u w * f w) w 1 -
      -connectionZeroOneForm c w 1 * (u w * f w) =
        u w * covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b f w 1 := by
    have hfw : DifferentiableAt ℝ f w :=
      (hf.differentiableOn one_ne_zero w hw).differentiableAt (isOpen_ball.mem_nhds hw)
    rw [neg_mul, sub_neg_eq_add, ← covariantDBar_ofComplexModule_apply]
    simp only [covariantDBar_apply]
    rw [covariantDeriv_poincareHomotopy_exp_mul hs isOpen_ball hb₁ hfw hw]
    simp only [smul_apply, smul_eq_mul, u]
    ring
  have key := h 0 (fun w ↦ u w * f w) (fun w ↦ -connectionZeroOneForm c w 1) (hu₁.mul hf)
    (contDiffOn_connectionZeroOneForm_apply hc 1).neg
    (fun w hw ↦ by
      rw [norm_neg]
      simpa using (norm_connectionZeroOneForm_apply_le c w 1).trans (by simpa using hcC w hw))
    (fun w hw ↦ by simpa [hu] using hM w hw)
    (fun w hw ↦ by rw [hdbar w hw, norm_mul, hu, one_mul]; exact hfε w hw)
    (fun w hw ↦ mul_ne_zero (exp_ne_zero _) (hne w hw)) (by simpa [hu] using hf₀) z hz
  simpa [hu] using key

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {JV : Π x : M, V x →L[ℝ] V x}

section Frame

variable {cov : _root_.CovariantDerivative I F V} {e : Π x : M, V x} {U : Set M}
  {θ : SmoothForm I M ℝ 1} {D : ℂ → M} {s : Set ℂ}
  {b : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {w : ℂ}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **The covariant derivative along a map in a unit frame.** Let `e` be a section of length one on
an open set `U`, with phase form `θ`. The coordinate of a section `α` along `D`, differentiated with
the pulled-back connection form `D^*θ`, is the coordinate of `∇α ∘ dD`. -/
private theorem covariantDeriv_frameCoord_comp (hL : cov.IsHermitianLine JV) {α : Π x : M, V x}
    (hα : CMDiff ∞ (T% α)) (he : CMDiff ∞ (T% e)) (hU : IsOpen U) (he₁ : ∀ y ∈ U, ‖e y‖ = 1)
    (hθ : ∀ x (v : TangentSpace I x), θ.val x ![v] = cov.phaseForm JV e x v)
    (hb : b = mpullbackWithin 𝓘(ℝ, ℂ) I D s θ.val) (hs : IsOpen s)
    (hw : w ∈ s) (hD : MDifferentiableAt 𝓘(ℝ, ℂ) I D w) (hDU : D w ∈ U) (ξ : ℂ) :
    covariantDeriv b (fun w ↦ frameCoord (JV (D w)) (e (D w)) (α (D w))) w ξ =
      frameCoord (JV (D w)) (e (D w)) (cov α (D w) (mfderiv 𝓘(ℝ, ℂ) I D w ξ)) := by
  have hz := hL.contMDiff_frameCoord he hα
  have hbξ : b w (fun _ ↦ ξ) = cov.phaseForm JV e (D w) (mfderiv 𝓘(ℝ, ℂ) I D w ξ) := by
    rw [hb, ← hθ, ← mfderivWithin_of_isOpen hs hw]
    exact (mpullbackWithin_apply (I := 𝓘(ℝ, ℂ)) D s θ.val w fun _ ↦ ξ).trans
      (congrArg _ (List.ofFn_inj.1 rfl))
  have hd : fderiv ℝ (fun w ↦ frameCoord (JV (D w)) (e (D w)) (α (D w))) w ξ =
      mvfderiv I (fun y ↦ frameCoord (JV y) (e y) (α y)) (D w) (mfderiv 𝓘(ℝ, ℂ) I D w ξ) := by
    refine Eq.trans ?_ (mvfderiv_comp_apply w (hz.mdifferentiableAt (by simp)) hD ξ)
    -- Mathlib identifies the tangent spaces of `ℂ` definitionally with `ℂ`.
    rw [mvfderiv_eq_fderiv]
    rfl
  rw [hL.frameCoord_apply_eq_mvfderiv_add (he.mdifferentiableAt (by simp))
    (hα.mdifferentiableAt (by simp)) (eventually_of_mem (hU.mem_nhds hDU) he₁),
    covariantDeriv_apply, hd, hbξ, real_smul, smul_eq_mul]

/-- **The curvature along a map in a unit frame.** In the setting of
`covariantDeriv_frameCoord_comp`, the exterior derivative of the pulled-back connection form is the
pullback of the curvature form. -/
private theorem extDeriv_mpullbackWithin_eq_lineCurvatureForm [ContMDiffCovariantDerivative cov ∞]
    (hL : cov.IsHermitianLine JV) (he : CMDiff ∞ (T% e)) (hU : IsOpen U)
    (he₁ : ∀ y ∈ U, ‖e y‖ = 1)
    (hθ : ∀ x (v : TangentSpace I x), θ.val x ![v] = cov.phaseForm JV e x v)
    (hb : b = mpullbackWithin 𝓘(ℝ, ℂ) I D s θ.val) (hs : IsOpen s)
    (hw : w ∈ s) (hD : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ D s) (hDU : D w ∈ U) (v : Fin 2 → ℂ) :
    extDeriv b w v = cov.lineCurvatureForm JV (D w)
      ![mfderiv 𝓘(ℝ, ℂ) I D w (v 0), mfderiv 𝓘(ℝ, ℂ) I D w (v 1)] := by
  have h₁ := extDerivWithin_mpullbackWithin (φ := θ.val) ((hD w hw).of_le (by simp))
    hs.uniqueDiffOn (subset_closure (by rwa [hs.interior_eq])) hw
    ((θ.contMDiff _).mdifferentiableAt (by simp))
  subst hb
  rw [hL.lineCurvatureForm_eq_mextDeriv he hU he₁ θ hθ hDU, ← mfderivWithin_of_isOpen hs hw]
  refine (congrArg (fun L ↦ L v) ((extDerivWithin_of_isOpen hs hw).symm.trans h₁)).trans ?_
  refine (mpullbackWithin_apply (I := 𝓘(ℝ, ℂ)) D s (mextDeriv θ.val) w v).trans ?_
  congr 1
  ext i
  fin_cases i <;> rfl

end Frame

/-- **A nearly holomorphic section of a Hermitian line along a disc.** The case of
`exists_forall_norm_le_of_norm_covariantDBar_le` for the pullback of a section `α` of a Hermitian
line over `M` along a smooth map `D` from the disc `|w| < R` to `M`, in a frame `e` of length one on
an open set containing the image. The bound `C` is one for the pulled-back curvature form, and the
hypothesis on `∇α` says that `∇α ∘ dD` is complex linear up to an error `2 ε`. -/
private theorem exists_forall_norm_comp_le_of_norm_apply_add_le {R R' ρ : ℝ} (C N : ℝ) {δ : ℝ}
    (hR' : R' < R) (hρ : 0 < ρ) (hρR : ρ ≤ R) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞],
      cov.IsHermitianLine JV → ∀ α e : Π x : M, V x, CMDiff ∞ (T% α) → CMDiff ∞ (T% e) →
      ∀ U : Set M, IsOpen U → (∀ y ∈ U, ‖e y‖ = 1) →
      ∀ D : ℂ → M, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ D (ball 0 R) → MapsTo D (ball 0 R) U →
      (∀ w ∈ ball 0 R, ∀ ξ η : ℂ, |cov.lineCurvatureForm JV (D w)
        ![mfderiv 𝓘(ℝ, ℂ) I D w ξ, mfderiv 𝓘(ℝ, ℂ) I D w η]| ≤ C * ‖ξ‖ * ‖η‖) →
      (∀ w ∈ ball 0 R, ‖α (D w)‖ ≤ N) →
      (∀ w ∈ ball 0 R, ‖cov α (D w) (mfderiv 𝓘(ℝ, ℂ) I D w (1 : ℂ)) +
        JV (D w) (cov α (D w) (mfderiv 𝓘(ℝ, ℂ) I D w Complex.I))‖ ≤ 2 * ε) →
      (∀ w ∈ ball 0 ρ, α (D w) ≠ 0) → ‖α (D 0)‖ ≤ ε → ∀ w ∈ closedBall 0 R', ‖α (D w)‖ ≤ δ := by
  obtain ⟨ε, hε, h⟩ := exists_forall_norm_le_of_norm_covariantDBar_le (max C 0) N hR' hρ hδ
  refine ⟨ε, hε, fun cov _ hL α e hα he U hU he₁ D hD hDU hC hN hbar hne h₀ w hw ↦ ?_⟩
  have hR : 0 < R := (dist_nonneg.trans (mem_closedBall.1 hw)).trans_lt hR'
  obtain ⟨θ, hθ⟩ := cov.exists_smoothForm_eq_phaseForm JV e hL.contMDiff he
  have hnorm {y : M} (hy : y ∈ U) (v : V y) : ‖frameCoord (JV y) (e y) v‖ = ‖v‖ := by
    rw [norm_frameCoord (hL.inner_apply_left y) (hL.apply_apply y) (hL.finrank_fiber y), he₁ y hy,
      one_mul]
  -- The connection form in the frame `e`, pulled back along `D`.
  obtain ⟨b, hb⟩ : ∃ b : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ,
    b = mpullbackWithin 𝓘(ℝ, ℂ) I D (ball 0 R) θ.val := ⟨_, rfl⟩
  have hcov (p : ℂ) (hp : p ∈ ball 0 R) := covariantDeriv_frameCoord_comp hL hα he hU he₁ hθ hb
    isOpen_ball hp ((hD.contMDiffAt (isOpen_ball.mem_nhds hp)).mdifferentiableAt (by simp)) (hDU hp)
  rw [← hnorm (hDU (closedBall_subset_ball hR' hw))]
  refine h b (fun w ↦ frameCoord (JV (D w)) (e (D w)) (α (D w))) (fun p hp ↦ ?_) ?_ (fun p hp ↦ ?_)
    (fun p hp ↦ (hnorm (hDU hp) _).trans_le (hN p hp)) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    ((hnorm (hDU (mem_ball_self hR)) _).trans_le h₀) w hw
  · subst hb
    exact (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
      (ContMDiffOn.mpullbackWithin_form (θ.contMDiff.contMDiffOn (s := univ))
        hD (by simp) (mapsTo_univ _ _) isOpen_ball.uniqueMDiffOn p hp)).of_le (by simp)
  · exact (((hL.contMDiff_frameCoord he hα).contMDiffOn (s := univ)).comp hD
      (mapsTo_univ _ _)).contDiffOn.of_le (by simp)
  · refine (extDeriv b p).opNorm_le_bound (le_max_right _ _) fun v ↦ ?_
    rw [extDeriv_mpullbackWithin_eq_lineCurvatureForm hL he hU he₁ hθ hb isOpen_ball hp hD (hDU hp),
      Fin.prod_univ_two, ← mul_assoc, Real.norm_eq_abs]
    exact (hC p hp _ _).trans (by gcongr; exact le_max_left _ _)
  · rw [covariantDBar_apply, hcov p hp, hcov p hp, AlmostComplexStructure.ofComplexModule_apply,
      smul_eq_mul, mul_one, ← frameCoord_apply_right (hL.inner_apply_left _) (hL.apply_apply _),
      ← frameCoord_add_right, norm_div, hnorm (hDU hp), Complex.norm_ofNat, div_le_iff₀' two_pos]
    exact hbar p hp
  · rw [← norm_ne_zero_iff, hnorm (hDU (ball_subset_ball hρR hp)), norm_ne_zero_iff]
    exact hne p hp

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- If `∇α` and `∂bar_∇ α` are bounded at a point, `∇α` is complex linear up to a small error on
tangent vectors `v` and `v'` with `v'` near `J v`:
`∇_v α + J ∇_{v'} α = 2 ∂bar_∇ α (v) + J ∇_{v' - J v} α`. -/
private theorem norm_apply_add_apply_le [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I M} {cov : _root_.CovariantDerivative I F V}
    (hL : cov.IsHermitianLine JV) {α : Π x : M, V x} {y : M} {A B a c : ℝ}
    (hA : ‖cov α y‖ ≤ A) (hB : ‖cov.covariantDBar JV J α y‖ ≤ B) {v v' : TangentSpace I y}
    (hv : ‖v‖ ≤ a) (hv' : ‖v' - J y v‖ ≤ c) :
    ‖cov α y v + JV y (cov α y v')‖ ≤ A * c + 2 * B * a := by
  have hsplit : cov α y v + JV y (cov α y v') =
      JV y (cov α y (v' - J y v)) + (2 : ℝ) • cov.covariantDBar JV J α y v := by
    rw [cov.covariantDBar_apply, map_sub, map_sub]
    module
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [hL.norm_apply]
    exact (cov α y).le_of_opNorm_le_of_le hA hv'
  · rw [norm_smul, Real.norm_ofNat, mul_assoc]
    gcongr
    exact (cov.covariantDBar JV J α y).le_of_opNorm_le_of_le hB hv

end Manifold

/-! ### Discs in a unitary Darboux chart -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {J₀ : AlmostComplexStructure W}
  {e : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞} {S : W → W →L[ℝ] W}

/-- The real-linear map `s + i t ↦ s p + t J₀ p` onto the complex line through `p`. -/
private def lineMap₀ (J₀ : AlmostComplexStructure W) (p : W) : ℂ →L[ℝ] W :=
  reCLM.smulRight p + imCLM.smulRight (J₀ p)

private theorem lineMap₀_apply (p : W) (w : ℂ) : lineMap₀ J₀ p w = w.re • p + w.im • J₀ p := by
  simp [lineMap₀]

private theorem norm_lineMap₀ (hJ₀ : ∀ u v, ⟪J₀ u, J₀ v⟫ = ⟪u, v⟫) (p : W) (w : ℂ) :
    ‖lineMap₀ J₀ p w‖ = ‖w‖ * ‖p‖ := by
  have h := norm_smul_add_smul_apply_sq_of_skew_of_sq_neg_id (f := J₀)
    (fun a b ↦ by rw [← hJ₀ a (J₀ b), J₀.apply_apply, inner_neg_right, neg_neg])
    J₀.apply_apply w.re w.im p
  rw [← abs_of_nonneg (norm_nonneg (lineMap₀ J₀ p w)), ← abs_of_nonneg (by positivity :
    0 ≤ ‖w‖ * ‖p‖), ← sq_eq_sq_iff_abs_eq_abs, lineMap₀_apply, h, mul_pow, Complex.sq_norm,
    Complex.normSq_apply]
  ring

/-- A linear map `A` near the identity carries the complex line through `p` to a nearly complex
line. -/
private theorem norm_apply_lineMap₀_le (hJ₀ : ∀ u v, ⟪J₀ u, J₀ v⟫ = ⟪u, v⟫) {A : W →L[ℝ] W} {a : ℝ}
    (hA : ‖A - 1‖ ≤ a) (p : W) :
    (∀ ξ, ‖A (lineMap₀ J₀ p ξ)‖ ≤ (1 + a) * ‖p‖ * ‖ξ‖) ∧
      ‖A (lineMap₀ J₀ p Complex.I) - J₀ (A (lineMap₀ J₀ p 1))‖ ≤ 2 * a * ‖p‖ := by
  have hA₀ (u : W) : (A - 1) u = A u - u := rfl
  have hA₁ (u : W) : ‖(A - 1) u‖ ≤ a * ‖u‖ := (A - 1).le_of_opNorm_le hA u
  refine ⟨fun ξ ↦ ?_, ?_⟩
  · calc ‖A (lineMap₀ J₀ p ξ)‖ = ‖lineMap₀ J₀ p ξ + (A - 1) (lineMap₀ J₀ p ξ)‖ := by
          rw [hA₀, add_sub_cancel]
      _ ≤ ‖lineMap₀ J₀ p ξ‖ + a * ‖lineMap₀ J₀ p ξ‖ :=
          (norm_add_le _ _).trans (by gcongr; exact hA₁ _)
      _ = _ := by rw [norm_lineMap₀ hJ₀]; ring
  · have h1 : lineMap₀ J₀ p 1 = p := by simp [lineMap₀_apply]
    have hI : lineMap₀ J₀ p Complex.I = J₀ p := by simp [lineMap₀_apply]
    have hJn (u : W) : ‖J₀ u‖ = ‖u‖ := by
      rw [@norm_eq_sqrt_real_inner W, hJ₀, ← norm_eq_sqrt_real_inner]
    calc ‖A (lineMap₀ J₀ p Complex.I) - J₀ (A (lineMap₀ J₀ p 1))‖
        = ‖(A - 1) (J₀ p) - J₀ ((A - 1) p)‖ := by
          rw [h1, hI, hA₀, hA₀, map_sub]
          congr 1
          abel
      _ ≤ a * ‖p‖ + a * ‖p‖ :=
          (norm_sub_le _ _).trans (add_le_add ((hA₁ _).trans_eq (by rw [hJn]))
            ((hJn _).trans_le (hA₁ _)))
      _ = _ := by ring

/-- **Complex lines in a unitary Darboux chart are nearly `J`-holomorphic.** Let `e` be a unitary
Darboux chart with coframe `S`, `‖S x - 1‖ ≤ L ‖x‖`, and let `D(s + i t) = e⁻¹(s p + t J₀ p)`. At
every `w` with `‖w‖ ≤ 2`, if the target contains the ball of radius `R > 2 ‖p‖`, then `dD` has norm
at most `(1 + L R) ‖p‖`, and `dD(i) - J dD(1)` has norm at most `4 L ‖p‖²`. -/
private theorem norm_mfderiv_symm_comp_lineMap₀_le
    (h : SmoothTwoForm.IsUnitaryDarbouxChart form J J₀ e S)
    (hg : ∀ (x : M) (u w : TangentSpace I x), ⟪u, w⟫ = form.eval₂ x u (J x w))
    (hJ₀ : ∀ u v, ⟪J₀ u, J₀ v⟫ = ⟪u, v⟫) {R : ℝ} {L : ℝ≥0} (hRe : ball 0 R ⊆ e.target)
    (hS : ∀ x ∈ e.target, ‖S x - 1‖ ≤ L * ‖x‖) {p : W} {w : ℂ} (hw : ‖w‖ ≤ 2)
    (hpR : 2 * ‖p‖ < R) :
    (∀ ξ : ℂ, ‖mfderiv 𝓘(ℝ, ℂ) I (fun w ↦ e.symm (lineMap₀ J₀ p w)) w ξ‖ ≤
      (1 + L * R) * ‖p‖ * ‖ξ‖) ∧
    ‖mfderiv 𝓘(ℝ, ℂ) I (fun w ↦ e.symm (lineMap₀ J₀ p w)) w Complex.I -
      J _ (mfderiv 𝓘(ℝ, ℂ) I (fun w ↦ e.symm (lineMap₀ J₀ p w)) w (1 : ℂ))‖ ≤
      4 * L * ‖p‖ ^ 2 := by
  set x := lineMap₀ J₀ p w
  have hx : ‖x‖ ≤ 2 * ‖p‖ := (norm_lineMap₀ hJ₀ p w).trans_le (by gcongr)
  have hxt : x ∈ e.target := hRe (mem_ball_zero_iff.2 (hx.trans_lt hpR))
  have hy : e.symm x ∈ e.source := e.map_target hxt
  have hxy : e (e.symm x) = x := e.right_inv hxt
  obtain ⟨T, hT, hTJ⟩ := h.exists_linearIsometryEquiv hg hy
  -- Through the isometry `T`, the differential of the disc is `S x` after the linear disc.
  have hTd (ξ : ℂ) : T (mfderiv 𝓘(ℝ, ℂ) I (fun w ↦ e.symm (lineMap₀ J₀ p w)) w ξ) =
      S x (lineMap₀ J₀ p ξ) := by
    have hd := (e.symm.mdifferentiableAt (by simp) hxt).hasMFDerivAt.comp w
      (lineMap₀ J₀ p).hasFDerivAt.hasMFDerivAt
    have hdd (v : W) : mvfderiv I e (e.symm x) (mfderiv 𝓘(ℝ, W) I e.symm x v) = v := by
      rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
      exact e.mfderiv_apply_mfderiv_symm_apply (by simp) hxt v
    refine (hT _).trans ?_
    rw [hxy]
    exact congrArg (S x) ((congrArg _ (congrArg (fun A ↦ A ξ) hd.mfderiv)).trans (hdd _))
  suffices H : ∀ d : ℂ → TangentSpace I (e.symm x), (∀ ξ, T (d ξ) = S x (lineMap₀ J₀ p ξ)) →
      (∀ ξ, ‖d ξ‖ ≤ (1 + L * R) * ‖p‖ * ‖ξ‖) ∧
        ‖d Complex.I - J _ (d 1)‖ ≤ 4 * L * ‖p‖ ^ 2 from H _ hTd
  intro d hd
  obtain ⟨h₁, h₂⟩ := norm_apply_lineMap₀_le hJ₀ (hS x hxt) p
  refine ⟨fun ξ ↦ ?_, ?_⟩
  · rw [← T.norm_map, hd]
    refine (h₁ ξ).trans ?_
    gcongr
    exact (hx.trans_lt hpR).le
  · rw [← T.norm_map, map_sub, hTJ, hd, hd]
    calc _ ≤ 2 * (L * ‖x‖) * ‖p‖ := h₂
      _ ≤ 2 * (L * (2 * ‖p‖)) * ‖p‖ := by gcongr
      _ = _ := by ring

omit [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- The preimage of a closed ball in the target of a chart is compact and contractible. -/
private theorem isCompact_and_contractibleSpace_image_symm {R : ℝ} (hR : 0 ≤ R)
    [FiniteDimensional ℝ W] (hRe : closedBall 0 R ⊆ e.target) :
    IsCompact (e.symm '' closedBall 0 R) ∧ ContractibleSpace (e.symm '' closedBall 0 R) := by
  refine ⟨(isCompact_closedBall _ _).image_of_continuousOn
    (e.symm.contMDiffOn.continuousOn.mono hRe), ?_⟩
  have : ContractibleSpace (closedBall (0 : W) R) :=
    (convex_closedBall 0 R).contractibleSpace ⟨0, mem_closedBall_self hR⟩
  exact (e.symm.toOpenPartialHomeomorph.homeomorphOfImageSubsetSource hRe
    rfl).symm.contractibleSpace

end Chart

/-! ### Discs and balls in a closed four-manifold -/

section Global

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {J : SmoothAlmostComplexStructure I M}
  (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
  (hω : (J.kahlerTwoForm hJ).IsClosed) (hE : finrank ℝ E = 4)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

include hω hE

/-- **Nearly pseudoholomorphic discs through nearby points.** Let `M` be a closed four-manifold with
an orthogonal almost complex structure `J` with closed Kähler form, and fix `R ≥ 0`. There are
constants `C` and `σ₀ > 0` such that for `0 < σ ≤ σ₀` any two points `z` and `y` of `M` at distance
at most `R σ` lie on a smooth disc `D`, `D 0 = z` and `D 1 = y`, defined on `|w| < 2`, with
`dist (D w) z ≤ C σ |w|`, `‖dD‖ ≤ C σ` and `‖dD(i) - J dD(1)‖ ≤ C σ²`. The image of the disc lies
in a compact contractible subset of `M`.

The discs are complex lines through `z` in unitary Darboux charts. -/
theorem exists_forall_exists_disc_norm_mfderiv_sub_le {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∃ σ₀ > 0, ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ z, ∀ y ∈ closedBall z (R * σ),
      ∃ (D : ℂ → M) (Q : Set M), D 0 = z ∧ D 1 = y ∧ ContMDiffOn 𝓘(ℝ, ℂ) I ∞ D (ball 0 2) ∧
        IsCompact Q ∧ ContractibleSpace Q ∧ MapsTo D (ball 0 2) Q ∧ ∀ w ∈ ball 0 2,
          dist (D w) z ≤ C * σ * ‖w‖ ∧ (∀ ξ : ℂ, ‖mfderiv 𝓘(ℝ, ℂ) I D w ξ‖ ≤ C * σ * ‖ξ‖) ∧
            ‖mfderiv 𝓘(ℝ, ℂ) I D w Complex.I - J (D w) (mfderiv 𝓘(ℝ, ℂ) I D w (1 : ℂ))‖ ≤
              C * σ ^ 2 := by
  obtain ⟨J₀, h₀, h₂⟩ := (EuclideanSpace.basisFun (Fin 4) ℝ).exists_almostComplexStructure_finFour
  have hJ₀ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂
  have hsymp : SmoothTwoForm.IsSymplectic (J.kahlerTwoForm hJ) :=
    ⟨hω, (J.compatible_kahlerTwoForm hJ).isNondegenerate⟩
  obtain ⟨R₁, hR₁, ρ₁, hρ₁, L, Λ, hchart⟩ := hsymp.exists_forall_isUnitaryDarbouxChart
    (J.compatible_kahlerTwoForm hJ) hJ₀ (by rw [finrank_euclideanSpace_fin, hE]) isCompact_univ
  -- In the chart, the points at distance `R σ` lie within `P σ` of the origin.
  set P : ℝ := Λ * R
  have _ : 0 ≤ P := by positivity
  refine ⟨Λ * P + (1 + L * R₁) * P + 4 * L * P ^ 2, by positivity,
    min (ρ₁ / (R + 1)) (R₁ / (4 * P + 1)), by positivity, fun σ hσ hσ₀ z y hy ↦ ?_⟩
  have hσ₁ := (le_div_iff₀ (by positivity)).1 (hσ₀.trans (min_le_left _ _))
  have hσ₂ := (le_div_iff₀ (by positivity)).1 (hσ₀.trans (min_le_right _ _))
  obtain ⟨e, S, h, hze, hz₀, hRe, hρe, he, he', hS⟩ := hchart z (mem_univ z)
  have hye : y ∈ e.source := hρe (closedBall_subset_closedBall (by linarith) hy)
  have hp : ‖e y‖ ≤ P * σ := by
    have h₁ := he.dist_le_mul y hye z hze
    rw [hz₀, dist_zero_right] at h₁
    exact h₁.trans ((mul_le_mul_of_nonneg_left hy Λ.coe_nonneg).trans_eq (mul_assoc _ _ _).symm)
  have hRe' : closedBall 0 (R₁ / 2) ⊆ e.target :=
    (closedBall_subset_ball (half_lt_self hR₁)).trans hRe
  have hsymm₀ : e.symm 0 = z := hz₀ ▸ e.left_inv hze
  have hℓ {w : ℂ} (hw : w ∈ ball 0 2) : lineMap₀ J₀ (e y) w ∈ closedBall 0 (R₁ / 2) := by
    rw [mem_closedBall_zero_iff, norm_lineMap₀ hJ₀]
    nlinarith [mem_ball_zero_iff.1 hw, norm_nonneg w, norm_nonneg (e y)]
  obtain ⟨hKc, hKcon⟩ := isCompact_and_contractibleSpace_image_symm (half_pos hR₁).le hRe'
  refine ⟨fun w ↦ e.symm (lineMap₀ J₀ (e y) w), _, by simpa using hsymm₀, ?_,
    e.symm.contMDiffOn.comp (lineMap₀ J₀ (e y)).contDiff.contMDiff.contMDiffOn
      fun w hw ↦ hRe' (hℓ hw), hKc, hKcon, fun w hw ↦ ⟨_, hℓ hw, rfl⟩, fun w hw ↦ ?_⟩
  · simpa [lineMap₀_apply] using e.left_inv hye
  obtain ⟨hd, hdJ⟩ := norm_mfderiv_symm_comp_lineMap₀_le h (J.inner_eq_eval₂_kahlerTwoForm hJ) hJ₀
    hRe hS (p := e y) (mem_ball_zero_iff.1 hw).le (by linarith)
  refine ⟨?_, fun ξ ↦ (hd ξ).trans ?_, hdJ.trans ?_⟩
  · have h₁ := he'.dist_le_mul _ (hRe' (hℓ hw)) _ (hRe' (mem_closedBall_self (by positivity)))
    rw [hsymm₀, dist_zero_right, norm_lineMap₀ hJ₀] at h₁
    calc _ ≤ Λ * (P * σ * ‖w‖) := h₁.trans (by rw [mul_comm ‖w‖]; gcongr)
      _ = Λ * P * σ * ‖w‖ := by ring
      _ ≤ _ := by gcongr; rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)
  · calc _ ≤ (1 + L * R₁) * (P * σ) * ‖ξ‖ := by gcongr
      _ = (1 + L * R₁) * P * σ * ‖ξ‖ := by ring
      _ ≤ _ := by
        gcongr
        rw [add_right_comm]
        exact le_add_of_nonneg_left (by positivity)
  · calc _ ≤ 4 * L * (P * σ) ^ 2 := by gcongr
      _ = 4 * L * P ^ 2 * σ ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  (JV : Π x : M, V x →L[ℝ] V x)

/-- **A section that is small but nonzero near a point is small on balls.** Let `(V, J_V)` be a
Hermitian line over a closed four-manifold `M` with closed Kähler form. Fix `K ≥ 0` and `N`, radii
`ρ > 0` and `R ≥ 0`, and `δ > 0`. There are `ε > 0` and `r₀ ≥ 1` such that for every `r ≥ r₀`, every
unitary connection `∇` on `V` with curvature at most `K r` and every smooth section `α` with
`|α| ≤ N`, `|∇α| ≤ K √r` and `|∂bar_∇ α| ≤ K`: if `α` has no zeros at distance less than `ρ / √r`
from `z` and `|α(z)| ≤ ε`, then `|α| ≤ δ` on the closed ball of radius `R / √r` about `z`. -/
theorem exists_forall_norm_le_of_forall_mem_ball_ne_zero {K ρ R δ : ℝ} (N : ℝ) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ ε > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r →
      ∀ (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞],
      cov.IsHermitianLine JV → ∀ α : Π x : M, V x, CMDiff ∞ (T% α) →
      (∀ y (u v : TangentSpace I y), |cov.lineCurvatureForm JV y ![u, v]| ≤ K * r * ‖u‖ * ‖v‖) →
      (∀ y, ‖α y‖ ≤ N) → (∀ y, ‖cov α y‖ ≤ K * √r) → (∀ y, ‖cov.covariantDBar JV J α y‖ ≤ K) →
      ∀ z, (∀ y ∈ ball z (ρ / √r), α y ≠ 0) → ‖α z‖ ≤ ε →
        ∀ y ∈ closedBall z (R / √r), ‖α y‖ ≤ δ := by
  obtain ⟨C, hC, σ₀, hσ₀, hD⟩ := exists_forall_exists_disc_norm_mfderiv_sub_le hJ hω hE hR
  obtain ⟨ε, hε, hdisc⟩ := exists_forall_norm_comp_le_of_norm_apply_add_le (I := I) (F := F)
    (V := V) (JV := JV) (R := 2) (R' := 1) (ρ := min 1 (ρ / (C + 1))) (K * C ^ 2) N one_lt_two
    (by positivity) ((min_le_left _ _).trans one_le_two) hδ
  -- The failure of complex linearity along the discs is `O(1 / √r)`.
  set r₁ : ℝ := max 1 (max σ₀⁻¹ (3 * K * C / (2 * ε)))
  have hr₁ : 1 ≤ r₁ := le_max_left _ _
  refine ⟨ε, hε, r₁ ^ 2, one_le_pow₀ hr₁,
    fun r hr cov _ hL α hα hcurv hN hdα hdbar z hne hz y hy ↦ ?_⟩
  have hsr : r₁ ≤ √r := Real.le_sqrt_of_sq_le hr
  have hs₀ : 0 < √r := by linarith
  have hsq : √r ^ 2 = r := Real.sq_sqrt ((sq_nonneg _).trans hr)
  set t : ℝ := (√r)⁻¹
  have ht : 0 < t := inv_pos.2 hs₀
  have hst : √r * t = 1 := mul_inv_cancel₀ hs₀.ne'
  have hr₂ : 3 * K * C ≤ √r * (2 * ε) := (div_le_iff₀ (by positivity)).1
    ((le_max_right _ _).trans ((le_max_right _ _).trans hsr))
  obtain ⟨D, Q, hD₀, hD₁, hDs, hQ, hQc, hDQ, hgeom⟩ := hD t ht (inv_le_of_inv_le₀ hσ₀
    ((le_max_left _ _).trans ((le_max_right _ _).trans hsr))) z y hy
  -- A unit frame of the line along the disc.
  obtain ⟨u, hu, U, hU, hQU, hu₁⟩ :=
    VectorBundle.exists_contMDiff_along_norm_eq_one_of_isCompact_of_contractibleSpace (F := F)
      (V := V) (by rw [hL.finrank_eq_two]; norm_num) (contMDiff_id (I := I) (M := M)) hQ
  rw [← hD₁]
  refine hdisc cov hL α u hα hu U hU hu₁ D hDs (hDQ.mono_right hQU)
    (fun w hw ξ η ↦ ?_) (fun w _ ↦ hN _) (fun w hw ↦ ?_) (fun w hw ↦ hne _ ?_) (by rwa [hD₀]) 1
    (by simp)
  · obtain ⟨-, hd, -⟩ := hgeom w hw
    have hr₀ : 0 ≤ r := hsq ▸ sq_nonneg _
    calc _ ≤ K * r * (C * t * ‖ξ‖) * (C * t * ‖η‖) :=
          (hcurv _ _ _).trans (by gcongr; exacts [hd ξ, hd η])
      _ = K * C ^ 2 * (√r * t) ^ 2 * ‖ξ‖ * ‖η‖ := by rw [mul_pow, hsq]; ring
      _ = _ := by rw [hst]; ring
  · obtain ⟨-, hd, hdJ⟩ := hgeom w hw
    refine (norm_apply_add_apply_le hL (hdα _) (hdbar _) (a := C * t)
      (by simpa using hd 1) hdJ).trans ?_
    calc _ = (√r * t) * (K * C * t) + 2 * (K * C * t) := by ring
      _ = 3 * K * C * t := by rw [hst]; ring
      _ ≤ √r * (2 * ε) * t := by gcongr
      _ = √r * t * (2 * ε) := by ring
      _ = 2 * ε := by rw [hst, one_mul]
  · have hwρ : ‖w‖ * (C + 1) < ρ := (lt_div_iff₀ (by positivity)).1
      ((mem_ball_zero_iff.1 hw).trans_le (min_le_right _ _))
    refine mem_ball.2 ((hgeom w (ball_subset_ball ((min_le_left _ _).trans one_le_two) hw)).1
      |>.trans_lt ?_)
    calc C * t * ‖w‖ ≤ ‖w‖ * (C + 1) * t := by nlinarith [mul_nonneg (norm_nonneg w) ht.le]
      _ < ρ * t := by gcongr

end Global

end TauCeti.SeibergWitten
