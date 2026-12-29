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
import TauCeti.Analysis.Complex.Wirtinger.Similarity.Hurwitz
import TauCeti.Analysis.PDE.SeibergWitten.HolomorphicGauge
import TauCeti.Analysis.PDE.SeibergWitten.RadialGauge
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.UnitFrame
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection.Contractible
import TauCeti.Geometry.Symplectic.Manifold.UnitaryDarboux.Disc

/-!
# Slicing by nearly pseudoholomorphic discs

Let `M` be a closed manifold with an orthogonal almost complex structure `J` whose Kähler form is
closed, and let `(V, J_V)` be a Hermitian line over `M`. At a large parameter `r`, a solution of
the Seiberg–Witten equations gives a unitary connection `∇` on `V` with curvature `O(r)` and a
section `α` with `|∇α| = O(√r)`, while `∂bar_∇ α` is only `O(1)`: at the scale `1 / √r` the section
is nearly holomorphic. This file reduces questions about `α` on balls of radius `O(1 / √r)` to
functions of one complex variable, by restricting `α` to discs.

* **Discs.** Any two points at distance at most `R σ`, with `σ` small, lie on a disc of size `σ`
  whose differential fails to be complex linear only by `O(σ²)`
  (`TauCeti.exists_forall_exists_disc_norm_mfderiv_sub_le`). The discs are complex lines in unitary
  Darboux charts, so no pseudoholomorphic curves have to be constructed.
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
* `TauCeti.SeibergWitten.exists_forall_norm_le_of_forall_mem_ball_ne_zero`: the statement on balls
  of radius `R / √r` in a closed manifold.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4.
-/

public section

open Bundle Complex CovariantDerivative Filter Metric Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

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
  {θ : SmoothForm I M ℝ 1} {D : ℂ → M} {b : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {w : ℂ}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **The covariant derivative along a map in a unit frame.** Let `e` be a section of length one on
an open set `U`, with phase form `θ`. The coordinate of a section `α` along `D`, differentiated with
the pulled-back connection form `D^*θ`, is the coordinate of `∇α ∘ dD`. -/
private theorem covariantDeriv_frameCoord_comp (hL : cov.IsHermitianLine JV) {α : Π x : M, V x}
    (hα : CMDiff ∞ (T% α)) (he : CMDiff ∞ (T% e)) (hU : IsOpen U) (he₁ : ∀ y ∈ U, ‖e y‖ = 1)
    (hθ : ∀ x (v : TangentSpace I x), θ.val x ![v] = cov.phaseForm JV e x v)
    (hb : b = mpullback 𝓘(ℝ, ℂ) I D θ.val) (hD : MDifferentiableAt 𝓘(ℝ, ℂ) I D w)
    (hDU : D w ∈ U) (ξ : ℂ) :
    covariantDeriv b (fun w ↦ frameCoord (JV (D w)) (e (D w)) (α (D w))) w ξ =
      frameCoord (JV (D w)) (e (D w)) (cov α (D w) (mfderiv 𝓘(ℝ, ℂ) I D w ξ)) := by
  have hz := hL.contMDiff_frameCoord he hα
  have hbξ : b w (fun _ ↦ ξ) = cov.phaseForm JV e (D w) (mfderiv 𝓘(ℝ, ℂ) I D w ξ) := by
    rw [hb, ← hθ, ← Matrix.cons_fin_one ξ ![]]
    exact mpullback_apply_one D θ.val w ξ
  have hd : fderiv ℝ (fun w ↦ frameCoord (JV (D w)) (e (D w)) (α (D w))) w ξ =
      mvfderiv I (fun y ↦ frameCoord (JV y) (e y) (α y)) (D w) (mfderiv 𝓘(ℝ, ℂ) I D w ξ) := by
    refine Eq.trans ?_ (mvfderiv_comp_apply w (hz.mdifferentiableAt (by simp)) hD ξ)
    -- Mathlib identifies the tangent spaces of `ℂ` definitionally with `ℂ`.
    rw [mvfderiv_eq_fderiv]
    rfl
  rw [hL.frameCoord_apply_eq_mvfderiv_add (he.mdifferentiableAt (by simp))
    (hα.mdifferentiableAt (by simp)) (eventually_of_mem (hU.mem_nhds hDU) he₁),
    covariantDeriv_apply, hd, hbξ, real_smul, smul_eq_mul]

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
    b = mpullback 𝓘(ℝ, ℂ) I D θ.val := ⟨_, rfl⟩
  have hDp (p : ℂ) (hp : p ∈ ball 0 R) := hD.contMDiffAt (isOpen_ball.mem_nhds hp)
  have hcov (p : ℂ) (hp : p ∈ ball 0 R) := covariantDeriv_frameCoord_comp hL hα he hU he₁ hθ hb
    ((hDp p hp).mdifferentiableAt (by simp)) (hDU hp)
  rw [← hnorm (hDU (closedBall_subset_ball hR' hw))]
  refine h b (fun w ↦ frameCoord (JV (D w)) (e (D w)) (α (D w))) (fun p hp ↦ ?_) ?_ (fun p hp ↦ ?_)
    (fun p hp ↦ (hnorm (hDU hp) _).trans_le (hN p hp)) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    ((hnorm (hDU (mem_ball_self hR)) _).trans_le h₀) w hw
  · have h₁ := (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
      (ContMDiffOn.mpullbackWithin_form (θ.contMDiff.contMDiffOn (s := univ))
        hD (by simp) (mapsTo_univ _ _) isOpen_ball.uniqueMDiffOn p hp)).of_le (m := 2) (by simp)
    have h₂ (q : ℂ) (hq : q ∈ ball 0 R) :
        b q = mpullbackWithin 𝓘(ℝ, ℂ) I D (ball 0 R) θ.val q := by
      rw [hb, mpullbackWithin_eq_mpullback (isOpen_ball.uniqueMDiffOn q hq)
        ((hDp q hq).mdifferentiableAt (by simp))]
    exact h₁.congr h₂ (h₂ p hp)
  · exact (((hL.contMDiff_frameCoord he hα).contMDiffOn (s := univ)).comp hD
      (mapsTo_univ _ _)).contDiffOn.of_le (by simp)
  · refine (extDeriv b p).opNorm_le_bound (le_max_right _ _) fun v ↦ ?_
    have hv := hL.extDeriv_mpullback_eq_lineCurvatureForm he hU he₁ θ hθ
      ((hDp p hp).of_le (by simp)) (hDU hp) (v 0) (v 1)
    rw [← hb, show ![v 0, v 1] = v from FinVec.etaExpand_eq v] at hv
    rw [hv, Fin.prod_univ_two, ← mul_assoc, Real.norm_eq_abs]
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

/-! ### Balls in a closed manifold -/

section Global

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {J : SmoothAlmostComplexStructure I M}
  (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
  (hω : (J.kahlerTwoForm hJ).IsClosed)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

include hω

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  (JV : Π x : M, V x →L[ℝ] V x)

/-- **A section that is small but nonzero near a point is small on balls.** Let `(V, J_V)` be a
Hermitian line over a closed almost Hermitian manifold `M` with closed Kähler form. Fix `K ≥ 0` and
`N`, radii `ρ > 0` and `R ≥ 0`, and `δ > 0`. There are `ε > 0` and `r₀ ≥ 1` such that for every
`r ≥ r₀`, every unitary connection `∇` on `V` with curvature at most `K r` and every smooth
section `α` with `|α| ≤ N`, `|∇α| ≤ K √r` and `|∂bar_∇ α| ≤ K`: if `α` has no zeros at distance
less than `ρ / √r` from `z` and `|α(z)| ≤ ε`, then `|α| ≤ δ` on the closed ball of radius `R / √r`
about `z`. -/
theorem exists_forall_norm_le_of_forall_mem_ball_ne_zero {K ρ R δ : ℝ} (N : ℝ) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ ε > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r →
      ∀ (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞],
      cov.IsHermitianLine JV → ∀ α : Π x : M, V x, CMDiff ∞ (T% α) →
      (∀ y (u v : TangentSpace I y), |cov.lineCurvatureForm JV y ![u, v]| ≤ K * r * ‖u‖ * ‖v‖) →
      (∀ y, ‖α y‖ ≤ N) → (∀ y, ‖cov α y‖ ≤ K * √r) → (∀ y, ‖cov.covariantDBar JV J α y‖ ≤ K) →
      ∀ z, (∀ y ∈ ball z (ρ / √r), α y ≠ 0) → ‖α z‖ ≤ ε →
        ∀ y ∈ closedBall z (R / √r), ‖α y‖ ≤ δ := by
  obtain ⟨C, hC, σ₀, hσ₀, hD⟩ := exists_forall_exists_disc_norm_mfderiv_sub_le hJ hω hR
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
