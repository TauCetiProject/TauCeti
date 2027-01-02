/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Positive.ConeDefect
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Support
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.Riemannian.Basic
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.PositiveCone
import TauCeti.Geometry.Manifold.Current.Coefficients
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Symplectic.JHolomorphic.AffineFrame
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.AveragedPositivity
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity

/-!
# Positivity of nearly positive forms on pseudoholomorphic discs

Let `M` be a Riemannian four-manifold with an almost complex structure `J` compatible with the
metric and the orientation `o`, and let `Θ_k` be continuous two-forms on `M` along a filter. Suppose
that

* the distances of `Θ_k` to the cone of positive `(1,1)`-forms, the cone defects
  `TauCeti.RoughForm.coneDefect J o (Θ_k)`, tend to zero in `L¹` on compact sets; and
* the currents `[Θ_k] = ∫ Θ_k ∧ ·` converge weakly to a current `T`.

Then `T` is a positive current, and its support is where the forms `Θ_k` keep a mass. The integral
of `Θ_k` over one pseudoholomorphic disc `u` need not be nearly nonnegative, since the disc is a
null set for the volume of `M`. This file shows that, for a disc centred at a point of the support
of `T`, it becomes positive after a small change of the disc: if `u(0) ∈ supp T`, then for all small
`ρ` and all `k` far along the filter there is a pseudoholomorphic disc `w` close to the rescaled
disc `z ↦ u(ρ z)` with `∫_{|z| < R} w^* Θ_k > 0`
(`TauCeti.exists_forall_eventually_exists_isPseudoholomorphicOn_integral_pos`).

In the construction of pseudoholomorphic curves from solutions of the Seiberg–Witten equations,
`Θ_k` is a multiple of the curvature of a connection, and the integral is, up to a small error, `2π`
times the number of zeros of the framing on the disc. A small change of the disc does not change
this number.

The proof reads everything in real linear coordinates of the chart at `u(0)` in which `J` is
standard at the origin, where it is the theorem
`ContDiffAt.exists_pos_forall_exists_forall_integral_pos` for nearly positive two-forms on a
complex vector space. The mass of `Θ_k` near the origin has a positive lower bound, since some test
form supported there has nonzero value under `T`, and the cone defects tend to zero.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5.
-/

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set Topology exteriorPower
open scoped ContDiff ENNReal NNReal Manifold RealInnerProductSpace

namespace TauCeti

/-- The pullback of a two-form `Θ` by a complex linear map `L` is as close to a positive
`(1,1)`-form as `Θ` is to the cone of positive forms, up to the factor `‖L‖ ^ 2`: pull back the
nearest positive form. -/
private theorem exists_positive_norm_compContinuousLinearMap_sub_le
    {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {j : AlmostComplexStructure V}
    (hj : ∀ v w, ⟪j v, j w⟫ = ⟪v, w⟫) {j' : F →L[ℝ] F} (hj' : ∀ v, j' (j' v) = -v)
    {L : F →L[ℝ] V} (hL : ∀ v, L (j' v) = j (L v)) {C : ℝ} (hC : ‖L‖ ≤ C)
    (Θ : V [⋀^Fin 2]→L[ℝ] ℝ) :
    ∃ p : F [⋀^Fin 2]→L[ℝ] ℝ, (∀ v w, p ![j' v, w] = -p ![v, j' w]) ∧ (∀ v, 0 ≤ p ![v, j' v]) ∧
      ‖Θ.compContinuousLinearMap L - p‖ ≤ C ^ 2 * infDist ((alternatingFormEquiv V 2).symm Θ)
        (j.positiveCone : Set (⋀[ℝ]^2 V)) := by
  have : 0 ≤ C := (norm_nonneg _).trans hC
  obtain ⟨η, hη, hd⟩ := (j.isClosed_positiveCone).exists_infDist_eq_dist ⟨0, zero_mem _⟩
    ((alternatingFormEquiv V 2).symm Θ)
  obtain ⟨h1, h2⟩ := AlmostComplexStructure.mem_positiveCone.1 hη
  set q := alternatingFormEquiv V 2 η
  have hq (v w : V) : q ![v, w] = ⟪η, ιMulti ℝ 2 ![v, w]⟫ := alternatingFormEquiv_apply _ _
  have hinv (v w : V) : q ![j v, j w] = q ![v, w] := by
    rw [hq, hq]
    exact (AlmostComplexStructure.lieMap_eq_zero_iff_forall_inner_ιMulti_apply hj _).1 h1 v w
  have hcomp (A : V [⋀^Fin 2]→L[ℝ] ℝ) (v w : F) :
      A.compContinuousLinearMap L ![v, w] = A ![L v, L w] := by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    ext i
    fin_cases i <;> rfl
  refine ⟨q.compContinuousLinearMap L, fun v w ↦ ?_, fun v ↦ ?_, ?_⟩
  · have h3 := hinv (j (L v)) (L w)
    have h4 := q.map_vecCons_smul (n := 1) ![j (L w)] (-1) (L v)
    have h5 : j (j (L v)) = (-1 : ℝ) • L v := by rw [← hL, ← hL, hj', map_neg, neg_one_smul]
    rw [hcomp, hcomp, hL, hL, ← h3, h5]
    exact h4.trans (by simp)
  · rw [hcomp, hL, hq]
    exact h2 _
  · have e1 : Θ.compContinuousLinearMap L - q.compContinuousLinearMap L =
        (Θ - q).compContinuousLinearMap L := by ext; rfl
    have e2 : ‖Θ - q‖ ≤ infDist ((alternatingFormEquiv V 2).symm Θ)
        (j.positiveCone : Set (⋀[ℝ]^2 V)) := by
      rw [hd, dist_eq_norm]
      refine le_trans (le_of_eq ?_) (norm_alternatingFormEquiv_le _)
      rw [map_sub, LinearEquiv.apply_symm_apply]
    rw [e1]
    refine ((Θ - q).norm_compContinuousLinearMap_le L).trans ?_
    rw [Fintype.card_fin, mul_comm]
    gcongr
/-- Small rescalings of a `C¹` map vanishing at `0` are `C¹`-small on the unit disc. -/
private theorem exists_pos_forall_rescale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : ℂ → F} {r' : ℝ} (hr' : 0 < r') (hV : ContDiffOn ℝ 1 V (ball 0 r')) (hV0 : V 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ > 0, ρ₀ ≤ 1 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∀ z ∈ ball (0 : ℂ) 1,
      ρ • z ∈ ball (0 : ℂ) r' ∧ ‖V (ρ • z)‖ < ε ∧ ‖fderiv ℝ (fun z ↦ V (ρ • z)) z‖ ≤ ε := by
  have h0 := isOpen_ball.mem_nhds (mem_ball_self hr' : (0 : ℂ) ∈ _)
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖V z‖ < ε := by
    have := (hV.continuousOn.continuousAt h0).norm
    rw [ContinuousAt, hV0, norm_zero] at this
    exact this.eventually_lt_const hε
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖fderiv ℝ V z‖ < ‖fderiv ℝ V 0‖ + 1 :=
    ((hV.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).continuousAt h0).norm
      |>.eventually_lt_const (lt_add_one _)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 ((h1.and h2).and h0)
  set B := ‖fderiv ℝ V 0‖ + 1
  have hB : 0 < B := by positivity
  refine ⟨min 1 (min r (ε / B)), by positivity, min_le_left _ _, fun ρ hρ hρ₀ z hz ↦ ?_⟩
  have hρr := hρ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρε := (le_div_iff₀ hB).1 (hρ₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hmem : ρ • z ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le]
    exact (mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 hz)).trans_le hρr
  obtain ⟨⟨h3, h4⟩, h5⟩ := h _ hmem
  refine ⟨h5, h3, ?_⟩
  rw [fderiv_comp_smul, norm_smul, Real.norm_of_nonneg hρ.le]
  exact (by gcongr : ρ * ‖fderiv ℝ V (ρ • z)‖ ≤ ρ * B).trans hρε

section Frame

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Real linear coordinates in which the almost complex structure is standard at the centre of a
chart. -/
private structure AdaptedFrame (J : SmoothAlmostComplexStructure I M) (y : M) (n : ℕ) where
  /-- The linear change of coordinates. -/
  Φ : EuclideanSpace ℂ (Fin n) ≃L[ℝ] E
  /-- The almost complex structure in the new coordinates. -/
  J' : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)
  apply_J' : ∀ x v, Φ (J' x v) = J.inChart y (extChartAt I y y + Φ x) (Φ v)
  contDiffAt_J' : ContDiffAt ℝ 1 J' 0
  J'_zero : ∀ v, J' 0 v = Complex.I • v

private theorem exists_adaptedFrame [I.Boundaryless] [FiniteDimensional ℝ E]
    (J : SmoothAlmostComplexStructure I M) (y : M) :
    ∃ n, Nonempty (AdaptedFrame J y n) := by
  have hy := mem_extChartAt_target (I := I) y
  obtain ⟨n, Φ, J', h₁, h₂, h₃, -⟩ :=
    ContDiffAt.exists_continuousLinearEquiv_euclideanSpace_of_apply_apply_eq_neg
      (m := 1)
      ((J.contDiffAt_inChart y hy).of_le (by exact_mod_cast le_top)) (J.inChart_inChart y hy)
  exact ⟨n, ⟨Φ, J', h₁, h₂, h₃⟩⟩

namespace AdaptedFrame

variable {J : SmoothAlmostComplexStructure I M} {y : M} {n : ℕ} (A : AdaptedFrame J y n)

/-- The chart point with the given coordinates. -/
private def pt (x : EuclideanSpace ℂ (Fin n)) : E := extChartAt I y y + A.Φ x

private theorem pt_zero : A.pt 0 = extChartAt I y y := by simp [pt]

private theorem continuous_pt : Continuous A.pt := continuous_const.add A.Φ.continuous

private theorem hasFDerivAt_pt (x) : HasFDerivAt A.pt (A.Φ : _ →L[ℝ] E) x :=
  A.Φ.hasFDerivAt.const_add _

/-- The derivative of the parametrization of `M` by the coordinates. -/
private def ptDeriv (x : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) →L[ℝ] TangentSpace I ((extChartAt I y).symm (A.pt x)) :=
  (mfderiv 𝓘(ℝ, E) I (extChartAt I y).symm (A.pt x)) ∘L (A.Φ : _ →L[ℝ] E)

/-- A two-form on `M` in the coordinates. -/
private def readForm (Θ : RoughForm I M ℝ 2) (x : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ :=
  (Θ.inChartAt y (A.pt x)).compContinuousLinearMap (A.Φ : _ →L[ℝ] E)

variable [I.Boundaryless]

omit [I.Boundaryless] in
private theorem J'_J' {x : EuclideanSpace ℂ (Fin n)} (hx : A.pt x ∈ (extChartAt I y).target) (v) :
    A.J' x (A.J' x v) = -v :=
  A.Φ.injective <| by
    rw [A.apply_J', A.apply_J', map_neg]
    exact J.inChart_inChart y hx _

private theorem readForm_eq (Θ : RoughForm I M ℝ 2) (x : EuclideanSpace ℂ (Fin n)) :
    A.readForm Θ x =
      (Θ ((extChartAt I y).symm (A.pt x))).compContinuousLinearMap (A.ptDeriv x) := by
  ext v
  simp only [readForm, ptDeriv, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    RoughForm.inChartAt_apply, I.range_eq_univ, mfderivWithin_univ]
  rfl

omit [I.Boundaryless] in
private theorem continuousOn_readForm {Θ : RoughForm I M ℝ 2}
    (hΘ : Continuous fun x ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) x (Θ x)) {S : Set _}
    (hS : ∀ x ∈ S, A.pt x ∈ (extChartAt I y).target) : ContinuousOn (A.readForm Θ) S := by
  have h1 : IsSmoothForm I 0 Θ := (isSmoothForm_def 0 _).2 (contMDiff_zero_iff.2 hΘ)
  have h2 : ContinuousOn (fun x ↦ Θ.inChartAt y (A.pt x)) S :=
    (h1.continuousOn_inChartAt y).comp A.continuous_pt.continuousOn hS
  have h3 : Continuous fun g : E [⋀^Fin 2]→L[ℝ] ℝ ↦
      g.compContinuousLinearMap (A.Φ : EuclideanSpace ℂ (Fin n) →L[ℝ] E) :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (A.Φ : EuclideanSpace ℂ (Fin n) →L[ℝ] E)).continuous
  exact h3.comp_continuousOn h2

/-- A map into `M` read in the coordinates. -/
private def readMap (u : ℂ → M) (z : ℂ) : EuclideanSpace ℂ (Fin n) :=
  A.Φ.symm (extChartAt I y (u z) - extChartAt I y y)

omit [I.Boundaryless] in
private theorem pt_readMap (u : ℂ → M) (z : ℂ) : A.pt (A.readMap u z) = extChartAt I y (u z) := by
  simp [pt, readMap]

omit [I.Boundaryless] in
/-- A `J`-holomorphic disc in the chart, read in the coordinates, solves the equation for `J'`. -/
private theorem contDiffOn_readMap {u : ℂ → M} {S : Set ℂ} (hS : IsOpen S)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u S)
    (hJu : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u S)
    (huS : ∀ z ∈ S, u z ∈ (extChartAt I y).source) :
    ContDiffOn ℝ 1 (A.readMap u) S ∧ ∀ z ∈ S, fderiv ℝ (A.readMap u) z 1 +
      A.J' (A.readMap u z) (fderiv ℝ (A.readMap u) z Complex.I) = 0 := by
  have h1 : ContDiffOn ℝ 1 (fun z ↦ extChartAt I y (u z)) S :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := 1)).comp hu fun z hz ↦ by
      simpa using huS z hz)
  refine ⟨A.Φ.symm.contDiff.comp_contDiffOn (h1.sub contDiffOn_const), fun z hz ↦ ?_⟩
  have hd : HasFDerivAt (A.readMap u)
      ((A.Φ.symm : E →L[ℝ] EuclideanSpace ℂ (Fin n)) ∘L fderiv ℝ (extChartAt I y ∘ u) z) z :=
    A.Φ.symm.hasFDerivAt.comp z ((((h1.contDiffAt (hS.mem_nhds hz)).differentiableAt
      one_ne_zero).hasFDerivAt).sub_const _)
  have hat : IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u z :=
    (isPseudoholomorphicOn_iff.1 hJu z hz).isPseudoholomorphicAt_of_mem_nhds (hS.mem_nhds hz)
  have h2 : fderiv ℝ (extChartAt I y ∘ u) z (Complex.I * 1) =
      J.inChart y (extChartAt I y (u z)) (fderiv ℝ (extChartAt I y ∘ u) z 1) :=
    J.fderiv_extChartAt_comp_apply_eq_inChart y hat.mdifferentiableAt.continuousAt (huS z hz) (by
      have := hat.mfderiv_apply_commute (1 : ℂ)
      rwa [AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.ofComplexModule_apply,
        smul_eq_mul] at this)
  rw [mul_one] at h2
  rw [hd.fderiv]
  apply A.Φ.injective
  rw [map_add, A.apply_J', map_zero]
  have h3 : extChartAt I y y + A.Φ (A.readMap u z) = extChartAt I y (u z) := A.pt_readMap u z
  have h4 := J.inChart_inChart y ((extChartAt I y).map_source (huS z hz))
    (fderiv ℝ (extChartAt I y ∘ u) z 1)
  have h5 (v : ℂ) : A.Φ (((A.Φ.symm : E →L[ℝ] EuclideanSpace ℂ (Fin n)) ∘L
      fderiv ℝ (extChartAt I y ∘ u) z) v) = fderiv ℝ (extChartAt I y ∘ u) z v :=
    A.Φ.apply_symm_apply _
  rw [h5, h5, h3, h2, h4, add_neg_cancel]

/-- A solution of the equation for `J'` in the coordinates gives a smooth `J`-holomorphic disc in
`M`, and the integrands of a two-form on the two discs agree. -/
private theorem isPseudoholomorphicOn_symm_comp [FiniteDimensional ℝ E]
    {w : ℂ → EuclideanSpace ℂ (Fin n)} {S : Set ℂ}
    (hS : IsOpen S) (hw : ContDiffOn ℝ 1 w S)
    (hCR : ∀ z ∈ S, fderiv ℝ w z 1 + A.J' (w z) (fderiv ℝ w z Complex.I) = 0)
    (hwS : ∀ z ∈ S, A.pt (w z) ∈ (extChartAt I y).target) :
    IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
        (fun z ↦ (extChartAt I y).symm (A.pt (w z))) S ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (fun z ↦ (extChartAt I y).symm (A.pt (w z))) S ∧
      ∀ (Θ : RoughForm I M ℝ 2), ∀ z ∈ S,
        A.readForm Θ (w z) ![fderiv ℝ w z 1, fderiv ℝ w z Complex.I] =
          Θ ((extChartAt I y).symm (A.pt (w z)))
            ![mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ (extChartAt I y).symm (A.pt (w z))) z (1 : ℂ),
              mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ (extChartAt I y).symm (A.pt (w z))) z Complex.I] := by
  have hd (z) (hz : z ∈ S) : HasFDerivAt (fun z ↦ A.pt (w z))
      ((A.Φ : EuclideanSpace ℂ (Fin n) →L[ℝ] E) ∘L fderiv ℝ w z) z :=
    (A.hasFDerivAt_pt _).comp z ((hw.contDiffAt (hS.mem_nhds hz)).differentiableAt
      one_ne_zero).hasFDerivAt
  have h1 : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
      (fun z ↦ (extChartAt I y).symm (A.pt (w z))) S := by
    refine isPseudoholomorphicOn_iff.2 fun z hz ↦
      (isPseudoholomorphicAt_extChartAt_symm_comp J y (hd z hz).differentiableAt (hwS z hz)
        ?_).isPseudoholomorphicWithinAt
    rw [(hd z hz).fderiv]
    have := congrArg A.Φ (hCR z hz)
    rw [map_add, A.apply_J', map_zero] at this
    exact this
  have h2 : ContMDiffOn 𝓘(ℝ, ℂ) I 1 (fun z ↦ (extChartAt I y).symm (A.pt (w z))) S :=
    (contMDiffOn_extChartAt_symm (n := 1) y).comp
      (contMDiffOn_iff_contDiffOn.2 ((contDiff_const.add A.Φ.contDiff).comp_contDiffOn hw)) hwS
  refine ⟨h1, h1.contMDiffOn hS h2, fun Θ z hz ↦ ?_⟩
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I y).symm (A.pt (w z)) :=
    (mdifferentiableWithinAt_extChartAt_symm (hwS z hz)).mdifferentiableAt
      (by simp [I.range_eq_univ])
  have h3 : mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ (extChartAt I y).symm (A.pt (w z))) z =
      A.ptDeriv (w z) ∘L fderiv ℝ w z :=
    (hsymm.hasMFDerivAt.comp z (hasMFDerivAt_iff_hasFDerivAt.2 (hd z hz))).mfderiv
  rw [readForm_eq, h3, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- A disc in the coordinates, close to `V`, as a disc in `M`. -/
private theorem exists_isPseudoholomorphicOn_integral_pos [FiniteDimensional ℝ E]
    {w V : ℂ → EuclideanSpace ℂ (Fin n)} {r s R δ δ' : ℝ}
    (hA : ∀ x ∈ ball (0 : EuclideanSpace ℂ (Fin n)) r, A.pt x ∈ (extChartAt I y).target)
    (hV : ∀ z ∈ ball (0 : ℂ) s, ‖V z‖ < r / 2) (hδr : δ' ≤ r / 2)
    (hδ : δ' ≤ δ / (‖(A.Φ : EuclideanSpace ℂ (Fin n) →L[ℝ] E)‖ + 1))
    (hw : ContDiffOn ℝ 1 w (ball 0 s))
    (hCR : ∀ z ∈ ball (0 : ℂ) s, fderiv ℝ w z 1 + A.J' (w z) (fderiv ℝ w z Complex.I) = 0)
    (hwV : ∀ z ∈ ball (0 : ℂ) s, ‖w z - V z‖ ≤ δ') (hRs : R ≤ s) {Θ : RoughForm I M ℝ 2}
    (hpos : 0 < ∫ z in ball (0 : ℂ) R,
      A.readForm Θ (w z) ![fderiv ℝ w z 1, fderiv ℝ w z Complex.I]) :
    ∃ w' : ℂ → M,
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J w'
        (ball 0 s) ∧ ContMDiffOn 𝓘(ℝ, ℂ) I ∞ w' (ball 0 s) ∧
      (∀ z ∈ ball (0 : ℂ) s, w' z ∈ (extChartAt I y).source ∧
        ‖extChartAt I y (w' z) - A.pt (V z)‖ ≤ δ) ∧
      0 < ∫ z in ball (0 : ℂ) R, Θ (w' z)
        ![mfderiv 𝓘(ℝ, ℂ) I w' z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I w' z Complex.I] := by
  have hwt (z) (hz : z ∈ ball (0 : ℂ) s) : A.pt (w z) ∈ (extChartAt I y).target :=
    hA _ (mem_ball_zero_iff.2 (by
      linarith [hwV z hz, hV z hz, norm_le_norm_add_norm_sub' (w z) (V z)]))
  obtain ⟨h1, h2, h3⟩ := A.isPseudoholomorphicOn_symm_comp isOpen_ball hw hCR hwt
  refine ⟨_, h1, h2, fun z hz ↦ ⟨(extChartAt I y).map_target (hwt z hz), ?_⟩, ?_⟩
  · have h4 : A.pt (w z) - A.pt (V z) = A.Φ (w z - V z) := by simp [pt]
    have h5 := (le_div_iff₀ (by positivity)).1 ((hwV z hz).trans hδ)
    rw [(extChartAt I y).right_inv (hwt z hz), h4]
    refine ((A.Φ : EuclideanSpace ℂ (Fin n) →L[ℝ] E).le_opNorm _).trans ?_
    nlinarith [norm_nonneg (w z - V z)]
  · rwa [← setIntegral_congr_fun measurableSet_ball fun z hz ↦ h3 Θ z (ball_subset_ball hRs hz)]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {o : Manifold.Orientation I M (Fin (2 + 2))}

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- In the coordinates, a two-form on `M` is as close to the positive `(1,1)`-forms of `J'` as its
cone defect, up to a constant factor. -/
private theorem exists_positive_enorm_sub_le (hjo : J.IsCompatibleOrientation o)
    (Θ : RoughForm I M ℝ 2) {x : EuclideanSpace ℂ (Fin n)} {C : ℝ}
    (hx : A.pt x ∈ (extChartAt I y).target) (hC : ‖A.ptDeriv x‖ ≤ C) :
    ∃ p : EuclideanSpace ℂ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ v w, p ![A.J' x v, w] = -p ![v, A.J' x w]) ∧ (∀ v, 0 ≤ p ![v, A.J' x v]) ∧
        ‖A.readForm Θ x - p‖ₑ ≤ ENNReal.ofReal (C ^ 2) *
          ENNReal.ofReal (RoughForm.coneDefect J o Θ ((extChartAt I y).symm (A.pt x))) := by
  obtain ⟨e, he, h₀, h₂⟩ := hjo.exists_frame ((extChartAt I y).symm (A.pt x))
  obtain ⟨p, hp₁, hp₂, hp⟩ := exists_positive_norm_compContinuousLinearMap_sub_le
    (j := J.almostComplexStructureAt ((extChartAt I y).symm (A.pt x)))
    (fun v w ↦ by
      simp only [J.almostComplexStructureAt_apply]
      exact hjo.inner_apply_apply _ v w) (A.J'_J' hx) (L := A.ptDeriv x)
    (fun v ↦ by
      simp only [ptDeriv, J.almostComplexStructureAt_apply]
      exact (congrArg _ (A.apply_J' x v)).trans (J.mfderiv_extChartAt_symm_inChart_apply y hx _))
    hC (Θ ((extChartAt I y).symm (A.pt x)))
  refine ⟨p, hp₁, hp₂, ?_⟩
  rw [RoughForm.coneDefect_eq_infDist_positiveCone
    ((J.almostComplexStructureAt_apply _ _).symm.trans h₀)
    ((J.almostComplexStructureAt_apply _ _).symm.trans h₂) he,
    ← ENNReal.ofReal_mul (sq_nonneg C), readForm_eq, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hp

/-- On a small ball the coordinates stay in the chart and in a given neighbourhood `K` of `y`, the
volume density is bounded below, and the derivative of the parametrization is bounded. -/
private theorem exists_pos_forall_ball {K : Set M} (hK : K ∈ 𝓝 y) :
    ∃ r₀ > 0, ∃ C : ℝ, ∃ m > 0, ∀ x ∈ ball (0 : EuclideanSpace ℂ (Fin n)) r₀,
      A.pt x ∈ (extChartAt I y).target ∧ (extChartAt I y).symm (A.pt x) ∈ K ∧
        m ≤ chartVolumeDensity (I := I) y ((extChartAt I y).symm (A.pt x)) ∧ ‖A.ptDeriv x‖ ≤ C := by
  have hpt : Tendsto A.pt (𝓝 0) (𝓝 (extChartAt I y y)) := by
    simpa [A.pt_zero] using A.continuous_pt.tendsto 0
  obtain ⟨C, -, hC⟩ := eventually_norm_mfderivWithin_symm_extChartAt_lt I y
  rw [I.range_eq_univ, nhdsWithin_univ] at hC
  have hpos : 0 < chartVolumeDensity (I := I) y ((extChartAt I y).symm (extChartAt I y y)) :=
    chartVolumeDensity_pos y (by simp)
  have hm := ((continuousOn_chartVolumeDensity_extChartAt_symm (I := I) y).continuousAt
    (extChartAt_target_mem_nhds y)).eventually (lt_mem_nhds (half_lt_self hpos))
  obtain ⟨r₀, hr₀, h⟩ := Metric.eventually_nhds_iff_ball.1 (hpt.eventually
    ((show ∀ᶠ v in _, v ∈ (extChartAt I y).target from extChartAt_target_mem_nhds y).and
      ((show ∀ᶠ v in _, (extChartAt I y).symm v ∈ K from extChartAt_preimage_mem_nhds hK).and
        (hm.and hC))))
  refine ⟨r₀, hr₀, C * ‖(A.Φ : EuclideanSpace ℂ (Fin n) →L[ℝ] E)‖, _, half_pos hpos,
    fun x hx ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h x hx
  refine ⟨h₁, h₂, h₃.le,
    (ContinuousLinearMap.opNorm_comp_le (E := EuclideanSpace ℂ (Fin n)) (F := E)
      (G := TangentSpace I ((extChartAt I y).symm (A.pt x))) _ _).trans ?_⟩
  rw [mfderivWithin_univ] at h₄
  gcongr
  exact h₄.le

variable [MeasurableSpace E] [BorelSpace E]

/-- The Haar measure of `E` in the coordinates. -/
private def coordHaar : Measure (EuclideanSpace ℂ (Fin n)) := (finBasis ℝ E).addHaar.map A.Φ.symm

omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem isAddHaarMeasure_coordHaar : A.coordHaar.IsAddHaarMeasure :=
  A.Φ.symm.isAddHaarMeasure_map _

omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem setLIntegral_comp_pt (g : E → ℝ≥0∞) (S : Set (EuclideanSpace ℂ (Fin n))) :
    ∫⁻ x in S, g (A.pt x) ∂A.coordHaar = ∫⁻ v in A.pt '' S, g v ∂(finBasis ℝ E).addHaar := by
  have h1 : MeasurePreserving A.Φ A.coordHaar (finBasis ℝ E).addHaar :=
    ⟨A.Φ.continuous.measurable, by
      rw [coordHaar, Measure.map_map A.Φ.continuous.measurable A.Φ.symm.continuous.measurable]
      simp⟩
  exact ((measurePreserving_add_left _ (extChartAt I y y)).comp h1).setLIntegral_comp_emb
    ((Homeomorph.addLeft _).measurableEmbedding.comp A.Φ.toHomeomorph.measurableEmbedding) g S

omit [I.Boundaryless] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem isOpen_image_pt (r : ℝ) : IsOpen (A.pt '' ball 0 r) :=
  ((Homeomorph.addLeft (extChartAt I y y)).isOpenMap.comp A.Φ.toHomeomorph.isOpenMap) _ isOpen_ball

omit [I.Boundaryless] in
/-- The integral of a nonnegative function over a ball in the coordinates is at most a constant
times its Riemannian integral over a set that contains the image of the ball. -/
private theorem setLIntegral_le_mul_setLIntegral [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] {K : Set M} (hK : MeasurableSet K) {r m : ℝ} (hm : 0 < m)
    (h : ∀ x ∈ ball (0 : EuclideanSpace ℂ (Fin n)) r,
      A.pt x ∈ (extChartAt I y).target ∧ (extChartAt I y).symm (A.pt x) ∈ K ∧
        m ≤ chartVolumeDensity (I := I) y ((extChartAt I y).symm (A.pt x))) (g : M → ℝ≥0∞) :
    ∫⁻ x in ball 0 r, g ((extChartAt I y).symm (A.pt x)) ∂A.coordHaar ≤
      ENNReal.ofReal m⁻¹ * ∫⁻ x in K, g x ∂riemannianVolume I M := by
  obtain rfl : ‹MeasurableSpace E› = borel E := BorelSpace.measurable_eq
  let : MeasurableSpace E := borel E
  rw [A.setLIntegral_comp_pt (fun v ↦ g ((extChartAt I y).symm v)), ← lintegral_indicator hK]
  refine le_trans (setLIntegral_mono' (A.isOpen_image_pt r).measurableSet ?_)
    (setLIntegral_comp_extChartAt_symm_le_mul_lintegral y (A.isOpen_image_pt r)
      (image_subset_iff.2 fun x hx ↦ (h x hx).1) hm (forall_mem_image.2 fun x hx ↦ (h x hx).2.2) _)
  rintro _ ⟨x, hx, rfl⟩
  rw [indicator_of_mem (h x hx).2.1]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- If `y` is in the support of `T`, some test form `ζ` with `T ζ ≠ 0` bounds the mass of every
two-form near `y` from below by the value of its current at `ζ`. -/
private theorem exists_testForm_enorm_le [T2Space M] [SigmaCompactSpace M] {T : Current I M 2}
    (hy : y ∈ BundleTest.dsupport T) {t : ℝ} (ht : 0 < t) :
    ∃ ζ, T ζ ≠ 0 ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ Θ : RoughForm I M ℝ 2,
      (Continuous fun x ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) x (Θ x)) →
        ‖o.formCurrent Θ ζ‖ₑ ≤ C * ∫⁻ x in ball 0 t, ‖A.readForm Θ x‖ₑ ∂A.coordHaar := by
  have hΩ := A.isOpen_image_pt t
  obtain ⟨ζ, hζ, hT⟩ : ∃ ζ, closure {x | ζ x ≠ 0} ⊆
      (extChartAt I y).source ∩ extChartAt I y ⁻¹' (A.pt '' ball 0 t) ∧ T ζ ≠ 0 := by
    by_contra! h
    exact BundleTest.notMem_dsupport_iff.2 ⟨_, isOpen_extChartAt_preimage' y hΩ,
      ⟨mem_extChartAt_source y, 0, mem_ball_self ht, A.pt_zero⟩,
      BundleTest.isVanishingOn_iff.2 h⟩ hy
  obtain ⟨C, hC, h⟩ := Manifold.Orientation.exists_forall_enorm_formCurrent_apply_le o y
    hΩ.measurableSet ζ hζ (finBasis ℝ E).addHaar
  let c : ℝ≥0∞ := ENNReal.ofReal (‖(A.Φ.symm : E →L[ℝ] EuclideanSpace ℂ (Fin n))‖ ^ 2)
  refine ⟨ζ, hT, C * c, ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top, fun Θ hΘ ↦ ?_⟩
  refine (h Θ hΘ).trans ?_
  rw [mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← A.setLIntegral_comp_pt (fun v ↦ ‖Θ.inChartAt y v‖ₑ)]
  gcongr with x
  have hx : Θ.inChartAt y (A.pt x) = (A.readForm Θ x).compContinuousLinearMap
      (A.Φ.symm : E →L[ℝ] EuclideanSpace ℂ (Fin n)) := by
    ext v
    simp [readForm]
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (sq_nonneg _), hx,
    mul_comm]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using ContinuousAlternatingMap.norm_compContinuousLinearMap_le (A.readForm Θ x)
    (A.Φ.symm : E →L[ℝ] EuclideanSpace ℂ (Fin n))

end AdaptedFrame

end Frame

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  {J : SmoothAlmostComplexStructure I M} {o : Manifold.Orientation I M (Fin (2 + 2))}

section Frame
variable {y : M} {n : ℕ} (A : AdaptedFrame J y n)

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  [BorelSpace M] in
/-- At a point of the support of the weak limit `T` the forms keep a mass, so quantities that tend
to zero are eventually smaller than the mass of the forms near that point. -/
private theorem AdaptedFrame.eventually_lt
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} {l : Filter ι} {Θ : ι → RoughForm I M ℝ 2}
    (hΘ : ∀ k, Continuous fun x ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) x (Θ k x)) {T : Current I M 2}
    (hT : ∀ ζ, Tendsto (fun k ↦ o.formCurrent (Θ k) ζ) l (𝓝 (T ζ)))
    (hy : y ∈ BundleTest.dsupport T) {D : ι → ℝ≥0∞} (hD : Tendsto D l (𝓝 0)) {t : ℝ}
    (ht : 0 < t) : ∀ᶠ k in l, D k < ∫⁻ x in ball 0 t, ‖A.readForm (Θ k) x‖ₑ ∂A.coordHaar := by
  obtain ⟨ζ, hζ, C, hC, h⟩ := A.exists_testForm_enorm_le (o := o) hy ht
  have h1 : Tendsto (fun k ↦ C * D k) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hD (.inr hC)
  have h2 : Tendsto (fun k ↦ ‖o.formCurrent (Θ k) ζ‖ₑ) l (𝓝 ‖T ζ‖ₑ) := (hT ζ).eNorm
  filter_upwards [h1.eventually_lt h2 (by simpa using hζ)] with k hk
  exact lt_of_mul_lt_mul_left' (hk.trans_le (h (Θ k) (hΘ k)))

omit [I.Boundaryless] [T2Space M] in
/-- The cone defects have small integrals in the coordinates if they do on a compact set of `M`. -/
private theorem AdaptedFrame.tendsto_setLIntegral_coneDefect [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} {l : Filter ι} {Θ : ι → RoughForm I M ℝ 2} {K : Set M} (hK : MeasurableSet K)
    (hdef : Tendsto (fun k ↦ ∫⁻ x in K,
      ENNReal.ofReal (RoughForm.coneDefect J o (Θ k) x) ∂riemannianVolume I M) l (𝓝 0))
    {r m : ℝ} (hm : 0 < m) (h : ∀ x ∈ ball (0 : EuclideanSpace ℂ (Fin n)) r,
      A.pt x ∈ (extChartAt I y).target ∧ (extChartAt I y).symm (A.pt x) ∈ K ∧
        m ≤ chartVolumeDensity (I := I) y ((extChartAt I y).symm (A.pt x)))
    {B C : ℝ≥0∞} (hB : B ≠ ⊤) (hC : C ≠ ⊤) :
    Tendsto (fun k ↦ B * ∫⁻ x in ball (0 : EuclideanSpace ℂ (Fin n)) r, C * ENNReal.ofReal
      (RoughForm.coneDefect J o (Θ k) ((extChartAt I y).symm (A.pt x))) ∂A.coordHaar) l (𝓝 0) := by
  have h1 : Tendsto (fun k ↦ B * (C * (ENNReal.ofReal m⁻¹ *
      ∫⁻ x in K, ENNReal.ofReal (RoughForm.coneDefect J o (Θ k) x) ∂riemannianVolume I M)))
      l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
      hdef (.inr ENNReal.ofReal_ne_top)) (.inr hC)) (.inr hB)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun k ↦ ?_
  dsimp only
  rw [lintegral_const_mul' _ _ hC]
  gcongr
  exact A.setLIntegral_le_mul_setLIntegral hK hm h
    fun x ↦ ENNReal.ofReal (RoughForm.coneDefect J o (Θ k) x)

end Frame

/-- **Nearly positive forms are positive near discs through the support.** Let `J` be an almost
complex structure on a Riemannian four-manifold `M`, compatible with the metric and the orientation
`o`. Let `Θ k` be continuous two-forms whose cone defects tend to zero in `L¹` on compact sets and
whose currents converge weakly to `T`. Let `u` be a `C¹` `J`-holomorphic disc with `u 0` in the
support of `T`. Then, for all small `ρ > 0`, all `0 < R < s < 1` and all `δ > 0`, and for all `k`
far along the filter, there is a smooth `J`-holomorphic disc `w` on the disc of radius `s`, within
`δ` of `z ↦ u (ρ z)` in the chart at `u 0`, with `∫_{|z| < R} Θ k (w z) (∂ₛw, ∂ₜw) dz > 0`. -/
public theorem exists_forall_eventually_exists_isPseudoholomorphicOn_integral_pos
    (hjo : J.IsCompatibleOrientation o) {ι : Type*} {l : Filter ι} {Θ : ι → RoughForm I M ℝ 2}
    (hΘ : ∀ k, Continuous fun x ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) x (Θ k x))
    (hdef : ∀ K : Set M, IsCompact K → Tendsto (fun k ↦ ∫⁻ x in K,
      ENNReal.ofReal (RoughForm.coneDefect J o (Θ k) x) ∂riemannianVolume I M) l (𝓝 0))
    {T : Current I M 2} (hT : ∀ ζ, Tendsto (fun k ↦ o.formCurrent (Θ k) ζ) l (𝓝 (T ζ)))
    {u : ℂ → M} {r : ℝ} (hr : 0 < r) (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u (ball 0 r))
    (hJu : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 r)) (hu₀ : u 0 ∈ BundleTest.dsupport T) :
    ∃ ρ₀ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
      (∀ z ∈ ball (0 : ℂ) 1, ρ • z ∈ ball (0 : ℂ) r ∧ u (ρ • z) ∈ (extChartAt I (u 0)).source) ∧
      ∀ R s : ℝ, 0 < R → R < s → s < 1 → ∀ δ > 0, ∀ᶠ k in l, ∃ w : ℂ → M,
        IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J w
          (ball 0 s) ∧ ContMDiffOn 𝓘(ℝ, ℂ) I ∞ w (ball 0 s) ∧
        (∀ z ∈ ball (0 : ℂ) s, w z ∈ (extChartAt I (u 0)).source ∧
          ‖extChartAt I (u 0) (w z) - extChartAt I (u 0) (u (ρ • z))‖ ≤ δ) ∧
        0 < ∫ z in ball (0 : ℂ) R, Θ k (w z)
          ![mfderiv 𝓘(ℝ, ℂ) I w z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I w z Complex.I] := by
  borelize E
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  set y := u 0 with hy
  obtain ⟨n, ⟨A⟩⟩ := exists_adaptedFrame J y
  have := A.isAddHaarMeasure_coordHaar
  obtain ⟨K, hK, hKy⟩ := exists_compact_mem_nhds y
  obtain ⟨r₀, hr₀, C, m, hm, hball⟩ := A.exists_pos_forall_ball hKy
  obtain ⟨r₁, hr₁, H⟩ := ContDiffAt.exists_pos_forall_exists_forall_integral_pos A.coordHaar
    A.contDiffAt_J' A.J'_zero (by
      filter_upwards [ball_mem_nhds 0 hr₀] with x hx v using A.J'_J' (hball x hx).1 v)
  set r₂ := min r₀ r₁
  have hr₂ : 0 < r₂ := lt_min hr₀ hr₁
  have hb (x) (hx : x ∈ ball (0 : EuclideanSpace ℂ (Fin n)) r₂) :=
    hball x (ball_subset_ball (min_le_left _ _) hx)
  -- The disc `u` in the coordinates, near `0`.
  obtain ⟨r', hr', hur'⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds 0 hr)
    ((hu.continuousOn.continuousAt (ball_mem_nhds 0 hr)).preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := I) y)))
  obtain ⟨hV, hVCR⟩ := A.contDiffOn_readMap isOpen_ball (hu.mono fun z hz ↦ (hur' hz).1)
    (hJu.mono fun z hz ↦ (hur' hz).1) fun z hz ↦ (hur' hz).2
  obtain ⟨ρ₀, hρ₀, -, hρ⟩ := exists_pos_forall_rescale hr' hV (by simp [AdaptedFrame.readMap, hy])
    (half_pos hr₂)
  refine ⟨ρ₀, hρ₀, fun ρ hρ0 hρρ₀ ↦ ?_⟩
  have hsc := hρ ρ hρ0 hρρ₀
  refine ⟨fun z hz ↦ hur' (hsc z hz).1, fun R s hR hRs hs δ hδ ↦ ?_⟩
  obtain ⟨t, ht, C', hC', h⟩ := H r₂ (min_le_right _ _) (fun z ↦ A.readMap u (ρ • z))
    (hV.comp (contDiff_const_smul ρ).contDiffOn fun z hz ↦ (hsc z hz).1)
    (fun z hz ↦ (hsc z hz).2.1) (fun z hz ↦ (hsc z hz).2.2) (fun z hz ↦ by
      have := hVCR _ (hsc z hz).1
      simp only [fderiv_comp_smul, smul_apply, map_smul]
      rw [← smul_add, this, smul_zero])
    0 R s (by simpa using hR) hRs hs
    (min (r₂ / 2) (δ / (‖(A.Φ : EuclideanSpace ℂ (Fin n) →L[ℝ] E)‖ + 1))) (by positivity)
  have hsmall := A.tendsto_setLIntegral_coneDefect (o := o) hK.measurableSet (hdef K hK) hm
    (fun x hx ↦ ⟨(hb x hx).1, (hb x hx).2.1, (hb x hx).2.2.1⟩) hC'
    (ENNReal.ofReal_ne_top (r := C ^ 2))
  filter_upwards [A.eventually_lt hΘ hT hu₀ hsmall ht] with k hk
  have hV0 : A.readMap u (ρ • (0 : ℂ)) = 0 := by simp [AdaptedFrame.readMap, hy]
  obtain ⟨w, hw, hwCR, hwV, hpos⟩ := h (A.readForm (Θ k)) _
    (A.continuousOn_readForm (hΘ k) fun x hx ↦ (hb x hx).1)
    (fun x hx ↦ A.exists_positive_enorm_sub_le hjo (Θ k) (hb x hx).1 (hb x hx).2.2.2)
    (by rwa [hV0])
  simpa only [A.pt_readMap] using A.exists_isPseudoholomorphicOn_integral_pos
    (fun x hx ↦ (hb x hx).1) (fun z hz ↦ (hsc z (ball_subset_ball hs.le hz)).2.1)
    (min_le_left _ _) (min_le_right _ _) hw hwCR hwV hRs.le hpos

end TauCeti
