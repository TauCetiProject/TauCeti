/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.PullbackEnd
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Foliation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.ContDiff.LocalInjectivity
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.DomRestrict
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Complex.Module

/-!
# The chart of a tube foliated by pseudoholomorphic normal discs

Near an embedded pseudoholomorphic curve `C` in an almost complex four-manifold, Taubes reads the
fields in coordinates `(z, w)` from a disc bundle over `C`, given by a map `F(z, w)` with
`F(z, 0) = z` whose restriction to each normal disc `w ↦ F(z, w)` is a `J`-holomorphic disc
through `z`. The tube map of `TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Foliation`,
`Φ(p, w) = ι p + u_{p, ξ₀}(w)`, built from the `J`-holomorphic discs `u_{p, ξ₀}` through the
points `ι p` of a piece of the curve with first jet `ξ₀`, is such a map: it is an antilipschitz
`C¹` embedding of a tube `‖p - p₀‖ < δ`, `|w| < ε` onto an open set. This file inverts it, and
reads the almost complex structure in the resulting coordinates.

When `E × ℂ` and the ambient space `F` have the same real dimension, the tube map is a chart on
the whole tube: an open partial homeomorphism `e` with source the tube, `C¹` with `C¹` inverse
(`TauCeti.exists_pos_exists_openPartialHomeomorph_pullbackEnd_apply_zero_mk_eq`). Its derivative
along the zero section is the linear model `(v, ζ) ↦ ι v + ζ ξ₀`, the identification of the
tangent directions of the curve and the normal direction `ξ₀`. The derivative of a map that is
antilipschitz on an open set is antilipschitz there (`HasFDerivAt.antilipschitzWith`), so the
derivative of the tube map is invertible at every point of the tube, and the injective tube map is
a chart with `C¹` inverse by the inverse function theorem
(`ContDiffOn.exists_openPartialHomeomorph_source_eq`). Write
`e.pullbackEnd J q = De_q⁻¹ ∘ J(e q) ∘ De_q` for the structure read in the chart.

* **The vertical discs are complex curves.** At every point `q` of the tube, the slice
  `w ↦ e (q.1, w)` is `J`-holomorphic, so the structure read in the chart preserves the vertical
  line `{0} × ℂ` and is multiplication by `i` on it:
  `e.pullbackEnd J q (0, ζ) = (0, i ζ)`
  (`OpenPartialHomeomorph.pullbackEnd_apply_zero_mk_of_cauchyRiemann`). This is the hypothesis
  on the coordinate fields under which pseudoholomorphic curves project holomorphically, and
  hence positively, to the base in
  `TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Projection`.
* **The zero section.** If the base `E` is a complex space and `ι` is complex linear, as for a
  holomorphic chart of the curve, the structure read in the chart is multiplication by `i` at
  every point `(p, 0)` of the zero section
  (`OpenPartialHomeomorph.pullbackEnd_mk_zero_eq_I_smul_of_hasFDerivAt`); in particular the
  base coordinate is holomorphic along the curve.

The same block form for a chart whose first factor is the disc variable, built from discs with
varying centres, is `TauCeti.Geometry.Symplectic.JHolomorphic.Disc.FamilyChart`. The chart here is
only `C¹`, so the structure read in it is only continuous; estimates that differentiate the
structure need more regularity of the tube map in the base point.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public noncomputable section

open Complex Metric Set Function Filter
open scoped NNReal Topology

namespace OpenPartialHomeomorph

open TauCeti

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **The structure read in a chart by normal discs is standard on vertical vectors.** At a point
`q` of the source of a chart `e` on `E × ℂ` whose vertical slice `w ↦ e (q.1, w)` solves the
Cauchy–Riemann equation `∂ₛu + J(u) ∂ₜu = 0` at `q.2`, with `J(e q)² = -1`, the structure
`e.pullbackEnd J q` read in the chart sends `(0, ζ)` to `(0, i ζ)`. -/
theorem pullbackEnd_apply_zero_mk_of_cauchyRiemann {e : OpenPartialHomeomorph (E × ℂ) V}
    {J : V → V →L[ℝ] V} {q : E × ℂ} (hq : q ∈ e.source) (he : DifferentiableAt ℝ e q)
    (hs : DifferentiableAt ℝ e.symm (e q)) (hsq : ∀ v, J (e q) (J (e q) v) = -v)
    (hCR : fderiv ℝ (fun w ↦ e (q.1, w)) q.2 1 +
      J (e q) (fderiv ℝ (fun w ↦ e (q.1, w)) q.2 I) = 0) (ζ : ℂ) :
    e.pullbackEnd J q (0, ζ) = (0, I * ζ) := by
  have hd : DifferentiableAt ℝ e (q.1, q.2) := he
  -- The slice is `J`-holomorphic, so its derivative commutes with `i` and `J(e q)`.
  have h := (LinearMap.forall_apply_I_mul_eq_iff
    (fderiv ℝ (fun w ↦ e (q.1, w)) q.2 : ℂ →ₗ[ℝ] V) (A := (J (e q) : V →ₗ[ℝ] V)) hsq).2 hCR ζ
  have h' : fderiv ℝ e q (0, I * ζ) = J (e q) (fderiv ℝ e q (0, ζ)) := by
    simpa [fderiv_slice_right hd] using h
  rw [pullbackEnd_apply, ← h', e.fderiv_symm_apply_fderiv_apply_of_mem_source hq he hs]

/-- **The structure read in a chart by normal discs along the zero section.** Let `E` and `F` be
complex spaces and `ι : E →L[ℝ] F` complex linear. At a point `(p, 0)` of the source of a chart
`e` on `E × ℂ` where `e` has the derivative `(v, ζ) ↦ ι v + ζ ξ₀` and `J(e (p, 0))` is
multiplication by `i`, the structure read in the chart is multiplication by `i`. -/
theorem pullbackEnd_mk_zero_eq_I_smul_of_hasFDerivAt [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {e : OpenPartialHomeomorph (E × ℂ) F}
    {J : F → F →L[ℝ] F} {ι : E →L[ℝ] F} {ξ₀ : F} {p : E} (hp : (p, 0) ∈ e.source)
    (he : HasFDerivAt e (ι.coprod ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ₀)) (p, 0))
    (hs : DifferentiableAt ℝ e.symm (e (p, 0))) (hJ : ∀ v, J (e (p, 0)) v = I • v)
    (hι : ∀ v, ι (I • v) = I • ι v) :
    e.pullbackEnd J (p, 0) = I • ContinuousLinearMap.id ℝ (E × ℂ) := by
  refine e.pullbackEnd_eq_of_fderiv_comp_eq hp he.differentiableAt hs ?_
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp [he.fderiv, hJ, hι, smul_add, smul_smul]

end OpenPartialHomeomorph

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- The derivative at `(p, 0)` of a map `Φ` on `E × ℂ` that agrees with `ι` along `E × {0}` near
`p`, and whose slice `w ↦ Φ (p, w)` solves the Cauchy–Riemann equation at `0` for the standard
structure with first jet `ξ₀`, is the linear model `(v, ζ) ↦ ι v + ζ ξ₀`. -/
private theorem hasFDerivAt_mk_zero_of_cauchyRiemann {Φ : E × ℂ → F} {ι : E →L[ℝ] F} {ξ₀ : F}
    {p : E} (hΦ : DifferentiableAt ℝ Φ (p, 0)) (hι : (fun x ↦ Φ (x, 0)) =ᶠ[𝓝 p] ι)
    (hξ : fderiv ℝ (fun w ↦ Φ (p, w)) 0 1 = ξ₀)
    (hCR : fderiv ℝ (fun w ↦ Φ (p, w)) 0 1 + I • fderiv ℝ (fun w ↦ Φ (p, w)) 0 I = 0) :
    HasFDerivAt Φ (ι.coprod ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ₀)) (p, 0) := by
  set D := fderiv ℝ (fun w ↦ Φ (p, w)) 0
  -- The slice derivative commutes with `i`, so it is `ζ ↦ ζ ξ₀`.
  have hD : ∀ z, D (I * z) = I • D z :=
    (LinearMap.forall_apply_I_mul_eq_iff (D : ℂ →ₗ[ℝ] F)
      (A := ((I • ContinuousLinearMap.id ℝ F : F →L[ℝ] F) : F →ₗ[ℝ] F))
      (fun v ↦ by simp [smul_smul])).2 (by simpa using hCR)
  have hDz (z : ℂ) : D z = z • ξ₀ := by
    simpa [hξ] using (D : ℂ →ₗ[ℝ] F).map_smul_of_map_I_smul (fun z ↦ by simpa using hD z) z 1
  have hfst : fderiv ℝ (fun x ↦ Φ (x, 0)) p = ι := hι.fderiv_eq.trans ι.fderiv
  convert hΦ.hasFDerivAt using 1
  refine ContinuousLinearMap.ext fun q ↦ ?_
  rw [fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hΦ, hfst, hDz]
  simp

variable [FiniteDimensional ℂ F]

/-- The tube map of
`TauCeti.exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_isOpen_image` on a tube
`ball p₀ r ×ˢ ball 0 r` small enough that `J² = -1` on its image and `J` is standard along its
zero section. -/
private theorem exists_pos_tubeMap [FiniteDimensional ℝ E] {J : F → F →L[ℝ] F} {ι : E →L[ℝ] F}
    {p₀ : E} (hJ : ContDiffAt ℝ 3 J (ι p₀)) (hJι : ∀ᶠ p in 𝓝 p₀, ∀ v, J (ι p) v = I • v)
    (hJJ : ∀ᶠ x in 𝓝 (ι p₀), ∀ v, J x (J x v) = -v) {ξ₀ : F} (hξ₀ : ‖ξ₀‖ < 1) {K : ℝ≥0}
    (hK : AntilipschitzWith K (ι.coprod ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ₀))) :
    ∃ r > 0, ∃ Φ : E → ℂ → F,
      ContDiffOn ℝ 1 (uncurry Φ) (ball p₀ r ×ˢ ball 0 r) ∧
      AntilipschitzWith (2 * K) ((ball p₀ r ×ˢ ball (0 : ℂ) r).domRestrict (uncurry Φ)) ∧
      (∀ p ∈ ball p₀ r, Φ p 0 = ι p ∧ fderiv ℝ (Φ p) 0 1 = ξ₀ ∧ ∀ v, J (ι p) v = I • v) ∧
      ∀ q ∈ ball p₀ r ×ˢ ball (0 : ℂ) r, (∀ v, J (Φ q.1 q.2) (J (Φ q.1 q.2) v) = -v) ∧
        fderiv ℝ (Φ q.1) q.2 1 + J (Φ q.1 q.2) (fderiv ℝ (Φ q.1) q.2 I) = 0 := by
  obtain ⟨δ, hδ, ε, hε, Φ, hΦ, hanti, -, -, hC1⟩ :=
    exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_isOpen_image (n := 1)
      (hJ.of_le (by norm_num)) hJι hJJ hξ₀.le hK
  replace hC1 := hC1 one_ne_zero ‹_› hξ₀
  set T := ball p₀ δ ×ˢ ball (0 : ℂ) ε
  have hT : IsOpen T := isOpen_ball.prod isOpen_ball
  have hq₀ : (p₀, (0 : ℂ)) ∈ T := ⟨mem_ball_self hδ, mem_ball_self hε⟩
  have hΦ₀ : uncurry Φ (p₀, 0) = ι p₀ := (hΦ p₀ (mem_closedBall_self hδ.le)).2.1
  have hcont : Tendsto (uncurry Φ) (𝓝 (p₀, 0)) (𝓝 (ι p₀)) :=
    hΦ₀ ▸ (hC1.continuousOn.continuousAt (hT.mem_nhds hq₀)).tendsto
  have hN : ∀ᶠ q in 𝓝 (p₀, (0 : ℂ)), q ∈ T ∧
      (∀ v, J (uncurry Φ q) (J (uncurry Φ q) v) = -v) ∧ ∀ v, J (ι q.1) v = I • v :=
    (hT.eventually_mem hq₀).and
      ((hcont.eventually hJJ).and ((continuous_fst.tendsto (p₀, (0 : ℂ))).eventually hJι))
  obtain ⟨r, hr, hrN⟩ := Metric.eventually_nhds_iff_ball.1 hN
  have hSN (q : E × ℂ) (hq : q ∈ ball p₀ r ×ˢ ball (0 : ℂ) r) := hrN q (by rwa [← ball_prod_same])
  have hST (q : E × ℂ) (hq : q ∈ ball p₀ r ×ˢ ball (0 : ℂ) r) :
      q ∈ closedBall p₀ δ ×ˢ ball (0 : ℂ) ε :=
    ⟨ball_subset_closedBall (hSN q hq).1.1, (hSN q hq).1.2⟩
  refine ⟨r, hr, Φ, hC1.mono fun q hq ↦ (hSN q hq).1,
    .of_le_mul_dist fun x y ↦ hanti.le_mul_dist ⟨x, hST x x.property⟩ ⟨y, hST y y.property⟩,
    fun p hp ↦ ?_, fun q hq ↦ ⟨(hSN q hq).2.1, (hΦ q.1 (hST q hq).1).2.2.2 q.2 (hST q hq).2⟩⟩
  have hp0 : (p, (0 : ℂ)) ∈ ball p₀ r ×ˢ ball (0 : ℂ) r := ⟨hp, mem_ball_self hr⟩
  obtain ⟨-, hι, hξ, -⟩ := hΦ p (hST _ hp0).1
  exact ⟨hι, hξ, (hSN _ hp0).2.2⟩

/-- **The chart of a tube foliated by `J`-holomorphic normal discs.** Let `J : F → (F →L[ℝ] F)`
be a field of real endomorphisms of a finite-dimensional complex normed space, of class `C³` near
`ι p₀`, with `J(x)² = -1` near `ι p₀`, and standard along the image of the real-linear map
`ι : E →L[ℝ] F` from a finite-dimensional space: `J (ι p) v = i v` for `p` near `p₀`. Let
`ξ₀ ∈ F` with `‖ξ₀‖ < 1` be such that the linear model `L (p, w) = ι p + w ξ₀` is antilipschitz,
and let `E × ℂ` and `F` have the same real dimension. Then there are `δ, ε > 0` and an open
partial homeomorphism `e` from the tube `‖p - p₀‖ < δ`, `|w| < ε` onto an open subset of `F`,
`C¹` with `C¹` inverse, such that

* along the zero section, `e (p, 0) = ι p`, `J (ι p)` is multiplication by `i`, and `e` has the
  derivative `L`;
* at every point `q` of the tube, `J(e q)² = -1` and the vertical slice `w ↦ e (q.1, w)` solves the
  Cauchy–Riemann equation `∂ₛu + J(u) ∂ₜu = 0` at `q.2`, so the tube is foliated by the
  `J`-holomorphic discs `w ↦ e (p, w)` through the points `ι p`;
* the structure `e.pullbackEnd J q` read in the chart sends each vertical vector `(0, ζ)` to
  `(0, i ζ)`. -/
theorem exists_pos_exists_openPartialHomeomorph_pullbackEnd_apply_zero_mk_eq
    [FiniteDimensional ℝ E] {J : F → F →L[ℝ] F} {ι : E →L[ℝ] F} {p₀ : E}
    (hJ : ContDiffAt ℝ 3 J (ι p₀)) (hJι : ∀ᶠ p in 𝓝 p₀, ∀ v, J (ι p) v = I • v)
    (hJJ : ∀ᶠ x in 𝓝 (ι p₀), ∀ v, J x (J x v) = -v) {ξ₀ : F} (hξ₀ : ‖ξ₀‖ < 1) {K : ℝ≥0}
    (hK : AntilipschitzWith K (ι.coprod ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ₀)))
    (hEF : Module.finrank ℝ (E × ℂ) = Module.finrank ℝ F) :
    ∃ δ > 0, ∃ ε > 0, ∃ e : OpenPartialHomeomorph (E × ℂ) F,
      e.source = ball p₀ δ ×ˢ ball 0 ε ∧ ContDiffOn ℝ 1 e e.source ∧
      ContDiffOn ℝ 1 e.symm e.target ∧
      (∀ p ∈ ball p₀ δ, e (p, 0) = ι p ∧ (∀ v, J (ι p) v = I • v) ∧
        HasFDerivAt e (ι.coprod ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ₀)) (p, 0)) ∧
      (∀ q ∈ e.source, (∀ v, J (e q) (J (e q) v) = -v) ∧
        fderiv ℝ (fun w ↦ e (q.1, w)) q.2 1 + J (e q) (fderiv ℝ (fun w ↦ e (q.1, w)) q.2 I) = 0) ∧
      ∀ q ∈ e.source, ∀ ζ : ℂ, e.pullbackEnd J q (0, ζ) = (0, I * ζ) := by
  obtain ⟨r, hr, Φ, hC1, hanti, hzero, hdisc⟩ := exists_pos_tubeMap hJ hJι hJJ hξ₀ hK
  set S := ball p₀ r ×ˢ ball (0 : ℂ) r
  have hS : IsOpen S := isOpen_ball.prod isOpen_ball
  have hd : ∀ q ∈ S, DifferentiableAt ℝ (uncurry Φ) q := fun q hq ↦
    (hC1.differentiableOn one_ne_zero q hq).differentiableAt (hS.mem_nhds hq)
  -- The tube map is injective on `S`, and its derivative is antilipschitz, hence invertible,
  -- at every point of `S`, so it is a chart with source `S`.
  have hinv (q : E × ℂ) (hq : q ∈ S) : (fderiv ℝ (uncurry Φ) q).IsInvertible :=
    (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq hEF).2
      ((hd q hq).hasFDerivAt.antilipschitzWith hanti (hS.mem_nhds hq)).injective
  obtain ⟨e, hecoe, hes, hsymm⟩ := hC1.exists_openPartialHomeomorph_source_eq one_ne_zero hS
    (injOn_iff_injective.2 hanti.injective) hinv
  refine ⟨r, hr, r, hr, e, hes, hecoe ▸ hes ▸ hC1, hsymm, fun p hp ↦ ?_,
    fun ⟨p, w⟩ hq ↦ ?_, fun ⟨p, w⟩ hq ζ ↦ ?_⟩
  · -- The zero section.
    have hp0 : (p, (0 : ℂ)) ∈ S := ⟨hp, mem_ball_self hr⟩
    obtain ⟨hι, hξ, hJp⟩ := hzero p hp
    rw [hecoe]
    refine ⟨hι, hJp, hasFDerivAt_mk_zero_of_cauchyRiemann (hd _ hp0) ?_ hξ ?_⟩
    · filter_upwards [isOpen_ball.mem_nhds hp] with x hx using (hzero x hx).1
    · simpa [hι, hJp] using (hdisc _ hp0).2
  · -- The vertical discs.
    rw [hes] at hq
    rw [hecoe]
    exact hdisc _ hq
  · -- The structure read in the chart on vertical vectors.
    have hq' : (p, w) ∈ S := hes ▸ hq
    refine e.pullbackEnd_apply_zero_mk_of_cauchyRiemann hq (hecoe ▸ hd _ hq') ?_
      (hecoe ▸ (hdisc _ hq').1) (by simpa only [hecoe, uncurry_apply_pair] using (hdisc _ hq').2) ζ
    exact (hsymm.differentiableOn one_ne_zero _ (e.map_source hq)).differentiableAt
      (e.open_target.mem_nhds (e.map_source hq))

end TauCeti
