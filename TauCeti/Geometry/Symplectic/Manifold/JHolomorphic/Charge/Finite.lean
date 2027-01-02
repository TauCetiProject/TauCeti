/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.PositiveCohomologyAssignment
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Foliation
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Analysis.Complex.UnitDisc.Basic
import TauCeti.Analysis.Complex.UnitDisc.Subdisc
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.CountablePreimage
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann

/-!
# Small pseudoholomorphic discs meet the support of a cohomology assignment finitely often

Let `A` be a positive cohomology assignment (`TauCeti.PositiveCohomologyAssignment`) to a closed
subset `Z` of locally finite two-dimensional Hausdorff measure in an almost complex manifold
`(Y, J)` without boundary, of real dimension at least four. In Taubes's reconstruction of a
pseudoholomorphic curve from the large-parameter limits of Seiberg–Witten solutions, `Z` is the
support of the limiting curve. The area bound and Eilenberg's inequality show only that *almost
every* disc of a family meets `Z` in finitely many points. For a foliation `e` by `J`-holomorphic
discs, this file shows that *every* disc `z ↦ e (w, R z)` with `‖w‖` and `R > 0` small does so, if
it meets `Z` in a compact set.

**The argument.** Let `σ` be a small `J`-holomorphic disc with `σ⁻¹(Z)` compact, and suppose that
this set has more points than the charge of `σ`. Take a finite set `T ⊆ σ⁻¹(Z)` with one more point
than the charge. There is a `J`-holomorphic disc `u` close to `σ` that agrees with `σ` on `T` and
meets `Z` in a countable set (`TauCeti.exists_pos_forall_exists_forall_eq_and_countable`). In a
chart, segments join `σ` to `u`. As `u` is close to `σ`, they meet `Z` only at parameters in a
compact subset of the disc, so `u` and `σ` have the same charge. A disc with countable compact
preimage of `Z` meets `Z` in finitely many points, at most as many as its charge
(`TauCeti.PositiveCohomologyAssignment.finite_preimage_of_countable`,
`TauCeti.PositiveCohomologyAssignment.card_le_charge`). But `u` meets `Z` at all points of `T`, a
contradiction.

## Main results

* `TauCeti.PositiveCohomologyAssignment.exists_pos_forall_finite_preimage_of_chart`: a small
  `J`-holomorphic disc in a chart, with derivative close to one nonzero complex linear map, meets
  `Z` in a finite set if it meets it in a compact set.
* `TauCeti.PositiveCohomologyAssignment.exists_pos_forall_eventually_finite_preimage_and_charge_eq`:
  if discs in a chart converge in `C¹` to such a disc, then on smaller discs they eventually meet
  `Z` in finite sets and have the charge of the limit.
* `TauCeti.PositiveCohomologyAssignment.exists_pos_forall_finite_preimage_comp_mul`: finiteness for
  the rescaled discs `z ↦ v (R z)` of a `J`-holomorphic disc `v` of radius `ε` and `0 < R < ε`.
* `TauCeti.PositiveCohomologyAssignment.exists_pos_forall_finite_preimage_leaf`: small discs in the
  leaves of a foliation, near its centre, meet `Z` in finite sets if they meet it in compact sets.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

noncomputable section

open Complex.UnitDisc
open Complex Filter Metric Set MeasureTheory Module
open TauCeti.Complex.UnitDisc
open scoped Complex.UnitDisc ContDiff Manifold Topology

namespace TauCeti

namespace PositiveCohomologyAssignment

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {J : SmoothAlmostComplexStructure I Y} {Z : Set Y} (A : PositiveCohomologyAssignment J Z) {y : Y}

omit [I.Boundaryless] in
/-- **Discs joined by a segment in a chart have the same charge**, if the segment meets `Z` only at
parameters `‖z‖ ≤ ρ < 1`. -/
private theorem charge_eq_of_segment (hZc : IsClosed Z) {V u : ℂ → E} {ρ : ℝ} (hρ : ρ < 1)
    (hV : ContinuousOn V (ball 0 1)) (hu : ContinuousOn u (ball 0 1))
    (hseg : ∀ z ∈ ball (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      V z + t • (u z - V z) ∈ (extChartAt I y).target ∧
        ((extChartAt I y).symm (V z + t • (u z - V z)) ∈ Z → ‖z‖ ≤ ρ))
    {σ τ : C(𝔻, Y)} (hσ : ∀ z : 𝔻, σ z = (extChartAt I y).symm (V z))
    (hτ : ∀ z : 𝔻, τ z = (extChartAt I y).symm (u z)) (hσK : IsCompact (σ ⁻¹' Z)) :
    ∃ hτK : IsCompact (τ ⁻¹' Z), A.charge σ hσK = A.charge τ hτK := by
  have hmem (z : 𝔻) : (z : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 z.norm_lt_one
  have hVc : Continuous fun z : 𝔻 ↦ V z := hV.comp_continuous continuous_coe hmem
  have huc : Continuous fun z : 𝔻 ↦ u z := hu.comp_continuous continuous_coe hmem
  let F : σ.Homotopy τ :=
    { toFun := fun p ↦ (extChartAt I y).symm (V p.2 + (p.1 : ℝ) • (u p.2 - V p.2))
      continuous_toFun := (continuousOn_extChartAt_symm y).comp_continuous
        ((hVc.comp continuous_snd).add ((continuous_subtypeVal.comp continuous_fst).smul
          ((huc.comp continuous_snd).sub (hVc.comp continuous_snd))))
        fun p ↦ (hseg p.2 (hmem p.2) p.1 p.1.property).1
      map_zero_left := fun z ↦ by simp [hσ]
      map_one_left := fun z ↦ by simp [hτ] }
  have hK := Complex.UnitDisc.isCompact_setOf_norm_le hρ
  have hτK : IsCompact (τ ⁻¹' Z) := hK.of_isClosed_subset (hZc.preimage τ.continuous)
    fun z hz ↦ (hseg z (hmem z) 1 (by simp)).2 (by
      rw [one_smul, add_sub_cancel, ← hτ]
      exact hz)
  refine ⟨hτK, A.charge_eq_of_homotopy F ?_ hσK hτK⟩
  exact (isCompact_univ.prod hK).of_isClosed_subset (hZc.preimage F.continuous)
    fun p hp ↦ ⟨trivial, (hseg p.2 (hmem p.2) p.1 p.1.property).2 hp⟩

omit [I.Boundaryless] [IsManifold I ∞ Y] in
/-- Discs close to `V`, in a chart, are joined to `V` by segments that stay in the chart and meet
the closed set `Z` only near the points where `V` does. -/
private theorem exists_pos_forall_segment (hZc : IsClosed Z) {V : ℂ → E} {r s₀ s₁ : ℝ}
    (hr : ball (extChartAt I y y) r ⊆ (extChartAt I y).target)
    (hV : ContinuousOn V (closedBall 0 s₁))
    (hVr : ∀ z ∈ closedBall (0 : ℂ) s₁, V z ∈ ball (extChartAt I y y) r)
    (hVZ : ∀ z ∈ closedBall (0 : ℂ) s₁, (extChartAt I y).symm (V z) ∈ Z → ‖z‖ < s₀) :
    ∃ δ > 0, ∀ z ∈ closedBall (0 : ℂ) s₁, ∀ x, dist x (V z) ≤ δ →
      x ∈ ball (extChartAt I y y) r ∧ ((extChartAt I y).symm x ∈ Z → ‖z‖ ≤ s₀) := by
  have hsymm := (continuousOn_extChartAt_symm (I := I) y).mono hr
  have hO : IsOpen (ball (extChartAt I y y) r ∩ (extChartAt I y).symm ⁻¹' Zᶜ) :=
    hsymm.isOpen_inter_preimage isOpen_ball hZc.isOpen_compl
  obtain ⟨δ₁, hδ₁, h₁⟩ := ((isCompact_closedBall (0 : ℂ) s₁).image_of_continuousOn
    hV).exists_cthickening_subset_open isOpen_ball (image_subset_iff.2 hVr)
  have hK : IsCompact (closedBall (0 : ℂ) s₁ ∩ {z | s₀ ≤ ‖z‖}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨δ₂, hδ₂, h₂⟩ := (hK.image_of_continuousOn
    (hV.mono inter_subset_left)).exists_cthickening_subset_open hO
    (image_subset_iff.2 fun z hz ↦ ⟨hVr z hz.1, fun h ↦ (hVZ z hz.1 h).not_ge hz.2⟩)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz x hx ↦ ⟨h₁ (mem_cthickening_of_dist_le _ _ _ _
    (mem_image_of_mem V hz) (hx.trans (min_le_left _ _))), fun hxZ ↦ ?_⟩⟩
  by_contra! hlt
  exact (h₂ (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem V ⟨hz, hlt.le⟩)
    (hx.trans (min_le_right _ _)))).2 hxZ

/-- The point `s z` lies in the closed disc of radius `s > 0`, for `z` in the unit disc. -/
private theorem ofReal_mul_coe_mem_closedBall {s : ℝ} (hs : 0 < s) (z : 𝔻) :
    (s * z : ℂ) ∈ closedBall (0 : ℂ) s :=
  ball_subset_closedBall (Complex.UnitDisc.ofReal_mul_coe_mem_ball hs z)

omit [I.Boundaryless] [IsManifold I ∞ Y] in
/-- If a disc `V` meets the closed set `Z` only at parameters `‖z‖ < s₀ < s`, the disc
`z ↦ V (s z)` has compact preimage of `Z`. -/
private theorem isCompact_preimage_comp_mul (hZc : IsClosed Z) {V : ℂ → E} {s₀ s : ℝ} (hs : 0 < s)
    (hs₀ : s₀ < s) (hs1 : s < 1)
    (hVZ : ∀ z ∈ ball (0 : ℂ) 1, (extChartAt I y).symm (V z) ∈ Z → ‖z‖ < s₀) {σ : C(𝔻, Y)}
    (hσ : ∀ z : 𝔻, σ z = (extChartAt I y).symm (V (s * z))) : IsCompact (σ ⁻¹' Z) :=
  (Complex.UnitDisc.isCompact_setOf_norm_le ((div_lt_one hs).2 hs₀)).of_isClosed_subset
    (hZc.preimage σ.continuous) fun z hz ↦ by
      have h := hVZ _ (closedBall_subset_ball hs1 (ofReal_mul_coe_mem_closedBall hs z)) (hσ z ▸ hz)
      rw [norm_mul, Complex.norm_of_nonneg hs.le] at h
      exact (le_div_iff₀' hs).2 h.le

omit [I.Boundaryless] in
/-- A disc `u` close to `V` for `‖z‖ ≤ s`, where points close to `V z` lie in the chart and lie in
`Z` only for `‖z‖ ≤ s₀ < s`, has the charge of `V` on the disc of radius `s`. -/
private theorem exists_charge_eq_comp_mul (hZc : IsClosed Z) {V u : ℂ → E} {s₀ s δ : ℝ}
    (hs : 0 < s) (hs₀ : s₀ < s) (hs1 : s < 1) (hV : ContinuousOn V (ball 0 1))
    (hu : ContinuousOn u (ball 0 1))
    (hseg : ∀ z ∈ closedBall (0 : ℂ) s, ∀ x, dist x (V z) ≤ δ →
      x ∈ (extChartAt I y).target ∧ ((extChartAt I y).symm x ∈ Z → ‖z‖ ≤ s₀))
    (huV : ∀ z ∈ closedBall (0 : ℂ) s, dist (u z) (V z) ≤ δ) {σ : C(𝔻, Y)}
    (hσ : ∀ z : 𝔻, σ z = (extChartAt I y).symm (V (s * z))) (hσK : IsCompact (σ ⁻¹' Z)) :
    ∃ τ : C(𝔻, Y), (∀ z : 𝔻, τ z = (extChartAt I y).symm (u (s * z))) ∧
      ∃ hτK : IsCompact (τ ⁻¹' Z), A.charge τ hτK = A.charge σ hσK := by
  have hsz {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (s : ℂ) * z ∈ closedBall (0 : ℂ) s :=
    ofReal_mul_coe_mem_closedBall hs (.mk z (mem_ball_zero_iff.1 hz))
  have hcomp {f : ℂ → E} (hf : ContinuousOn f (ball 0 1)) :
      ContinuousOn (fun z ↦ f (s * z)) (ball 0 1) :=
    hf.comp (by fun_prop) fun z hz ↦ closedBall_subset_ball hs1 (hsz hz)
  have hmem (z : 𝔻) : (z : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 z.norm_lt_one
  have hseg' (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) s) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    hseg z hz (V z + t • (u z - V z)) (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg ht.2).trans (huV z hz))
  let τ : C(𝔻, Y) := ⟨fun z ↦ (extChartAt I y).symm (u (s * z)),
    (continuousOn_extChartAt_symm y).comp_continuous
      ((hcomp hu).comp_continuous continuous_coe hmem)
        fun z ↦ (hseg _ (hsz (hmem z)) _ (huV _ (hsz (hmem z)))).1⟩
  obtain ⟨hτK, hτ⟩ := A.charge_eq_of_segment hZc ((div_lt_one hs).2 hs₀) (hcomp hV) (hcomp hu)
    (fun z hz t ht ↦ ⟨(hseg' _ (hsz hz) t ht).1, fun h ↦ (le_div_iff₀' hs).2 (by
      simpa [abs_of_pos hs] using (hseg' _ (hsz hz) t ht).2 h)⟩) hσ (τ := τ) (fun _ ↦ rfl) hσK
  exact ⟨τ, fun _ ↦ rfl, hτK, hτ.symm⟩

/-- A disc `u` satisfying the Cauchy–Riemann equation in the chart at `y` gives a pseudoholomorphic
disc `z ↦ u (s z)` in the manifold. -/
private theorem isPseudoholomorphicOn_extChartAt_symm_comp {u : ℂ → E} {s : ℝ} (hs : 0 < s)
    (hs1 : s < 1) (hu : ContDiffOn ℝ 1 u (ball 0 1))
    (hucr : ∀ z ∈ ball (0 : ℂ) 1,
      fderiv ℝ u z 1 + J.inChart y (u z) (fderiv ℝ u z Complex.I) = 0)
    (hut : ∀ z ∈ closedBall (0 : ℂ) s, u z ∈ (extChartAt I y).target) :
    IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
      (fun z ↦ (extChartAt I y).symm (u (0 + s * z))) (ball 0 1) := by
  refine IsPseudoholomorphicOn.comp_add_mul (u := (extChartAt I y).symm ∘ u) (s := ball 0 s)
    (isPseudoholomorphicOn_iff.2 fun z hz ↦ ?_) hs subset_rfl
  have hz' := ball_subset_closedBall hz
  have hz1 := closedBall_subset_ball hs1 hz'
  exact (isPseudoholomorphicAt_extChartAt_symm_comp J y
    ((hu.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hz1))
    (hut z hz') (hucr z hz1)).isPseudoholomorphicWithinAt

variable [MeasurableSpace E] [BorelSpace E]

include A

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The counting step.** Let `u` be a `J`-holomorphic disc in the chart at `y`, joined to the disc
`V` for `|z| ≤ s₁` by segments meeting `Z` only at parameters `|z| ≤ s₀ < s₁`, and meeting `Z` there
countably often. Then the charge of `V` bounds the number of points of `Z` that `u` and `V`
share. -/
private theorem card_le_charge_of_segment (hZc : IsClosed Z) {U : Set Y} {r : ℝ}
    (hball : ball (extChartAt I y y) r ⊆ (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' U)
    {V u : ℂ → E} {s₀ s₁ : ℝ} (hs₁ : 0 < s₁) (hs₀₁ : s₀ < s₁) (hs₁1 : s₁ < 1)
    (hV : ContinuousOn V (ball 0 1)) (hu : ContDiffOn ℝ 1 u (ball 0 1))
    (hucr : ∀ z ∈ ball (0 : ℂ) 1,
      fderiv ℝ u z 1 + J.inChart y (u z) (fderiv ℝ u z Complex.I) = 0)
    (hseg : ∀ z ∈ closedBall (0 : ℂ) s₁, ∀ t ∈ Icc (0 : ℝ) 1,
      V z + t • (u z - V z) ∈ ball (extChartAt I y y) r ∧
        ((extChartAt I y).symm (V z + t • (u z - V z)) ∈ Z → ‖z‖ ≤ s₀))
    (hcount : {z | ‖z‖ ≤ s₁ ∧ u z ∈ extChartAt I y '' (Z ∩ U)}.Countable) {σ : C(𝔻, Y)}
    (hσ : ∀ z : 𝔻, σ z = (extChartAt I y).symm (V z)) (hK : IsCompact (σ ⁻¹' Z))
    (hKs : ∀ z : 𝔻, σ z ∈ Z → ‖(z : ℂ)‖ < s₀) {T : Finset 𝔻} (hTZ : ∀ a ∈ T, σ a ∈ Z)
    (huT : ∀ a ∈ T, u a = V a) : (T.card : ℤ) ≤ A.charge σ hK := by
  have hmem (z : 𝔻) : (z : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 z.norm_lt_one
  have hsub : closedBall (0 : ℂ) s₁ ⊆ ball 0 1 := closedBall_subset_ball hs₁1
  have h0 : ‖(0 : ℂ)‖ + s₁ ≤ 1 := by simpa using hs₁1.le
  have hnorm (z : ℂ) : ‖(s₁ : ℂ) * z‖ = s₁ * ‖z‖ := by
    rw [norm_mul, Complex.norm_of_nonneg hs₁.le]
  have hs₁z {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (s₁ : ℂ) * z ∈ closedBall (0 : ℂ) s₁ := by
    rw [mem_closedBall_zero_iff, hnorm]
    exact mul_le_of_le_one_right hs₁.le (mem_ball_zero_iff.1 hz).le
  have hcomp {f : ℂ → E} (hf : ContinuousOn f (ball 0 1)) :
      ContinuousOn (fun z ↦ f (s₁ * z)) (ball 0 1) :=
    hf.comp (by fun_prop) fun z hz ↦ hsub (hs₁z hz)
  have hur {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) s₁) : u z ∈ ball (extChartAt I y y) r := by
    simpa using (hseg z hz 1 (by simp)).1
  -- The restriction of `σ` to `|z| < s₁`, and the disc `τ` given there by `u`.
  let τ : C(𝔻, Y) := ⟨fun z ↦ (extChartAt I y).symm (u (s₁ * z)),
    (continuousOn_extChartAt_symm y).comp_continuous
      ((hcomp hu.continuousOn).comp_continuous continuous_coe hmem)
        fun z ↦ (hball (hur (hs₁z (hmem z)))).1⟩
  have hK₁ : IsCompact ((σ.comp (subdisc 0 s₁ h0 hs₁)) ⁻¹' Z) :=
    isCompact_subdisc_preimage hK fun z hz ↦ by simpa using ((hKs z hz).trans hs₀₁).ne
  obtain ⟨hτK, hτ⟩ := A.charge_eq_of_segment hZc ((div_lt_one hs₁).2 hs₀₁) (hcomp hV)
    (hcomp hu.continuousOn) (fun z hz t ht ↦ ⟨(hball (hseg _ (hs₁z hz) t ht).1).1, fun h ↦
      (le_div_iff₀' hs₁).2 ((hnorm z).symm.trans_le ((hseg _ (hs₁z hz) t ht).2 h))⟩)
    (σ := σ.comp (subdisc 0 s₁ h0 hs₁)) (τ := τ)
    (fun z ↦ by rw [ContinuousMap.comp_apply, hσ, coe_subdisc_apply, zero_add]) (fun _ ↦ rfl) hK₁
  have hhol := isPseudoholomorphicOn_extChartAt_symm_comp (J := J) hs₁ hs₁1 hu hucr
    fun z hz ↦ (hball (hur hz)).1
  have hτu (z : 𝔻) : (extChartAt I y).symm (u (0 + s₁ * z)) = τ z := by
    rw [zero_add, ContinuousMap.coe_mk]
  have hfin : (τ ⁻¹' Z).Finite := by
    refine A.finite_preimage_of_countable hτK ((hcount.preimage (f := fun z : 𝔻 ↦ (s₁ : ℂ) * z)
      ((mul_right_injective₀ (ofReal_ne_zero.2 hs₁.ne')).comp coe_injective)).mono fun z hz ↦ ?_)
      _ hτu hhol
    have h := hball (hur (hs₁z (hmem z)))
    exact ⟨mem_closedBall_zero_iff.1 (hs₁z (hmem z)), _, ⟨hz, h.2⟩, (extChartAt I y).right_inv h.1⟩
  have hle : T.card ≤ hfin.toFinset.card := by
    refine Finset.card_le_card_of_surjOn (subdisc 0 s₁ h0 hs₁) fun a ha ↦ ?_
    obtain ⟨b, rfl⟩ := (mem_range_subdisc (hc := h0) (hr := hs₁)).2
      (mem_ball_zero_iff.2 ((hKs a (hTZ a ha)).trans hs₀₁))
    refine ⟨b, hfin.mem_toFinset.2 ?_, rfl⟩
    rw [mem_preimage, ← hτu, ← coe_subdisc_apply (hc := h0) (hr := hs₁), huT _ ha, ← hσ]
    exact hTZ _ ha
  rw [A.charge_eq_charge_comp_subdisc hK h0 hs₁
    (fun z hz ↦ mem_ball_zero_iff.2 ((hKs z hz).trans hs₀₁)) hK₁, hτ]
  exact (Nat.cast_le.2 hle).trans
    (A.card_le_charge hτK _ hτu hhol hfin.toFinset fun z ↦ by simp)

/-- **A small pseudoholomorphic disc meets the support finitely often, if compactly.** Let `Z` be a
closed subset of an almost complex manifold `(Y, J)` without boundary, modelled on a space of
dimension at least `4`, carrying a positive cohomology assignment, and let `Z` have finite
two-dimensional Hausdorff measure near `y`, in the chart there. Then there are `r > 0` and `κ > 0`
with the following property. Let `V` be a disc in the chart at `y` that satisfies the Cauchy–Riemann
equation for `J` read in the chart. Suppose that `V` stays within `r` of the image of `y`, that its
derivative has norm at most `r`, and that its derivative differs by at most `κ ‖L‖` from one nonzero
map `L : ℂ → E` that is complex linear for the structure at `y`. If the disc `σ` in `Y` given by `V`
meets `Z` in a compact set, it meets `Z` in a finite set. -/
theorem exists_pos_forall_finite_preimage_of_chart (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z)
    {U : Set Y} (hU : U ∈ 𝓝 y) (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) :
    ∃ r > 0, ∃ κ > 0, ∀ (V : ℂ → E) (L : ℂ →L[ℝ] E), L ≠ 0 →
      L 1 + J.inChart y (extChartAt I y y) (L Complex.I) = 0 → ContDiffOn ℝ 1 V (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖V z - extChartAt I y y‖ < r) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z‖ ≤ r) →
      (∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ V z 1 + J.inChart y (V z) (fderiv ℝ V z Complex.I) = 0) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z - L‖ ≤ κ * ‖L‖) →
      ∀ σ : C(𝔻, Y), (∀ z : 𝔻, σ z = (extChartAt I y).symm (V z)) →
        IsCompact (σ ⁻¹' Z) → (σ ⁻¹' Z).Finite := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨r₀, hr₀, κ, hκ, H⟩ := exists_pos_forall_exists_forall_eq_and_countable hE
    ((J.contDiffAt_inChart y (mem_extChartAt_target y)).of_le (by simp))
    (by filter_upwards [extChartAt_target_mem_nhds (I := I) y] with z hz w
        using J.inChart_inChart y hz w) one_pos
    (ne_top_of_le_ne_top hZ (measure_mono inter_subset_left))
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (extChartAt_target_mem_nhds (I := I) y) (extChartAt_preimage_mem_nhds (I := I) hU))
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, κ, hκ, fun V L hL hLJ hV hVr hDV hcr hVL σ hσ hK ↦ ?_⟩
  by_contra hinf
  have hmem (z : 𝔻) : (z : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 z.norm_lt_one
  -- One more point of `σ⁻¹(Z)` than the charge of `σ`, and a disc `|z| < s₁ < 1` containing
  -- `σ⁻¹(Z)` well inside.
  obtain ⟨T, hTZ, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((A.charge σ hK).toNat + 1)
  obtain ⟨s₀, ⟨hs₀, hs₀1⟩, hKs⟩ := exists_pos_lt_subset_ball one_pos
    (hK.image continuous_coe).isClosed (image_subset_iff.2 fun z _ ↦ hmem z)
  obtain ⟨s₁, hs₀₁, hs₁1⟩ := exists_between hs₀1
  have hs₁ : 0 < s₁ := hs₀.trans hs₀₁
  have hsub : closedBall (0 : ℂ) s₁ ⊆ ball 0 1 := closedBall_subset_ball hs₁1
  obtain ⟨δ, hδ, hseg⟩ := exists_pos_forall_segment hZc (hball.trans inter_subset_left)
    (hV.continuousOn.mono hsub)
    (fun z hz ↦ mem_ball_iff_norm.2 ((hVr z (hsub hz)).trans_le (min_le_right _ _)))
    (s₀ := s₀) fun z hz hzZ ↦ mem_ball_zero_iff.1 (hKs
      ⟨.mk z (mem_ball_zero_iff.1 (hsub hz)), by simpa [hσ] using hzZ, by simp⟩)
  obtain ⟨u, hu, hucr, huT, huV, hcount⟩ := H V L hL hLJ hV
    (fun z hz ↦ (hVr z hz).trans_le (min_le_left _ _))
    (fun z hz ↦ (hDV z hz).trans (min_le_left _ _)) hcr hVL (T.image (↑)) hs₁1 hδ
  have hcard := A.card_le_charge_of_segment hZc hball hs₁ hs₀₁ hs₁1 hV.continuousOn hu hucr
    (fun z hz t ht ↦ hseg z hz _ ?_) hcount hσ hK
    (fun z hz ↦ mem_ball_zero_iff.1 (hKs (mem_image_of_mem _ hz))) hTZ
    fun a ha ↦ huT a (Finset.mem_image_of_mem _ ha)
  · omega
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (huV z (hsub hz))

/-- The finiteness statement of
`TauCeti.PositiveCohomologyAssignment.exists_pos_forall_finite_preimage_of_chart` for the disc
`z ↦ v (R z)` that rescales a disc `v` of radius `R`. -/
private theorem exists_pos_forall_finite_preimage_comp_mul_of_norm_le (hE : 4 ≤ finrank ℝ E)
    (hZc : IsClosed Z) {U : Set Y} (hU : U ∈ 𝓝 y) (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) :
    ∃ r > 0, ∃ κ > 0, ∀ (v : ℂ → E) (L : ℂ →L[ℝ] E), L ≠ 0 →
      L 1 + J.inChart y (extChartAt I y y) (L Complex.I) = 0 → ∀ R : ℝ, 0 < R →
      ContDiffOn ℝ 1 v (ball 0 R) →
      (∀ z ∈ ball (0 : ℂ) R, fderiv ℝ v z 1 + J.inChart y (v z) (fderiv ℝ v z Complex.I) = 0) →
      (∀ z ∈ ball (0 : ℂ) R, v z ∈ ball (extChartAt I y y) r ∧ R * ‖fderiv ℝ v z‖ ≤ r ∧
        ‖fderiv ℝ v z - L‖ ≤ κ * ‖L‖) →
      ∀ σ : C(𝔻, Y), (∀ z : 𝔻, σ z = (extChartAt I y).symm (v (R * z))) →
        IsCompact (σ ⁻¹' Z) → (σ ⁻¹' Z).Finite := by
  obtain ⟨r, hr, κ, hκ, H⟩ := A.exists_pos_forall_finite_preimage_of_chart hE hZc hU hZ
  refine ⟨r, hr, κ, hκ, fun v L hL hLJ R hR hv hvCR hvr σ hσ hK ↦ ?_⟩
  have hRz {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (R : ℂ) * z ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR hz
  have hd (z : ℂ) : fderiv ℝ (fun z ↦ v (R * z)) z = R • fderiv ℝ v (R * z) := by
    simpa only [Complex.real_smul] using fderiv_comp_smul (𝕜 := ℝ) (f := v) (c := R) (x := z)
  have hRn (T : ℂ →L[ℝ] E) : ‖R • T‖ = R * ‖T‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
  refine H (fun z ↦ v (R * z)) (R • L) (smul_ne_zero hR.ne' hL) ?_
    (hv.comp (by fun_prop) fun z hz ↦ hRz hz)
    (fun z hz ↦ mem_ball_iff_norm.1 (hvr _ (hRz hz)).1) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_) σ hσ hK
  · simp only [smul_apply, map_smul, ← smul_add, hLJ, smul_zero]
  · rw [hd z, hRn]
    exact (hvr _ (hRz hz)).2.1
  · rw [hd z]
    simp only [smul_apply, map_smul, ← smul_add]
    rw [hvCR _ (hRz hz), smul_zero]
  · rw [hd z, ← smul_sub, hRn, hRn, mul_left_comm]
    gcongr
    exact (hvr _ (hRz hz)).2.2

/-- **Charges and finiteness persist under `C¹` convergence of discs.** Let `Z` be a closed subset
of an almost complex manifold `(Y, J)` without boundary, modelled on a space of dimension at least
`4`, carrying a positive cohomology assignment `A`, and let `Z` have finite two-dimensional
Hausdorff measure near `y`, in the chart there. Let `O` be a neighbourhood of `y`. Then there are
`r > 0` and `κ > 0` with the following property. Let `V` be a `C¹` disc in the chart at `y` that
stays within `r` of the image of `y`, with derivative of norm at most `r` and within `κ ‖L‖` of one
nonzero map `L : ℂ → E` that is complex linear for the structure at `y`. Let `V` meet `Z` only at
parameters `‖z‖ < s₀`, where `s₀ < s < 1`. Let `u i` be discs that satisfy the Cauchy–Riemann
equation for `J` read in the chart, and converge to `V` locally uniformly together with their
derivatives. Then the disc `z ↦ V (s z)` has compact preimage of `Z`. For large `i` the disc
`z ↦ u i (s z)` is a pseudoholomorphic disc in `O` which meets `Z` in a finite set and has the same
charge. -/
theorem exists_pos_forall_eventually_finite_preimage_and_charge_eq (hE : 4 ≤ finrank ℝ E)
    (hZc : IsClosed Z) {U : Set Y} (hU : U ∈ 𝓝 y) (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤)
    {O : Set Y} (hO : O ∈ 𝓝 y) :
    ∃ r > 0, ∃ κ > 0, ∀ (V : ℂ → E) (L : ℂ →L[ℝ] E), L ≠ 0 →
      L 1 + J.inChart y (extChartAt I y y) (L Complex.I) = 0 → ContDiffOn ℝ 1 V (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖V z - extChartAt I y y‖ < r) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z‖ ≤ r) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z - L‖ ≤ κ * ‖L‖) →
      ∀ {s₀ s : ℝ}, 0 < s → s₀ < s → s < 1 →
      (∀ z ∈ ball (0 : ℂ) 1, (extChartAt I y).symm (V z) ∈ Z → ‖z‖ < s₀) →
      ∀ {ι : Type*} {l : Filter ι} {u : ι → ℂ → E}, (∀ i, ContDiffOn ℝ 1 (u i) (ball 0 1)) →
      (∀ i, ∀ z ∈ ball (0 : ℂ) 1,
        fderiv ℝ (u i) z 1 + J.inChart y (u i z) (fderiv ℝ (u i) z Complex.I) = 0) →
      TendstoLocallyUniformlyOn u V l (ball 0 1) →
      TendstoLocallyUniformlyOn (fun i ↦ fderiv ℝ (u i)) (fderiv ℝ V) l (ball 0 1) →
      ∀ σ : C(𝔻, Y), (∀ z : 𝔻, σ z = (extChartAt I y).symm (V (s * z))) →
      ∃ hσ : IsCompact (σ ⁻¹' Z), ∀ᶠ i in l, ∃ (τ : C(𝔻, Y)) (hτ : (τ ⁻¹' Z).Finite),
        (∀ z : 𝔻, τ z = (extChartAt I y).symm (u i (s * z))) ∧
        IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
          (fun z ↦ (extChartAt I y).symm (u i (s * z))) (ball 0 1) ∧
        range τ ⊆ O ∧ A.charge τ hτ.isCompact = A.charge σ hσ := by
  obtain ⟨r₁, hr₁, κ, hκ, H⟩ :=
    A.exists_pos_forall_finite_preimage_comp_mul_of_norm_le hE hZc hU hZ
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (extChartAt_target_mem_nhds (I := I) y) (extChartAt_preimage_mem_nhds (I := I) hO))
  have hball := (ball_subset_ball (min_le_right r₁ r₂)).trans hball₂
  refine ⟨min (r₁ / 2) (min r₁ r₂), by positivity, κ / 2, by positivity, fun V L hL hLJ hV hVr hDV
    hVL s₀ s hs hs₀ hs1 hVZ ι l u hu hucr huV hduV σ hσ ↦ ?_⟩
  have hsub : closedBall (0 : ℂ) s ⊆ ball 0 1 := closedBall_subset_ball hs1
  have hσK := isCompact_preimage_comp_mul hZc hs hs₀ hs1 hVZ hσ
  refine ⟨hσK, ?_⟩
  obtain ⟨δ, hδ, hseg⟩ := exists_pos_forall_segment hZc (hball.trans inter_subset_left)
    (hV.continuousOn.mono hsub)
    (fun z hz ↦ mem_ball_iff_norm.2 ((hVr z (hsub hz)).trans_le (min_le_right _ _)))
    fun z hz ↦ hVZ z (hsub hz)
  have hcpt := isCompact_closedBall (0 : ℂ) s
  have h1 := Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 huV _ hsub hcpt) δ hδ
  have hη : 0 < min (r₁ / 2) (κ / 2 * ‖L‖) := by positivity
  have h2 := Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hduV _ hsub hcpt) _ hη
  filter_upwards [h1, h2] with i hi hdi
  have hur {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) s) := (hseg z hz (u i z) (by
    rw [dist_comm]
    exact (hi z hz).le)).1
  obtain ⟨τ, hτ, hτK, hch⟩ := A.exists_charge_eq_comp_mul hZc hs hs₀ hs1 hV.continuousOn
    (hu i).continuousOn (fun z hz x hx ↦ ⟨(hball (hseg z hz x hx).1).1, (hseg z hz x hx).2⟩)
    (fun z hz ↦ (dist_comm (V z) _ ▸ hi z hz).le) hσ hσK
  have hfin := H (u i) L hL hLJ s hs ((hu i).mono (ball_subset_closedBall.trans hsub))
    (fun z hz ↦ hucr i z (hsub (ball_subset_closedBall hz))) (fun z hz ↦ ?_) τ hτ hτK
  · refine ⟨τ, hfin, hτ, ?_, range_subset_iff.2 fun z ↦ hτ z ▸
      (hball (hur (ofReal_mul_coe_mem_closedBall hs z))).2, hch⟩
    simpa only [zero_add] using isPseudoholomorphicOn_extChartAt_symm_comp (J := J) hs hs1 (hu i)
      (hucr i) fun z hz ↦ (hball (hur hz)).1
  · have hz' := ball_subset_closedBall hz
    have hd := lt_min_iff.1 (hdi z hz')
    rw [dist_comm, dist_eq_norm] at hd
    have hV' := (hDV z (hsub hz')).trans (min_le_left _ _)
    refine ⟨ball_subset_ball (min_le_left _ _) (hur hz'),
      (mul_le_of_le_one_left (norm_nonneg _) hs1.le).trans ?_, ?_⟩
    · linarith [norm_le_norm_add_norm_sub' (fderiv ℝ (u i) z) (fderiv ℝ V z)]
    · linarith [norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (u i) z) (fderiv ℝ V z) L,
        hVL z (hsub hz')]

/-- **Rescaled pseudoholomorphic discs meet the support finitely often, if compactly.** Under the
hypotheses of `TauCeti.PositiveCohomologyAssignment.exists_pos_forall_finite_preimage_of_chart`,
there are `r > 0` and `κ > 0` with the following property. Let `v` be a `C¹` disc of radius `ε` in
the chart at `y` that satisfies the Cauchy–Riemann equation for `J` read in the chart. Suppose that
`v` stays within `r` of the image of `y`, and that its derivative differs by less than
`min 1 (κ ‖L‖)` from one nonzero map `L : ℂ → E` that is complex linear for the structure at `y`,
where `ε (‖L‖ + 1) ≤ r`. If, for `0 < R < ε`, the disc `σ z = v (R z)` in `Y` meets `Z` in a compact
set, it meets `Z` in a finite set. -/
theorem exists_pos_forall_finite_preimage_comp_mul (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z)
    {U : Set Y} (hU : U ∈ 𝓝 y) (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) :
    ∃ r > 0, ∃ κ > 0, ∀ (v : ℂ → E) (L : ℂ →L[ℝ] E), L ≠ 0 →
      L 1 + J.inChart y (extChartAt I y y) (L Complex.I) = 0 → ∀ ε : ℝ, ε * (‖L‖ + 1) ≤ r →
      ContDiffOn ℝ 1 v (ball 0 ε) →
      (∀ z ∈ ball (0 : ℂ) ε, fderiv ℝ v z 1 + J.inChart y (v z) (fderiv ℝ v z Complex.I) = 0) →
      (∀ z ∈ ball (0 : ℂ) ε, v z ∈ ball (extChartAt I y y) r ∧
        ‖fderiv ℝ v z - L‖ < min 1 (κ * ‖L‖)) →
      ∀ R : ℝ, 0 < R → R < ε → ∀ σ : C(𝔻, Y), (∀ z : 𝔻, σ z = (extChartAt I y).symm (v (R * z))) →
        IsCompact (σ ⁻¹' Z) → (σ ⁻¹' Z).Finite := by
  obtain ⟨r, hr, κ, hκ, H⟩ :=
    A.exists_pos_forall_finite_preimage_comp_mul_of_norm_le hE hZc hU hZ
  refine ⟨r, hr, κ, hκ, fun v L hL hLJ ε hε hv hvCR hvr R hR hRε σ hσ hK ↦ ?_⟩
  have hsub : ball (0 : ℂ) R ⊆ ball 0 ε := ball_subset_ball hRε.le
  refine H v L hL hLJ R hR (hv.mono hsub) (fun z hz ↦ hvCR z (hsub hz)) (fun z hz ↦ ?_) σ hσ hK
  have hlt := lt_min_iff.1 (hvr z (hsub hz)).2
  exact ⟨(hvr z (hsub hz)).1, (mul_le_mul hRε.le (by
    linarith [norm_le_norm_add_norm_sub' (fderiv ℝ v z) L]) (norm_nonneg _)
      (hR.trans hRε).le).trans hε, hlt.2.le⟩

end PositiveCohomologyAssignment

namespace PositiveCohomologyAssignment

variable {N E H Y : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I ∞ Y] {J : SmoothAlmostComplexStructure I Y} {Z : Set Y}
  (A : PositiveCohomologyAssignment J Z) {e : OpenPartialHomeomorph (N × ℂ) Y}

include A

/-- **Every leaf near the central one meets the support finitely often, on small discs.** Let `Z` be
a closed subset of an almost complex manifold `(Y, J)` without boundary, modelled on a space of
dimension at least `4`, carrying a positive cohomology assignment. Let `e` be a foliation by
`J`-holomorphic discs, such that `Z` has finite two-dimensional Hausdorff measure near `e 0`, in the
chart there. Then there is `δ > 0` such that for `‖w‖ < δ` and `0 < R < δ` the disc `z ↦ e (w, R z)`
meets `Z` in a finite set, if it meets `Z` in a compact set. -/
theorem exists_pos_forall_finite_preimage_leaf (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z)
    (h : IsDiscFoliation J e) {U : Set Y} (hU : U ∈ 𝓝 (e 0))
    (hZ : μH[2] (extChartAt I (e 0) '' (Z ∩ U)) ≠ ⊤) :
    ∃ δ > 0, ∀ w : N, ‖w‖ < δ → ∀ R : ℝ, 0 < R → R < δ → ∀ σ : C(𝔻, Y),
      (∀ z : 𝔻, σ z = e (w, R • (z : ℂ))) → IsCompact (σ ⁻¹' Z) → (σ ⁻¹' Z).Finite := by
  obtain ⟨r, hr, κ, hκ, H⟩ := A.exists_pos_forall_finite_preimage_comp_mul hE hZc hU hZ
  set L := IsDiscFoliation.leafDeriv I e (e 0) 0
  have h0 : (0 : N × ℂ) ∈ IsDiscFoliation.chartSource I e (e 0) := h.zero_mem_chartSource
  have hL : L ≠ 0 := h.leafDeriv_ne_zero h0
  obtain ⟨δ, hδ, hball⟩ := h.exists_pos_forall_dist_leafDeriv_lt hr
    (ε := min 1 (κ * ‖L‖)) (by positivity)
  set ε := min δ (r / (‖L‖ + 1))
  refine ⟨ε, lt_min hδ (by positivity), fun w hw R hR hRε σ hσ hK ↦ ?_⟩
  -- The leaf through `w`, read in the chart at `e 0`, on the disc of radius `ε`.
  have hp (z : ℂ) (hz : z ∈ ball (0 : ℂ) ε) := hball (w, z) (by
    rw [mem_ball_zero_iff, Prod.norm_mk]
    exact max_lt (hw.trans_le (min_le_left _ _)) ((mem_ball_zero_iff.1 hz).trans_le
      (min_le_left _ _)))
  have hd (z : ℂ) (hz : z ∈ ball (0 : ℂ) ε) :
      fderiv ℝ (fun z ↦ extChartAt I (e 0) (e (w, z))) z =
        IsDiscFoliation.leafDeriv I e (e 0) (w, z) :=
    (h.hasFDerivAt_leaf (hp z hz).1).fderiv
  refine H (fun z ↦ extChartAt I (e 0) (e (w, z))) L hL (h.leafDeriv_cauchyRiemann h0) ε
    ((le_div_iff₀ (by positivity)).1 (min_le_right _ _))
    ((h.contDiffOn_chart (y := e 0)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun z hz ↦ (hp z hz).1) (fun z hz ↦ ?_) (fun z hz ↦ ?_) R hR hRε σ (fun z ↦ ?_) hK
  · rw [hd z hz]
    exact h.leafDeriv_cauchyRiemann (hp z hz).1
  · rw [hd z hz, ← dist_eq_norm]
    exact ⟨(hp z hz).2.1, (hp z hz).2.2⟩
  · have hz : R • (z : ℂ) ∈ ball (0 : ℂ) ε := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
      exact (mul_le_of_le_one_right hR.le z.norm_lt_one.le).trans_lt hRε
    rw [hσ, ← Complex.real_smul, (extChartAt I (e 0)).left_inv
      (IsDiscFoliation.mem_chartSource_iff.1 (hp _ hz).1).2]

end PositiveCohomologyAssignment

end TauCeti
