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
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.CountablePreimage
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann

/-!
# Small pseudoholomorphic discs meet the support of a cohomology assignment finitely often

Let `A` be a positive cohomology assignment (`TauCeti.PositiveCohomologyAssignment`) to a closed
subset `Z` of locally finite two-dimensional Hausdorff measure in an almost complex manifold
`(Y, J)` without boundary, of real dimension at least four. In Taubes's reconstruction of a
pseudoholomorphic curve from the large-parameter limits of Seiberg–Witten solutions, `Z` is the
support of the limiting curve. The area bound and Eilenberg's inequality show only that *almost
every* disc of a family meets `Z` in finitely many points. This file shows that *every* small disc
in the leaves of a foliation by `J`-holomorphic discs does so, if it meets `Z` in a compact set.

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
  have hK₁ : IsCompact ((σ.comp (subdisc 0 s₁ h0 hs₁)) ⁻¹' Z) := by
    refine (Complex.UnitDisc.isCompact_setOf_norm_le ((div_lt_one hs₁).2 hs₀₁)).of_isClosed_subset
      (hZc.preimage (ContinuousMap.continuous _)) fun z hz ↦ ?_
    have h := hKs _ hz
    rw [coe_subdisc_apply, zero_add, hnorm] at h
    exact (le_div_iff₀' hs₁).2 h.le
  obtain ⟨hτK, hτ⟩ := A.charge_eq_of_segment hZc ((div_lt_one hs₁).2 hs₀₁) (hcomp hV)
    (hcomp hu.continuousOn) (fun z hz t ht ↦ ⟨(hball (hseg _ (hs₁z hz) t ht).1).1, fun h ↦
      (le_div_iff₀' hs₁).2 ((hnorm z).symm.trans_le ((hseg _ (hs₁z hz) t ht).2 h))⟩)
    (σ := σ.comp (subdisc 0 s₁ h0 hs₁)) (τ := τ)
    (fun z ↦ by rw [ContinuousMap.comp_apply, hσ, coe_subdisc_apply, zero_add]) (fun _ ↦ rfl) hK₁
  have hhol := isPseudoholomorphicOn_extChartAt_symm_comp (J := J) hs₁ hs₁1 hu hucr
    fun z hz ↦ (hball (hur hz)).1
  have hτu (z : 𝔻) : (extChartAt I y).symm (u (0 + s₁ * z)) = τ z := by rw [zero_add]; rfl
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

/-- **A small pseudoholomorphic disc meets the support finitely often, if compactly.** -/
private theorem exists_pos_forall_finite_preimage_of_chart (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z)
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
        using J.inChart_inChart y hz w) hZ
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

end PositiveCohomologyAssignment

section Chart

variable {N E H Y : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I ∞ Y] {J : SmoothAlmostComplexStructure I Y}
  {e : OpenPartialHomeomorph (N × ℂ) Y} {y : Y}

namespace IsDiscFoliation

/-- The part of the parameter domain of a foliation that maps into the chart at `y`. -/
private def chartSource (I : ModelWithCorners ℝ E H) (e : OpenPartialHomeomorph (N × ℂ) Y) (y : Y) :
    Set (N × ℂ) :=
  e.source ∩ e ⁻¹' (extChartAt I y).source

omit [NormedSpace ℝ N] [IsManifold I ∞ Y] in
private theorem isOpen_chartSource : IsOpen (chartSource I e y) :=
  e.isOpen_inter_preimage (isOpen_extChartAt_source y)

private theorem contDiffOn_chart (h : IsDiscFoliation J e) :
    ContDiffOn ℝ 1 (extChartAt I y ∘ e) (chartSource I e y) := by
  have : IsManifold I 1 Y := .of_le (n := ∞) (by simp)
  refine contMDiffOn_iff_contDiffOn.1 (ContMDiffOn.comp (t := (chartAt H y).source)
    contMDiffOn_extChartAt (h.contMDiffOn.mono inter_subset_left) fun p hp ↦ ?_)
  simpa using hp.2

/-- The derivative of the leaves, read in the chart at `y`. -/
private def leafDeriv (I : ModelWithCorners ℝ E H) (e : OpenPartialHomeomorph (N × ℂ) Y) (y : Y)
    (p : N × ℂ) : ℂ →L[ℝ] E :=
  fderiv ℝ (extChartAt I y ∘ e) p ∘L ContinuousLinearMap.inr ℝ N ℂ

private theorem hasFDerivAt_leaf (h : IsDiscFoliation J e) {w : N} {z : ℂ}
    (hp : (w, z) ∈ chartSource I e y) :
    HasFDerivAt (fun z ↦ extChartAt I y (e (w, z))) (leafDeriv I e y (w, z)) z :=
  (((h.contDiffOn_chart).differentiableOn one_ne_zero).differentiableAt
    (isOpen_chartSource.mem_nhds hp)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right w z)

private theorem leafDeriv_cauchyRiemann (h : IsDiscFoliation J e) {p : N × ℂ}
    (hp : p ∈ chartSource I e y) : leafDeriv I e y p 1 +
      J.inChart y (extChartAt I y (e p)) (leafDeriv I e y p Complex.I) = 0 := by
  have hhol := h.isPseudoholomorphicAt p.1 (h.mem_source_iff.1 hp.1)
  rw [← SmoothAlmostComplexStructure.ofComplexManifold_self_eq_constSmooth] at hhol
  have := IsPseudoholomorphicAt.fderiv_extChartAt_comp_add_eq_zero_of_mem (c := (0 : ℂ)) y
    (z := p.2) (by simp) (by simpa using hhol) (by simpa using hp.2)
  have heq : extChartAt I y ∘ (fun z ↦ e (p.1, z)) ∘ (extChartAt 𝓘(ℝ, ℂ) (0 : ℂ)).symm =
      fun z ↦ extChartAt I y (e (p.1, z)) := by
    ext z
    simp
  rw [heq, (h.hasFDerivAt_leaf (w := p.1) (z := p.2) hp).fderiv] at this
  exact this

private theorem leafDeriv_ne_zero [I.Boundaryless] (h : IsDiscFoliation J e) {p : N × ℂ}
    (hp : p ∈ chartSource I e y) : leafDeriv I e y p ≠ 0 := by
  have : IsManifold I 1 Y := .of_le (n := ∞) (by simp)
  -- The inverse of the foliation chart, read in the chart at `y`, is a left inverse.
  have hx : extChartAt I y (e p) ∈ (extChartAt I y).target := (extChartAt I y).map_source hp.2
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I y).symm (extChartAt I y (e p)) :=
    (mdifferentiableWithinAt_extChartAt_symm hx).mdifferentiableAt (by simp [I.range_eq_univ])
  have hinv : MDifferentiableAt I 𝓘(ℝ, N × ℂ) e.symm
      ((extChartAt I y).symm (extChartAt I y (e p))) := by
    rw [(extChartAt I y).left_inv hp.2]
    exact (h.contMDiffOn_symm.mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_target.mem_nhds (e.map_source hp.1))
  have hd := (mdifferentiableAt_iff_differentiableAt.1 (hinv.comp _ hsymm)).hasFDerivAt.comp p
    ((h.contDiffOn_chart.differentiableOn one_ne_zero).differentiableAt
      (isOpen_chartSource.mem_nhds hp)).hasFDerivAt
  have hid : (e.symm ∘ (extChartAt I y).symm) ∘ (extChartAt I y ∘ e) =ᶠ[𝓝 p] id := by
    filter_upwards [isOpen_chartSource.mem_nhds hp] with q hq
    simp only [Function.comp_apply, (extChartAt I y).left_inv hq.2, e.left_inv hq.1, id]
  have hcomp := hd.unique ((hasFDerivAt_id p).congr_of_eventuallyEq hid)
  intro h0
  have h1 : fderiv ℝ (extChartAt I y ∘ e) p (0, 1) = 0 :=
    congrArg (fun T : ℂ →L[ℝ] E ↦ T 1) h0
  have h2 := DFunLike.congr_fun hcomp (0, 1)
  rw [ContinuousLinearMap.comp_apply, h1, map_zero] at h2
  exact zero_ne_one (α := ℂ) (congrArg Prod.snd h2)

private theorem zero_mem_chartSource (h : IsDiscFoliation J e) :
    (0 : N × ℂ) ∈ chartSource I e (e 0) :=
  ⟨h.mem_source_iff.2 (by simp), mem_extChartAt_source (e 0)⟩

/-- Near the origin the leaves are close to `e 0` in the chart there, with derivative close to that
of the central leaf at `0`. -/
private theorem exists_pos_forall_dist_leafDeriv_lt (h : IsDiscFoliation J e) {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ ball (0 : N × ℂ) δ, p ∈ chartSource I e (e 0) ∧
      dist (extChartAt I (e 0) (e p)) (extChartAt I (e 0) (e 0)) < r ∧
      dist (leafDeriv I e (e 0) p) (leafDeriv I e (e 0) 0) < 1 ∧
      dist (leafDeriv I e (e 0) p) (leafDeriv I e (e 0) 0) < ε := by
  have h0 := isOpen_chartSource.mem_nhds (h.zero_mem_chartSource)
  have hcont : ContinuousAt (leafDeriv I e (e 0)) 0 :=
    ((h.contDiffOn_chart.continuousOn_fderiv_of_isOpen isOpen_chartSource le_rfl).continuousAt
      h0).clm_comp continuousAt_const
  have hG : ContinuousAt (extChartAt I (e 0) ∘ e) 0 :=
    h.contDiffOn_chart.continuousOn.continuousAt h0
  exact Metric.eventually_nhds_iff_ball.1 ((eventually_mem_set.2 h0).and
    ((Metric.tendsto_nhds.1 hG r hr).and ((Metric.tendsto_nhds.1 hcont 1 one_pos).and
      (Metric.tendsto_nhds.1 hcont ε hε))))

end IsDiscFoliation

end Chart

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
  obtain ⟨r, hr, κ, hκ, H⟩ := A.exists_pos_forall_finite_preimage_of_chart hE hZc hU hZ
  set L := IsDiscFoliation.leafDeriv I e (e 0) 0
  have h0 : (0 : N × ℂ) ∈ IsDiscFoliation.chartSource I e (e 0) := h.zero_mem_chartSource
  have hL : L ≠ 0 := h.leafDeriv_ne_zero h0
  obtain ⟨δ, hδ, hball⟩ := h.exists_pos_forall_dist_leafDeriv_lt hr
    (ε := κ * ‖L‖) (by positivity)
  refine ⟨min δ (min 1 (r / (‖L‖ + 1))), by positivity, fun w hw R hR hRδ σ hσ hK ↦ ?_⟩
  have hR1 : R * (‖L‖ + 1) ≤ r := by
    rw [← le_div_iff₀ (by positivity)]
    exact (hRδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hp (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) := hball (w, R • z) (by
    rw [mem_ball_zero_iff, Prod.norm_mk, norm_smul, Real.norm_of_nonneg hR.le]
    exact max_lt (hw.trans_le (min_le_left _ _)) ((mul_le_of_le_one_right hR.le
      (mem_ball_zero_iff.1 hz).le).trans_lt (hRδ.trans_le (min_le_left _ _))))
  have hd (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      fderiv ℝ (fun z ↦ extChartAt I (e 0) (e (w, R • z))) z =
        R • IsDiscFoliation.leafDeriv I e (e 0) (w, R • z) := by
    refine ((h.hasFDerivAt_leaf (hp z hz).1).comp z
      ((hasFDerivAt_id z).const_smul R)).fderiv.trans ?_
    ext v
    simp
  have hRn (T : ℂ →L[ℝ] E) : ‖R • T‖ = R * ‖T‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
  refine H (fun z ↦ extChartAt I (e 0) (e (w, R • z))) (R • L) (smul_ne_zero hR.ne' hL) ?_ ?_
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_) σ (fun z ↦ ?_) hK
  · rw [smul_apply, smul_apply, map_smul, ← smul_add]
    exact (congrArg (R • ·) (h.leafDeriv_cauchyRiemann h0)).trans (smul_zero R)
  · exact (h.contDiffOn_chart (y := e 0)).comp
      (contDiff_const.prodMk (contDiff_const_smul R)).contDiffOn fun z hz ↦ (hp z hz).1
  · exact (dist_eq_norm _ _).symm.trans_lt (hp z hz).2.1
  · have h1 := (hp z hz).2.2.1
    rw [dist_eq_norm] at h1
    rw [hd z hz, hRn]
    refine le_trans ?_ hR1
    gcongr
    linarith [norm_le_norm_add_norm_sub' (IsDiscFoliation.leafDeriv I e (e 0) (w, R • z)) L]
  · have h1 := h.leafDeriv_cauchyRiemann (hp z hz).1
    rw [hd z hz]
    simp only [smul_apply, map_smul, ← smul_add]
    rw [h1, smul_zero]
  · have h1 := (hp z hz).2.2.2
    rw [dist_eq_norm] at h1
    rw [hd z hz, ← smul_sub, hRn, hRn, mul_left_comm]
    gcongr
  · rw [hσ, (extChartAt I (e 0)).left_inv (hp z (mem_ball_zero_iff.2 z.norm_lt_one)).1.2]

end PositiveCohomologyAssignment

end TauCeti
