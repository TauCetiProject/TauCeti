/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.Arc.FiniteCrossing
public import TauCeti.Topology.FilledHull
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Basic

/-!
# Jordan curves around a disc with finitely many crossings

Let `G` be a closed subset of the plane that can be crossed finitely often in the sense of
`TauCeti.HasFiniteCrossings`, for instance a finite graph. We construct a Jordan curve `C` that
encloses the closed unit disc and meets `G` in finitely many points only
(`TauCeti.HasFiniteCrossings.exists_isJordanCurve`).

The curve lies in the annulus `1 < ‖z‖ < 2`. Choose a point `u` of the annulus such that neither `u`
nor `-u` is in `G`. The line through `u` and `-u` divides the annulus into two halves, each of them
connected and open, and in each half there is an arc from `u` to `-u` with finitely many crossings.
The two arcs form a Jordan curve. It encloses `0`: along the first arc the argument decreases by
`π` from `-u` to `u`, and along the second one it increases by `π`, so there is no continuous
logarithm on the curve.

## Main results

* `TauCeti.HasFiniteCrossings.exists_isJordanCurve`: a Jordan curve around the closed unit disc with
  finitely many crossings.
-/

public section

open Bornology Metric Set Topology

namespace TauCeti

variable {G σ : Set ℂ} {u : ℂ}

/-- The part of the annulus `1 < ‖z‖ < 2` on the left of the line from `-u` to `u`. -/
private def halfAnnulus (u : ℂ) : Set ℂ :=
  {z | 1 < ‖z‖ ∧ ‖z‖ < 2 ∧ 0 < (z / u).im}

private theorem isOpen_halfAnnulus (u : ℂ) : IsOpen (halfAnnulus u) := by
  have h : Continuous fun z : ℂ ↦ (z / u).im := by fun_prop
  exact (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const h))

/-- In polar coordinates the half annulus is a rectangle. -/
private theorem isPreconnected_halfAnnulus (hu : u ≠ 0) : IsPreconnected (halfAnnulus u) := by
  have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  let f : ℝ × ℝ → ℂ := fun p ↦ ((p.1 / ‖u‖ : ℝ) : ℂ) * u * Complex.exp (p.2 * Complex.I)
  have hf : Continuous f := by fun_prop
  have hR : IsPreconnected (Ioo (1 : ℝ) 2 ×ˢ Ioo 0 Real.pi) :=
    isPreconnected_Ioo.prod isPreconnected_Ioo
  convert hR.image f hf.continuousOn
  ext z
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(‖z‖, Complex.arg (z / u)), ⟨⟨h1, h2⟩, ?_, ?_⟩, ?_⟩
    · refine (Complex.arg_nonneg_iff.2 h3.le).lt_of_ne fun h ↦ h3.ne ?_
      exact (Complex.arg_eq_zero_iff.1 h.symm).2.symm
    · refine (Complex.arg_le_pi _).lt_of_ne fun h ↦ h3.ne ?_
      exact (Complex.arg_eq_pi_iff.1 h).2.symm
    · have h := Complex.norm_mul_exp_arg_mul_I (z / u)
      rw [norm_div] at h
      calc ((‖z‖ / ‖u‖ : ℝ) : ℂ) * u * Complex.exp (Complex.arg (z / u) * Complex.I)
          = (((‖z‖ / ‖u‖ : ℝ) : ℂ) * Complex.exp (Complex.arg (z / u) * Complex.I)) * u := by ring
        _ = z := by rw [h, div_mul_cancel₀ z hu]
  · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, hθ⟩, rfl⟩
    have hr : 0 < r := by simp only at hr1; linarith
    have hn : ‖f (r, θ)‖ = r := by
      simp only [f, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos hr (norm_pos_iff.2 hu)), mul_one]
      exact div_mul_cancel₀ r hu'
    have hd : f (r, θ) / u = ((r / ‖u‖ : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
      simp only [f]
      field_simp
    refine ⟨hn.symm ▸ hr1, hn.symm ▸ hr2, ?_⟩
    rw [hd, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_pos (div_pos hr (norm_pos_iff.2 hu)) (Real.sin_pos_of_mem_Ioo hθ)

/-- If neither `u` nor `-u` is in `G`, they are joined by an arc in the half annulus that meets `G`
finitely often. -/
private theorem exists_isArcBetween_halfAnnulus (h : HasFiniteCrossings G) (hG : IsClosed G)
    (hu1 : 1 < ‖u‖) (hu2 : ‖u‖ < 2) (huG : u ∉ G) (huG' : -u ∉ G) :
    ∃ σ, IsArcBetween u (-u) σ ∧ (σ ∩ G).Finite ∧ σ ⊆ insert u (insert (-u) (halfAnnulus u)) := by
  have hu : u ≠ 0 := norm_pos_iff.1 (by linarith)
  -- The ray from `x = ± u` in the direction `u * I` enters the half annulus.
  have key : ∀ x : ℂ, ‖x‖ = ‖u‖ → x ∉ G → (x / u).im = 0 →
      ∀ᶠ s : ℝ in 𝓝[>] 0, x + s • (u * Complex.I) ∈ halfAnnulus u \ G := by
    intro x hx hxG him
    have hO : IsOpen {z : ℂ | (1 < ‖z‖ ∧ ‖z‖ < 2) ∧ z ∉ G} :=
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).inter hG.isOpen_compl
    have hc : Continuous fun s : ℝ ↦ x + s • (u * Complex.I) := by fun_prop
    have hev := hc.continuousAt.eventually_mem (x := 0)
      (hO.mem_nhds (by simpa [hx] using ⟨⟨hu1, hu2⟩, hxG⟩))
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs hs0
    refine ⟨⟨hs.1.1, hs.1.2, ?_⟩, hs.2⟩
    have : (x + s • (u * Complex.I)) / u = x / u + s * Complex.I := by
      rw [Complex.real_smul]
      field_simp
    rw [this]
    simpa [him] using hs0
  obtain ⟨σ, hσ, hsub, hfin⟩ := h.exists_isArcBetween (by simp [Complex.rank_real_complex]) hG
    (isOpen_halfAnnulus u) (isPreconnected_halfAnnulus hu) (self_ne_neg.2 hu)
    (mul_ne_zero hu Complex.I_ne_zero) (mul_ne_zero hu Complex.I_ne_zero)
    (key u rfl huG (by simp [hu])) (key (-u) (norm_neg u) huG' (by simp [hu]))
  exact ⟨σ, hσ, hfin, hsub⟩

/-- Along an arc in the half annulus, a continuous logarithm changes by `-π * I` from `-u` to
`u`. -/
private theorem sub_eq_neg_pi_mul_I {L : ℂ → ℂ} (hu : u ≠ 0) (hσ : IsPreconnected σ) (hu₁ : u ∈ σ)
    (hu₂ : -u ∈ σ) (hsub : σ ⊆ insert u (insert (-u) (halfAnnulus u))) (hLc : ContinuousOn L σ)
    (hL : ∀ z ∈ σ, Complex.exp (L z) = z) : L u - L (-u) = -(Real.pi * Complex.I) := by
  -- The principal logarithm of `z / u * (-I)` is continuous on the arc.
  let q : ℂ → ℂ := fun z ↦ z / u * -Complex.I
  have hqu : q u = -Complex.I := by simp [q, hu]
  have hqu' : q (-u) = Complex.I := by simp [q, hu]
  have hq : ∀ z ∈ σ, q z ∈ Complex.slitPlane := by
    intro z hz
    rcases hsub hz with rfl | rfl | hz
    · rw [hqu]
      exact Complex.mem_slitPlane_iff.2 (Or.inr (by simp))
    · rw [hqu']
      exact Complex.mem_slitPlane_iff.2 (Or.inr (by simp))
    · exact Complex.mem_slitPlane_iff.2 (Or.inl (by simpa [q] using hz.2.2))
  let g : ℂ → ℂ := fun z ↦ L z - Complex.log (q z)
  have hqc : Continuous q := by fun_prop
  have hgc : ContinuousOn g σ := hLc.sub (hqc.continuousOn.clog hq)
  -- Its difference to the given logarithm is constant.
  have hg : ∀ z ∈ σ, Complex.exp (g z) = u * Complex.I := by
    intro z hz
    have hz0 : z ≠ 0 := hL z hz ▸ Complex.exp_ne_zero _
    rw [Complex.exp_sub, hL z hz, Complex.exp_log (Complex.slitPlane_ne_zero (hq z hz))]
    simp only [q]
    field_simp
    simp
  have hconst : g u - g u = g (-u) - g u := by
    refine eq_of_isPreconnected_of_forall_exp_eq_one
      (hσ.image (fun z ↦ g z - g u) (hgc.sub continuousOn_const)) ?_
      (mem_image_of_mem _ hu₁) (mem_image_of_mem _ hu₂)
    rintro _ ⟨z, hz, rfl⟩
    rw [Complex.exp_sub, hg z hz, hg u hu₁, div_self (mul_ne_zero hu Complex.I_ne_zero)]
  simp only [g, hqu, hqu', Complex.log_I, Complex.log_neg_I] at hconst
  linear_combination hconst

/-- Two arcs from `u` to `-u` in the two halves of the annulus enclose the closed unit disc. -/
private theorem closedBall_subset_filledHull_sdiff {τ : Set ℂ} (hu1 : 1 < ‖u‖)
    (hσ : IsArcBetween u (-u) σ) (hτ : IsArcBetween (-u) u τ)
    (hσs : σ ⊆ insert u (insert (-u) (halfAnnulus u)))
    (hτs : τ ⊆ insert (-u) (insert u (halfAnnulus (-u)))) (hC : IsJordanCurve (σ ∪ τ)) :
    closedBall 0 1 ⊆ filledHull (σ ∪ τ) \ (σ ∪ τ) := by
  have hu : u ≠ 0 := norm_pos_iff.1 (by linarith)
  -- The curve lies outside the closed unit disc.
  have hnorm : ∀ z ∈ σ ∪ τ, 1 < ‖z‖ := by
    rintro z (hz | hz)
    · rcases hσs hz with rfl | rfl | hz
      exacts [hu1, by rwa [norm_neg], hz.1]
    · rcases hτs hz with rfl | rfl | hz
      exacts [by rwa [norm_neg], hu1, hz.1]
  have hdisj : Disjoint (closedBall (0 : ℂ) 1) (σ ∪ τ) :=
    disjoint_left.2 fun z hz hz' ↦ (hnorm z hz').not_ge (mem_closedBall_zero_iff.1 hz)
  refine subset_sdiff.2 ⟨?_, hdisj⟩
  refine (convex_closedBall (0 : ℂ) 1).isPreconnected.subset_filledHull hdisj
    ⟨0, mem_closedBall_self zero_le_one, ?_⟩
  -- A continuous logarithm on the curve would change by `-π * I` both from `-u` to `u` and back.
  by_contra h0
  obtain ⟨L, hLc, hL⟩ := hasContinuousLogOn_iff.1
    ((hasContinuousLogOn_sub_iff_notMem_filledHull hC.isClosed hC.isCompact.isBounded).2 h0)
  simp only [sub_zero] at hL
  have h1 := sub_eq_neg_pi_mul_I hu hσ.isConnected.isPreconnected hσ.left_mem hσ.right_mem hσs
    (hLc.mono subset_union_left) fun z hz ↦ hL z (Or.inl hz)
  have h2 := sub_eq_neg_pi_mul_I (neg_ne_zero.2 hu) hτ.isConnected.isPreconnected hτ.left_mem
    ((neg_neg u).symm ▸ hτ.right_mem) ((neg_neg u).symm ▸ hτs)
    (hLc.mono subset_union_right) fun z hz ↦ hL z (Or.inr hz)
  rw [neg_neg] at h2
  have h3 : (2 * Real.pi : ℂ) * Complex.I = 0 := by linear_combination h1 + h2
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
    Complex.I_ne_zero h3

/-- **A Jordan curve around a disc with finitely many crossings.** Let `G` be a closed subset of the
plane with finitely many exceptional points in the sense of `TauCeti.HasFiniteCrossings`. Then some
Jordan curve that encloses the closed unit disc meets `G` in finitely many points. -/
theorem HasFiniteCrossings.exists_isJordanCurve (h : HasFiniteCrossings G) (hG : IsClosed G) :
    ∃ C : Set ℂ, IsJordanCurve C ∧ closedBall 0 1 ⊆ filledHull C \ C ∧ (C ∩ G).Finite := by
  -- Choose `u` in the annulus such that `u` and `-u` are not in `G`.
  have hd : Dense Gᶜ := interior_eq_empty_iff_dense_compl.1 h.interior_eq_empty
  have hd' : Dense ((Homeomorph.neg ℂ) ⁻¹' Gᶜ) := hd.preimage (Homeomorph.neg ℂ).isOpenMap
  have hA : IsOpen {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  obtain ⟨u, ⟨hu1, hu2⟩, huG, huG'⟩ :=
    (hd.inter_of_isOpen_left hd' hG.isOpen_compl).inter_open_nonempty _ hA
      ⟨(3 / 2 : ℝ), by rw [mem_ofPred_eq, Complex.norm_real]; norm_num⟩
  replace huG' : -u ∉ G := huG'
  have hu : u ≠ 0 := norm_pos_iff.1 (by linarith)
  -- Join `u` and `-u` in the two halves of the annulus.
  obtain ⟨σ, hσ, hσG, hσs⟩ := exists_isArcBetween_halfAnnulus h hG hu1 hu2 huG huG'
  obtain ⟨τ, hτ, hτG, hτs⟩ := exists_isArcBetween_halfAnnulus (u := -u) h hG (by rwa [norm_neg])
    (by rwa [norm_neg]) huG' (by rwa [neg_neg])
  rw [neg_neg] at hτ hτs
  have hmeet : σ ∩ τ = {u, -u} := by
    refine Subset.antisymm ?_ (Set.pair_subset ⟨hσ.left_mem, hτ.right_mem⟩
      ⟨hσ.right_mem, hτ.left_mem⟩)
    rintro z ⟨hzσ, hzτ⟩
    rcases hσs hzσ with hz | hz | hz
    · exact Or.inl hz
    · exact Or.inr hz
    rcases hτs hzτ with hz' | hz' | hz'
    · exact Or.inr hz'
    · exact Or.inl hz'
    · have h1 := hz.2.2
      have h2 := hz'.2.2
      rw [div_neg, Complex.neg_im] at h2
      linarith
  have hC : IsJordanCurve (σ ∪ τ) := hσ.isJordanCurve_union hτ.symm hmeet
  exact ⟨σ ∪ τ, hC, closedBall_subset_filledHull_sdiff hu1 hσ hτ hσs hτs hC,
    union_inter_distrib_right σ τ G ▸ hσG.union hτG⟩

end TauCeti
