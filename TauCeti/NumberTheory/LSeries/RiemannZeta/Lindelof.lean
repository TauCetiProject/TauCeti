/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannHypothesis
import TauCeti.NumberTheory.LSeries.RiemannZeta.Bounds
import TauCeti.Analysis.Complex.Annulus.ThreeCircles
import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The Lindelöf bound from a zero-free half-plane

We first bound both the Riemann zeta function and its reciprocal by every
positive power of the height at a fixed positive distance to the right of the
zero-free boundary. We apply Borel–Carathéodory on two discs to a holomorphic
logarithm normalized at the center and interpolate by Hadamard's three circles.

To include the boundary for the upper bound, apply three circles again to
zeta itself. The inner radius can be taken arbitrarily close to the intermediate
radius, so the polynomial bound on the outer circle costs an arbitrarily small
power. This step allows zeros on the boundary.

## References

* E. C. Titchmarsh, rev. D. R. Heath-Brown, *The Theory of the Riemann Zeta-Function*,
  2nd ed., Chapter XIV.
-/

public section

open Complex Metric Set Filter
open scoped Topology

namespace TauCeti

private theorem abs_log_norm_riemannZeta_le_of_five_fourths_le_re {z : ℂ}
    (hz : 5 / 4 ≤ z.re) : |Real.log ‖riemannZeta z‖| ≤ Real.log 5 := by
  have h₁ : 1 < z.re := by linarith
  have hp : 0 < ‖riemannZeta z‖ := norm_pos_iff.mpr
    (riemannZeta_ne_zero_of_one_le_re h₁.le)
  have hm : 1 + 1 / (z.re - 1) ≤ 5 := by
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by linarith : 0 < z.re - 1)]
    linarith
  refine abs_le'.mpr ⟨Real.log_le_log hp
    ((norm_riemannZeta_lt_one_add_one_div_sub_one h₁).le.trans hm), ?_⟩
  rw [← Real.log_inv]
  exact Real.log_le_log (inv_pos.mpr hp)
    ((inv_norm_riemannZeta_lt_one_add_one_div_sub_one h₁).le.trans hm)

private theorem analyticOnNhd_riemannZeta_closedBall_of_le_one {c : ℂ} {R : ℝ}
    (hc : 2 ≤ |c.im|) (hR : R ≤ 1) :
    AnalyticOnNhd ℂ riemannZeta (closedBall c R) := by
  apply (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton).mono
  intro w hw
  rintro (rfl : w = 1)
  have h : |(1 - c).im| ≤ 1 :=
    (abs_im_le_norm _).trans ((mem_closedBall_iff_norm.mp hw).trans hR)
  simp at h
  linarith

private theorem re_center_sub_le_of_mem_closedBall {z c : ℂ} {R : ℝ}
    (hz : z ∈ closedBall c R) : c.re - R ≤ z.re := by
  have h := (abs_re_le_norm (z - c)).trans (mem_closedBall_iff_norm.mp hz)
  rw [sub_re, abs_le] at h
  linarith

private theorem exists_log_riemannZeta_on_disc {σ R : ℝ} {c : ℂ}
    (hσ : ZeroFreeRightOf σ riemannZeta) (hc : 2 ≤ |c.im|) (hR : R ≤ 1)
    (hσR : σ < c.re - R) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (closedBall c R) ∧
      ∀ w ∈ closedBall c R, (L w).re = Real.log ‖riemannZeta w‖ := by
  have ha := analyticOnNhd_riemannZeta_closedBall_of_le_one hc hR
  have hn (w : ℂ) (hw : w ∈ closedBall c R) : riemannZeta w ≠ 0 :=
    zeroFreeRightOf_riemannZeta_iff.mp hσ w (hσR.trans_le (re_center_sub_le_of_mem_closedBall hw))
  by_cases h : 0 ≤ R
  · obtain ⟨L, hL, -, he⟩ := ha.exists_eqOn_exp_comp_closedBall hn
      (Complex.exp_log (hn c (mem_closedBall_self h)))
    refine ⟨L, hL, fun w hw ↦ ?_⟩
    rw [← he hw, Function.comp_apply, norm_exp, Real.log_exp]
  · exact ⟨fun _ ↦ 0, analyticOnNhd_const, by simp [closedBall_eq_empty.mpr (not_le.mp h)]⟩

private theorem log_riemannZeta_disc_bounds {t R : ℝ} (ht : 2 ≤ |t|) (hR : R ≤ 1)
    (h₀ : 1 / 4 ≤ R) {L : ℂ → ℂ}
    (he : ∀ w ∈ closedBall (3 / 2 + t * I) R, (L w).re = Real.log ‖riemannZeta w‖) :
    (∀ w ∈ ball (3 / 2 + t * I) (1 / 4), (L w).re - (L (3 / 2 + t * I)).re ≤
      2 * Real.log 5) ∧
    (∀ w ∈ ball (3 / 2 + t * I) R, (L w).re - (L (3 / 2 + t * I)).re ≤
      5 * Real.log |t|) := by
  have hc : (3 / 2 + t * I : ℂ).re = 3 / 2 := by norm_num
  have hcenter := abs_log_norm_riemannZeta_le_of_five_fourths_le_re
    (show 5 / 4 ≤ (3 / 2 + t * I : ℂ).re by rw [hc]; norm_num)
  have hl := (abs_le.mp hcenter).1
  rw [← he _ (mem_closedBall_self (by linarith))] at hl
  constructor
  · intro w hw
    have hm := re_center_sub_le_of_mem_closedBall (ball_subset_closedBall hw)
    have hu := (abs_le.mp (abs_log_norm_riemannZeta_le_of_five_fourths_le_re
      (show 5 / 4 ≤ w.re by linarith))).2
    rw [he _ (closedBall_subset_closedBall h₀ (ball_subset_closedBall hw))]
    linarith
  · intro w hw
    have hwR := ball_subset_closedBall hw
    have hζ := norm_riemannZeta_le_linear ht (closedBall_subset_closedBall hR hwR)
    have hlog : Real.log ‖riemannZeta w‖ ≤ Real.log (4 + |t|) := by
      rcases (norm_nonneg (riemannZeta w)).eq_or_lt with hz | hz
      · rw [← hz, Real.log_zero]
        exact Real.log_nonneg (by linarith)
      · exact Real.log_le_log hz hζ
    have hp : 5 * (4 + |t|) ≤ |t| ^ (5 : ℕ) := by
      have hh := pow_le_pow_left₀ (by norm_num) ht 4
      nlinarith [mul_le_mul_of_nonneg_right hh (abs_nonneg t)]
    have hu := Real.log_le_log (by positivity) hp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hu
    rw [he _ hwR]
    push_cast at hu
    linarith


private theorem norm_log_riemannZeta_disp_le {t R u : ℝ} (ht : 2 ≤ |t|) (hR : R ≤ 1)
    (hu : 1 / 4 ≤ u) (huR : u < R) {L : ℂ → ℂ}
    (hL : AnalyticOnNhd ℂ L (closedBall (3 / 2 + t * I) R))
    (he : ∀ w ∈ closedBall (3 / 2 + t * I) R, (L w).re = Real.log ‖riemannZeta w‖) :
    (∀ w ∈ sphere (3 / 2 + t * I) (1 / 8), ‖L w - L (3 / 2 + t * I)‖ ≤
      4 * Real.log 5) ∧
    (∀ w ∈ sphere (3 / 2 + t * I) u, ‖L w - L (3 / 2 + t * I)‖ ≤
      10 * u / (R - u) * Real.log |t|) := by
  have hx := hu.trans huR.le
  obtain ⟨ha, hb⟩ := log_riemannZeta_disc_bounds ht hR hx he
  have hd := hL.differentiableOn.mono ball_subset_closedBall
  constructor
  · intro w hw
    have h := Complex.norm_sub_le_of_forall_mem_ball_re_sub_le
      (hd.mono (ball_subset_ball hx)) ha (sphere_subset_ball (by norm_num) hw)
    rw [mem_sphere_iff_norm.mp hw] at h
    exact h.trans_eq (by ring)
  · intro w hw
    have h := Complex.norm_sub_le_of_forall_mem_ball_re_sub_le hd hb (sphere_subset_ball huR hw)
    rw [mem_sphere_iff_norm.mp hw] at h
    exact h.trans_eq (by ring)

private theorem abs_log_norm_riemannZeta_le_of_mem_disc {t σ r u R : ℝ}
    (hσ : ZeroFreeRightOf σ riemannZeta) (ht : 2 ≤ |t|)
    (hr : 1 / 4 ≤ r) (hru : r ≤ u) (huR : u < R) (hR : R ≤ 1) (hs : σ < 3 / 2 - R)
    {z : ℂ} (hz : z ∈ closedBall (3 / 2 + t * I) r) :
    let θ := Real.log (r / (1 / 8)) / Real.log (u / (1 / 8))
    |Real.log ‖riemannZeta z‖| ≤ Real.log 5 +
      (4 * Real.log 5) ^ (1 - θ) * (10 * u / (R - u) * Real.log |t|) ^ θ := by
  let c : ℂ := 3 / 2 + t * I
  have hc : c.re = 3 / 2 := by norm_num [c]
  obtain ⟨L, hL, he⟩ := exists_log_riemannZeta_on_disc hσ (c := c)
    (by simpa [c] using ht) hR (by rwa [hc])
  obtain ⟨ha, hb⟩ := norm_log_riemannZeta_disp_le ht hR (hr.trans hru) huR hL he
  have hd : DiffContOnCl ℂ (fun w ↦ L w - L c) (ball c u) :=
    (hL.differentiableOn.sub_const _).diffContOnCl_ball (closedBall_subset_closedBall huR.le)
  have h := Complex.norm_le_rpow_mul_rpow_of_diffContOnCl_ball (by norm_num : (0 : ℝ) < 1 / 8)
    (by linarith : 1 / 8 ≤ r) hru hd ha hb hz
  have h₀ : |(L c).re| ≤ Real.log 5 := by
    rw [he _ (mem_closedBall_self (by linarith))]
    exact abs_log_norm_riemannZeta_le_of_five_fourths_le_re (by rw [hc]; norm_num)
  have h₁ := (abs_re_le_norm (L z - L c)).trans h
  rw [sub_re] at h₁
  rw [← he _ (closedBall_subset_closedBall (hru.trans huR.le) hz)]
  exact (abs_le.mpr (by constructor <;> linarith [abs_le.mp h₀, abs_le.mp h₁]))

private theorem exists_zeroFreeRightOf_le_one {σ : ℝ} (hσ₀ : 1 / 2 ≤ σ)
    (hσ : ZeroFreeRightOf σ riemannZeta) :
    ∃ s : ℝ, 1 / 2 ≤ s ∧ s ≤ 1 ∧ ZeroFreeRightOf s riemannZeta ∧ s ≤ σ := by
  rcases le_total σ 1 with hs | hs
  · exact ⟨σ, hσ₀, hs, hσ, le_rfl⟩
  · exact ⟨1, by norm_num, le_rfl, zeroFreeRightOf_one_riemannZeta, hs⟩

/-- **Logarithmic growth inside a zero-free half-plane.** Uniformly a fixed
positive distance to its right, the absolute logarithm of the norm of zeta is
bounded by a strictly sublinear power of the logarithm of the height, plus a constant. -/
theorem exists_abs_log_norm_riemannZeta_le_of_zeroFreeRightOf
    {σ : ℝ} (hσ₀ : 1 / 2 ≤ σ) (hσ : ZeroFreeRightOf σ riemannZeta)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < C ∧ ∀ z : ℂ, σ + δ ≤ z.re → 2 ≤ |z.im| →
      |Real.log ‖riemannZeta z‖| ≤ Real.log 5 + C * Real.log |z.im| ^ θ := by
  obtain ⟨σ, hσ₀, hσ₁, hσ, hle⟩ := exists_zeroFreeRightOf_le_one hσ₀ hσ
  let d := min δ (1 / 4)
  let r := 3 / 2 - σ - d
  let u := r + d / 3
  let R := u + d / 3
  have hd : 0 < d := lt_min hδ (by norm_num)
  have hr : 1 / 4 ≤ r := by dsimp [r]; linarith [min_le_right δ (1 / 4)]
  have hru : r < u := by dsimp [u]; linarith
  have huR : u < R := by dsimp [R]; linarith
  have hR : R ≤ 1 := by dsimp [R, u, r]; linarith
  have hs : σ < 3 / 2 - R := by dsimp [R, u, r]; linarith
  let θ := Real.log (r / (1 / 8)) / Real.log (u / (1 / 8))
  have ha : 0 < Real.log (r / (1 / 8)) := Real.log_pos (by linarith)
  have hb : Real.log (r / (1 / 8)) < Real.log (u / (1 / 8)) :=
    Real.log_lt_log (by linarith) (by linarith)
  have hθ : 0 < θ := div_pos ha (ha.trans hb)
  let C := (4 * Real.log 5) ^ (1 - θ) * (10 * u / (R - u)) ^ θ
  have hu : 0 < u := by linarith
  have hC : 0 < C := mul_pos
    (Real.rpow_pos_of_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num : (1 : ℝ) < 5))) _)
    (Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num) hu) (sub_pos.mpr huR)) _)
  refine ⟨θ, C, hθ, (div_lt_one (ha.trans hb)).mpr hb, hC, fun z hz ht ↦ ?_⟩
  rcases le_total (5 / 4) z.re with he | he
  · have hl := Real.log_pos (one_lt_two.trans_le ht)
    exact (abs_log_norm_riemannZeta_le_of_five_fourths_le_re he).trans
      (le_add_of_nonneg_right (by positivity))
  have hw : z ∈ closedBall (3 / 2 + z.im * I) r := by
    rw [mem_closedBall_iff_norm,
      show z - (3 / 2 + z.im * I) = ((z.re - 3 / 2 : ℝ) : ℂ) by
        push_cast; linear_combination -(Complex.re_add_im z),
      norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    dsimp only [r, d]
    linarith [min_le_left δ (1 / 4)]
  have h := abs_log_norm_riemannZeta_le_of_mem_disc hσ ht hr hru.le huR hR hs hw
  dsimp only [C]
  rw [mul_assoc, ← Real.mul_rpow (div_nonneg (by positivity) (sub_nonneg.mpr huR.le))
    (Real.log_nonneg (one_lt_two.le.trans ht))]
  exact h


private theorem exists_rpow_le_affine {θ C ε : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hC : 0 < C) (hε : 0 < ε) :
    ∃ D : ℝ, ∀ x : ℝ, 0 ≤ x → C * x ^ θ ≤ D + x * ε := by
  have ht : Tendsto (fun x : ℝ ↦ C * x ^ (-(1 - θ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hθ₁)).const_mul C
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    ((ht.eventually_lt_const hε).and (eventually_gt_atTop (0 : ℝ)))
  refine ⟨C * A ^ θ, fun x hx ↦ ?_⟩
  rcases le_total x A with h | h
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h hθ.le) hC.le) (mul_nonneg hx hε.le)
  have hp := (hA A le_rfl).2
  apply le_add_of_nonneg_of_le (by positivity)
  have hm := mul_le_mul_of_nonneg_right (hA x h).1.le hx
  rw [mul_assoc, ← Real.rpow_add_one (hp.trans_le h).ne',
    show -(1 - θ) + 1 = θ by ring, mul_comm ε] at hm
  exact hm

/-- **Interior Lindelöf bounds.** At a fixed positive distance to the right of a
zero-free boundary, both zeta and its reciprocal grow more slowly than every
positive power of the height. -/
theorem exists_norm_riemannZeta_le_and_inv_le_of_zeroFreeRightOf
    {σ : ℝ} (hσ₀ : 1 / 2 ≤ σ) (hσ : ZeroFreeRightOf σ riemannZeta)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, σ + δ ≤ z.re → 2 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ C * |z.im| ^ ε ∧ ‖riemannZeta z‖⁻¹ ≤ C * |z.im| ^ ε := by
  obtain ⟨θ, A, hθ, hθ₁, hA, h⟩ :=
    exists_abs_log_norm_riemannZeta_le_of_zeroFreeRightOf hσ₀ hσ hδ
  obtain ⟨D, hD⟩ := exists_rpow_le_affine hθ hθ₁ hA hε
  refine ⟨Real.exp (Real.log 5 + D), Real.exp_pos _, fun z hz ht ↦ ?_⟩
  have hl := (h z hz ht).trans
    (add_le_add_right (hD _ (Real.log_nonneg (one_lt_two.le.trans ht))) (Real.log 5))
  rw [← add_assoc, abs_le', ← Real.log_inv] at hl
  rw [Real.rpow_def_of_pos (lt_of_lt_of_le (by norm_num) ht), ← Real.exp_add]
  exact ⟨Real.le_exp_of_log_le hl.1, Real.le_exp_of_log_le hl.2⟩


private theorem exists_radii_lindelof {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧
      Real.log ((1 / 4) / r) / Real.log ((1 / 2) / r) < ε := by
  have hc : ContinuousAt
      (fun r : ℝ ↦ Real.log ((1 / 4) / r) / Real.log ((1 / 2) / r)) (1 / 4) := by
    fun_prop (disch := first | norm_num | exact (Real.log_pos (by norm_num)).ne')
  have ht : Tendsto (fun r : ℝ ↦ Real.log ((1 / 4) / r) / Real.log ((1 / 2) / r))
      (𝓝[<] (1 / 4)) (𝓝 0) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa using hc.tendsto
  have hp : ∀ᶠ r : ℝ in 𝓝[<] (1 / 4), 0 < r :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_const_lt (by norm_num)
  exact (hp.and ((show ∀ᶠ r : ℝ in 𝓝[<] (1 / 4), r < 1 / 4 from self_mem_nhdsWithin).and
    (ht.eventually_lt_const hε))).exists

private theorem riemannZeta_boundary_disc {σ t : ℝ} (hσ₀ : 1 / 2 ≤ σ) (hσ₁ : σ ≤ 1)
    (ht : 2 ≤ |t|) {w : ℂ}
    (hw : w ∈ closedBall (↑(σ + 1 / 4 : ℝ) + t * I) (1 / 2)) :
    abs (|w.im| - |t|) ≤ 1 / 2 ∧ ‖riemannZeta w‖ ≤ 9 * |t| := by
  let c : ℂ := ↑(σ + 1 / 4 : ℝ) + t * I
  have hc : c.re = σ + 1 / 4 := by simp [c]
  have hci : c.im = t := by simp [c]
  have hwc : ‖w - c‖ ≤ 1 / 2 := mem_closedBall_iff_norm.mp hw
  have hwi := (abs_im_le_norm (w - c)).trans hwc
  rw [sub_im, hci] at hwi
  have h := (abs_abs_sub_abs_le _ _).trans hwi
  refine ⟨h, ?_⟩
  have hm : c.re - 1 / 2 ≤ w.re := re_center_sub_le_of_mem_closedBall hw
  have hw₀ : 0 < w.re := by linarith
  have hp : 1 ≤ ‖w - 1‖ := by
    apply le_trans _ (abs_im_le_norm _)
    rw [sub_im, one_im, sub_zero]
    linarith [abs_le.mp h]
  have hcw : ‖c‖ ≤ σ + 1 / 4 + |t| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ σ + 1 / 4),
      norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  have hn : ‖w‖ / w.re ≤ 4 * ‖w‖ := by
    rw [div_le_iff₀ hw₀, mul_comm (4 : ℝ), mul_assoc]
    exact le_mul_of_one_le_right (norm_nonneg _) (by linarith)
  exact (norm_riemannZeta_le_of_re_pos hw₀).trans (by
    linarith [norm_le_norm_sub_add w c, inv_le_one_of_one_le₀ hp])


private theorem exists_norm_riemannZeta_le_of_mem_inner_circle
    {σ : ℝ} (hσ₀ : 1 / 2 ≤ σ) (hσ₁ : σ ≤ 1) (hσ : ZeroFreeRightOf σ riemannZeta)
    {ε r : ℝ} (hε : 0 < ε) (hr : r < 1 / 4) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, 2 ≤ |t| → ∀ w : ℂ, σ + 1 / 4 - r ≤ w.re →
      (w.im = t ∨ w ∈ sphere (↑(σ + 1 / 4 : ℝ) + t * I) r) →
        ‖riemannZeta w‖ ≤ A * |t| ^ ε := by
  obtain ⟨C, hC, h⟩ := exists_norm_riemannZeta_le_and_inv_le_of_zeroFreeRightOf
    hσ₀ hσ (sub_pos.mpr hr) hε
  let A := 27 + C * 2 ^ ε
  have hA : 27 ≤ A := le_add_of_nonneg_right (by positivity)
  refine ⟨A, by linarith, fun t ht w hw he ↦ ?_⟩
  have hm : 1 ≤ |t| ^ ε := Real.one_le_rpow (one_lt_two.le.trans ht) hε.le
  have hn : 2 ≤ |w.im| ∧ |w.im| ≤ 2 * |t| ∨ ‖riemannZeta w‖ ≤ 27 := by
    rcases he with he | he
    · exact Or.inl (by rw [he]; constructor <;> linarith)
    obtain ⟨hi, hb⟩ := riemannZeta_boundary_disc hσ₀ hσ₁ ht
      (ball_subset_closedBall (sphere_subset_ball (show r < 1 / 2 by linarith) he))
    rcases le_total 2 |w.im| with hl | hl
    · exact Or.inl ⟨hl, by linarith [abs_le.mp hi]⟩
    · exact Or.inr (by linarith [abs_le.mp hi])
  rcases hn with ⟨hi, hu⟩ | hb
  · refine (h w (by linarith) hi).1.trans ?_
    calc
      _ ≤ C * (2 * |t|) ^ ε :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hu hε.le) hC.le
      _ ≤ A * |t| ^ ε := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)
  · exact hb.trans (hA.trans (le_mul_of_one_le_right (by linarith) hm))


private theorem lindelof_interpolation {A t ε θ : ℝ} (hA : 1 ≤ A) (ht : 2 ≤ |t|)
    (hθ : 0 ≤ θ) (hθε : θ ≤ ε / 2) :
    (A * |t| ^ (ε / 2)) ^ (1 - θ) * (9 * |t|) ^ θ ≤ A * 9 ^ (ε / 2) * |t| ^ ε := by
  have ht₁ := one_lt_two.le.trans ht
  have ha := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow ht₁ (hθ.trans hθε))
  have hb : 1 ≤ 9 * |t| := by linarith
  calc
    _ ≤ A * |t| ^ (ε / 2) * (9 * |t|) ^ (ε / 2) := by
      refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hb hθε)
        (Real.rpow_nonneg (by positivity) _) (zero_le_one.trans ha)
      exact (Real.rpow_le_rpow_of_exponent_le ha (sub_le_self 1 hθ)).trans_eq
        (Real.rpow_one _)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 9) (abs_nonneg t), mul_mul_mul_comm,
        ← Real.rpow_add (zero_lt_one.trans_le ht₁), add_halves]

/-- **Lindelöf up to a zero-free boundary.** Zeros on the line itself are allowed.
The constant is uniform on the entire closed half-plane at heights at least two. -/
theorem exists_norm_riemannZeta_le_of_zeroFreeRightOf
    {σ : ℝ} (hσ₀ : 1 / 2 ≤ σ) (hσ : ZeroFreeRightOf σ riemannZeta)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, σ ≤ z.re → 2 ≤ |z.im| → ‖riemannZeta z‖ ≤ C * |z.im| ^ ε := by
  obtain ⟨σ, hσ₀, hσ₁, hσ, hle⟩ := exists_zeroFreeRightOf_le_one hσ₀ hσ
  obtain ⟨r, hr, hr₁, hθ⟩ := exists_radii_lindelof (half_pos hε)
  obtain ⟨A, hA, ha⟩ :=
    exists_norm_riemannZeta_le_of_mem_inner_circle hσ₀ hσ₁ hσ (half_pos hε) hr₁
  have hA₀ := zero_lt_one.trans_le hA
  refine ⟨A * 9 ^ (ε / 2), by positivity, fun z hz ht ↦ ?_⟩
  have hb := one_lt_two.le.trans ht
  rcases le_total (σ + 1 / 4 - r) z.re with h | h
  · refine (ha _ ht z h (Or.inl rfl)).trans ?_
    exact mul_le_mul (le_mul_of_one_le_right hA₀.le
      (Real.one_le_rpow (by norm_num) (half_pos hε).le))
      (Real.rpow_le_rpow_of_exponent_le hb (by linarith)) (by positivity) (by positivity)
  let c : ℂ := ↑(σ + 1 / 4 : ℝ) + z.im * I
  have hc : c.re = σ + 1 / 4 := by simp [c]
  have hd := analyticOnNhd_riemannZeta_closedBall_of_le_one
    (c := c) (by simpa [c] using ht) (show (1 : ℝ) / 2 ≤ 1 by norm_num)
  have hi (w : ℂ) (hw : w ∈ sphere c r) : ‖riemannZeta w‖ ≤ A * |z.im| ^ (ε / 2) :=
    ha _ ht w (hc ▸ re_center_sub_le_of_mem_closedBall (sphere_subset_closedBall hw)) (Or.inr hw)
  have ho (w : ℂ) (hw : w ∈ sphere c (1 / 2)) : ‖riemannZeta w‖ ≤ 9 * |z.im| :=
    (riemannZeta_boundary_disc hσ₀ hσ₁ ht (sphere_subset_closedBall hw)).2
  have hw : z ∈ closedBall c (1 / 4) := by
    rw [mem_closedBall_iff_norm,
      show z - c = ((z.re - (σ + 1 / 4) : ℝ) : ℂ) by
        dsimp [c]; push_cast; linear_combination -(Complex.re_add_im z),
      norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine (Complex.norm_le_rpow_mul_rpow_of_diffContOnCl_ball hr hr₁.le (by norm_num)
    (hd.differentiableOn.diffContOnCl_ball le_rfl) hi ho hw).trans ?_
  exact lindelof_interpolation hA ht (div_nonneg
    (Real.log_nonneg ((one_le_div hr).mpr hr₁.le))
    (Real.log_nonneg ((one_le_div hr).mpr (by linarith)))) hθ.le

open Asymptotics Bornology in
/-- **The Riemann hypothesis implies the Lindelöf hypothesis.** On the critical
line the Riemann zeta function is `O(|t| ^ ε)` as `|t| → ∞`, for every `ε > 0`. -/
theorem isBigO_riemannZeta_criticalLine_of_riemannHypothesis (rh : RiemannHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℝ ↦ riemannZeta (1 / 2 + t * I)) =O[cobounded ℝ] (fun t ↦ |t| ^ ε) := by
  obtain ⟨C, -, h⟩ := exists_norm_riemannZeta_le_of_zeroFreeRightOf le_rfl
    (riemannHypothesis_iff_zeroFreeRightOf.mp rh) hε
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (2 : ℝ))] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  simpa using h (1 / 2 + t * I) (by norm_num) (by simpa using ht)

end TauCeti
