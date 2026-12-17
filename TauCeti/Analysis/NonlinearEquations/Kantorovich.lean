/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NonlinearEquations.AffineCovariant
import TauCeti.Analysis.Calculus.MeanValue.Quadratic

/-!
# The Newton–Kantorovich theorem

Let `f` be continuous on a set `C` in a real Banach space and differentiable in its interior.
Write `A` for the invertible derivative at the starting point `x₀`. Suppose `L > 0` bounds
the Lipschitz constant of `A⁻¹ ∘ f'` in the interior and `b > 0` bounds `‖A⁻¹ (f x₀)‖`.
When `2 b L ≤ 1`, write `r` for the smaller root of `p(t) = L t² / 2 - t + b` and suppose
the closed ball of radius `r` about `x₀` lies in `C`.

* `TauCeti.newtonSeq_kantorovich` gives convergence with at least halving of the error, even
  when the majorant has a double root.
* `TauCeti.newtonSeq_kantorovich_quadratic` gives the quadratic rate when the roots are distinct.
  Any zero in a concentric closed ball contained in `C` of radius below the larger root
  equals the limit.

We track the gap `g` from the scalar Newton iterate to `r`. Writing `a = 1 - L r`,
the residual bound is `p(r - g) = a g + L g² / 2`. The next gap is `L g² / (2 (a + L g))`.
We apply `StarConvex.norm_apply_sub_sub_le_of_affineCovariant` on the open ball, using
continuity at the second endpoint. This allows a zero on the boundary where the derivative
may fail to exist.

## References

* O. P. Ferreira and B. F. Svaiter, *Kantorovich's Theorem on Newton's Method*,
  arXiv:1209.5704v1, Theorem 1, p. 2.
-/

public section

open ContinuousLinearMap Filter Metric Set
open scoped Topology

namespace TauCeti

/-- The smaller root of `L t² / 2 - t + b` when `0 < L` and `2 b L ≤ 1`. -/
noncomputable def kantorovichRadius (L b : ℝ) : ℝ :=
  (1 - √(1 - 2 * b * L)) / L

/-- The larger root of `L t² / 2 - t + b` when `0 < L` and `2 b L ≤ 1`. -/
noncomputable def kantorovichOuterRadius (L b : ℝ) : ℝ :=
  (1 + √(1 - 2 * b * L)) / L

/-- The formula for the Kantorovich radius in terms of the discriminant. -/
theorem kantorovichRadius_def (L b : ℝ) :
    kantorovichRadius L b = (1 - √(1 - 2 * b * L)) / L :=
  kantorovichRadius.eq_def L b

/-- The formula for the outer radius in terms of the discriminant. -/
theorem kantorovichOuterRadius_def (L b : ℝ) :
    kantorovichOuterRadius L b = (1 + √(1 - 2 * b * L)) / L :=
  kantorovichOuterRadius.eq_def L b

/-- The Kantorovich radius vanishes for a zero residual bound. -/
@[simp] theorem kantorovichRadius_zero (L : ℝ) : kantorovichRadius L 0 = 0 := by
  simp [kantorovichRadius_def]

/-- The outer radius for a zero residual bound is the radial uniqueness radius. -/
@[simp] theorem kantorovichOuterRadius_zero (L : ℝ) : kantorovichOuterRadius L 0 = 2 / L := by
  simp [kantorovichOuterRadius_def, one_add_one_eq_two]

variable {L b : ℝ}

/-- A positive residual bound gives a positive radius for every nonzero `L`. -/
theorem kantorovichRadius_pos (hL : L ≠ 0) (hb : 0 < b) : 0 < kantorovichRadius L b := by
  rw [kantorovichRadius_def]
  rcases hL.lt_or_gt with h | h
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.lt_sqrt_of_sq_lt (by nlinarith))) h
  · exact div_pos (sub_pos.mpr ((Real.sqrt_lt' one_pos).mpr (by nlinarith))) h

/-- A nonnegative residual bound gives a nonnegative radius for every `L`. -/
theorem kantorovichRadius_nonneg (hb : 0 ≤ b) : 0 ≤ kantorovichRadius L b := by
  rcases hb.eq_or_lt with rfl | hb
  · simp
  by_cases hL : L = 0
  · simp [kantorovichRadius_def, hL]
  exact (kantorovichRadius_pos hL hb).le

/-- The outer radius is positive for positive `L`, regardless of the residual bound. -/
theorem kantorovichOuterRadius_pos (hL : 0 < L) : 0 < kantorovichOuterRadius L b := by
  rw [kantorovichOuterRadius_def]
  positivity

/-- For nonnegative `L` the inner radius never exceeds the outer radius. -/
theorem kantorovichRadius_le_kantorovichOuterRadius (hL : 0 ≤ L) :
    kantorovichRadius L b ≤ kantorovichOuterRadius L b := by
  rw [kantorovichRadius_def, kantorovichOuterRadius_def]
  have hs := Real.sqrt_nonneg (1 - 2 * b * L)
  exact div_le_div_of_nonneg_right ((sub_le_self _ hs).trans (le_add_of_nonneg_right hs)) hL

/-- For positive `L` and positive discriminant the two radii are strictly ordered. -/
theorem kantorovichRadius_lt_kantorovichOuterRadius (hL : 0 < L) (h : 2 * b * L < 1) :
    kantorovichRadius L b < kantorovichOuterRadius L b := by
  rw [kantorovichRadius_def, kantorovichOuterRadius_def]
  have hs := Real.sqrt_pos_of_pos (sub_pos.mpr h)
  exact div_lt_div_of_pos_right ((sub_lt_self _ hs).trans (lt_add_of_pos_right _ hs)) hL

/-- The negative of the slope of the majorant at the Kantorovich radius. -/
@[simp] theorem one_sub_mul_kantorovichRadius (L b : ℝ) :
    1 - L * kantorovichRadius L b = √(1 - 2 * b * L) := by
  by_cases hL : L = 0
  · simp [hL]
  rw [kantorovichRadius_def, mul_div_cancel₀ _ hL, sub_sub_cancel]

/-- Factorization of the majorant at the two Kantorovich radii. -/
theorem kantorovich_factorization (hL : L ≠ 0) (h : 2 * b * L ≤ 1) (t : ℝ) :
    L / 2 * t ^ 2 - t + b =
      L / 2 * (t - kantorovichRadius L b) * (t - kantorovichOuterRadius L b) := by
  rw [kantorovichRadius_def, kantorovichOuterRadius_def]
  have hs := Real.sq_sqrt (sub_nonneg.mpr h)
  generalize √(1 - 2 * b * L) = a at *
  field_simp
  linarith only [hs]

/-- The quadratic majorant vanishes at the Kantorovich radius when `L ≠ 0` and `2 b L ≤ 1`. -/
theorem majorant_kantorovichRadius_eq_zero (hL : L ≠ 0) (h : 2 * b * L ≤ 1) :
    L / 2 * kantorovichRadius L b ^ 2 - kantorovichRadius L b + b = 0 := by
  rw [kantorovich_factorization hL h, sub_self, mul_zero, zero_mul]

/-- The quadratic majorant vanishes at the outer radius when `L ≠ 0` and `2 b L ≤ 1`. -/
theorem majorant_kantorovichOuterRadius_eq_zero (hL : L ≠ 0) (h : 2 * b * L ≤ 1) :
    L / 2 * kantorovichOuterRadius L b ^ 2 - kantorovichOuterRadius L b + b = 0 := by
  rw [kantorovich_factorization hL h, sub_self, mul_zero]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {f : E → F} {f' : E → E →L[ℝ] F}
  {C : Set E} {x₀ : E} {A : E ≃L[ℝ] F}
  (hf : ∀ x ∈ interior C, HasFDerivAt f (f' x) x) (hfc : ContinuousOn f C)
  (hA : f' x₀ = A)
  (hLip : ∀ x ∈ interior C, ∀ y ∈ interior C,
    ‖(A.symm : F →L[ℝ] E) ∘L (f' y - f' x)‖ ≤ L * ‖x - y‖)

/-- Apply the normalized derivative difference to the displacement in the Taylor bound. -/
private theorem kantorovich_directional_bound {x w : E}
    (h : ‖(A.symm : F →L[ℝ] E) ∘L (f' w - f' x)‖ ≤ L * ‖x - w‖) :
    ‖A.symm ((f' w - f' x) (w - x))‖ ≤ L * ‖w - x‖ ^ 2 := by
  rw [norm_sub_rev x w] at h
  rw [pow_two, ← mul_assoc]
  simpa only [comp_apply, ContinuousLinearEquiv.coe_coe] using
    ContinuousLinearMap.le_of_opNorm_le _ h (w - x)

include hf hfc hA hLip

/-- Bounds on a Newton step, the new residual if the step stays in the closed ball,
and the distance to any zero in that ball. -/
private theorem kantorovich_bounds [HasSummableGeomSeries (E →L[ℝ] E)]
    {r : ℝ} {x : E}
    (hC : closedBall x₀ r ⊆ C) (hx : x ∈ ball x₀ r) (hlt : L * ‖x - x₀‖ < 1) :
    (1 - L * ‖x - x₀‖) * ‖newtonMap f x - x‖ ≤ ‖A.symm (f x)‖ ∧
    (newtonMap f x ∈ closedBall x₀ r →
      ‖A.symm (f (newtonMap f x))‖ ≤ L / 2 * ‖newtonMap f x - x‖ ^ 2) ∧
    ∀ z ∈ closedBall x₀ r, f z = 0 →
      (1 - L * ‖x - x₀‖) * ‖z - newtonMap f x‖ ≤ L / 2 * ‖z - x‖ ^ 2 := by
  have hi := ball_subset_interior_closedBall.trans (interior_mono hC)
  have hr := pos_of_mem_ball hx
  have hM : ‖(A.symm : F →L[ℝ] E) ∘L f' x - .id ℝ E‖ ≤ L * ‖x - x₀‖ := by
    simpa [comp_sub, hA, norm_sub_rev x₀ x] using hLip x₀ (hi (mem_ball_self hr)) x (hi hx)
  have hb (w) (hw : w ∈ ball x₀ r) :=
    kantorovich_directional_bound (hLip x (hi hx) w (hi hw))
  have h := ((convex_ball x₀ r).starConvex hx).newtonMap_bounds_of_affineCovariant
    (hf x (hi hx)) (fun w hw ↦ (hf w (hi hw)).hasFDerivWithinAt) hM hlt hb
  rw [closure_ball x₀ hr.ne'] at h
  have hc (y) (hy : y ∈ closedBall x₀ r) := (hfc y (hC hy)).mono (ball_subset_closedBall.trans hC)
  exact ⟨h.1, fun hn ↦ h.2.1 hn (hc _ hn), fun z hz ↦ h.2.2 z hz (hc z hz)⟩

variable {r a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (har : a ≤ 1 - L * r)
  (hC : closedBall x₀ r ⊆ C)

include hL ha har hC in
/-- One Newton step uses at most `g - u` of the available radius. Relative to the gaps
`g` and `u`, the new error at any zero in the ball is at most the old error squared. -/
private theorem kantorovich_step [HasSummableGeomSeries (E →L[ℝ] E)]
    {x : E} {g : ℝ} (hg : 0 < g) (hx : ‖x - x₀‖ + g ≤ r)
    (hres : ‖A.symm (f x)‖ ≤ a * g + L / 2 * g ^ 2) :
    ∃ u > 0, u ≤ g / 2 ∧ ‖newtonMap f x - x‖ ≤ g - u ∧
      ‖A.symm (f (newtonMap f x))‖ ≤ a * u + L / 2 * u ^ 2 ∧
      ∀ z ∈ closedBall x₀ r, f z = 0 →
        ‖z - newtonMap f x‖ ≤ u * (‖z - x‖ / g) ^ 2 := by
  have hm : 0 < a + L * g := by positivity
  have hd : a + L * g ≤ 1 - L * ‖x - x₀‖ := by
    linarith only [har, mul_le_mul_of_nonneg_left hx hL.le]
  obtain ⟨hs, he, hzero⟩ := kantorovich_bounds hf hfc hA hLip hC
    (mem_ball_iff_norm.mpr (by linarith)) (by linarith)
  let u := L / 2 * g ^ 2 / (a + L * g)
  have hu : 0 < u := by positivity
  have heq : (a + L * g) * u = L / 2 * g ^ 2 := mul_div_cancel₀ _ hm.ne'
  have hhalf : u ≤ g / 2 := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [heq, mul_nonneg ha hg.le]
  have hstep : ‖newtonMap f x - x‖ ≤ g - u := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [heq, (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans (hs.trans hres)]
  refine ⟨u, hu, hhalf, hstep, ?_, fun z hzr hfz ↦ ?_⟩
  · have hn : newtonMap f x ∈ closedBall x₀ r := by
      rw [mem_closedBall_iff_norm]
      linarith [norm_sub_le_norm_sub_add_norm_sub (newtonMap f x) x x₀]
    refine (he hn).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      hstep 2) (half_pos hL).le).trans_eq ?_)
    linarith only [heq]
  · apply le_of_mul_le_mul_left _ hm
    rw [← mul_assoc, heq]
    refine (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans ((hzero z hzr hfz).trans_eq ?_)
    field_simp

include hL ha har hC in
/-- The scalar comparison along the entire Newton sequence. -/
private theorem kantorovich_comparison [HasSummableGeomSeries (E →L[ℝ] E)]
    (hr : 0 < r)
    (hb : ‖A.symm (f x₀)‖ ≤ a * r + L / 2 * r ^ 2) (k : ℕ) :
    ∃ g > 0, g ≤ r * (1 / 2) ^ k ∧ ‖newtonSeq f x₀ k - x₀‖ + g ≤ r ∧
      ‖A.symm (f (newtonSeq f x₀ k))‖ ≤ a * g + L / 2 * g ^ 2 ∧
      ∀ z ∈ closedBall x₀ r, f z = 0 → ‖z - newtonSeq f x₀ k‖ ≤ g := by
  induction k with
  | zero =>
    refine ⟨r, hr, by simp, by simp, by simpa using hb, fun z hz _ ↦ ?_⟩
    simpa using mem_closedBall_iff_norm.mp hz
  | succ k ih =>
    obtain ⟨g, hg, hgk, hx, hres, hz⟩ := ih
    obtain ⟨u, hu, hhalf, hstep, he, hzero⟩ :=
      kantorovich_step hf hfc hA hLip hL ha har hC hg hx hres
    rw [newtonSeq_succ]
    refine ⟨u, hu, ?_, ?_, he, fun z hzr hfz ↦ ?_⟩
    · rw [pow_succ]
      linarith only [hgk, hhalf]
    · linarith only [hx, hstep, norm_sub_le_norm_sub_add_norm_sub
        (newtonMap f (newtonSeq f x₀ k)) (newtonSeq f x₀ k) x₀]
    · exact (hzero z hzr hfz).trans (mul_le_of_le_one_right hu.le
        (pow_le_one₀ (by positivity) ((div_le_one hg).mpr (hz z hzr hfz))))

variable [CompleteSpace E]

include hL ha har hC in
/-- The Newton sequence converges to a zero. Every zero in the closed ball is within
the remaining radius of each iterate. -/
private theorem kantorovich_convergence (hr : 0 < r)
    (hb : ‖A.symm (f x₀)‖ ≤ a * r + L / 2 * r ^ 2) :
    (∀ k, newtonSeq f x₀ k ∈ ball x₀ r) ∧
      ∃ xStar ∈ closedBall x₀ r, f xStar = 0 ∧ Tendsto (newtonSeq f x₀) atTop (𝓝 xStar) ∧
        (∀ z ∈ closedBall x₀ r, f z = 0 → z = xStar) ∧
        ∀ k, ‖xStar - newtonSeq f x₀ k‖ + ‖newtonSeq f x₀ k - x₀‖ ≤ r := by
  choose g hg hle hx hres hz using kantorovich_comparison hf hfc hA hLip hL ha har hC hr hb
  have hmem (k : ℕ) : newtonSeq f x₀ k ∈ ball x₀ r :=
    mem_ball_iff_norm.mpr (by linarith only [hx k, hg k])
  have hc : CauchySeq (newtonSeq f x₀) := by
    refine cauchySeq_of_le_geometric (1 / 2) r (by norm_num) fun k ↦ ?_
    obtain ⟨u, hu, -, hs, -⟩ :=
      kantorovich_step hf hfc hA hLip hL ha har hC (hg k) (hx k) (hres k)
    rw [dist_comm, dist_eq_norm, newtonSeq_succ]
    linarith only [hs, hu, hle k]
  obtain ⟨xStar, ht⟩ := cauchySeq_tendsto_of_complete hc
  have hball := Eventually.of_forall (f := atTop) fun k ↦ ball_subset_closedBall (hmem k)
  have hstar := isClosed_closedBall.mem_of_tendsto ht hball
  have hg0 : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (hg k).le) hle ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul r
  have hf0 : f xStar = 0 := by
    have ht' := (hfc.mono hC xStar hstar).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, hball⟩)
    apply A.symm.injective
    rw [map_zero]
    refine tendsto_nhds_unique (A.symm.continuous.continuousAt.tendsto.comp ht') ?_
    refine squeeze_zero_norm hres ?_
    simpa using (hg0.const_mul a).add ((hg0.pow 2).const_mul (L / 2))
  refine ⟨hmem, xStar, hstar, hf0, ht, fun z hzr hfz ↦ ?_, fun k ↦ ?_⟩
  · exact sub_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds.sub ht)
      (squeeze_zero_norm (fun k ↦ hz k z hzr hfz) hg0))
  · linarith only [hz k xStar hstar hf0, hx k]

variable (hL0 : L ≠ 0) (hb : ‖A.symm (f x₀)‖ ≤ b)
  (hball : closedBall x₀ (kantorovichRadius L b) ⊆ C)

include hL0 hb hball in
/-- The two error estimates in a form that also makes sense at the double root. -/
private theorem kantorovich_rates (hb0 : b ≠ 0) (hbL : 2 * b * L ≤ 1) :
    (∀ k, newtonSeq f x₀ k ∈ ball x₀ (kantorovichRadius L b)) ∧
    ∃ xStar ∈ closedBall x₀ (kantorovichRadius L b), f xStar = 0 ∧
      Tendsto (newtonSeq f x₀) atTop (𝓝 xStar) ∧
      (∀ z ∈ closedBall x₀ (kantorovichRadius L b), f z = 0 → z = xStar) ∧
      ∀ k, ‖xStar - newtonSeq f x₀ (k + 1)‖ ≤ ‖xStar - newtonSeq f x₀ k‖ / 2 ∧
        √(1 - 2 * b * L) * ‖xStar - newtonSeq f x₀ (k + 1)‖ ≤
          L / 2 * ‖xStar - newtonSeq f x₀ k‖ ^ 2 := by
  set r := kantorovichRadius L b
  have hr := kantorovichRadius_pos hL0
    (lt_of_le_of_ne ((norm_nonneg _).trans hb) hb0.symm)
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hseq : newtonSeq f x₀ = fun _ ↦ x₀ := Subsingleton.elim _ _
    rw [hseq]
    exact ⟨fun _ ↦ mem_ball_self hr, x₀, mem_closedBall_self hr.le,
      A.symm.injective (Subsingleton.elim _ _), tendsto_const_nhds,
      fun _ _ _ ↦ Subsingleton.elim _ _, by simp⟩
  have hL : 0 < L := by
    have hi := ball_subset_interior_closedBall.trans (interior_mono hball)
    obtain ⟨x, hx, y, hy, hne⟩ :=
      (infinite_of_mem_nhds x₀ (mem_of_superset (ball_mem_nhds x₀ hr) hi)).nontrivial
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hLip x hx y hy)) (norm_sub_pos_iff.mpr hne)) hL0.symm
  have ha : 0 ≤ 1 - L * r := by simp [r, Real.sqrt_nonneg]
  have hroot := majorant_kantorovichRadius_eq_zero hL0 hbL
  obtain ⟨hmem, xStar, hstar, hf0, ht, hu, hd⟩ :=
    kantorovich_convergence hf hfc hA hLip hL ha le_rfl hball hr (by linarith only [hb, hroot])
  refine ⟨hmem, xStar, hstar, hf0, ht, hu, fun k ↦ ?_⟩
  have hlt : L * ‖newtonSeq f x₀ k - x₀‖ < 1 :=
    (mul_lt_mul_of_pos_left (mem_ball_iff_norm.mp (hmem k)) hL).trans_le (by linarith)
  have he := (kantorovich_bounds hf hfc hA hLip hball (hmem k) hlt).2.2 xStar hstar hf0
  rw [newtonSeq_succ]
  refine ⟨?_, ?_⟩
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
    have h : L * ‖xStar - newtonSeq f x₀ k‖ ≤ 1 - L * ‖newtonSeq f x₀ k - x₀‖ := by
      linarith only [ha, mul_le_mul_of_nonneg_left (hd k) hL.le]
    linarith only [he, mul_le_mul_of_nonneg_right h (norm_nonneg (xStar - newtonSeq f x₀ k))]
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) he
    rw [← one_sub_mul_kantorovichRadius L b]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (mem_ball_iff_norm.mp (hmem k)).le hL.le) _

include hL0 hb hball in
/-- **Newton–Kantorovich theorem** (Ferreira–Svaiter, Theorem 1). Let `E` be complete.
Suppose `f` is continuous on `C` with derivative `f'` on its interior and `A = f' x₀` is
invertible. Suppose the derivative differences after applying `A⁻¹` are bounded by `L`
times the distance there, `L ≠ 0`, `‖A⁻¹ (f x₀)‖ ≤ b`, `b ≠ 0` and `2 b L ≤ 1`. If `C`
contains the closed Kantorovich ball, the iterates stay in the open ball and converge
to the unique zero in the closed ball. The error at least halves at every step. -/
theorem newtonSeq_kantorovich (hb0 : b ≠ 0) (hbL : 2 * b * L ≤ 1) :
    (∀ k, newtonSeq f x₀ k ∈ ball x₀ (kantorovichRadius L b)) ∧
    ∃ xStar ∈ closedBall x₀ (kantorovichRadius L b), f xStar = 0 ∧
      Tendsto (newtonSeq f x₀) atTop (𝓝 xStar) ∧
      (∀ z ∈ closedBall x₀ (kantorovichRadius L b), f z = 0 → z = xStar) ∧
      ∀ k, ‖xStar - newtonSeq f x₀ (k + 1)‖ ≤ ‖xStar - newtonSeq f x₀ k‖ / 2 := by
  obtain ⟨hmem, xStar, hstar, hf0, ht, hu, hrate⟩ :=
    kantorovich_rates hf hfc hA hLip hL0 hb hball hb0 hbL
  exact ⟨hmem, xStar, hstar, hf0, ht, hu, fun k ↦ (hrate k).1⟩

omit [CompleteSpace E] hLip hf hfc in
include hb in
/-- **Exclusion of zeros between the Kantorovich radii.** Let `z` be a zero strictly inside
the outer radius. Suppose `f' x₀ = A` and `‖A⁻¹ (f x₀)‖ ≤ b`. On the open ball about `x₀` of
radius `‖z - x₀‖`, assume `f` has derivative `f'` with
`‖A⁻¹ ((f' w - f' x₀) (w - x₀))‖ ≤ L ‖w - x₀‖²`. If `f` is continuous at `z` within this ball,
then `z` lies in the closed ball of the smaller radius. Neither space needs to be complete. -/
theorem mem_closedBall_kantorovichRadius_of_eq_zero {z : E}
    (hz : z ∈ ball x₀ (kantorovichOuterRadius L b))
    (hd : ∀ w ∈ ball x₀ ‖z - x₀‖, HasFDerivAt f (f' w) w)
    (hc : ContinuousWithinAt f (ball x₀ ‖z - x₀‖) z)
    (hbound : ∀ w ∈ ball x₀ ‖z - x₀‖,
      ‖A.symm ((f' w - f' x₀) (w - x₀))‖ ≤ L * ‖w - x₀‖ ^ 2)
    (hfz : f z = 0) :
    z ∈ closedBall x₀ (kantorovichRadius L b) := by
  rw [mem_ball_iff_norm] at hz
  rw [mem_closedBall_iff_norm]
  have hL : 0 < L := by
    rw [kantorovichOuterRadius_def] at hz
    exact (div_pos_iff_of_pos_left (by positivity)).mp ((norm_nonneg _).trans_lt hz)
  have hr := kantorovichRadius_nonneg (L := L) ((norm_nonneg _).trans hb)
  by_contra! h
  have hbL : 2 * b * L ≤ 1 := by
    by_contra! hdisc
    apply (h.trans hz).ne
    simp [kantorovichRadius_def, kantorovichOuterRadius_def,
      Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hdisc.le)]
  have hx := mem_ball_self (x := x₀) (hr.trans_lt h)
  have hn := ((convex_ball x₀ _).starConvex hx).norm_apply_sub_sub_le_of_affineCovariant
    (A.symm : F →L[ℝ] E) (fun w hw ↦ (hd w hw).hasFDerivWithinAt) hbound
    (y := z) (by rw [closure_ball x₀ (hr.trans_lt h).ne', mem_closedBall_iff_norm])
    (A.symm.continuous.continuousAt.comp_continuousWithinAt hc)
  simp only [hfz, zero_sub, map_sub, map_neg, hA, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] at hn
  have hp : 0 ≤ L / 2 * ‖z - x₀‖ ^ 2 - ‖z - x₀‖ + b := by
    rw [norm_sub_rev] at hn
    linarith only [hn, hb, norm_sub_norm_le (z - x₀) (-A.symm (f x₀)), norm_neg (A.symm (f x₀))]
  rw [kantorovich_factorization hL.ne' hbL] at hp
  exact (mul_neg_of_pos_of_neg (mul_pos (half_pos hL) (sub_pos.mpr h))
    (sub_neg.mpr hz)).not_ge hp

include hL0 hb hball in
/-- **Quadratic Newton–Kantorovich theorem** (Ferreira–Svaiter, Theorem 1, inequality (4)).
Assume the hypotheses of `newtonSeq_kantorovich`, allowing `b = 0` and requiring `2 b L < 1`.
The iterates converge to a zero in the closed Kantorovich ball. The error is at most
`L / (2 √(1 - 2 b L))` times the previous squared error. Any zero in a concentric
closed ball contained in `C` with radius strictly below the outer radius equals the limit. -/
theorem newtonSeq_kantorovich_quadratic (hbL : 2 * b * L < 1) :
    ∃ xStar ∈ closedBall x₀ (kantorovichRadius L b), f xStar = 0 ∧
      Tendsto (newtonSeq f x₀) atTop (𝓝 xStar) ∧
      (∀ k, ‖xStar - newtonSeq f x₀ (k + 1)‖ ≤
        L / (2 * √(1 - 2 * b * L)) * ‖xStar - newtonSeq f x₀ k‖ ^ 2) ∧
      ∀ ρ < kantorovichOuterRadius L b, closedBall x₀ ρ ⊆ C →
        ∀ z ∈ closedBall x₀ ρ, f z = 0 → z = xStar := by
  have hsmall {ρ : ℝ} (hρ : ρ < kantorovichOuterRadius L b) (hC : closedBall x₀ ρ ⊆ C)
      {z : E} (hz : z ∈ closedBall x₀ ρ) (hfz : f z = 0) :
      z ∈ closedBall x₀ (kantorovichRadius L b) := by
    have hsub := (closedBall_subset_closedBall (mem_closedBall_iff_norm.mp hz)).trans hC
    have hi := ball_subset_interior_closedBall.trans (interior_mono hsub)
    refine mem_closedBall_kantorovichRadius_of_eq_zero hA hb
      (closedBall_subset_ball hρ hz) (fun w hw ↦ hf w (hi hw))
      ((hfc z (hC hz)).mono (ball_subset_closedBall.trans hsub))
      (fun w hw ↦ kantorovich_directional_bound
        (hLip x₀ (hi (mem_ball_self (pos_of_mem_ball hw))) w (hi hw))) hfz
  rcases ((norm_nonneg _).trans hb).eq_or_lt with h | hb0
  · subst b
    have hf0 : f x₀ = 0 := A.symm.map_eq_zero_iff.mp (norm_le_zero_iff.mp hb)
    have hseq : newtonSeq f x₀ = fun _ ↦ x₀ := by
      funext k
      rw [newtonSeq_def, Function.iterate_fixed (newtonMap_eq_self_of_eq_zero hf0)]
    rw [hseq]
    refine ⟨x₀, by simp, hf0, tendsto_const_nhds, by simp,
      fun _ hρ hC z hz hfz ↦ ?_⟩
    simpa using hsmall hρ hC hz hfz
  obtain ⟨-, xStar, hstar, hf0, ht, hu, hrate⟩ :=
    kantorovich_rates hf hfc hA hLip hL0 hb hball hb0.ne' hbL.le
  refine ⟨xStar, hstar, hf0, ht, fun k ↦ ?_,
    fun _ hρ hC z hz hfz ↦ hu z (hsmall hρ hC hz hfz) hfz⟩
  have ha := Real.sqrt_pos_of_pos (sub_pos.mpr hbL)
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos two_pos ha)]
  linarith only [(hrate k).2]

end TauCeti
