/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.Algebra.BigOperators.Finset.Erase
import TauCeti.Analysis.Asymptotics.VerticalStrip
import TauCeti.Analysis.Complex.PhragmenLindelof.Polynomial

/-!
# Rapid decay spreads from one vertical line to a strip

Let `f` be holomorphic on a vertical strip `a < Re z < b` with values in a complex normed space,
and of at most polynomial growth in `|Im z|` there. If on one line `Re z = σ` of the strip `f`
decays faster than every power of `|Im z|`, then it does so uniformly on every closed substrip.
This follows from the polynomial-edge Phragmén–Lindelöf principle on the two sides of the line:
the interpolated exponent at a point off the outer edge tends to `-∞` with the exponent on the line.

## Main results

* `TauCeti.PhragmenLindelof.exists_norm_le_one_add_abs_im_rpow_neg`: rapid decay on closed
  substrips.

## References

* E. C. Titchmarsh, *The Theory of Functions*, 2nd ed., Oxford University Press, 1939, §5.65.
-/

public section

open Asymptotics Bornology Complex Filter Set

namespace TauCeti

namespace PhragmenLindelof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- One side of the line: polynomial growth on `a < Re z < b` and rapid decay on `Re z = σ` give
rapid decay on `u ≤ Re z ≤ σ`. -/
private theorem exists_norm_le_one_add_abs_im_rpow_neg_left {f : ℂ → E} {a b σ u C p : ℝ}
    (hσ : σ ∈ Ioo a b) (hd : DifferentiableOn ℂ f (re ⁻¹' Ioo a b))
    (hg : ∀ z : ℂ, z.re ∈ Ioo a b → ‖f z‖ ≤ C * (1 + |z.im|) ^ p)
    (hline : ∀ K : ℝ, (fun t : ℝ ↦ f (σ + t * I)) =O[cocompact ℝ] fun t ↦ |t| ^ (-K))
    (hu : a < u) (K : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℂ, z.re ∈ Icc u σ → ‖f z‖ ≤ D * (1 + |z.im|) ^ (-K) := by
  -- Enlarge the exponent to `q ≥ 0`.
  obtain ⟨q, hq, hpq⟩ : ∃ q : ℝ, 0 ≤ q ∧ p ≤ q := ⟨max p 0, le_max_right _ _, le_max_left _ _⟩
  have hg' (z : ℂ) (hz : z.re ∈ Ioo a b) : ‖f z‖ ≤ |C| * (1 + |z.im|) ^ q := by
    refine (hg z hz).trans ?_
    gcongr
    · exact le_abs_self C
    · linarith [abs_nonneg z.im]
  obtain ⟨a', ha', ha''⟩ := exists_between (lt_min hu hσ.1)
  obtain ⟨hau, haσ⟩ := lt_min_iff.1 ha''
  have hsub : re ⁻¹' Icc a' σ ⊆ re ⁻¹' Ioo a b := fun z hz ↦
    ⟨ha'.trans_le hz.1, hz.2.trans_lt hσ.2⟩
  have hdiff : DiffContOnCl ℂ f (re ⁻¹' Ioo a' σ) :=
    (hd.mono ((closure_minimal (preimage_mono Ioo_subset_Icc_self)
      (isClosed_Icc.preimage continuous_re)).trans hsub)).diffContOnCl
  have hgrow : ∃ A B : ℝ,
      f =O[cobounded ℂ ⊓ 𝓟 (re ⁻¹' Ioo a' σ)] fun w ↦ Real.exp (B * ‖w‖ ^ A) := by
    refine ⟨1, q, .of_bound |C| (Filter.mem_inf_of_right fun z hz ↦
      (hg' z (hsub (Ioo_subset_Icc_self hz))).trans ?_)⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one, mul_comm q, Real.exp_mul]
    gcongr
    linarith [Real.add_one_le_exp ‖z‖, abs_im_le_norm z]
  have hedge : (fun t : ℝ ↦ f (a' + t * I)) =O[cocompact ℝ] fun t ↦ |t| ^ q :=
    isBigO_norm_rpow_of_norm_le fun t ↦ by
      simpa using hg' (a' + t * I) (by simpa using ⟨ha', haσ.trans hσ.2⟩)
  -- `δ` is the least weight of the line `Re z = σ` in the interpolated exponents.
  set δ : ℝ := (u - a') / (σ - a')
  have hσa : 0 < σ - a' := sub_pos.mpr haσ
  have hδ0 : 0 < δ := div_pos (sub_pos.mpr hau) hσa
  obtain ⟨D, hD, h⟩ := exists_norm_le_mul_rpow_interp_of_isBigO_exp_rpow haσ one_pos
    hdiff hgrow hedge (hline ((q + |K|) / δ))
  refine ⟨D, hD, fun z hz ↦ (h z ⟨hau.le.trans hz.1, hz.2⟩).trans ?_⟩
  gcongr
  · linarith [abs_nonneg z.im]
  · set θ := (z.re - a') / (σ - a')
    have hθδ : δ ≤ θ := div_le_div_of_nonneg_right (sub_le_sub_right hz.1 a') hσa.le
    have h₁ : q + |K| ≤ θ * ((q + |K|) / δ) := by
      calc q + |K| = δ * ((q + |K|) / δ) := by field_simp
        _ ≤ _ := by gcongr
    nlinarith [le_abs_self K, mul_nonneg (hδ0.le.trans hθδ) hq]

/-- **Rapid decay spreads from one vertical line to a strip.** If `f` is holomorphic on
`a < Re z < b`, bounded there by a multiple of a power of `1 + |Im z|`, and `O(|t| ^ (-K))` for
every `K` on one line `Re z = σ` of the strip, then on every closed substrip `u ≤ Re z ≤ v` it is
bounded by a multiple of `(1 + |Im z|) ^ (-K)`, for every `K`. -/
theorem exists_norm_le_one_add_abs_im_rpow_neg {f : ℂ → E} {a b σ u v C p : ℝ}
    (hσ : σ ∈ Ioo a b) (hd : DifferentiableOn ℂ f (re ⁻¹' Ioo a b))
    (hg : ∀ z : ℂ, z.re ∈ Ioo a b → ‖f z‖ ≤ C * (1 + |z.im|) ^ p)
    (hline : ∀ K : ℝ, (fun t : ℝ ↦ f (σ + t * I)) =O[cocompact ℝ] fun t ↦ |t| ^ (-K))
    (hu : a < u) (hv : v < b) (K : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℂ, z.re ∈ Icc u v → ‖f z‖ ≤ D * (1 + |z.im|) ^ (-K) := by
  obtain ⟨D₁, hD₁, h₁⟩ := exists_norm_le_one_add_abs_im_rpow_neg_left hσ hd hg hline hu K
  -- The right side of the line is the left side for `z ↦ f (-z)`.
  obtain ⟨D₂, -, h₂⟩ := exists_norm_le_one_add_abs_im_rpow_neg_left (f := fun z ↦ f (-z))
    (a := -b) (b := -a) (σ := -σ) (u := -v)
    ⟨neg_lt_neg hσ.2, neg_lt_neg hσ.1⟩
    (hd.comp (differentiableOn_neg _) fun z hz ↦ by
      simpa [neg_lt, lt_neg, and_comm] using hz)
    (fun z hz ↦ by simpa using hg (-z) (by simpa [neg_lt, lt_neg, and_comm] using hz))
    (fun K ↦ by
      have h := (hline K).comp_tendsto (Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact
      refine h.congr (fun t ↦ ?_) fun t ↦ ?_
      · simp only [Function.comp_apply, Homeomorph.coe_neg]
        congr 1
        push_cast
        ring
      · simp)
    (neg_lt_neg hv) K
  refine ⟨max D₁ D₂, lt_max_of_lt_left hD₁, fun z hz ↦ ?_⟩
  rcases le_total z.re σ with hzσ | hzσ
  · refine (h₁ z ⟨hz.1, hzσ⟩).trans ?_
    gcongr
    exact le_max_left _ _
  · have h := h₂ (-z) ⟨by simpa using hz.2, by simpa using hzσ⟩
    rw [neg_neg, neg_im, abs_neg] at h
    refine h.trans ?_
    gcongr
    exact le_max_right _ _

/-- Partial products of `z + w k` are bounded by a power of `1 + |Im z|` on a vertical strip. -/
private theorem norm_prod_add_le {ι : Type*} {s t : Finset ι} (hts : t ⊆ s) (w : ι → ℂ) {a b : ℝ}
    {z : ℂ} (hz : z.re ∈ Ioo a b) :
    ‖∏ k ∈ t, (z + w k)‖ ≤
      ((1 + |a| + |b| + ∑ k ∈ s, ‖w k‖) * (1 + |z.im|)) ^ s.card := by
  have hS : 0 ≤ ∑ k ∈ s, ‖w k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h1 : 1 ≤ (1 + |a| + |b| + ∑ k ∈ s, ‖w k‖) * (1 + |z.im|) :=
    one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg a, abs_nonneg b])
      (by linarith [abs_nonneg z.im])
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k hk ↦ ?_).trans
    ((Finset.prod_const _).trans_le (pow_le_pow_right₀ h1 (Finset.card_le_card hts)))
  have hk' := Finset.single_le_sum (f := fun k ↦ ‖w k‖) (fun _ _ ↦ norm_nonneg _) (hts hk)
  have hre : |z.re| ≤ |a| + |b| := abs_le.mpr
    ⟨by linarith [neg_abs_le a, abs_nonneg b, hz.1],
      by linarith [le_abs_self b, abs_nonneg a, hz.2]⟩
  have := (norm_add_le z (w k)).trans (add_le_add_left (norm_le_abs_re_add_abs_im z) _)
  nlinarith [abs_nonneg z.im, abs_nonneg a, abs_nonneg b]

/-- High up in the strip every `z + w k` has norm at least `1`. -/
private theorem one_le_norm_add {ι : Type*} {s : Finset ι} (w : ι → ℂ) {z : ℂ}
    (hz : 1 + ∑ k ∈ s, ‖w k‖ ≤ |z.im|) {k : ι} (hk : k ∈ s) : 1 ≤ ‖z + w k‖ := by
  have hk' := Finset.single_le_sum (f := fun k ↦ ‖w k‖) (fun _ _ ↦ norm_nonneg _) hk
  have h := abs_im_le_norm (z + w k)
  rw [add_im] at h
  have h' := abs_sub_abs_le_abs_sub z.im (-(w k).im)
  rw [sub_neg_eq_add, abs_neg] at h'
  linarith [abs_im_le_norm (w k)]

/-- The function with cleared poles has polynomial growth on the strip. -/
private theorem norm_prod_smul_add_sum_le {ι : Type*} [DecidableEq ι] {s : Finset ι} (w : ι → ℂ)
    (c : ι → E) {x : E} {a b C p : ℝ} {z : ℂ} (hz : z.re ∈ Ioo a b)
    (hx : ‖x‖ ≤ C * (1 + |z.im|) ^ p) :
    ‖(∏ k ∈ s, (z + w k)) • x + ∑ k ∈ s, (∏ j ∈ s.erase k, (z + w j)) • c k‖ ≤
      (1 + |a| + |b| + ∑ k ∈ s, ‖w k‖) ^ s.card * (|C| + ∑ k ∈ s, ‖c k‖) *
        (1 + |z.im|) ^ (s.card + max p 0) := by
  have : 0 ≤ ∑ k ∈ s, ‖w k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set B : ℝ := 1 + |a| + |b| + ∑ k ∈ s, ‖w k‖
  have h1 : 1 ≤ 1 + |z.im| := by linarith [abs_nonneg z.im]
  have hR : ‖x‖ ≤ |C| * (1 + |z.im|) ^ max p 0 := by
    refine hx.trans ?_
    gcongr
    exacts [le_abs_self C, le_max_left _ _]
  have hq : 1 ≤ (1 + |z.im|) ^ max p 0 := Real.one_le_rpow h1 (le_max_right _ _)
  calc _ ≤ (B * (1 + |z.im|)) ^ s.card * (|C| * (1 + |z.im|) ^ max p 0) +
        ∑ k ∈ s, (B * (1 + |z.im|)) ^ s.card * ‖c k‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le_of_le _ fun k _ ↦ ?_))
        · rw [norm_smul]
          gcongr
          exact norm_prod_add_le subset_rfl w hz
        · rw [norm_smul]
          gcongr
          exact norm_prod_add_le (Finset.erase_subset _ _) w hz
    _ = B ^ s.card * (1 + |z.im|) ^ s.card *
        (|C| * (1 + |z.im|) ^ max p 0 + (∑ k ∈ s, ‖c k‖) * 1) := by
        rw [← Finset.mul_sum, mul_pow]; ring
    _ ≤ B ^ s.card * (1 + |z.im|) ^ s.card *
        (|C| * (1 + |z.im|) ^ max p 0 + (∑ k ∈ s, ‖c k‖) * (1 + |z.im|) ^ max p 0) := by
        gcongr
    _ = _ := by
        rw [Real.rpow_add (by linarith), Real.rpow_natCast]; ring

/-- **Rapid decay spreads across finitely many simple poles.** Let `f - ∑ₖ (z + wₖ)⁻¹ cₖ` be
holomorphic on `a < Re z < b` and bounded there by a multiple of a power of `1 + |Im z|`. If `f` is
`O(|t| ^ (-K))` for every `K` on one line `Re z = σ` of the strip, then it is so uniformly on every
closed substrip `u ≤ Re z ≤ v`. -/
theorem isBigO_abs_rpow_neg_of_sub_sum_inv_smul {ι : Type*} {s : Finset ι} {w : ι → ℂ} {c : ι → E}
    {f : ℂ → E} {a b σ u v C p : ℝ} (hσ : σ ∈ Ioo a b)
    (hd : DifferentiableOn ℂ (fun z ↦ f z - ∑ k ∈ s, (z + w k)⁻¹ • c k) (re ⁻¹' Ioo a b))
    (hg : ∀ z : ℂ, z.re ∈ Ioo a b →
      ‖f z - ∑ k ∈ s, (z + w k)⁻¹ • c k‖ ≤ C * (1 + |z.im|) ^ p)
    (hline : ∀ K : ℝ, (fun t : ℝ ↦ f (σ + t * I)) =O[cocompact ℝ] fun t ↦ |t| ^ (-K))
    (hu : a < u) (hv : v < b) (K : ℝ) :
    (fun q : ℝ × ℝ ↦ f (q.1 + q.2 * I)) =O[𝓟 (Icc u v) ×ˢ cocompact ℝ] fun q ↦ |q.2| ^ (-K) := by
  classical
  -- `F = P f` off the poles, and `F` is holomorphic on the strip.
  set P : ℂ → ℂ := fun z ↦ ∏ k ∈ s, (z + w k) with hP
  set F : ℂ → E := fun z ↦ P z • (f z - ∑ k ∈ s, (z + w k)⁻¹ • c k) +
    ∑ k ∈ s, (∏ j ∈ s.erase k, (z + w j)) • c k
  have hFd : DifferentiableOn ℂ F (re ⁻¹' Ioo a b) :=
    (DifferentiableOn.smul (by fun_prop) hd).add (by fun_prop)
  have hhigh {z : ℂ} (hz : 1 + ∑ k ∈ s, ‖w k‖ ≤ |z.im|) : F z = P z • f z ∧ 1 ≤ ‖P z‖ := by
    have h1 (k) (hk : k ∈ s) : 1 ≤ ‖z + w k‖ := one_le_norm_add w hz hk
    refine ⟨?_, ?_⟩
    · simp only [F, hP]
      rw [smul_sub, Finset.prod_smul_sum_inv_smul c fun k hk ↦
        norm_pos_iff.mp (one_pos.trans_le (h1 k hk)), sub_add_cancel]
    rw [hP, norm_prod]
    exact Finset.prod_induction _ (fun x ↦ 1 ≤ x) (fun _ _ ↦ one_le_mul_of_one_le_of_one_le)
      le_rfl h1
  have hT (T : ℝ) : ∀ᶠ t : ℝ in cocompact ℝ, T ≤ |t| :=
    tendsto_norm_cocompact_atTop.eventually_ge_atTop T
  have hFline (K : ℝ) : (fun t : ℝ ↦ F (σ + t * I)) =O[cocompact ℝ] fun t ↦ |t| ^ (-K) := by
    have hPO : (fun t : ℝ ↦ P (σ + t * I)) =O[cocompact ℝ] fun t ↦ |t| ^ (s.card : ℝ) :=
      isBigO_norm_rpow_of_norm_le (C := (1 + |a| + |b| + ∑ k ∈ s, ‖w k‖) ^ s.card)
        fun t ↦ by
          have h := norm_prod_add_le subset_rfl w (z := σ + t * I) (s := s) (by simpa using hσ)
          simpa [hP, mul_pow] using h
    refine (hPO.smul (hline (s.card + K))).congr' ?_ ?_
    · filter_upwards [hT (1 + ∑ k ∈ s, ‖w k‖)] with t ht
      exact (hhigh (by simpa using ht)).1.symm
    · filter_upwards [hT 1] with t ht
      rw [smul_eq_mul, ← Real.rpow_add (one_pos.trans_le ht)]
      ring_nf
  obtain ⟨D, hD, h⟩ := exists_norm_le_one_add_abs_im_rpow_neg hσ hFd
    (fun z hz ↦ norm_prod_smul_add_sum_le w c hz (hg z hz)) hFline hu hv |K|
  refine .of_bound D ?_
  filter_upwards [prod_mem_prod (mem_principal_self _)
    ((hT 1).and (hT (1 + ∑ k ∈ s, ‖w k‖)))] with q hq
  obtain ⟨hFP, hP1⟩ := hhigh (z := q.1 + q.2 * I) (by simpa using hq.2.2)
  have h0 := h (q.1 + q.2 * I) (by simpa using hq.1)
  have hq1 : 1 ≤ |q.2| := hq.2.1
  rw [hFP, norm_smul] at h0
  rw [Real.norm_of_nonneg (by positivity)]
  refine ((le_mul_of_one_le_left (norm_nonneg _) hP1).trans h0).trans ?_
  gcongr
  refine (Real.rpow_le_rpow_of_nonpos (by linarith) ?_ (neg_nonpos.mpr (abs_nonneg K))).trans
    (Real.rpow_le_rpow_of_exponent_le hq1 (neg_le_neg (le_abs_self K)))
  simp

end PhragmenLindelof

end TauCeti
