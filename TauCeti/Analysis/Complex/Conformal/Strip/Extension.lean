/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Topology

/-!
# Extending holomorphic functions past the boundary lines of a strip

Let `f` be holomorphic on the open strip `0 < Im z < 1`. If near every point `p` of the two boundary
lines `f` continues holomorphically from the closed strip to a disc about `p`, and the radii of
these discs are bounded below, then `f` extends holomorphically to a strip `-ε < Im z < 1 + ε`. Two
of the continuations agree where their discs overlap, by the identity theorem: the reflection of a
point of the overlap in the boundary line lies in both discs, and there both continuations are `f`.

The radii are bounded below when they are near the two ends of the strip, since the rest of the
boundary lines is compact.

## Main results

* `TauCeti.exists_eqOn_closedStrip_differentiableOn_of_forall_ball`: the extension past the boundary
  lines.
* `TauCeti.eqOn_re_lt_inter_strip`: the identity theorem on a half-strip.
* `TauCeti.exists_mem_ball_of_im_notMem_Ioo`: the discs about the points of the boundary lines cover
  the part of the wider strip outside the open strip.
* `TauCeti.exists_pos_forall_strip_boundary_ball`: a local property which holds on discs about the
  points of the boundary lines, and near the ends, holds on discs of one radius.
-/

public section

open Complex Metric Set
open scoped ComplexConjugate Topology

namespace TauCeti

/-- The disc of radius `ε` about a point `p` of the lines `Im z = 0` and `Im z = 1` with
`Re p < R - ε` lies in the half-strip `Re z < R`, `-ε < Im z < 1 + ε`. -/
private theorem ball_subset_re_lt_inter_strip {ε R : ℝ} {p : ℂ} (hp : p.im = 0 ∨ p.im = 1)
    (hpR : p.re < R - ε) : ball p ε ⊆ {z | z.re < R} ∩ im ⁻¹' Ioo (-ε) (1 + ε) := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have hre := (le_abs_self _).trans_lt ((abs_re_le_norm (z - p)).trans_lt hz)
  have him := abs_lt.1 ((abs_im_le_norm (z - p)).trans_lt hz)
  rw [sub_re] at hre
  rw [sub_im] at him
  refine ⟨show z.re < R by linarith, ?_⟩
  rcases hp with hp | hp <;> rw [hp] at him <;> constructor <;> linarith

/-- **A uniform radius along the boundary lines of the strip.** Let `Q` be a property of sets which
passes to subsets, and let `Q'` be the corresponding property after the reflection `z ↦ I - z`,
which exchanges the two boundary lines and the two ends of the strip. If both hold on a half-strip
`Re z < R`, `-ε < Im z < 1 + ε`, and on some disc about every real point, then `Q` holds on the
discs of one radius about all the points of the lines `Im z = 0` and `Im z = 1`. -/
theorem exists_pos_forall_strip_boundary_ball {Q Q' : Set ℂ → Prop}
    (hQ : ∀ ⦃U V⦄, V ⊆ U → Q U → Q V) (hQ' : ∀ ⦃U V⦄, V ⊆ U → Q' U → Q' V)
    (hQQ' : ∀ p r, Q' (ball (I - p) r) → Q (ball p r)) {ε : ℝ} (hε : 0 < ε)
    (hend : ∃ R : ℝ, Q ({z | z.re < R} ∩ im ⁻¹' Ioo (-ε) (1 + ε)))
    (hend' : ∃ R : ℝ, Q' ({z | z.re < R} ∩ im ⁻¹' Ioo (-ε) (1 + ε)))
    (hloc : ∀ a : ℝ, ∃ r > 0, Q (ball (a : ℂ) r)) (hloc' : ∀ a : ℝ, ∃ r > 0, Q' (ball (a : ℂ) r)) :
    ∃ δ > 0, ∀ p : ℂ, p.im = 0 ∨ p.im = 1 → Q (ball p δ) := by
  obtain ⟨R₁, hR₁⟩ := hend
  obtain ⟨R₂, hR₂⟩ := hend'
  have hball (p : ℂ) (hp : p.im = 0 ∨ p.im = 1) : ∃ r > 0, Q (ball p r) := by
    rcases hp with hp | hp
    · obtain ⟨r, hr, h⟩ := hloc p.re
      exact ⟨r, hr, by rwa [show (p.re : ℂ) = p from Complex.ext rfl hp.symm] at h⟩
    · obtain ⟨r, hr, h⟩ := hloc' (-p.re)
      exact ⟨r, hr, hQQ' _ _ (by
        rwa [show ((-p.re : ℝ) : ℂ) = I - p from Complex.ext (by simp) (by simp [hp])] at h)⟩
  choose! r hr hrQ using hball
  -- the part of the boundary lines away from the ends is compact
  set K : Set ℂ := Icc (R₁ - ε) (ε - R₂) ×ℂ {0, 1}
  have hK : IsCompact K := isCompact_Icc.reProdIm (Set.toFinite _).isCompact
  obtain ⟨δ, hδ, hδK⟩ := lebesgue_number_lemma_of_metric (c := fun p : K => ball (p : ℂ) (r p)) hK
    (fun _ => isOpen_ball) fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, mem_ball_self (hr p hp.2)⟩
  refine ⟨min δ ε, lt_min hδ hε, fun p hp => ?_⟩
  have hpε : ball p (min δ ε) ⊆ ball p ε := ball_subset_ball (min_le_right _ _)
  rcases lt_or_ge p.re (R₁ - ε) with h₁ | h₁
  · exact hQ (hpε.trans (ball_subset_re_lt_inter_strip hp h₁)) hR₁
  rcases lt_or_ge (ε - R₂) p.re with h₂ | h₂
  · refine hQ hpε (hQQ' _ _ (hQ' (ball_subset_re_lt_inter_strip ?_ ?_) hR₂))
    · rcases hp with hp | hp <;> simp [hp]
    · simp only [sub_re, I_re]
      linarith
  · obtain ⟨q, hq⟩ := hδK p ⟨⟨h₁, h₂⟩, hp⟩
    exact hQ ((ball_subset_ball (min_le_left _ _)).trans hq) (hrQ q q.property.2)

/-- A point of the strip `-ε < Im z < 1 + ε` outside the open strip `0 < Im z < 1` is within `ε` of
a point of one of the lines `Im z = 0` and `Im z = 1`. -/
theorem exists_mem_ball_of_im_notMem_Ioo {ε : ℝ} {z : ℂ} (hz : z.im ∈ Ioo (-ε) (1 + ε))
    (hz' : z.im ∉ Ioo (0 : ℝ) 1) : ∃ p : ℂ, (p.im = 0 ∨ p.im = 1) ∧ z ∈ ball p ε := by
  have h (t : ℝ) (ht : |z.im - t| < ε) : z ∈ ball (⟨z.re, t⟩ : ℂ) ε := by
    rwa [mem_ball, dist_of_re_eq (z := z) (w := ⟨z.re, t⟩) rfl, Real.dist_eq]
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz'
  rcases hz' with hz' | hz'
  · exact ⟨_, .inl rfl, h 0 (abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.1]⟩)⟩
  · exact ⟨_, .inr rfl, h 1 (abs_lt.2 ⟨by linarith [hz.2], by linarith [hz.2]⟩)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Two holomorphic functions on the half-strip `Re z < R`, `-ε < Im z < 1 + ε` which agree for
`0 < Im z < 1` are equal. -/
theorem eqOn_re_lt_inter_strip [CompleteSpace E] {f g : ℂ → E} {ε R : ℝ} (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f ({z | z.re < R} ∩ im ⁻¹' Ioo (-ε) (1 + ε)))
    (hg : DifferentiableOn ℂ g ({z | z.re < R} ∩ im ⁻¹' Ioo (-ε) (1 + ε)))
    (h : EqOn f g ({z | z.re < R} ∩ im ⁻¹' Ioo 0 1)) :
    EqOn f g ({z | z.re < R} ∩ im ⁻¹' Ioo (-ε) (1 + ε)) := by
  have hO (a b : ℝ) : IsOpen ({z : ℂ | z.re < R} ∩ im ⁻¹' Ioo a b) :=
    (isOpen_lt continuous_re continuous_const).inter (isOpen_Ioo.preimage continuous_im)
  have hz₀ : (⟨R - 1, 1 / 2⟩ : ℂ) ∈ {z : ℂ | z.re < R} ∩ im ⁻¹' Ioo 0 1 := by
    constructor <;> norm_num
  exact (hf.analyticOnNhd (hO _ _)).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd (hO _ _)) ((convex_halfSpace_re_lt R).inter
      ((convex_Ioo _ _).linear_preimage imLm)).isPreconnected
    ⟨hz₀.1, Ioo_subset_Ioo (by linarith) (by linarith) hz₀.2⟩
    (h.eventuallyEq_of_mem ((hO _ _).mem_nhds hz₀))

/-- Two continuations of `f` from the closed strip to discs of radius `δ ≤ 1 / 2` about points `p`
and `q` of the same boundary line agree at every common point `z` outside the closed strip. -/
private theorem eq_of_mem_ball_inter_ball [CompleteSpace E] {f F G : ℂ → E} {δ : ℝ}
    (hδ : δ ≤ 1 / 2) {p q z : ℂ} (hp : p.im = 0 ∨ p.im = 1) (hpq : q.im = p.im)
    (hF : DifferentiableOn ℂ F (ball p δ)) (hG : DifferentiableOn ℂ G (ball q δ))
    (hFf : EqOn F f (ball p δ ∩ {z | z.im ∈ Icc 0 1}))
    (hGf : EqOn G f (ball q δ ∩ {z | z.im ∈ Icc 0 1})) (hzp : z ∈ ball p δ) (hzq : z ∈ ball q δ)
    (hz : z.im ∉ Icc (0 : ℝ) 1) : F z = G z := by
  -- the reflection of `z` in the boundary line lies in both discs and in the open strip
  set z' : ℂ := conj z + 2 * p.im * I
  have hrefl {a : ℂ} (ha : a.im = p.im) (hza : z ∈ ball a δ) : z' ∈ ball a δ := by
    have h : z' - a = conj (z - a) := by
      apply Complex.ext
      · simp [z']
      · simp [z', ha]
        ring
    rwa [mem_ball, dist_eq_norm, h, norm_conj, ← dist_eq_norm]
  have hO : IsOpen (ball p δ ∩ ball q δ) := isOpen_ball.inter isOpen_ball
  have hz' : z'.im ∈ Ioo (0 : ℝ) 1 := by
    have h₁ := (abs_im_le_norm (z - p)).trans_lt (by simpa [dist_eq_norm] using hzp)
    rw [sub_im, abs_lt] at h₁
    have h₂ : z'.im = -z.im + 2 * p.im := by simp [z']
    rw [mem_Icc, not_and_or, not_le, not_le] at hz
    rw [h₂]
    rcases hp with h | h <;> rw [h] at h₁ ⊢ <;> rcases hz with hz | hz <;>
      constructor <;> linarith
  refine ((hF.mono inter_subset_left).analyticOnNhd hO).eqOn_of_preconnected_of_eventuallyEq
    ((hG.mono inter_subset_right).analyticOnNhd hO)
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected (z₀ := z')
    ⟨hrefl rfl hzp, hrefl hpq hzq⟩ ?_ ⟨hzp, hzq⟩
  filter_upwards [hO.mem_nhds ⟨hrefl rfl hzp, hrefl hpq hzq⟩,
    (isOpen_Ioo.preimage continuous_im).mem_nhds hz'] with w hw hwi
  exact (hFf ⟨hw.1, Ioo_subset_Icc_self hwi⟩).trans (hGf ⟨hw.2, Ioo_subset_Icc_self hwi⟩).symm

/-- **Extension past the boundary lines of the strip.** Let `f` be holomorphic on the open strip
`0 < Im z < 1`, and suppose that for every point `p` of the lines `Im z = 0` and `Im z = 1` there is
a holomorphic function `F p` on the disc of radius `δ` about `p` which agrees with `f` on the closed
strip. Then `f` extends holomorphically from the closed strip to a strip `-ε < Im z < 1 + ε`, where
`ε ≤ δ`, and the extension agrees with `F p` on the disc of radius `ε` about `p`. -/
theorem exists_eqOn_closedStrip_differentiableOn_of_forall_ball [CompleteSpace E] {f : ℂ → E}
    (hf : DifferentiableOn ℂ f {z | z.im ∈ Ioo 0 1}) {δ : ℝ} (hδ : 0 < δ) {F : ℂ → ℂ → E}
    (hF : ∀ p : ℂ, p.im = 0 ∨ p.im = 1 → DifferentiableOn ℂ (F p) (ball p δ))
    (hFf : ∀ p : ℂ, p.im = 0 ∨ p.im = 1 → EqOn (F p) f (ball p δ ∩ {z | z.im ∈ Icc 0 1})) :
    ∃ ε ∈ Ioc 0 δ, ∃ g : ℂ → E, EqOn g f {z | z.im ∈ Icc 0 1} ∧
      DifferentiableOn ℂ g (im ⁻¹' Ioo (-ε) (1 + ε)) ∧
      ∀ p : ℂ, p.im = 0 ∨ p.im = 1 → EqOn g (F p) (ball p ε) := by
  set ε := min δ (1 / 2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hεδ {p : ℂ} : ball p ε ⊆ ball p δ := ball_subset_ball (min_le_left _ _)
  have hε₂ : ε ≤ 1 / 2 := min_le_right _ _
  -- a point of the boundary lines near `z`
  choose! b hb hzb using fun (z : ℂ) (hz : z.im ∈ Ioo (-ε) (1 + ε)) =>
    exists_mem_ball_of_im_notMem_Ioo hz
  set g : ℂ → E := fun z => if z.im ∈ Icc (0 : ℝ) 1 then f z else F (b z) z
  have hgf : EqOn g f {z | z.im ∈ Icc 0 1} := fun z hz => ite_eq_left hz
  have hgF (p : ℂ) (hp : p.im = 0 ∨ p.im = 1) : EqOn g (F p) (ball p ε) := by
    intro z hz
    by_cases hzi : z.im ∈ Icc (0 : ℝ) 1
    · exact (hgf hzi).trans (hFf p hp ⟨hεδ hz, hzi⟩).symm
    have him {q : ℂ} (hq : z ∈ ball q ε) : -ε < z.im - q.im ∧ z.im - q.im < ε :=
      abs_lt.1 ((abs_im_le_norm (z - q)).trans_lt (by simpa [dist_eq_norm] using hq))
    have h₁ := him hz
    have hzS : z.im ∈ Ioo (-ε) (1 + ε) := by
      rcases hp with h | h <;> rw [h] at h₁ <;> constructor <;> linarith
    have hzi' : z.im ∉ Ioo (0 : ℝ) 1 := fun h => hzi (Ioo_subset_Icc_self h)
    have hzbz := hzb z hzS hzi'
    -- `z` is on the side of the line of `p`
    have hbp : (b z).im = p.im := by
      have h₂ := him hzbz
      rcases hp with h | h <;> rcases hb z hzS hzi' with h' | h' <;> rw [h] at h₁ ⊢ <;>
        rw [h'] at h₂ ⊢ <;> linarith
    refine (ite_eq_right hzi).trans (eq_of_mem_ball_inter_ball hε₂ hp hbp ((hF p hp).mono hεδ)
      ((hF _ (hb z hzS hzi')).mono hεδ) ((hFf p hp).mono (inter_subset_inter_left _ hεδ))
      ((hFf _ (hb z hzS hzi')).mono (inter_subset_inter_left _ hεδ)) hz hzbz hzi).symm
  refine ⟨ε, ⟨hε, min_le_left _ _⟩, g, hgf,
    fun z hz => DifferentiableAt.differentiableWithinAt ?_, hgF⟩
  by_cases hzi : z.im ∈ Ioo (0 : ℝ) 1
  · have hO : IsOpen {z : ℂ | z.im ∈ Ioo 0 1} := isOpen_Ioo.preimage continuous_im
    exact (hf.differentiableAt (hO.mem_nhds hzi)).congr_of_eventuallyEq
      (hgf.eventuallyEq_of_mem
        (Filter.mem_of_superset (hO.mem_nhds hzi) fun w hw => Ioo_subset_Icc_self hw))
  · have h := isOpen_ball.mem_nhds (hzb z hz hzi)
    exact (((hF _ (hb z hz hzi)).mono hεδ).differentiableAt h).congr_of_eventuallyEq
      ((hgF _ (hb z hz hzi)).eventuallyEq_of_mem h)

end TauCeti
