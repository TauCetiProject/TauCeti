/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile

/-!
# Interval weights and windows of levels

Let `μ` be a probability measure on `ℝ` with quantile function `Q = μ.quantile`. By inverse
transform sampling, `μ` is the law of `Q U` for a uniform level `U` on `(0, 1)`. A window
`(a, b)` of levels therefore selects a part of `μ` of mass `b - a`, and this part is described by
an *interval weight*: a measurable `w : ℝ → [0, 1]` equal to `1` on `(Q a, Q b)` and to `0`
outside `[Q a, Q b]`, with `∫ g w dμ = ∫_{(a, b)} g (Q u) du` for every `μ`-integrable `g`. The
values of `w` at the endpoints `Q a` and `Q b` are the fractions of the atoms of `μ` there that the
window covers, `w t = P(U ∈ (a, b) | Q U = t)`.

For a strictly increasing `μ`-integrable `h` and a law `μ` that is not a point mass, the average
of `h ∘ Q` over a window of length `α ∈ (0, 1)` is strictly below its overall average at the
lowest window and strictly above at the highest; by the intermediate value theorem some window
`(a, a + α)` strictly inside `(0, 1)` has exactly the overall average.

Interval weights of windows with a prescribed integral are the randomized interval tests that are
uniformly most powerful between two parameters of a one-parameter exponential family.

## Main statements

* `MeasureTheory.Measure.setIntegral_comp_quantile_eq_integral`: `∫_{(0, 1)} f (Q u) du = ∫ f dμ`.
* `MeasureTheory.Measure.exists_integral_mul_eq_setIntegral_Ioo_quantile`: interval weights
  exist.
* `MeasureTheory.Measure.exists_setIntegral_Ioo_add_quantile_eq_mul`: a window of levels of
  length `α` on which the integral of `h ∘ Q` is `α ∫ h dμ`.

## References

* M. J. Schervish, *Theory of Statistics*, Springer (1995), Lemma 4.81 and Theorem 4.82.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace MeasureTheory.Measure

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- **Integrals over the levels.** The integral over the levels `(0, 1)` of a function composed
with the quantile function is its integral against `μ`. -/
theorem setIntegral_comp_quantile_eq_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : AEStronglyMeasurable f μ) :
    ∫ u in Ioo 0 1, f (μ.quantile u) = ∫ t, f t ∂μ := by
  rw [← integral_map (measurable_quantile μ).aemeasurable
    (by rwa [map_quantile_volume_Ioo]), map_quantile_volume_Ioo]

/-- Under a finite measure, the indicator of `F` scaled by the fraction of `F` lying in `S` has
the same integral as the indicator of `F ∩ S`. -/
private lemma integral_indicator_div_sub_indicator {L : Measure ℝ} [IsFiniteMeasure L]
    {F S : Set ℝ} (hF : MeasurableSet F) (hS : MeasurableSet S) :
    ∫ u, (F.indicator (fun _ ↦ L.real (F ∩ S) / L.real F) u -
      (F ∩ S).indicator (fun _ ↦ (1 : ℝ)) u) ∂L = 0 := by
  rw [integral_sub ((integrable_const _).indicator hF) ((integrable_const _).indicator
    (hF.inter hS)), integral_indicator_const _ hF, integral_indicator_const _ (hF.inter hS),
    smul_eq_mul, smul_eq_mul, mul_one, sub_eq_zero]
  rcases eq_or_ne (L.real F) 0 with h0 | h0
  · rw [h0, zero_mul]
    exact (le_antisymm (h0 ▸ measureReal_mono inter_subset_left) measureReal_nonneg).symm
  · field_simp

/-- The integral identity of a weight `w` from its values along the quantile function: at the
levels `u` whose quantile lies outside a finite set `s`, `w (Q u)` is the indicator of the window
`(a, b)`, and at the others it is the fraction of the fibre `Q⁻¹ {Q u}` that lies in the window. -/
private lemma integral_mul_eq_setIntegral_Ioo_quantile_of_comp {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1) {w : ℝ → ℝ} (hwm : Measurable w) (s : Finset ℝ)
    (hw : ∀ u ∈ Ioo (0 : ℝ) 1, w (μ.quantile u) = if μ.quantile u ∈ s then
      (volume.restrict (Ioo 0 1)).real (μ.quantile ⁻¹' {μ.quantile u} ∩ Ioo a b) /
        (volume.restrict (Ioo 0 1)).real (μ.quantile ⁻¹' {μ.quantile u})
      else (Ioo a b).indicator (fun _ ↦ 1) u) {g : ℝ → ℝ} (hg : Integrable g μ) :
    ∫ t, g t * w t ∂μ = ∫ u in Ioo a b, g (μ.quantile u) := by
  set L := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure L := ⟨by simp [L]⟩
  set Q := μ.quantile
  set r : ℝ → ℝ := fun c ↦ L.real (Q ⁻¹' {c} ∩ Ioo a b) / L.real (Q ⁻¹' {c})
  -- The defect of the indicator of the window on the fibre `Q⁻¹ {c}`; it integrates to `0`.
  have hfib (c : ℝ) : MeasurableSet (Q ⁻¹' {c}) := measurable_quantile μ (measurableSet_singleton c)
  set D : ℝ → ℝ → ℝ := fun c u ↦ (Q ⁻¹' {c}).indicator (fun _ ↦ r c) u -
    (Q ⁻¹' {c} ∩ Ioo a b).indicator (fun _ ↦ (1 : ℝ)) u
  have hDi (c : ℝ) : Integrable (D c) L := ((integrable_const _).indicator (hfib c)).sub
    ((integrable_const _).indicator ((hfib c).inter measurableSet_Ioo))
  have hD0 (c u : ℝ) (h : Q u ≠ c) : D c u = 0 := by simp [D, h]
  have hD1 (u : ℝ) : D (Q u) u = r (Q u) - (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) u := by
    simp only [D, indicator_of_mem (show u ∈ Q ⁻¹' {Q u} from rfl), sub_right_inj]
    by_cases h : u ∈ Ioo a b
    · rw [indicator_of_mem h, indicator_of_mem (show u ∈ Q ⁻¹' {Q u} ∩ Ioo a b from ⟨rfl, h⟩)]
    · rw [indicator_of_notMem h,
        indicator_of_notMem (show u ∉ Q ⁻¹' {Q u} ∩ Ioo a b from fun h' ↦ h h'.2)]
  -- On the levels, `w ∘ Q` is the indicator of the window corrected on the fibres over `s`.
  have hsum (u : ℝ) : ∑ c ∈ s, D c u = if Q u ∈ s then D (Q u) u else 0 := by
    split_ifs with hu
    · exact Finset.sum_eq_single_of_mem _ hu fun c _ hc ↦ hD0 c u (Ne.symm hc)
    · exact Finset.sum_eq_zero fun c hc ↦ hD0 c u fun h ↦ hu (h ▸ hc)
  have hpt : ∀ᵐ u ∂L, g (Q u) * w (Q u) =
      (Ioo a b).indicator (fun u ↦ g (Q u)) u + ∑ c ∈ s, g c * D c u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hgD (c : ℝ) : g c * D c u = g (Q u) * D c u := by
      by_cases h : Q u = c
      · rw [h]
      · simp [hD0 c u h]
    simp only [hgD, ← Finset.mul_sum, hsum, hw u hu]
    by_cases hQu : Q u ∈ s
    · simp only [hQu, ↓reduceIte, hD1]
      by_cases hab' : u ∈ Ioo a b <;> simp [hab', mul_sub, r]
    · by_cases hab' : u ∈ Ioo a b <;> simp [hQu, hab']
  have hgQ : Integrable (fun u ↦ g (Q u)) L := ((measurePreserving_quantile μ).integrable_comp
    hg.1).2 hg
  rw [← setIntegral_comp_quantile_eq_integral μ (f := fun t ↦ g t * w t)
      (hg.1.mul hwm.aestronglyMeasurable),
    integral_congr_ae hpt, integral_add (hgQ.indicator measurableSet_Ioo)
      (integrable_finsetSum _ fun c _ ↦ (hDi c).const_mul (g c)),
    integral_finsetSum _ fun c _ ↦ (hDi c).const_mul (g c)]
  simp only [integral_const_mul, D, r, integral_indicator_div_sub_indicator (hfib _)
    measurableSet_Ioo, mul_zero, Finset.sum_const_zero, add_zero]
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Ioo ha hb)]

/-- **Interval weights.** For levels `0 < a ≤ b < 1` there is a measurable `w : ℝ → [0, 1]`, equal
to `1` on `(Q a, Q b)` and to `0` outside `[Q a, Q b]`, such that `∫ g w dμ` is the integral of
`g ∘ Q` over the window `(a, b)` of levels, for every `μ`-integrable `g`. In particular
`∫ w dμ = b - a`. -/
theorem exists_integral_mul_eq_setIntegral_Ioo_quantile {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) :
    ∃ w : ℝ → ℝ, Measurable w ∧ (∀ t, w t ∈ Icc 0 1) ∧
      (∀ t ∈ Ioo (μ.quantile a) (μ.quantile b), w t = 1) ∧
      (∀ t ∉ Icc (μ.quantile a) (μ.quantile b), w t = 0) ∧
      ∀ g : ℝ → ℝ, Integrable g μ → ∫ t, g t * w t ∂μ = ∫ u in Ioo a b, g (μ.quantile u) := by
  set L := volume.restrict (Ioo (0 : ℝ) 1) with hL
  set Q := μ.quantile with hQdef
  set c₁ := Q a
  set c₂ := Q b
  have hQ : MonotoneOn Q (Ioo 0 1) := monotoneOn_quantile μ
  have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, hab.trans_lt hb⟩
  have hb' : b ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hab, hb⟩
  have hc : c₁ ≤ c₂ := hQ ha' hb' hab
  -- At an endpoint, the weight is the fraction of the levels in its fibre that lie in the window.
  set r : ℝ → ℝ := fun c ↦ L.real (Q ⁻¹' {c} ∩ Ioo a b) / L.real (Q ⁻¹' {c})
  have hr (c : ℝ) : r c ∈ Icc 0 1 :=
    ⟨div_nonneg measureReal_nonneg measureReal_nonneg,
      div_le_one_of_le₀ (measureReal_mono inter_subset_left) measureReal_nonneg⟩
  set w : ℝ → ℝ := fun t ↦ if t ∈ Ioo c₁ c₂ then 1 else if t = c₁ then r c₁ else
    if t = c₂ then r c₂ else 0
  have hwm : Measurable w := Measurable.ite measurableSet_Ioo measurable_const (Measurable.ite
    measurableSet_eq measurable_const (Measurable.ite measurableSet_eq measurable_const
      measurable_const))
  have hw0 (t : ℝ) (ht : t ∉ Icc c₁ c₂) : w t = 0 := by
    have h₀ : t ∉ Ioo c₁ c₂ := fun h ↦ ht (Ioo_subset_Icc_self h)
    have h₁ : t ≠ c₁ := by rintro rfl; exact ht ⟨le_rfl, hc⟩
    have h₂ : t ≠ c₂ := by rintro rfl; exact ht ⟨hc, le_rfl⟩
    simp only [w, h₀, h₁, h₂, ↓reduceIte]
  refine ⟨w, hwm, fun t ↦ ?_, fun t ht ↦ by simp only [w, ht, ↓reduceIte], hw0, fun g hg ↦
    integral_mul_eq_setIntegral_Ioo_quantile_of_comp μ ha.le hb.le hwm {c₁, c₂} (fun u hu ↦ ?_)
      hg⟩
  · simp only [w]
    split_ifs
    exacts [⟨zero_le_one, le_rfl⟩, hr c₁, hr c₂, ⟨le_rfl, zero_le_one⟩]
  rw [← hQdef, ← hL]
  split_ifs with hQu
  · -- On the two endpoint fibres, `w ∘ Q` is the fibre fraction `r ∘ Q`.
    have hwr : w (Q u) = r (Q u) := by
      rcases Finset.mem_insert.1 hQu with h | h
      · simp [w, h]
      · rw [Finset.mem_singleton] at h
        by_cases h₁₂ : c₂ = c₁ <;> simp [w, h, h₁₂]
    exact hwr
  -- Off them, `w ∘ Q` is the indicator of the window, by monotonicity.
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hQu
  by_cases hab' : u ∈ Ioo a b
  · have hmem : Q u ∈ Ioo c₁ c₂ := ⟨lt_of_le_of_ne (hQ ha' hu hab'.1.le) (Ne.symm hQu.1),
      lt_of_le_of_ne (hQ hu hb' hab'.2.le) hQu.2⟩
    simp only [w, hmem, indicator_of_mem hab', ↓reduceIte]
  · have hmem : Q u ∉ Ioo c₁ c₂ := fun h ↦ hab' ⟨lt_of_not_ge fun hua ↦
      (hQ hu ha' hua).not_gt h.1, lt_of_not_ge fun hbu ↦ (hQ hb' hu hbu).not_gt h.2⟩
    simp only [w, hmem, hQu.1, hQu.2, indicator_of_notMem hab', ↓reduceIte]

/-- For a strictly increasing `h` and a law that is not a point mass, `h ∘ Q` cannot be almost
everywhere equal to its value at `β` on both sides of a level `β`. -/
private lemma not_ae_comp_quantile_eq_of_split (hμ : ∀ c, ¬ ∀ᵐ t ∂μ, t = c) {h : ℝ → ℝ}
    (hh : StrictMono h) {β : ℝ}
    (h₀ : ∀ᵐ u ∂volume.restrict (Ioo 0 β), h (μ.quantile u) = h (μ.quantile β))
    (h₁ : ∀ᵐ u ∂volume.restrict (Ioo β 1), h (μ.quantile u) = h (μ.quantile β)) : False := by
  have hall : ∀ᵐ u ∂volume.restrict (Ioo 0 1), h (μ.quantile u) = h (μ.quantile β) := by
    refine ae_restrict_of_ae_restrict_of_subset (t := Ioo 0 β ∪ Ioo β 1 ∪ {β})
      (fun u hu ↦ ?_) ((ae_restrict_union_iff _ _ _).2 ⟨(ae_restrict_union_iff _ _ _).2 ⟨h₀, h₁⟩,
        ae_restrict_of_forall_mem (measurableSet_singleton β) fun u hu ↦ by
          rw [mem_singleton_iff.1 hu]⟩)
    rcases lt_trichotomy u β with h | rfl | h
    exacts [.inl (.inl ⟨hu.1, h⟩), .inr rfl, .inl (.inr ⟨h, hu.2⟩)]
  -- Transported to `μ`, the statistic `h` is almost surely constant, so `μ` is a point mass.
  obtain ⟨c, hc⟩ : ∃ c, c = μ.quantile β := ⟨_, rfl⟩
  rw [← hc] at hall
  have hμae : ∀ᵐ t ∂μ, h t = h c := by
    rw [← map_quantile_volume_Ioo μ, ae_map_iff (measurable_quantile μ).aemeasurable
      (measurableSet_eq_fun hh.monotone.measurable measurable_const)]
    exact hall
  exact hμ c (hμae.mono fun t ht ↦ hh.injective ht)

/-- For a strictly increasing `h` and a law that is not a point mass, the average of `h ∘ Q` over
the levels below `β` is strictly less than its average over the levels above `β`. -/
private lemma one_sub_mul_setIntegral_lt (hμ : ∀ c, ¬ ∀ᵐ t ∂μ, t = c) {h : ℝ → ℝ}
    (hh : StrictMono h) (hi : IntegrableOn (fun u ↦ h (μ.quantile u)) (Ioo 0 1)) {β : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    (1 - β) * ∫ u in Ioo 0 β, h (μ.quantile u) < β * ∫ u in Ioo β 1, h (μ.quantile u) := by
  set g := fun u ↦ h (μ.quantile u)
  set m := g β
  have hQ := monotoneOn_quantile μ
  have hβ : β ∈ Ioo (0 : ℝ) 1 := ⟨hβ₀, hβ₁⟩
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  have hlo (u : ℝ) (hu : u ∈ Ioo 0 β) : g u ≤ m :=
    hh.monotone (hQ ⟨hu.1, hu.2.trans hβ₁⟩ hβ hu.2.le)
  have hhi (u : ℝ) (hu : u ∈ Ioo β 1) : m ≤ g u :=
    hh.monotone (hQ hβ ⟨hβ₀.trans hu.1, hu.2⟩ hu.1.le)
  have hi₀ : IntegrableOn g (Ioo 0 β) := hi.mono_set (Ioo_subset_Ioo_right hβ₁.le)
  have hi₁ : IntegrableOn g (Ioo β 1) := hi.mono_set (Ioo_subset_Ioo_left hβ₀.le)
  have hc₀ : ∫ _ in Ioo 0 β, m = β * m := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hβ₀.le, sub_zero, smul_eq_mul]
  have hc₁ : ∫ _ in Ioo β 1, m = (1 - β) * m := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hβ₁.le, smul_eq_mul]
  have hA : ∫ u in Ioo 0 β, g u ≤ β * m :=
    hc₀ ▸ setIntegral_mono_on hi₀ (integrableOn_const (by simp)) measurableSet_Ioo hlo
  have hB : (1 - β) * m ≤ ∫ u in Ioo β 1, g u :=
    hc₁ ▸ setIntegral_mono_on (integrableOn_const (by simp)) hi₁ measurableSet_Ioo hhi
  refine lt_of_le_of_ne (by linarith [mul_le_mul_of_nonneg_left hA h1β.le,
    mul_le_mul_of_nonneg_left hB hβ₀.le]) fun heq ↦ ?_
  -- Equality forces `g = m` almost everywhere on both sides of `β`, so `μ` is a point mass.
  have hA' : ∫ u in Ioo 0 β, g u = β * m := le_antisymm hA (le_of_mul_le_mul_left
    (by linarith [mul_le_mul_of_nonneg_left hB hβ₀.le]) h1β)
  have hB' : ∫ u in Ioo β 1, g u = (1 - β) * m := le_antisymm (le_of_mul_le_mul_left
    (by linarith [mul_le_mul_of_nonneg_left hA h1β.le]) hβ₀) hB
  have h₀ : ∀ᵐ u ∂volume.restrict (Ioo 0 β), g u = m := by
    have hz : ∫ u in Ioo 0 β, (m - g u) = 0 := by
      rw [integral_sub (integrableOn_const (by simp)) hi₀, hc₀, hA', sub_self]
    filter_upwards [(setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem
      measurableSet_Ioo fun u hu ↦ sub_nonneg.2 (hlo u hu))
        ((integrableOn_const (by simp)).sub hi₀)).1 hz] with u hu
    simp only [Pi.zero_apply, sub_eq_zero] at hu
    exact hu.symm
  have h₁ : ∀ᵐ u ∂volume.restrict (Ioo β 1), g u = m := by
    have hz : ∫ u in Ioo β 1, (g u - m) = 0 := by
      rw [integral_sub hi₁ (integrableOn_const (by simp)), hc₁, hB', sub_self]
    filter_upwards [(setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem
      measurableSet_Ioo fun u hu ↦ sub_nonneg.2 (hhi u hu))
        (hi₁.sub (integrableOn_const (by simp)))).1 hz] with u hu
    simpa only [Pi.zero_apply, sub_eq_zero] using hu
  exact not_ae_comp_quantile_eq_of_split μ hμ hh h₀ h₁

/-- Splitting the levels `(0, 1)` at `β ∈ [0, 1]`. -/
private lemma setIntegral_Ioo_zero_one_eq_add {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) {β : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) :
    ∫ u in Ioo 0 1, g u = (∫ u in Ioo 0 β, g u) + ∫ u in Ioo β 1, g u := by
  have hgI : IntegrableOn g (Icc 0 1) := by rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  have hint {x y : ℝ} (hxy : x ≤ y) : ∫ u in Ioo x y, g u = ∫ u in x..y, g u := by
    rw [intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo]
  rw [hint zero_le_one, hint hβ.1, hint hβ.2]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hgI.mono_set (uIcc_subset_Icc (left_mem_Icc.2 zero_le_one) hβ)).intervalIntegrable
    (hgI.mono_set (uIcc_subset_Icc hβ (right_mem_Icc.2 zero_le_one))).intervalIntegrable).symm

/-- The integral of a function integrable on `(0, 1)` over the window `(a, a + α)` is continuous
in `a ∈ [0, 1 - α]`. -/
private lemma continuousOn_setIntegral_Ioo_add {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1))
    {α : ℝ} (hα : 0 ≤ α) :
    ContinuousOn (fun a ↦ ∫ u in Ioo a (a + α), g u) (Icc 0 (1 - α)) := by
  have hgI : IntegrableOn g (Icc 0 1) := by rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hG : ContinuousOn (fun x ↦ ∫ u in (0 : ℝ)..x, g u) (Icc 0 1) := by
    rw [← h01]
    exact intervalIntegral.continuousOn_primitive_interval (by rwa [h01])
  have hii {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
      IntervalIntegrable g volume x y :=
    (hgI.mono_set (uIcc_subset_Icc hx hy)).intervalIntegrable
  refine ((hG.comp (continuous_id.add continuous_const).continuousOn
    fun a (ha : a ∈ Icc 0 (1 - α)) ↦ ⟨add_nonneg ha.1 hα, (by linarith [ha.2] : a + α ≤ 1)⟩).sub
      (hG.mono fun a (ha : a ∈ Icc 0 (1 - α)) ↦ ⟨ha.1, by linarith [ha.2]⟩)).congr
        fun a ha ↦ ?_
  simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, id_eq]
  rw [intervalIntegral.integral_interval_sub_left
    (hii (left_mem_Icc.2 zero_le_one) ⟨by linarith [ha.1], by linarith [ha.2]⟩)
    (hii (left_mem_Icc.2 zero_le_one) ⟨ha.1, by linarith [ha.2]⟩),
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

/-- **A window of levels with the overall average.** Let `μ` be a probability measure on `ℝ`
that is not a point mass, `h` a strictly increasing `μ`-integrable function and `0 < α < 1`. Some
window `(a, a + α)` strictly inside `(0, 1)` carries the fraction `α` of the integral of `h`:
`∫_{(a, a + α)} h (Q u) du = α ∫ h dμ`. -/
theorem exists_setIntegral_Ioo_add_quantile_eq_mul (hμ : ∀ c, ¬ ∀ᵐ t ∂μ, t = c) {h : ℝ → ℝ}
    (hh : StrictMono h) (hi : Integrable h μ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ a, 0 < a ∧ a + α < 1 ∧ ∫ u in Ioo a (a + α), h (μ.quantile u) = α * ∫ t, h t ∂μ := by
  have hg : IntegrableOn (fun u ↦ h (μ.quantile u)) (Ioo 0 1) :=
    ((measurePreserving_quantile μ).integrable_comp hi.1).2 hi
  rw [← setIntegral_comp_quantile_eq_integral μ hi.1]
  -- The lowest window has a smaller average than `(0, 1)`, the highest a larger one.
  have hlow := one_sub_mul_setIntegral_lt μ hμ hh hg hα₀ hα₁
  have hhigh := one_sub_mul_setIntegral_lt μ hμ hh hg (sub_pos.2 hα₁) (sub_lt_self 1 hα₀)
  have hs₁ := setIntegral_Ioo_zero_one_eq_add hg ⟨hα₀.le, hα₁.le⟩
  have hs₂ := setIntegral_Ioo_zero_one_eq_add hg ⟨(sub_pos.2 hα₁).le, sub_le_self 1 hα₀.le⟩
  obtain ⟨a, ha, hFa⟩ := intermediate_value_Ioo (by linarith : (0 : ℝ) ≤ 1 - α)
    (continuousOn_setIntegral_Ioo_add hg hα₀.le)
    (show (α * ∫ u in Ioo 0 1, h (μ.quantile u)) ∈ Ioo _ _ from
      ⟨by rw [zero_add, hs₁]; linarith, by rw [sub_add_cancel, hs₂]; linarith⟩)
  exact ⟨a, ha.1, by linarith [ha.2], hFa⟩

end MeasureTheory.Measure
