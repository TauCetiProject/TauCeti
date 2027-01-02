/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
import TauCeti.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.MeasureTheory.Function.UniformIntegrable

/-!
# Uniform moment bounds from pointwise bounds

On a finite measure space, a uniform comparison of two moments makes almost everywhere
pointwise boundedness imply boundedness in the smaller moment, and then uniform integrability
at that exponent. For a series of random vectors this gives moment bounds and uniform
integrability of the partial sums from almost sure convergence, even when the limit is not
known to have finite moments.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

/-- On a finite measure space, a sequence bounded in `Lᵠ` that tends to zero almost
everywhere tends to zero in every lower moment, even below exponent one. -/
theorem MeasureTheory.tendsto_eLpNorm_zero_of_eLpNorm_le_of_ae_tendsto
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    [IsFiniteMeasure μ] {g : ℕ → α → E} {p q C : ℝ≥0∞} (hpq : p < q) (hC : C ≠ ∞)
    (hq : ∀ n, eLpNorm (g n) q μ ≤ C)
    (hz : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (g n) p μ) atTop (𝓝 0) := by
  have hm (n : ℕ) := aestronglyMeasurable_of_eLpNorm_ne_top ((hq n).trans_lt hC.lt_top).ne
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [fun n ↦ eLpNorm_exponent_zero (hm n)]
    exact tendsto_const_nhds
  -- Apply Vitali at exponent one to the p-th powers.
  have hp' := (hpq.trans_le le_top).ne
  have hr := ENNReal.toReal_pos hp hp'
  let G (n : ℕ) (x : α) := ‖g n x‖ ^ p.toReal
  have hdiv : 1 < q / p := by
    rwa [ENNReal.lt_div_iff_mul_lt (.inl hp) (.inl hp'), one_mul]
  have hui : UniformIntegrable G 1 μ := by
    refine uniformIntegrable_of_eLpNorm_le hdiv (ENNReal.rpow_ne_top_of_nonneg hr.le hC)
      fun n ↦ ?_
    dsimp only [G]
    rw [eLpNorm_norm_rpow _ (hm n) hr, ENNReal.ofReal_toReal hp', ENNReal.div_mul_cancel hp hp']
    exact ENNReal.rpow_le_rpow (hq n) hr.le
  have hG (n : ℕ) : eLpNorm (G n) 1 μ = eLpNorm (g n) p μ ^ p.toReal := by
    dsimp only [G]
    rw [eLpNorm_norm_rpow _ (hm n) hr, one_mul, ENNReal.ofReal_toReal hp']
  have hl := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    hui.aestronglyMeasurable (MemLp.zero (p := 1)) hui.unifIntegrable (by
      filter_upwards [hz] with x hx
      simpa only [G, norm_zero, Real.zero_rpow hr.ne', Pi.zero_apply] using
        hx.norm.rpow_const (p := p.toReal) (.inr hr.le))
  simp only [sub_zero, hG] at hl
  simpa only [ENNReal.rpow_rpow_inv hr.ne', ENNReal.zero_rpow_of_pos (inv_pos.2 hr)]
    using hl.ennrpow_const p.toReal⁻¹

/-- On a finite measure space, suppose a family is almost everywhere pointwise bounded
and its finite `Lᵖ` norms control its `Lᵠ` norms uniformly for some `q > p`. Then its
`Lᵖ` norms are uniformly bounded, including in the quasi-norm range `0 < p < 1`.
The pointwise bound need not be integrable or even measurable. -/
theorem MeasureTheory.iSup_eLpNorm_lt_top_of_eLpNorm_le_mul_of_ae_bounded
    {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ι → α → E} {p q : ℝ≥0∞} (hpq : p < q)
    (hf : ∀ i, MemLp (f i) p μ) {K : ℝ≥0}
    (hK : ∀ i, eLpNorm (f i) q μ ≤ K * eLpNorm (f i) p μ)
    (hb : ∀ᵐ x ∂μ, ∃ M : ℝ, ∀ i, ‖f i x‖ ≤ M) :
    (⨆ i, eLpNorm (f i) p μ) < ∞ := by
  by_contra! h
  -- Normalize a sequence of members with diverging norms to have unit p-norm.
  have hex (n : ℕ) : ∃ i, (n : ℝ≥0∞) < eLpNorm (f i) p μ :=
    lt_iSup_iff.mp ((ENNReal.natCast_lt_top n).trans_le h)
  choose u hu using hex
  let c (n : ℕ) := (eLpNorm (f (u n)) p μ).toReal
  have hc (n : ℕ) : (n : ℝ) < c n := by
    simpa only [c, ENNReal.toReal_natCast] using
      ENNReal.toReal_strict_mono (hf (u n)).eLpNorm_ne_top (hu n)
  let g (n : ℕ) := (c n)⁻¹ • (fun x ↦ ‖f (u n) x‖)
  have he (n : ℕ) (r : ℝ≥0∞) :
      eLpNorm (g n) r μ = eLpNorm (f (u n)) r μ / eLpNorm (f (u n)) p μ := by
    refine (eLpNorm_inv_smul_of_pos ((Nat.cast_nonneg n).trans_lt (hc n))
      (fun x ↦ ‖f (u n) x‖) r μ).trans ?_
    dsimp only [c]
    rw [eLpNorm_norm _ (hf (u n)).aestronglyMeasurable,
      ENNReal.ofReal_toReal (hf (u n)).eLpNorm_ne_top]
  have hpos (n : ℕ) := (bot_le.trans_lt (hu n)).ne'
  have hone (n : ℕ) : eLpNorm (g n) p μ = 1 :=
    (he n p).trans (ENNReal.div_self (hpos n) (hf (u n)).eLpNorm_ne_top)
  have hq (n : ℕ) : eLpNorm (g n) q μ ≤ K := by
    rw [he]
    exact (ENNReal.div_le_iff (hpos n) (hf (u n)).eLpNorm_ne_top).2 (hK _)
  -- Pointwise boundedness gives convergence to zero, contradicting Vitali convergence.
  have ht : Tendsto (fun n ↦ (c n)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_mono (fun n ↦ (hc n).le) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hz : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 0) := by
    filter_upwards [hb] with x hx
    obtain ⟨M, hM⟩ := hx
    exact NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded
      (f := fun n ↦ ‖f (u n) x‖) ht
      ⟨M, eventually_map.2 (.of_forall fun n ↦ by simpa using hM (u n))⟩
  have hl := tendsto_eLpNorm_zero_of_eLpNorm_le_of_ae_tendsto hpq ENNReal.coe_ne_top hq hz
  simp only [hone] at hl
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hl)

/-- On a finite measure space, suppose a family is almost everywhere pointwise bounded
and its finite `Lᵖ` norms control its `Lᵠ` norms uniformly for some `q > p`. Then the
family is uniformly integrable in `Lᵖ`, with a uniform `Lᵖ` bound. -/
theorem MeasureTheory.uniformIntegrable_of_eLpNorm_le_mul_of_ae_bounded
    {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ι → α → E} {p q : ℝ≥0∞} (hpq : p < q)
    (hf : ∀ i, MemLp (f i) p μ) {K : ℝ≥0}
    (hK : ∀ i, eLpNorm (f i) q μ ≤ K * eLpNorm (f i) p μ)
    (hb : ∀ᵐ x ∂μ, ∃ M : ℝ, ∀ i, ‖f i x‖ ≤ M) :
    UniformIntegrable f p μ := by
  have hbd := iSup_eLpNorm_lt_top_of_eLpNorm_le_mul_of_ae_bounded hpq hf hK hb
  refine uniformIntegrable_of_eLpNorm_le hpq
    (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := K)) hbd.ne) fun i ↦ (hK i).trans ?_
  exact mul_le_mul' le_rfl (le_iSup (fun j ↦ eLpNorm (f j) p μ) i)

/-- On a finite measure space, a sequence that converges almost everywhere and whose finite
`Lᵖ` norms control its `Lᵠ` norms uniformly for some `q > p` is uniformly integrable in
`Lᵖ`. The limit need not be integrable or even measurable. -/
theorem MeasureTheory.uniformIntegrable_of_eLpNorm_le_mul_of_ae_tendsto
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ℕ → α → E} {g : α → E} {p q : ℝ≥0∞} (hpq : p < q)
    (hf : ∀ n, MemLp (f n) p μ) {K : ℝ≥0}
    (hK : ∀ n, eLpNorm (f n) q μ ≤ K * eLpNorm (f n) p μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    UniformIntegrable f p μ := by
  refine uniformIntegrable_of_eLpNorm_le_mul_of_ae_bounded hpq hf hK ?_
  filter_upwards [hlim] with x hx
  obtain ⟨M, hM⟩ := hx.norm.bddAbove_range
  exact ⟨M, fun n ↦ hM (Set.mem_range_self n)⟩
