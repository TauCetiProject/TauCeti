/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.UniformIntegrable

/-!
# Uniform moment bounds from pointwise bounds

Under a uniform comparison of two moments, almost everywhere pointwise boundedness
forces boundedness in the smaller moment. This lets one pass from almost sure convergence
of a series of random vectors to moment bounds on its partial sums, even when the limit
is not known to have finite moments.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

/-- If a family is almost everywhere pointwise bounded and its finite `Lᵖ` norms control
its `Lᵠ` norms uniformly for some `q > p ≥ 1`, then its `Lᵖ` norms are uniformly bounded.
The pointwise bound need not be integrable or even measurable. -/
theorem MeasureTheory.iSup_eLpNorm_lt_top_of_ae_bounded_of_eLpNorm_le_mul
    {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ι → α → E} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p < q)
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
      eLpNorm (g n) r μ = (eLpNorm (f (u n)) p μ)⁻¹ * eLpNorm (f (u n)) r μ := by
    have hc' := (Nat.cast_nonneg n).trans_lt (hc n)
    rw [eLpNorm_const_smul, eLpNorm_norm _ (hf (u n)).aestronglyMeasurable,
      Real.eNorm_eq_ofReal (inv_nonneg.mpr hc'.le), ENNReal.ofReal_inv_of_pos hc',
      ENNReal.ofReal_toReal (hf (u n)).eLpNorm_ne_top]
  have hone (n : ℕ) : eLpNorm (g n) p μ = 1 :=
    (he n p).trans (ENNReal.inv_mul_cancel (ne_of_gt (bot_le.trans_lt (hu n)))
      (hf (u n)).eLpNorm_ne_top)
  have hui : UniformIntegrable g p μ := by
    refine uniformIntegrable_of_eLpNorm_le hpq (ENNReal.coe_ne_top (r := K)) fun n ↦ ?_
    rw [he]
    refine (mul_le_mul' le_rfl (hK (u n))).trans ?_
    rw [mul_left_comm, ← he n p, hone, mul_one]
  -- Pointwise boundedness gives convergence to zero, contradicting Vitali convergence.
  have ht : Tendsto (fun n ↦ (c n)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_mono (fun n ↦ (hc n).le) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hz : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 0) := by
    filter_upwards [hb] with x hx
    obtain ⟨M, hM⟩ := hx
    exact NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded
      (f := fun n ↦ ‖f (u n) x‖) ht
      ⟨M, eventually_map.2 (.of_forall fun n ↦ by simpa using hM (u n))⟩
  have hl := tendsto_Lp_finite_of_tendsto_ae hp (hpq.trans_le le_top).ne
    hui.aestronglyMeasurable (MemLp.zero (p := p)) hui.unifIntegrable hz
  simp only [sub_zero, hone] at hl
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hl)
