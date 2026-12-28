/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.SpecificLimits.Absorption
import TauCeti.MeasureTheory.Integral.LayerCake.Threshold

/-!
# Higher integrability from a level-set estimate

Consider measures `m r`, such as the restrictions of one measure to concentric balls. If for `r < s`
the integral of `w ≥ 0` over `{w > t}` with respect to `m r` is controlled by `t (m s) {w > c t}`,
for all `t` above a suitable threshold, then `w` has slightly more than one integrable power: see
`TauCeti.exists_lintegral_rpow_le_of_setLIntegral_lt_le_mul_measure_lt` for the precise statement.

This is the self-improvement step in the reverse Hölder inequality for Muckenhoupt weights. The
argument is the scheme of Gehring and of Giaquinta–Modica; the level-set estimate in Gehring's
lemma `TauCeti.exists_setLAverage_rpow_add_le` has a second function and the weight `t ^ (q - 1)`,
and is not of this form.

## References

* F. W. Gehring, *The `Lᵖ`-integrability of the partial derivatives of a quasiconformal mapping*,
  Acta Math. **130** (1973), 265–277, Lemma 3.
* M. Giaquinta, G. Modica, *Regularity results for some classes of higher order nonlinear elliptic
  systems*, J. Reine Angew. Math. **311/312** (1979), 145–169.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Section 6.4, Theorem 6.38.
* R. R. Coifman, C. Fefferman, *Weighted norm inequalities for maximal functions and singular
  integrals*, Studia Math. **51** (1974), 241–250.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- The integrated level-set estimate, truncated at `k`. Let `w` be almost everywhere measurable for
`p` and `q`, let `c ≤ 1` and `ε > 0`, and suppose that `∫_{w > t} w dq ≤ A t p {w > c t}` for every
finite `t > 0` with `t ≥ t₀`. Then `∫ w min(w, k) ^ ε dq` is at most `t₀ ^ ε ∫ w dq` plus
`A (ε / (1 + ε)) c⁻¹ ^ (1 + ε)` times `∫ w min(w, k) ^ ε dp`. -/
private theorem lintegral_mul_min_rpow_le {α : Type*} [MeasurableSpace α] {p q : Measure α}
    {w : α → ℝ≥0∞} (hp : AEMeasurable w p) (hq : AEMeasurable w q) {A c t₀ : ℝ≥0∞} (hc : c ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (k : ℝ≥0)
    (h : ∀ t : ℝ≥0, 0 < t → t₀ ≤ t →
      ∫⁻ x in {x | (t : ℝ≥0∞) < w x}, w x ∂q ≤ A * t * p {x | c * t < w x}) :
    ∫⁻ x, w x * min (w x) k ^ ε ∂q ≤ t₀ ^ ε * ∫⁻ x, w x ∂q +
      A * ENNReal.ofReal (ε / (1 + ε)) * c⁻¹ ^ (1 + ε) * ∫⁻ x, w x * min (w x) k ^ ε ∂p := by
  have hε' : 0 < 1 + ε := by linarith
  -- The truncation `min w k` satisfies the same level-set estimate, because `c ≤ 1`.
  have hT := lintegral_rpow_le_add_of_measure_lt_le_rpow_mul (n := q.withDensity w)
    (f := fun x ↦ min (w x) k) (g := fun x ↦ min (w x) k) (hp.min aemeasurable_const) (a := 1)
    hε.le hε' (A := A) (c := c) (t₀ := t₀) fun t ht htt ↦ by
      rcases lt_or_ge (t : ℝ≥0∞) k with htk | htk
      · have hct : c * t < k := (mul_le_of_le_one_left' hc).trans_lt htk
        simp only [lt_min_iff, htk, hct, and_true, ENNReal.rpow_one]
        rw [withDensity_apply₀ _ (nullMeasurableSet_lt aemeasurable_const hq)]
        exact h t ht htt
      · simp [lt_min_iff, htk.not_gt]
  rw [withDensity_apply _ .univ, Measure.restrict_univ, lintegral_withDensity_eq_lintegral_mul₀ hq
    ((hq.min aemeasurable_const).pow_const ε)] at hT
  refine hT.trans ?_
  rw [mul_assoc _ (c⁻¹ ^ (1 + ε)), ← lintegral_const_mul'' (f := fun x ↦ w x * min (w x) k ^ ε) _
    (hp.mul ((hp.min aemeasurable_const).pow_const ε))]
  gcongr with x
  rw [div_eq_mul_inv, mul_comm, ENNReal.mul_rpow_of_nonneg _ _ hε'.le,
    ENNReal.rpow_add_of_nonneg (x := min (w x) k) _ _ zero_le_one hε.le, ENNReal.rpow_one]
  gcongr
  exact min_le_left _ _

/-- If `A < ∞` and `0 < c ≤ 1`, then for some `ε > 0` the coefficient in
`lintegral_mul_min_rpow_le` is at most `1 / 2`. -/
private theorem exists_gain {A c : ℝ≥0∞} (hA : A ≠ ∞) (hc0 : c ≠ 0) (hc : c ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ A * ENNReal.ofReal (ε / (1 + ε)) * c⁻¹ ^ (1 + ε) ≤ 2⁻¹ := by
  have hK : A * c⁻¹ ^ (2 : ℝ) ≠ ∞ := ENNReal.mul_ne_top hA
    (ENNReal.rpow_ne_top_of_nonneg zero_le_two (ENNReal.inv_ne_top.2 hc0))
  have h0 : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
    simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε : ℝ ↦ A * c⁻¹ ^ (2 : ℝ) * ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h0 (.inr hK)
  obtain ⟨ε, hlt, hε, hε1⟩ := ((hlim.eventually_lt_const (u := 2⁻¹) (by simp)).and
    (eventually_mem_set.2 (Ioo_mem_nhdsGT one_pos))).exists
  refine ⟨ε, hε, le_trans ?_ hlt.le⟩
  rw [mul_right_comm]
  gcongr
  · exact ENNReal.one_le_inv.2 hc
  · linarith
  · exact div_le_self hε.le (by linarith)

/-- **Higher integrability from a level-set estimate.** Let `A < ∞`, `c > 0` and `γ` be given. There
are `ε > 0` and a finite `C`, depending only on `A`, `c` and `γ`, such that the following holds. Let
`r₀ < r₁`, let `m r` be measures with `m r ≤ m r₁` for `r ∈ [r₀, r₁]`, and let `w` be almost
everywhere measurable with `∫ w d(m r₁) < ∞`. Suppose that for `r₀ ≤ r < s ≤ r₁`

`∫_{w > t} w d(m r) ≤ A t (m s) {w > c t}` for every finite `t > 0` with `t ≥ a (s - r) ^ (-γ)`.

Then `∫ w ^ (1 + ε) d(m r₀) ≤ C (a (r₁ - r₀) ^ (-γ)) ^ ε ∫ w d(m r₁)`. -/
theorem exists_lintegral_rpow_le_of_setLIntegral_lt_le_mul_measure_lt {A c : ℝ≥0∞}
    (hA : A ≠ ∞) (hc : c ≠ 0) (γ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0, ∀ {α : Type*} [MeasurableSpace α] {m : ℝ → Measure α}
      {w : α → ℝ≥0∞} {r₀ r₁ : ℝ} {a : ℝ≥0∞}, r₀ < r₁ → (∀ r ∈ Icc r₀ r₁, m r ≤ m r₁) →
      AEMeasurable w (m r₁) → ∫⁻ x, w x ∂m r₁ ≠ ∞ →
      (∀ r s, r₀ ≤ r → r < s → s ≤ r₁ → ∀ t : ℝ≥0, 0 < t →
        a * ENNReal.ofReal ((s - r) ^ (-γ)) ≤ t →
        ∫⁻ x in {x | (t : ℝ≥0∞) < w x}, w x ∂m r ≤ A * t * m s {x | c * t < w x}) →
      ∫⁻ x, w x ^ (1 + ε) ∂m r₀ ≤
        C * (a * ENNReal.ofReal ((r₁ - r₀) ^ (-γ))) ^ ε * ∫⁻ x, w x ∂m r₁ := by
  -- Lowering `c` weakens the level-set estimate, so it may be assumed to be at most `1`.
  obtain ⟨ε, hε, hgain⟩ := exists_gain hA (c := min c 1) (by simpa using hc) (min_le_right _ _)
  obtain ⟨C, -, hC⟩ :=
    exists_le_mul_mul_ofReal_rpow_add_of_le_mul_add ENNReal.one_half_lt_one (γ * ε)
  refine ⟨ε, hε, C, fun {α _ m w r₀ r₁ a} hr hm hw hI h ↦ ?_⟩
  set I := ∫⁻ x, w x ∂m r₁
  have hpow : ∀ d : ℝ, 0 < d → (a * ENNReal.ofReal (d ^ (-γ))) ^ ε * I =
      a ^ ε * I * ENNReal.ofReal (d ^ (-(γ * ε))) := fun d hd ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hε.le, ENNReal.ofReal_rpow_of_pos (by positivity),
      ← Real.rpow_mul hd.le, neg_mul, mul_right_comm]
  have hwm : ∀ r ∈ Icc r₀ r₁, AEMeasurable w (m r) := fun r hr' ↦ hw.mono_measure (hm r hr')
  -- Absorb at each truncation level `k`, where all the integrals are finite.
  have hk : ∀ k : ℝ≥0, ∫⁻ x, w x * min (w x) k ^ ε ∂m r₀ ≤
      C * ((a * ENNReal.ofReal ((r₁ - r₀) ^ (-γ))) ^ ε * I) := fun k ↦ by
    have hkε : (k : ℝ≥0∞) ^ ε ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hε.le ENNReal.coe_ne_top
    rw [hpow _ (sub_pos.2 hr), ← add_zero (a ^ ε * I * _)]
    refine hC (f := fun r ↦ ∫⁻ x, w x * min (w x) k ^ ε ∂m r) hr
      (ENNReal.mul_ne_top hI hkε) (fun r hr' ↦ ?_) fun r s hr' hrs hs ↦ ?_
    · rw [← lintegral_mul_const' _ _ hkε]
      exact lintegral_mono' (hm r hr') fun x ↦ by gcongr; exact min_le_right _ _
    · have hrm : r ∈ Icc r₀ r₁ := ⟨hr', hrs.le.trans hs⟩
      have hstep := lintegral_mul_min_rpow_le (hwm s ⟨hr'.trans hrs.le, hs⟩) (hwm r hrm)
        (min_le_right c 1) hε k fun t ht htt ↦ (h r s hr' hrs hs t ht htt).trans (by
          gcongr
          exact min_le_left _ _)
      rw [add_zero, ← hpow _ (sub_pos.2 hrs), add_comm]
      refine hstep.trans ?_
      gcongr
      exact lintegral_mono' (hm r hrm) le_rfl
  -- Remove the truncation by monotone convergence.
  have hw₀ := hwm r₀ (left_mem_Icc.2 hr.le)
  have hmk := hw₀.ae_eq_mk
  rw [mul_assoc, lintegral_congr_ae (hmk.mono fun x hx ↦ by rw [hx])]
  refine le_of_tendsto' ((m r₀).tendsto_lintegral_mul_min_rpow hw₀.measurable_mk zero_le_one hε)
    fun k ↦ le_trans (lintegral_mono_ae (hmk.mono fun x hx ↦ ?_)) (hk k)
  rw [ENNReal.rpow_one, hx]

end TauCeti
