/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.HolderEquality
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic

/-!
# The reverse Minkowski inequality

For an exponent `0 < p ≤ 1` and arbitrary functions `f g : α → ℝ≥0∞` on a measure space,

`(∫⁻ f ^ p) ^ (1/p) + (∫⁻ g ^ p) ^ (1/p) ≤ (∫⁻ (f + g) ^ p) ^ (1/p)`.

For `p < 1` this reverses Minkowski's inequality; for `p = 1` it is superadditivity of the lower
Lebesgue integral. Nonnegativity of the values is essential: for signed functions only the
quasi-triangle inequality `MeasureTheory.eLpNorm'_add_le_of_le_one` holds. The statement is in
`ℝ≥0∞`, so it needs neither measurability nor integrability hypotheses; for `p > 1` it fails
(indicators of two disjoint sets of measure `1` give `2 ≤ 2 ^ (1/p)`).

The proof applies Hölder's inequality with the weights `p` and `1 - p` to `f (f + g) ^ (p - 1)`
and `(f + g) ^ p`, which gives the reverse Hölder inequality
`∫⁻ f ^ p ≤ (∫⁻ f (f + g) ^ (p - 1)) ^ p (∫⁻ (f + g) ^ p) ^ (1 - p)`, and the same for `g`; the
two integrals `∫⁻ f (f + g) ^ (p - 1)` and `∫⁻ g (f + g) ^ (p - 1)` add up to `∫⁻ (f + g) ^ p`.
Non-measurable functions are reduced to measurable minorants with the same integrals.

For `p < 1`, equality in the reverse Minkowski inequality forces equality in both reverse Hölder
inequalities, which holds only if `f` and `g` are both multiples of `f + g`. Equality for
proportional functions is `TauCeti.lintegral_add_rpow_rpow_one_div_of_ae_eq_mul`.

## Main results

* `TauCeti.lintegral_rpow_add_rpow_le`: the reverse Minkowski inequality.
* `TauCeti.lintegral_rpow_le_lintegral_mul_rpow_sub_one`: the reverse Hölder inequality
  `∫⁻ f ^ p ≤ (∫⁻ f s ^ (p - 1)) ^ p (∫⁻ s ^ p) ^ (1 - p)` for `f ≤ s < ∞` and `0 ≤ p ≤ 1`.
* `TauCeti.lintegral_rpow_eq_lintegral_mul_rpow_sub_one_iff`: for measurable functions `f ≤ s`,
  `0 < p < 1`, `∫⁻ f ^ p ≠ 0` and `∫⁻ s ^ p` finite, the reverse Hölder inequality is an equality
  exactly when `f` is a positive multiple of `s` almost everywhere.
* `TauCeti.lintegral_rpow_add_rpow_eq_iff`: for measurable functions, `0 < p < 1` and
  `∫⁻ f ^ p`, `∫⁻ g ^ p` finite and nonzero, the reverse Minkowski inequality is an equality
  exactly when `f` is a positive multiple of `g` almost everywhere.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
  Press, 1952, Theorem 198, (6.13.2), p. 146 (reverse Minkowski for integrals), and Theorem 24,
  (2.11.2), p. 30 (reverse Minkowski for sums).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}

namespace TauCeti

/-- The pointwise factorization behind the reverse Hölder inequality:
`x ^ p = (x s ^ (p - 1)) ^ p (s ^ p) ^ (1 - p)` for `x ≤ s < ∞`. -/
private lemma rpow_eq_mul_rpow_sub_one_rpow_mul {x s : ℝ≥0∞} (hxs : x ≤ s) (hs : s ≠ ⊤) :
    x ^ p = (x * s ^ (p - 1)) ^ p * (s ^ p) ^ (1 - p) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [nonpos_iff_eq_zero.1 hxs, zero_mul]
    rcases lt_trichotomy p 0 with hp | rfl | hp
    · rw [ENNReal.zero_rpow_of_neg hp, ENNReal.top_rpow_of_pos (by linarith), ENNReal.top_mul_top]
    · simp only [ENNReal.rpow_zero, sub_zero, ENNReal.rpow_one, mul_one]
    · rw [ENNReal.zero_rpow_of_pos hp, zero_mul]
  have hx : x ≠ ⊤ := ne_top_of_le_ne_top hs hxs
  rw [ENNReal.mul_rpow_of_ne_top hx (ENNReal.rpow_ne_top_of_ne_zero hs0 hs), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_assoc, ← ENNReal.rpow_add _ _ hs0 hs,
    show (p - 1) * p + p * (1 - p) = 0 by ring, ENNReal.rpow_zero, mul_one]

/-- **The reverse Hölder inequality**: for `f ≤ s < ∞` a.e., `s` a.e.-measurable and
`0 ≤ p ≤ 1`, `∫⁻ f ^ p ≤ (∫⁻ f s ^ (p - 1)) ^ p (∫⁻ s ^ p) ^ (1 - p)`. No measurability of `f`
is needed. -/
theorem lintegral_rpow_le_lintegral_mul_rpow_sub_one {f s : α → ℝ≥0∞}
    (hs : AEMeasurable s μ) (hfs : ∀ᵐ a ∂μ, f a ≤ s a) (hs_top : ∀ᵐ a ∂μ, s a ≠ ⊤)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫⁻ a, f a ^ p ∂μ ≤
      (∫⁻ a, f a * s a ^ (p - 1) ∂μ) ^ p * (∫⁻ a, s a ^ p ∂μ) ^ (1 - p) := by
  obtain ⟨g, hg, hgf, hfg⟩ := exists_measurable_le_lintegral_rpow_eq (μ := μ) f hp0
  calc ∫⁻ a, f a ^ p ∂μ = ∫⁻ a, (g a * s a ^ (p - 1)) ^ p * (s a ^ p) ^ (1 - p) ∂μ := by
        rw [hfg]
        refine lintegral_congr_ae ?_
        filter_upwards [hfs, hs_top] with a ha ha'
        exact rpow_eq_mul_rpow_sub_one_rpow_mul ((hgf a).trans ha) ha'
    _ ≤ (∫⁻ a, g a * s a ^ (p - 1) ∂μ) ^ p * (∫⁻ a, s a ^ p ∂μ) ^ (1 - p) :=
        ENNReal.lintegral_mul_norm_pow_le (hg.aemeasurable.mul (hs.pow_const _))
          (hs.pow_const p) hp0 (sub_nonneg.2 hp1) (by ring)
    _ ≤ _ := by
        gcongr with a
        exact hgf a

/-- If `∫⁻ s ^ p` is finite and `p > 0`, then `s < ∞` and `s s ^ (p - 1) = s ^ p` almost
everywhere. -/
private lemma ae_ne_top_and_self_mul_rpow_sub_one {s : α → ℝ≥0∞} (hs : AEMeasurable s μ)
    (hp0 : 0 < p) (hF : ∫⁻ a, s a ^ p ∂μ ≠ ∞) :
    ∀ᵐ a ∂μ, s a ≠ ∞ ∧ s a * s a ^ (p - 1) = s a ^ p := by
  filter_upwards [ae_lt_top' (hs.pow_const p) hF] with a ha
  have ha' : s a ≠ ∞ := ((ENNReal.rpow_lt_top_iff_of_pos hp0).1 ha).ne
  have h := ENNReal.rpow_add_of_add_pos ha' 1 (p - 1) (by simpa using hp0)
  rw [add_sub_cancel, ENNReal.rpow_one] at h
  exact ⟨ha', h.symm⟩

/-- For `F = ∫⁻ (f + g) ^ p` finite, the right-hand sides
`((∫⁻ f (f + g) ^ (p - 1)) ^ p F ^ (1 - p)) ^ (1/p)` and
`((∫⁻ g (f + g) ^ (p - 1)) ^ p F ^ (1 - p)) ^ (1/p)` of the two reverse Hölder bounds add up to
`F ^ (1/p)`. -/
private lemma lintegral_mul_rpow_sub_one_rpow_add {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hp0 : 0 < p) (hF : ∫⁻ a, (f a + g a) ^ p ∂μ ≠ ∞) :
    ((∫⁻ a, f a * (f a + g a) ^ (p - 1) ∂μ) ^ p *
          (∫⁻ a, (f a + g a) ^ p ∂μ) ^ (1 - p)) ^ (1 / p) +
        ((∫⁻ a, g a * (f a + g a) ^ (p - 1) ∂μ) ^ p *
          (∫⁻ a, (f a + g a) ^ p ∂μ) ^ (1 - p)) ^ (1 / p) =
      (∫⁻ a, (f a + g a) ^ p ∂μ) ^ (1 / p) := by
  have hS : AEMeasurable (fun a ↦ f a + g a) μ := hf.add hg
  have hsum : ∫⁻ a, f a * (f a + g a) ^ (p - 1) ∂μ + ∫⁻ a, g a * (f a + g a) ^ (p - 1) ∂μ =
      ∫⁻ a, (f a + g a) ^ p ∂μ := by
    rw [← lintegral_add_left' (hf.fun_mul (hS.pow_const _))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_ne_top_and_self_mul_rpow_sub_one hS hp0 hF] with a ha
    rw [← add_mul, ha.2]
  have hroot (x y : ℝ≥0∞) : (x ^ p * y ^ (1 - p)) ^ (1 / p) = x * y ^ ((1 - p) / p) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le), one_div,
      ENNReal.rpow_rpow_inv hp0.ne', ← ENNReal.rpow_mul, div_eq_mul_inv]
  have hexp : 1 + (1 - p) / p = 1 / p := by field_simp; ring
  rw [hroot, hroot, ← add_mul, hsum, ← hexp, ENNReal.rpow_add_of_add_pos hF _ _
    (by rw [hexp]; positivity), ENNReal.rpow_one]

/-- **The reverse Minkowski inequality.** For `0 < p ≤ 1` and arbitrary functions
`f g : α → ℝ≥0∞`, `(∫⁻ f ^ p) ^ (1/p) + (∫⁻ g ^ p) ^ (1/p) ≤ (∫⁻ (f + g) ^ p) ^ (1/p)`.
For `p < 1` this reverses Minkowski's inequality; for `p = 1` it is the superadditivity of the
lower Lebesgue integral. -/
theorem lintegral_rpow_add_rpow_le (f g : α → ℝ≥0∞) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∫⁻ a, f a ^ p ∂μ) ^ (1 / p) + (∫⁻ a, g a ^ p ∂μ) ^ (1 / p) ≤
      (∫⁻ a, (f a + g a) ^ p ∂μ) ^ (1 / p) := by
  -- Replace `f` and `g` by measurable minorants `u` and `v` with the same `p`-th power integrals.
  obtain ⟨u, hu, hu_le, hfu⟩ := exists_measurable_le_lintegral_rpow_eq (μ := μ) f hp0.le
  obtain ⟨v, hv, hv_le, hgv⟩ := exists_measurable_le_lintegral_rpow_eq (μ := μ) g hp0.le
  set F := ∫⁻ a, (u a + v a) ^ p ∂μ
  have hFle : F ^ (1 / p) ≤ (∫⁻ a, (f a + g a) ^ p ∂μ) ^ (1 / p) :=
    ENNReal.rpow_le_rpow (lintegral_mono fun a ↦
      ENNReal.rpow_le_rpow (add_le_add (hu_le a) (hv_le a)) hp0.le) (by positivity)
  refine le_trans ?_ hFle
  rw [hfu, hgv]
  rcases eq_or_ne F ⊤ with hF | hF
  · rw [hF, ENNReal.top_rpow_of_pos (one_div_pos.2 hp0)]
    exact le_top
  have hS : AEMeasurable (fun a ↦ u a + v a) μ := (hu.add hv).aemeasurable
  have hS_top := (ae_ne_top_and_self_mul_rpow_sub_one hS hp0 hF).mono fun _ h ↦ h.1
  have hA := lintegral_rpow_le_lintegral_mul_rpow_sub_one hS
    (ae_of_all _ fun a ↦ le_self_add) hS_top hp0.le hp1
  have hB := lintegral_rpow_le_lintegral_mul_rpow_sub_one hS
    (ae_of_all _ fun a ↦ le_add_self) hS_top hp0.le hp1
  have hp : 0 ≤ 1 / p := one_div_nonneg.2 hp0.le
  exact (add_le_add (ENNReal.rpow_le_rpow hA hp) (ENNReal.rpow_le_rpow hB hp)).trans_eq
    (lintegral_mul_rpow_sub_one_rpow_add hu.aemeasurable hv.aemeasurable hp0 hF)

/-- **Equality in the reverse Hölder inequality**
`∫⁻ f ^ p ≤ (∫⁻ f s ^ (p - 1)) ^ p (∫⁻ s ^ p) ^ (1 - p)`: for `f ≤ s` a.e., `0 < p < 1`,
`∫⁻ f ^ p` nonzero and `∫⁻ s ^ p` finite, equality holds exactly when `f = c s` almost everywhere
for some `c > 0`. -/
theorem lintegral_rpow_eq_lintegral_mul_rpow_sub_one_iff {f s : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hs : AEMeasurable s μ) (hfs : ∀ᵐ a ∂μ, f a ≤ s a)
    (hp0 : 0 < p) (hp1 : p < 1) (hf0 : ∫⁻ a, f a ^ p ∂μ ≠ 0) (hs_top : ∫⁻ a, s a ^ p ∂μ ≠ ∞) :
    ∫⁻ a, f a ^ p ∂μ = (∫⁻ a, f a * s a ^ (p - 1) ∂μ) ^ p * (∫⁻ a, s a ^ p ∂μ) ^ (1 - p) ↔
      ∃ c : ℝ≥0, 0 < c ∧ f =ᵐ[μ] fun a ↦ (c : ℝ≥0∞) * s a := by
  have hs' := ae_ne_top_and_self_mul_rpow_sub_one hs hp0 hs_top
  have hle := lintegral_rpow_le_lintegral_mul_rpow_sub_one hs hfs (hs'.mono fun _ h ↦ h.1)
    hp0.le hp1.le
  have hs0 : ∫⁻ a, s a ^ p ∂μ ≠ 0 := fun h ↦ hf0 <| nonpos_iff_eq_zero.1 <|
    h ▸ lintegral_mono_ae (hfs.mono fun a ha ↦ ENNReal.rpow_le_rpow ha hp0.le)
  have hA0 : ∫⁻ a, f a * s a ^ (p - 1) ∂μ ≠ 0 := fun h ↦ hf0 <| nonpos_iff_eq_zero.1 <| by
    simpa only [h, ENNReal.zero_rpow_of_pos hp0, zero_mul] using hle
  have hAtop : ∫⁻ a, f a * s a ^ (p - 1) ∂μ ≠ ∞ := ne_top_of_le_ne_top hs_top <|
    lintegral_mono_ae <| by
      filter_upwards [hfs, hs'] with a ha ⟨_, ha'⟩
      calc f a * s a ^ (p - 1) ≤ s a * s a ^ (p - 1) := by gcongr
        _ = s a ^ p := ha'
  have hfactor : ∫⁻ a, f a ^ p ∂μ = ∫⁻ a, (f a * s a ^ (p - 1)) ^ p * (s a ^ p) ^ (1 - p) ∂μ :=
    lintegral_congr_ae <| by
      filter_upwards [hfs, hs'] with a ha ha' using rpow_eq_mul_rpow_sub_one_rpow_mul ha ha'.1
  rw [hfactor, lintegral_rpow_mul_rpow_one_sub_eq_iff (hf.fun_mul (hs.pow_const _)) (hs.pow_const p)
    hp0 hp1 hA0 hAtop hs0 hs_top]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ Filter.eventually_congr ?_
  filter_upwards [hfs, hs'] with a ha ⟨ha', hsp⟩
  -- Cancel the factor `s ^ (p - 1)`, which is finite and nonzero where `s ≠ 0`.
  rw [← hsp, ← mul_assoc]
  rcases eq_or_ne (s a) 0 with h0 | h0
  · simp [nonpos_iff_eq_zero.1 (ha.trans_eq h0), h0]
  · exact ENNReal.mul_left_inj (by simp [ENNReal.rpow_eq_zero_iff, h0, ha'])
      (ENNReal.rpow_ne_top_of_ne_zero h0 ha')

/-- **Equality in the reverse Minkowski inequality.** For `0 < p < 1` and a.e.-measurable
`f g : α → ℝ≥0∞` with `∫⁻ f ^ p` and `∫⁻ g ^ p` finite and nonzero,
`(∫⁻ f ^ p) ^ (1/p) + (∫⁻ g ^ p) ^ (1/p) = (∫⁻ (f + g) ^ p) ^ (1/p)` exactly when `f = c g`
almost everywhere for some `c > 0`. -/
theorem lintegral_rpow_add_rpow_eq_iff {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hp0 : 0 < p) (hp1 : p < 1)
    (hf0 : ∫⁻ a, f a ^ p ∂μ ≠ 0) (hf_top : ∫⁻ a, f a ^ p ∂μ ≠ ∞)
    (hg0 : ∫⁻ a, g a ^ p ∂μ ≠ 0) (hg_top : ∫⁻ a, g a ^ p ∂μ ≠ ∞) :
    (∫⁻ a, f a ^ p ∂μ) ^ (1 / p) + (∫⁻ a, g a ^ p ∂μ) ^ (1 / p) =
        (∫⁻ a, (f a + g a) ^ p ∂μ) ^ (1 / p) ↔
      ∃ c : ℝ≥0, 0 < c ∧ f =ᵐ[μ] fun a ↦ (c : ℝ≥0∞) * g a := by
  refine ⟨fun h ↦ ?_, fun ⟨c, _, h⟩ ↦ (lintegral_add_rpow_rpow_one_div_of_ae_eq_mul hp0 h).symm⟩
  have hp : 0 < 1 / p := one_div_pos.2 hp0
  have hf_top' := ENNReal.rpow_ne_top_of_nonneg hp.le hf_top
  have hg_top' := ENNReal.rpow_ne_top_of_nonneg hp.le hg_top
  have hF : ∫⁻ a, (f a + g a) ^ p ∂μ ≠ ∞ := fun hF ↦
    ENNReal.add_ne_top.2 ⟨hf_top', hg_top'⟩ (by rw [h, hF, ENNReal.top_rpow_of_pos hp])
  have hS : AEMeasurable (fun a ↦ f a + g a) μ := hf.add hg
  have hfS : ∀ᵐ a ∂μ, f a ≤ f a + g a := ae_of_all _ fun _ ↦ le_self_add
  have hgS : ∀ᵐ a ∂μ, g a ≤ f a + g a := ae_of_all _ fun _ ↦ le_add_self
  have hS_top := (ae_ne_top_and_self_mul_rpow_sub_one hS hp0 hF).mono fun _ h ↦ h.1
  have hA := ENNReal.rpow_le_rpow
    (lintegral_rpow_le_lintegral_mul_rpow_sub_one hS hfS hS_top hp0.le hp1.le) hp.le
  have hB := ENNReal.rpow_le_rpow
    (lintegral_rpow_le_lintegral_mul_rpow_sub_one hS hgS hS_top hp0.le hp1.le) hp.le
  -- The two bounds add up to an equality, so both are equalities.
  have hAB := (lintegral_mul_rpow_sub_one_rpow_add hf hg hp0 hF).trans h.symm
  have hA' := hA.antisymm <| ENNReal.le_of_add_le_add_right hg_top' <|
    (add_le_add_right hB _).trans_eq hAB
  have hB' := hB.antisymm <| ENNReal.le_of_add_le_add_left hf_top' <|
    (add_le_add_left hA _).trans_eq hAB
  obtain ⟨c, hc, hfc⟩ := (lintegral_rpow_eq_lintegral_mul_rpow_sub_one_iff hf hS hfS hp0 hp1 hf0
    hF).1 (ENNReal.rpow_left_injective hp.ne' hA')
  obtain ⟨d, hd, hgd⟩ := (lintegral_rpow_eq_lintegral_mul_rpow_sub_one_iff hg hS hgS hp0 hp1 hg0
    hF).1 (ENNReal.rpow_left_injective hp.ne' hB')
  refine ⟨c / d, div_pos hc hd, ?_⟩
  filter_upwards [hfc, hgd] with a hfa hga
  calc f a = c * (f a + g a) := hfa
    _ = (c / d : ℝ≥0) * (d * (f a + g a)) := by
      rw [ENNReal.coe_div hd.ne', ← mul_assoc,
        ENNReal.div_mul_cancel (ENNReal.coe_ne_zero.2 hd.ne') ENNReal.coe_ne_top]
    _ = (c / d : ℝ≥0) * g a := by rw [← hga]

end TauCeti
