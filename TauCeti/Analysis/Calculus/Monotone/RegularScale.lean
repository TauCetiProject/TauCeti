/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.MeasureTheory.Covering.MonotoneSlope

/-!
# Regular scales of a monotone function

A scale `ρ` is *regular* for a real function `f`, with constant `K`, if dilating `ρ` by a factor
`1 ± κ` changes `f ρ` by a factor at most `1 ± K * κ`, for every `κ ≥ 0` with `K * κ ≤ 1`. In the
applications `f t` is the measure of the `t`-dilate of a Bohr set or of the ball of radius `t`.
Regularity then says that the thin annuli around radius `ρ` have small measure, so that the dilate
at scale `ρ` is almost invariant under small translations.

Not every scale is regular, but Bourgain proved that regular scales exist as soon as `f` does not
grow too fast. If `c ≥ 0`, `f` is monotone on `[c / 2, c]` and `f c ≤ exp (K / 50) * f (c / 2)` with
`K ≥ 8`, then some `ρ ∈ [c / 2, c]` is regular with constant `K`
(`MonotoneOn.exists_isRegularScale`). For the proof, rescale to the interval `[1 / 2, 1]` and
suppose that `f` is positive there. If a scale `ρ ∈ [4 / 7, 8 / 9]` is not regular, then `log ∘ f`
has a chord in `[1 / 2, 1]` of slope at least `2 * K / 3` at `ρ`. By the Vitali covering lemma, in
the form of `MonotoneOn.mul_volume_le_of_forall_exists_mul_abs_sub_le`, the growth of `log ∘ f`
would be too large if this happened at every `ρ ∈ [4 / 7, 8 / 9]`.

## References

* J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal. 9 (1999), 968–984.
* T. Sanders, *On the Bogolyubov–Ruzsa lemma*, Anal. PDE 5 (2012), 627–655, Lemma 5.2.
* T. Bloom, Y. Dillies and B. Mehta, [LeanAPAP](https://github.com/YaelDillies/LeanAPAP)
  (Apache-2.0), where regular Bohr sets in finite abelian groups are defined by the same two
  inequalities, with `K = 100 * rank`.
* OpenAI, [openai/math](https://github.com/openai/math) at commit `adc7f124` (Apache-2.0), where the
  theorem is proved for Bohr sets in `ℤ/N`, with `K = 200 * max 1 rank`, by the same covering
  argument.
-/

public section

open Set

namespace TauCeti

/-- A scale `ρ` is **regular** for `f : ℝ → ℝ` with constant `K` if
`(1 - K * κ) * f ρ ≤ f ((1 - κ) * ρ)` and `f ((1 + κ) * ρ) ≤ (1 + K * κ) * f ρ` for all `κ ≥ 0` with
`K * κ ≤ 1`. -/
@[mk_iff]
structure IsRegularScale (f : ℝ → ℝ) (K ρ : ℝ) : Prop where
  /-- Shrinking the scale by the factor `1 - κ` loses at most the proportion `K * κ` of `f ρ`. -/
  le_apply_one_sub_mul : ∀ ⦃κ : ℝ⦄, 0 ≤ κ → K * κ ≤ 1 → (1 - K * κ) * f ρ ≤ f ((1 - κ) * ρ)
  /-- Enlarging the scale by the factor `1 + κ` gains at most the proportion `K * κ` of `f ρ`. -/
  apply_one_add_mul_le : ∀ ⦃κ : ℝ⦄, 0 ≤ κ → K * κ ≤ 1 → f ((1 + κ) * ρ) ≤ (1 + K * κ) * f ρ

namespace IsRegularScale

variable {f : ℝ → ℝ} {K K' ρ : ℝ}

/-- If `0 ≤ f ρ`, regularity with constant `K` implies regularity with every larger constant. -/
theorem mono (h : IsRegularScale f K ρ) (hf : 0 ≤ f ρ) (hK : K ≤ K') : IsRegularScale f K' ρ where
  le_apply_one_sub_mul κ hκ hκ' := by
    have hle : K * κ ≤ K' * κ := by gcongr
    exact le_trans (by gcongr) (h.le_apply_one_sub_mul hκ (hle.trans hκ'))
  apply_one_add_mul_le κ hκ hκ' := by
    have hle : K * κ ≤ K' * κ := by gcongr
    exact (h.apply_one_add_mul_le hκ (hle.trans hκ')).trans (by gcongr)

end IsRegularScale

/-- Regular scales of a dilated function: `ρ` is regular for `t ↦ f (t * c)` exactly when `ρ * c`
is regular for `f`. -/
theorem isRegularScale_comp_mul_right_iff {f : ℝ → ℝ} {K ρ c : ℝ} :
    IsRegularScale (fun t ↦ f (t * c)) K ρ ↔ IsRegularScale f K (ρ * c) := by
  simp only [isRegularScale_iff, mul_assoc]

/-- Let `f` be positive on `[1 / 2, 1]`. At a scale `ρ ∈ [4 / 7, 8 / 9]` that is not regular for
`f`, with constant `K ≥ 8`, the logarithm of `f` has a chord in `[1 / 2, 1]` of slope at least
`2 * K / 3`. -/
private theorem exists_mul_abs_sub_le_abs_log_sub {f : ℝ → ℝ} {K ρ : ℝ} (hK : 8 ≤ K)
    (hpos : ∀ t ∈ Icc (1 / 2 : ℝ) 1, 0 < f t) (hρ : ρ ∈ Icc (4 / 7 : ℝ) (8 / 9))
    (hreg : ¬ IsRegularScale f K ρ) :
    ∃ y ∈ Icc (1 / 2 : ℝ) 1, y ≠ ρ ∧
      2 * K / 3 * |y - ρ| ≤ |Real.log (f y) - Real.log (f ρ)| := by
  obtain ⟨hρ₁, hρ₂⟩ := hρ
  have hfρ : 0 < f ρ := hpos ρ ⟨by linarith, by linarith⟩
  -- The relevant factors `κ` are at most `1 / 8`, and the scale changes by `κ * ρ ≤ κ`.
  have hκ8 {κ : ℝ} (hκ : 0 ≤ κ) (hKκ : K * κ ≤ 1) : κ ≤ 1 / 8 := by nlinarith
  have hlen {κ : ℝ} (hκ : 0 ≤ κ) : K * (κ * ρ) ≤ K * κ := by
    gcongr
    exact mul_le_of_le_one_right hκ (by linarith)
  by_cases hleft : ∀ ⦃κ : ℝ⦄, 0 ≤ κ → K * κ ≤ 1 → (1 - K * κ) * f ρ ≤ f ((1 - κ) * ρ)
  · have hright : ¬ ∀ ⦃κ : ℝ⦄, 0 ≤ κ → K * κ ≤ 1 → f ((1 + κ) * ρ) ≤ (1 + K * κ) * f ρ :=
      fun h ↦ hreg ⟨hleft, h⟩
    push Not at hright
    obtain ⟨κ, hκ, hKκ, hlt⟩ := hright
    have hKκ₀ : 0 ≤ K * κ := by positivity
    have hκρ : κ * ρ ≤ 1 / 8 * (8 / 9) := mul_le_mul (hκ8 hκ hKκ) hρ₂ (by linarith) (by norm_num)
    have hy : (1 + κ) * ρ ∈ Icc (1 / 2 : ℝ) 1 := ⟨by nlinarith, by linarith⟩
    refine ⟨_, hy, fun h ↦ ?_, ?_⟩
    · rw [h] at hlt
      nlinarith
    · have hlog : Real.log (1 + K * κ) + Real.log (f ρ) ≤ Real.log (f ((1 + κ) * ρ)) := by
        rw [← Real.log_mul (by positivity) hfρ.ne']
        exact Real.log_le_log (by positivity) hlt.le
      have hlog' : 2 / 3 * (K * κ) ≤ Real.log (1 + K * κ) := by
        refine le_trans ?_ (Real.le_log_one_add_of_nonneg hKκ₀)
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      rw [show (1 + κ) * ρ - ρ = κ * ρ by ring, abs_of_nonneg (by nlinarith : 0 ≤ κ * ρ)]
      refine le_trans ?_ (le_abs_self _)
      linarith [hlen hκ]
  · push Not at hleft
    obtain ⟨κ, hκ, hKκ, hlt⟩ := hleft
    have hκρ : κ * ρ ≤ 1 / 8 * ρ := by
      gcongr
      exact hκ8 hκ hKκ
    have hy : (1 - κ) * ρ ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith, by nlinarith⟩
    have hfy := hpos _ hy
    have hKκ₁ : 0 < 1 - K * κ := pos_of_mul_pos_left (hfy.trans hlt) hfρ.le
    refine ⟨_, hy, fun h ↦ ?_, ?_⟩
    · rw [h] at hlt
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ K) hκ) hfρ.le]
    · have hlog : Real.log (f ((1 - κ) * ρ)) ≤ Real.log (1 - K * κ) + Real.log (f ρ) := by
        rw [← Real.log_mul hKκ₁.ne' hfρ.ne']
        exact Real.log_le_log hfy hlt.le
      have hlog' := Real.log_le_sub_one_of_pos hKκ₁
      rw [show (1 - κ) * ρ - ρ = -(κ * ρ) by ring, abs_neg,
        abs_of_nonneg (by nlinarith : 0 ≤ κ * ρ), abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      linarith [hlen hκ, mul_nonneg (by linarith : (0 : ℝ) ≤ K) hκ]

/-- Bourgain's theorem on regular scales, on the interval `[1 / 2, 1]`. -/
private theorem exists_isRegularScale_Icc_half_one {f : ℝ → ℝ} {K : ℝ}
    (hf : MonotoneOn f (Icc (1 / 2) 1)) (hK : 8 ≤ K)
    (hfK : f 1 ≤ Real.exp (K / 50) * f (1 / 2)) :
    ∃ ρ ∈ Icc (1 / 2 : ℝ) 1, IsRegularScale f K ρ := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := by norm_num
  have hone : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := by norm_num
  have hexp : 1 < Real.exp (K / 50) := Real.one_lt_exp_iff.2 (by linarith)
  have h0 : 0 ≤ f (1 / 2) := by nlinarith [hf hhalf hone (by norm_num)]
  rcases h0.eq_or_lt with h0 | h0
  · -- If `f (1 / 2) = 0`, then `f` vanishes on `[1 / 2, 1]`, and `3 / 4` is a regular scale.
    have hzero {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) : f t = 0 :=
      le_antisymm ((hf ht hone ht.2).trans (hfK.trans_eq (by rw [← h0, mul_zero])))
        (h0.trans_le (hf hhalf ht ht.1))
    have h34 : f (3 / 4) = 0 := hzero (by norm_num)
    refine ⟨3 / 4, by norm_num, fun κ hκ hKκ ↦ ?_, fun κ hκ hKκ ↦ ?_⟩ <;>
    · have hκ8 : κ ≤ 1 / 8 := by nlinarith
      rw [h34, hzero ⟨by linarith, by linarith⟩, mul_zero]
  · by_contra! hreg
    have hpos (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1) : 0 < f t := h0.trans_le (hf hhalf ht ht.1)
    have hlogmono : MonotoneOn (fun t ↦ Real.log (f t)) (Icc (1 / 2) 1) := fun x hx y hy hxy ↦
      Real.log_le_log (hpos x hx) (hf hx hy hxy)
    -- Every scale in `[4 / 7, 8 / 9]` is steep for `log ∘ f`, by the slope `2 * K / 3`.
    have hvol := hlogmono.mul_volume_le_of_forall_exists_mul_abs_sub_le (M := 2 * K / 3)
      (s := Icc (4 / 7) (8 / 9)) (Icc_subset_Icc (by norm_num) (by norm_num)) fun ρ hρ ↦
        exists_mul_abs_sub_le_abs_log_sub hK hpos hρ
          (hreg ρ (Icc_subset_Icc (by norm_num) (by norm_num) hρ))
    have hgrowth : Real.log (f 1) ≤ K / 50 + Real.log (f (1 / 2)) := by
      rw [← Real.log_exp (K / 50), ← Real.log_mul (Real.exp_pos _).ne' h0.ne']
      exact Real.log_le_log (hpos 1 hone) hfK
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff'] at hvol
    rcases hvol with hvol | hvol <;> linarith

/-- **Bourgain's theorem on regular scales.** If `f` is monotone on `[c / 2, c]`, where `c ≥ 0`,
and grows there by a factor at most `exp (K / 50)`, where `K ≥ 8`, then some `ρ ∈ [c / 2, c]` is a
regular scale for `f` with constant `K`. -/
theorem _root_.MonotoneOn.exists_isRegularScale {f : ℝ → ℝ} {K c : ℝ}
    (hf : MonotoneOn f (Icc (c / 2) c)) (hc : 0 ≤ c) (hK : 8 ≤ K)
    (hfK : f c ≤ Real.exp (K / 50) * f (c / 2)) :
    ∃ ρ ∈ Icc (c / 2) c, IsRegularScale f K ρ := by
  have hmaps {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) : t * c ∈ Icc (c / 2) c :=
    ⟨by nlinarith [ht.1], mul_le_of_le_one_left hc ht.2⟩
  obtain ⟨ρ, hρ, hreg⟩ := exists_isRegularScale_Icc_half_one (f := fun t ↦ f (t * c)) (K := K)
    (fun x hx y hy hxy ↦ hf (hmaps hx) (hmaps hy) (by gcongr)) hK
    (by simpa [div_eq_inv_mul] using hfK)
  exact ⟨ρ * c, hmaps hρ, isRegularScale_comp_mul_right_iff.1 hreg⟩

end TauCeti
