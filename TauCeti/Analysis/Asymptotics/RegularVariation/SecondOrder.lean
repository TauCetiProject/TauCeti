/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Function.MeasurableLogarithm

/-!
# Second-order regular variation

A measurable, eventually positive function `F` is *second-order regularly varying* with first
index `α`, second index `ρ` and auxiliary `A` when
`(F (t * x) / F t - x ^ α) / A t → x ^ α * K_ρ(x)` as `t → ∞` for every `x > 0`.
The comparison function is `K_ρ(x) = (x ^ ρ - 1) / ρ` for `ρ ≠ 0` and `K_0(x) = log x`.
The auxiliary is measurable, tends to zero, and is eventually of one strict sign.

The first-order laws follow: `F` is regularly varying with index `α`, `|A|` is regularly varying
with index `ρ`, and `ρ ≤ 0`. Conversely, every pointwise limit of the normalized remainders that
is not identically zero is of this form after a nonzero rescaling of the auxiliary.

## Main definitions

* `TauCeti.secondOrderRate`: the comparison function `K_ρ`.
* `TauCeti.IsSignedNull`: a measurable auxiliary that tends to zero and is eventually of one
  strict sign.
* `TauCeti.IsSecondOrderRegularlyVarying`: the second-order expansion above.

## Main results

* `TauCeti.secondOrderRate_mul`: `K_ρ(x y) = K_ρ(x) + x ^ ρ * K_ρ(y)` for `x, y > 0`.
* `TauCeti.secondOrderRate_pos_of_one_lt`: `K_ρ(x) > 0` for `x > 1`.
* `TauCeti.IsSignedNull.index_nonpos`: a signed null auxiliary that is regularly varying in
  absolute value has nonpositive index.
* `TauCeti.IsSecondOrderRegularlyVarying.isRegularlyVarying` and
  `TauCeti.IsSecondOrderRegularlyVarying.isRegularlyVarying_abs`: the two first-order laws.
* `TauCeti.IsSecondOrderRegularlyVarying.secondIndex_nonpos`: the second index is nonpositive.
* `TauCeti.IsSecondOrderRegularlyVarying.indices`: the two first-order laws and the nonpositivity
  of the second index together.
* `TauCeti.exists_secondOrderRate_of_tendsto`: a nontrivial remainder limit is a multiple of
  `K_ρ` after rescaling the auxiliary.

## References

* L. de Haan and U. Stadtmüller, *Generalized regular variation of second order*, J. Austral.
  Math. Soc. 61 (1996), 381–395.
* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Cambridge University Press,
  1987, §3.12.
* U. Horst and W. Xu, *Second-Order Regular Variation and Second-Order Approximation of Hawkes
  Processes*, arXiv:2311.02655, Definition 2.2.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- The second-order comparison function `K_ρ(x) = (x ^ ρ - 1) / ρ` for `ρ ≠ 0`, and `log x`
for `ρ = 0`. -/
noncomputable def secondOrderRate (ρ x : ℝ) : ℝ :=
  if ρ = 0 then Real.log x else (x ^ ρ - 1) / ρ

/-- For second index zero, `K_0(x) = log x`. -/
@[simp]
theorem secondOrderRate_zero_left (x : ℝ) : secondOrderRate 0 x = Real.log x := by
  simp [secondOrderRate]

/-- For a nonzero second index `ρ`, `K_ρ(x) = (x ^ ρ - 1) / ρ`. -/
theorem secondOrderRate_of_ne {ρ : ℝ} (hρ : ρ ≠ 0) (x : ℝ) :
    secondOrderRate ρ x = (x ^ ρ - 1) / ρ := by
  simp [secondOrderRate, hρ]

/-- `K_ρ` is continuous on the positive half-line. -/
theorem continuousOn_secondOrderRate (ρ : ℝ) : ContinuousOn (secondOrderRate ρ) (Ioi 0) := by
  by_cases hρ : ρ = 0
  · subst hρ
    exact (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt hx).congr fun x _ ↦
      secondOrderRate_zero_left x
  · exact (((continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)).sub
      continuousOn_const).div_const _).congr fun x _ ↦ secondOrderRate_of_ne hρ x

/-- For `x > 0` and `y > 0`, `K_ρ(x y) = K_ρ(x) + x ^ ρ * K_ρ(y)`. -/
theorem secondOrderRate_mul {ρ x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    secondOrderRate ρ (x * y) = secondOrderRate ρ x + x ^ ρ * secondOrderRate ρ y := by
  by_cases hρ : ρ = 0
  · subst hρ
    simp [Real.log_mul hx.ne' hy.ne']
  · rw [secondOrderRate_of_ne hρ, secondOrderRate_of_ne hρ, secondOrderRate_of_ne hρ,
      Real.mul_rpow hx.le hy.le]
    field_simp
    ring

/-- The comparison function vanishes at `1`. -/
@[simp]
theorem secondOrderRate_one (ρ : ℝ) : secondOrderRate ρ 1 = 0 := by
  by_cases hρ : ρ = 0 <;> simp [secondOrderRate, hρ]

/-- `K_ρ(x)` is positive for every `x > 1`. -/
theorem secondOrderRate_pos_of_one_lt {ρ x : ℝ} (hx : 1 < x) : 0 < secondOrderRate ρ x := by
  by_cases hρ : ρ = 0
  · subst hρ
    rw [secondOrderRate_zero_left]
    exact Real.log_pos hx
  · rw [secondOrderRate_of_ne hρ]
    rcases lt_or_gt_of_ne hρ with hneg | hpos
    · exact div_pos_of_neg_of_neg (sub_neg.2 (Real.rpow_lt_one_of_one_lt_of_neg hx hneg)) hneg
    · exact div_pos (sub_pos.2 (Real.one_lt_rpow hx hpos)) hpos

/-- `K_ρ(2)` is positive. -/
theorem secondOrderRate_two_pos (ρ : ℝ) : 0 < secondOrderRate ρ 2 :=
  secondOrderRate_pos_of_one_lt one_lt_two

/-- A *signed null auxiliary* is measurable, tends to zero at infinity, and is eventually of one
strict sign. -/
structure IsSignedNull (A : ℝ → ℝ) : Prop where
  /-- The auxiliary is Borel measurable. -/
  measurable : Measurable A
  /-- The auxiliary tends to zero. -/
  tendsto : Tendsto A atTop (𝓝 0)
  /-- The auxiliary is eventually strictly positive, or eventually strictly negative. -/
  eventually_signed : (∀ᶠ t in atTop, 0 < A t) ∨ ∀ᶠ t in atTop, A t < 0

/-- A signed null auxiliary is eventually nonzero. -/
theorem IsSignedNull.eventually_ne_zero {A : ℝ → ℝ} (h : IsSignedNull A) :
    ∀ᶠ t in atTop, A t ≠ 0 :=
  h.eventually_signed.elim (fun hp ↦ hp.mono fun _ ht ↦ ht.ne')
    (fun hn ↦ hn.mono fun _ ht ↦ ht.ne)

/-- The absolute value of a signed null auxiliary is eventually positive. -/
theorem IsSignedNull.eventually_pos_abs {A : ℝ → ℝ} (h : IsSignedNull A) :
    ∀ᶠ t in atTop, 0 < |A t| :=
  h.eventually_ne_zero.mono fun _ ht ↦ abs_pos.2 ht

/-- If `A` is a signed null auxiliary and `x > 0`, then eventually `A t` and `A (t * x)` have
the same strict sign, so their ratio is nonnegative. -/
theorem IsSignedNull.eventually_div_nonneg {A : ℝ → ℝ} (h : IsSignedNull A) {x : ℝ}
    (hx : 0 < x) : ∀ᶠ t in atTop, 0 ≤ A (t * x) / A t := by
  rcases h.eventually_signed with hp | hn
  · filter_upwards [hp, (tendsto_id.atTop_mul_const hx).eventually hp] with t h1 h2
    exact div_nonneg h2.le h1.le
  · filter_upwards [hn, (tendsto_id.atTop_mul_const hx).eventually hn] with t h1 h2
    exact div_nonneg_of_nonpos h2.le h1.le

/-- If `c ≠ 0` and `A` is a signed null auxiliary, then `t ↦ c * A t` is signed null. -/
theorem IsSignedNull.const_mul {A : ℝ → ℝ} {c : ℝ} (h : IsSignedNull A) (hc : c ≠ 0) :
    IsSignedNull fun t ↦ c * A t where
  measurable := h.measurable.const_mul _
  tendsto := by
    simpa only [mul_zero] using h.tendsto.const_mul c
  eventually_signed := by
    rcases h.eventually_signed with hp | hn
    · rcases lt_or_gt_of_ne hc with hcneg | hcpos
      · exact Or.inr (hp.mono fun t ht ↦ mul_neg_of_neg_of_pos hcneg ht)
      · exact Or.inl (hp.mono fun t ht ↦ mul_pos hcpos ht)
    · rcases lt_or_gt_of_ne hc with hcneg | hcpos
      · exact Or.inl (hn.mono fun t ht ↦ mul_pos_of_neg_of_neg hcneg ht)
      · exact Or.inr (hn.mono fun t ht ↦ mul_neg_of_pos_of_neg hcpos ht)

/-- `F` is *second-order regularly varying* with indices `α`, `ρ` and auxiliary `A` when `F` is
measurable and eventually positive, `A` is a signed null auxiliary, and the normalized remainders
converge to `x ^ α * K_ρ(x)` for every positive multiplier. -/
structure IsSecondOrderRegularlyVarying (α ρ : ℝ) (F A : ℝ → ℝ) : Prop where
  /-- The function is Borel measurable. -/
  measurable : Measurable F
  /-- The function is eventually positive. -/
  eventually_pos : ∀ᶠ t in atTop, 0 < F t
  /-- The auxiliary is a signed null function. -/
  signedNull : IsSignedNull A
  /-- The normalized remainders converge to `x ^ α * K_ρ(x)`. -/
  tendsto_remainder : ∀ x > 0,
    Tendsto (fun t ↦ (F (t * x) / F t - x ^ α) / A t) atTop
      (𝓝 (x ^ α * secondOrderRate ρ x))

/-- If `A` is a signed null auxiliary and `|A|` is regularly varying of index `ρ`,
then `ρ ≤ 0`. -/
theorem IsSignedNull.index_nonpos {ρ : ℝ} {A : ℝ → ℝ} (hA : IsSignedNull A)
    (hRV : IsRegularlyVarying ρ fun t ↦ |A t|) : ρ ≤ 0 := by
  by_contra! hρ
  have h2 : 1 < (2 : ℝ) ^ ρ := Real.one_lt_rpow one_lt_two hρ
  set r := (1 + (2 : ℝ) ^ ρ) / 2
  have hr : 1 < r := by dsimp [r]; linarith
  have hratio : ∀ᶠ t in atTop, r * |A t| ≤ |A (t * 2)| := by
    filter_upwards [hRV.eventually_pos,
      (hRV.tendsto_div 2 two_pos).eventually
        (lt_mem_nhds (by dsimp [r]; linarith : r < (2 : ℝ) ^ ρ))] with t ht hlt
    exact (le_div_iff₀ ht).1 hlt.le
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hratio.and hRV.eventually_pos)
  have hT1 : 0 < max T 1 := lt_max_of_lt_right one_pos
  set t := max T 1
  have htT : T ≤ t := le_max_left _ _
  have hAt : 0 < |A t| := (hT t htT).2
  have hiter : ∀ k : ℕ, r ^ k * |A t| ≤ |A (t * 2 ^ k)| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have htk : T ≤ t * 2 ^ k :=
        htT.trans (le_mul_of_one_le_right hT1.le (one_le_pow₀ one_le_two))
      have hstep := (hT _ htk).1
      have hpow : t * 2 ^ (k + 1) = t * 2 ^ k * 2 := by rw [pow_succ, mul_assoc]
      calc r ^ (k + 1) * |A t| = r * (r ^ k * |A t|) := by ring
        _ ≤ r * |A (t * 2 ^ k)| := mul_le_mul_of_nonneg_left ih (le_of_lt (one_pos.trans hr))
        _ ≤ |A (t * 2 ^ k * 2)| := hstep
        _ = |A (t * 2 ^ (k + 1))| := by rw [hpow]
  have htend : Tendsto (fun k : ℕ ↦ |A (t * 2 ^ k)|) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k : ℕ ↦ t * (2 : ℝ) ^ k) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hT1
    simpa [Function.comp_def] using (hA.tendsto.abs).comp hmul
  have hgrow : Tendsto (fun k : ℕ ↦ r ^ k * |A t|) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).atTop_mul_const hAt
  obtain ⟨k, hk1, hk2⟩ :=
    ((hgrow.eventually_gt_atTop 1).and
      (htend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)))).exists
  exact (not_le_of_gt hk2) (hk1.le.trans (hiter k))

/-- The slowly varying factor `F(t) t^{-α}`. -/
private noncomputable def slowPart (α : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  F t * t ^ (-α)

/-- The normalized second-order remainder of the slowly varying factor. -/
private noncomputable def remainder (α : ℝ) (F A : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (slowPart α F (t * x) / slowPart α F t - 1) / A t

private theorem slowPart_div_eq {α : ℝ} {F : ℝ → ℝ} {t x : ℝ} (ht : 0 < t) (hx : 0 < x)
    (hFt : F t ≠ 0) :
    slowPart α F (t * x) / slowPart α F t = F (t * x) / F t / x ^ α := by
  simp only [slowPart]
  calc F (t * x) * (t * x) ^ (-α) / (F t * t ^ (-α))
      = F (t * x) / F t * ((t * x) ^ (-α) / t ^ (-α)) := by field_simp
    _ = F (t * x) / F t * (t ^ (-α) * x ^ (-α) / t ^ (-α)) := by
          rw [Real.mul_rpow ht.le hx.le]
    _ = F (t * x) / F t * x ^ (-α) := by
          rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ht (-α)).ne']
    _ = F (t * x) / F t / x ^ α := by
          rw [Real.rpow_neg hx.le, ← div_eq_mul_inv]

private theorem remainder_eq {α : ℝ} {F A : ℝ → ℝ} {t x : ℝ} (ht : 0 < t) (hx : 0 < x)
    (hFt : F t ≠ 0) :
    remainder α F A t x = (F (t * x) / F t - x ^ α) / A t / x ^ α := by
  simp only [remainder]
  rw [slowPart_div_eq ht hx hFt]
  field_simp

/-- The remainder identity
`S_t(x y) = S_t(x) + (L(t x) A(t x) / (L(t) A(t))) S_{t x}(y)`. -/
private theorem remainder_mul {α : ℝ} {F A : ℝ → ℝ} {t x y : ℝ}
    (hL : slowPart α F t ≠ 0) (hLx : slowPart α F (t * x) ≠ 0) (hA : A t ≠ 0)
    (hAx : A (t * x) ≠ 0) :
    remainder α F A t (x * y) =
      remainder α F A t x +
        (slowPart α F (t * x) / slowPart α F t) * (A (t * x) / A t) *
          remainder α F A (t * x) y := by
  have htxy : t * (x * y) = t * x * y := by ring
  simp only [remainder, htxy]
  field_simp
  ring

/-- If the normalized remainders converge, the original ratios tend to `x ^ α`. -/
private theorem tendsto_ratio_of_tendsto {α : ℝ} {F A : ℝ → ℝ} {x : ℝ}
    (hA : IsSignedNull A) {ℓ : ℝ}
    (hlim : Tendsto (fun t ↦ (F (t * x) / F t - x ^ α) / A t) atTop (𝓝 ℓ)) :
    Tendsto (fun t ↦ F (t * x) / F t) atTop (𝓝 (x ^ α)) := by
  have hrem := hlim.mul hA.tendsto
  rw [mul_zero] at hrem
  have := hrem.add_const (x ^ α)
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [hA.eventually_ne_zero] with t hAt
  field_simp
  ring

private theorem eventually_pos_slowPart {α : ℝ} {F : ℝ → ℝ}
    (hpos : ∀ᶠ t in atTop, 0 < F t) : ∀ᶠ t in atTop, 0 < slowPart α F t := by
  filter_upwards [hpos, eventually_gt_atTop 0] with t hFt ht
  rw [slowPart]
  exact mul_pos hFt (Real.rpow_pos_of_pos ht _)

private theorem tendsto_slowPart_div_of_ratio {α : ℝ} {F : ℝ → ℝ} {x : ℝ}
    (hpos : ∀ᶠ t in atTop, 0 < F t) (hx : 0 < x)
    (hratio : Tendsto (fun t ↦ F (t * x) / F t) atTop (𝓝 (x ^ α))) :
    Tendsto (fun t ↦ slowPart α F (t * x) / slowPart α F t) atTop (𝓝 1) := by
  have := hratio.div_const (x ^ α)
  rw [div_self (Real.rpow_pos_of_pos hx α).ne'] at this
  refine this.congr' ?_
  filter_upwards [hpos, eventually_gt_atTop 0] with t hFt ht
  exact (slowPart_div_eq ht hx hFt.ne').symm

private theorem tendsto_remainder_of_tendsto {α : ℝ} {F A : ℝ → ℝ} {x : ℝ}
    (hpos : ∀ᶠ t in atTop, 0 < F t) (hx : 0 < x) {ℓ : ℝ}
    (hlim : Tendsto (fun t ↦ (F (t * x) / F t - x ^ α) / A t) atTop (𝓝 ℓ)) :
    Tendsto (fun t ↦ remainder α F A t x) atTop (𝓝 (ℓ / x ^ α)) := by
  refine (hlim.div_const (x ^ α)).congr' ?_
  filter_upwards [hpos, eventually_gt_atTop 0] with t hFt ht
  exact (remainder_eq ht hx hFt.ne').symm

/-- Auxiliary ratios recovered from the remainder identity at a multiplier where the limiting
remainder is nonzero. -/
private theorem tendsto_aux_div_of_remainder {α : ℝ} {F A : ℝ → ℝ} {x y ℓx ℓxy ℓy : ℝ}
    (hx : 0 < x) (hLpos : ∀ᶠ t in atTop, 0 < slowPart α F t)
    (hA0 : ∀ᶠ t in atTop, A t ≠ 0)
    (hSx : Tendsto (fun t ↦ remainder α F A t x) atTop (𝓝 ℓx))
    (hSxy : Tendsto (fun t ↦ remainder α F A t (x * y)) atTop (𝓝 ℓxy))
    (hL : Tendsto (fun t ↦ slowPart α F (t * x) / slowPart α F t) atTop (𝓝 1))
    (hSy : Tendsto (fun t ↦ remainder α F A (t * x) y) atTop (𝓝 ℓy)) (hℓy : ℓy ≠ 0) :
    Tendsto (fun t ↦ A (t * x) / A t) atTop (𝓝 ((ℓxy - ℓx) / ℓy)) := by
  have hnum : Tendsto (fun t ↦ remainder α F A t (x * y) - remainder α F A t x) atTop
      (𝓝 (ℓxy - ℓx)) :=
    hSxy.sub hSx
  have hden : Tendsto (fun t ↦
      slowPart α F (t * x) / slowPart α F t * remainder α F A (t * x) y) atTop (𝓝 ℓy) := by
    simpa using hL.mul hSy
  have hquot := hnum.div hden hℓy
  refine hquot.congr' ?_
  filter_upwards [hLpos, (tendsto_id.atTop_mul_const hx).eventually hLpos, hA0,
    (tendsto_id.atTop_mul_const hx).eventually hA0,
    hSy.eventually (isOpen_ne.mem_nhds hℓy)] with t hLt hLtx hAt hAtx hSne
  have hid := remainder_mul (α := α) (F := F) (A := A) hLt.ne' hLtx.ne' hAt hAtx (y := y)
  have hden0 : slowPart α F (t * x) / slowPart α F t * remainder α F A (t * x) y ≠ 0 :=
    mul_ne_zero (div_ne_zero hLtx.ne' hLt.ne') hSne
  apply (div_eq_iff hden0).2
  linarith [hid]

/-- The signed auxiliary ratios tend to `x ^ ρ` once their absolute values do. -/
private theorem tendsto_aux_div_of_abs {ρ : ℝ} {A : ℝ → ℝ} (hA : IsSignedNull A)
    (hRV : IsRegularlyVarying ρ fun t ↦ |A t|) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t ↦ A (t * x) / A t) atTop (𝓝 (x ^ ρ)) := by
  have habsρ : Tendsto (fun t ↦ |A (t * x) / A t|) atTop (𝓝 (x ^ ρ)) := by
    refine (hRV.tendsto_div x hx).congr' ?_
    filter_upwards [hA.eventually_ne_zero] with t _
    rw [abs_div]
  exact habsρ.congr' ((hA.eventually_div_nonneg hx).mono fun t ht ↦ abs_of_nonneg ht)

namespace IsSecondOrderRegularlyVarying

variable {α ρ : ℝ} {F A : ℝ → ℝ}

/-- If `F` is second-order regularly varying with first index `α` and `x > 0`, then
`F (t * x) / F t` tends to `x ^ α`. -/
theorem tendsto_div (h : IsSecondOrderRegularlyVarying α ρ F A) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t ↦ F (t * x) / F t) atTop (𝓝 (x ^ α)) :=
  tendsto_ratio_of_tendsto h.signedNull (h.tendsto_remainder x hx)

/-- A second-order regularly varying function is regularly varying with its first index. -/
theorem isRegularlyVarying (h : IsSecondOrderRegularlyVarying α ρ F A) :
    IsRegularlyVarying α F :=
  ⟨h.eventually_pos, fun _ hx ↦ h.tendsto_div hx⟩

private theorem tendsto_slowRemainder (h : IsSecondOrderRegularlyVarying α ρ F A) {x : ℝ}
    (hx : 0 < x) :
    Tendsto (fun t ↦ remainder α F A t x) atTop (𝓝 (secondOrderRate ρ x)) := by
  have := tendsto_remainder_of_tendsto h.eventually_pos hx (h.tendsto_remainder x hx)
  rwa [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hx α).ne'] at this

/-- If `F` is second-order regularly varying with second index `ρ` and auxiliary `A`, and
`x > 0`, then `A (t * x) / A t` tends to `x ^ ρ`. -/
theorem tendsto_aux_div (h : IsSecondOrderRegularlyVarying α ρ F A) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t ↦ A (t * x) / A t) atTop (𝓝 (x ^ ρ)) := by
  have hLpos := eventually_pos_slowPart (α := α) h.eventually_pos
  have hL := tendsto_slowPart_div_of_ratio h.eventually_pos hx (h.tendsto_div hx)
  have hquot := tendsto_aux_div_of_remainder (y := 2) hx hLpos h.signedNull.eventually_ne_zero
    (h.tendsto_slowRemainder hx) (h.tendsto_slowRemainder (mul_pos hx two_pos)) hL
    ((h.tendsto_slowRemainder two_pos).comp (tendsto_id.atTop_mul_const hx))
    (secondOrderRate_two_pos ρ).ne'
  rwa [secondOrderRate_mul hx two_pos, add_sub_cancel_left,
    mul_div_cancel_right₀ _ (secondOrderRate_two_pos ρ).ne'] at hquot

/-- If `F` is second-order regularly varying with second index `ρ` and auxiliary `A`, then
`|A|` is regularly varying with index `ρ`. -/
theorem isRegularlyVarying_abs (h : IsSecondOrderRegularlyVarying α ρ F A) :
    IsRegularlyVarying ρ fun t ↦ |A t| := by
  refine ⟨h.signedNull.eventually_pos_abs, fun x hx ↦ ?_⟩
  have habs := (h.tendsto_aux_div hx).abs
  have hpow : |x ^ ρ| = x ^ ρ := abs_of_nonneg (Real.rpow_nonneg hx.le _)
  rw [hpow] at habs
  refine habs.congr' ?_
  filter_upwards [h.signedNull.eventually_ne_zero] with t _
  rw [abs_div]

/-- The second index of a second-order regularly varying function is nonpositive. -/
theorem secondIndex_nonpos (h : IsSecondOrderRegularlyVarying α ρ F A) : ρ ≤ 0 :=
  h.signedNull.index_nonpos h.isRegularlyVarying_abs

end IsSecondOrderRegularlyVarying

/-- If `F` is second-order regularly varying with indices `α`, `ρ` and auxiliary `A`, then `F`
is regularly varying with index `α`, `|A|` is regularly varying with index `ρ`, and `ρ ≤ 0`. -/
theorem IsSecondOrderRegularlyVarying.indices {α ρ : ℝ} {F A : ℝ → ℝ}
    (h : IsSecondOrderRegularlyVarying α ρ F A) :
    IsRegularlyVarying α F ∧ IsRegularlyVarying ρ (fun t ↦ |A t|) ∧ ρ ≤ 0 :=
  ⟨h.isRegularlyVarying, h.isRegularlyVarying_abs, h.secondIndex_nonpos⟩

/-- A pointwise remainder limit is measurable on the positive half-line. -/
private theorem measurable_domRestrict_remainder_limit {α : ℝ} {F A q : ℝ → ℝ}
    (hF : Measurable F)
    (hSq : ∀ x > 0, Tendsto (fun t ↦ remainder α F A t x) atTop (𝓝 (q x))) :
    Measurable ((Ioi (0 : ℝ)).domRestrict q) := by
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (x : Ioi (0 : ℝ)) ↦ remainder α F A n x) (fun n ↦ ?_)
    (tendsto_pi_nhds.2 fun x ↦ (hSq x x.property).comp tendsto_natCast_atTop_atTop)
  have hmul : Measurable fun x : Ioi (0 : ℝ) ↦ (n : ℝ) * (x : ℝ) :=
    measurable_const.mul measurable_subtypeVal
  have hFn : Measurable fun x : Ioi (0 : ℝ) ↦ F ((n : ℝ) * x) := hF.comp hmul
  have hrpow : Measurable fun x : Ioi (0 : ℝ) ↦ ((n : ℝ) * x) ^ (-α) := hmul.pow_const _
  -- By definition, the remainder is this arithmetic combination of `F`, a power and `A n`.
  exact (((hFn.mul hrpow).div_const _).sub_const _).div_const _

/-- A remainder limit that is already a multiple of `K_ρ` yields the second-order law after
rescaling the auxiliary. -/
private theorem isSecondOrderRegularlyVarying_const_mul {α ρ c : ℝ} {F A h : ℝ → ℝ}
    (hF : Measurable F) (hpos : ∀ᶠ t in atTop, 0 < F t) (hA : IsSignedNull A) (hc : c ≠ 0)
    (hlim : ∀ x > 0, Tendsto (fun t ↦ (F (t * x) / F t - x ^ α) / A t) atTop (𝓝 (h x)))
    (hh : ∀ x > 0, h x = c * x ^ α * secondOrderRate ρ x) :
    IsSecondOrderRegularlyVarying α ρ F fun t ↦ c * A t := by
  refine ⟨hF, hpos, hA.const_mul hc, fun x hx ↦ ?_⟩
  have hval : h x / c = x ^ α * secondOrderRate ρ x := by
    rw [hh x hx]
    field_simp [hc]
  rw [← hval]
  refine ((hlim x hx).div_const c).congr' ?_
  filter_upwards [hA.eventually_ne_zero] with t hAt
  field_simp [hc, hAt]

/-- The normalized remainder at multiplier `1` tends to zero. -/
private theorem tendsto_remainder_one {α : ℝ} {F A : ℝ → ℝ}
    (hpos : ∀ᶠ t in atTop, 0 < F t) :
    Tendsto (fun t ↦ remainder α F A t 1) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_pos_slowPart (α := α) hpos] with t hLt
  simp [remainder, mul_one, div_self hLt.ne']

/-- The increment equation of a remainder limit, once the auxiliary ratios are known. -/
private theorem remainder_limit_mul {α ρ : ℝ} {F A q : ℝ → ℝ}
    (hpos : ∀ᶠ t in atTop, 0 < F t) (hA : IsSignedNull A)
    (hSq : ∀ x > 0, Tendsto (fun t ↦ remainder α F A t x) atTop (𝓝 (q x)))
    (hLratio : ∀ x > 0,
      Tendsto (fun t ↦ slowPart α F (t * x) / slowPart α F t) atTop (𝓝 1))
    (hauxρ : ∀ x > 0, Tendsto (fun t ↦ A (t * x) / A t) atTop (𝓝 (x ^ ρ)))
    {x z : ℝ} (hx : 0 < x) (hz : 0 < z) : q (x * z) = q x + x ^ ρ * q z := by
  have hLpos := eventually_pos_slowPart (α := α) hpos
  have hsum : Tendsto (fun t ↦ remainder α F A t (x * z)) atTop (𝓝 (q x + x ^ ρ * q z)) := by
    have hprod := ((hLratio x hx).mul (hauxρ x hx)).mul
      ((hSq z hz).comp (tendsto_id.atTop_mul_const hx))
    have hsum0 := (hSq x hx).add hprod
    simp only [one_mul] at hsum0
    refine hsum0.congr' ?_
    filter_upwards [hLpos, (tendsto_id.atTop_mul_const hx).eventually hLpos, hA.eventually_ne_zero,
      (tendsto_id.atTop_mul_const hx).eventually hA.eventually_ne_zero] with t hLt hLtx hAt hAtx
    exact (remainder_mul hLt.ne' hLtx.ne' hAt hAtx).symm
  exact tendsto_nhds_unique (hSq (x * z) (mul_pos hx hz)) hsum

/-- From a nontrivial remainder limit, recover a nonpositive index for `|A|` and the increment
equation of the normalized limit. -/
private theorem exists_remainder_increment {α : ℝ} {F A h : ℝ → ℝ}
    (hpos : ∀ᶠ t in atTop, 0 < F t) (hA : IsSignedNull A) {y : ℝ} (hy : 0 < y) (hhy : h y ≠ 0)
    (hlim : ∀ x > 0, Tendsto (fun t ↦ (F (t * x) / F t - x ^ α) / A t) atTop (𝓝 (h x))) :
    ∃ ρ : ℝ, ρ ≤ 0 ∧
      (∀ x > 0, Tendsto (fun t ↦ remainder α F A t x) atTop (𝓝 (h x / x ^ α))) ∧
      h y / y ^ α ≠ 0 ∧ h 1 / (1 : ℝ) ^ α = 0 ∧
      (∀ x > 0, ∀ z > 0, h (x * z) / (x * z) ^ α =
        h x / x ^ α + x ^ ρ * (h z / z ^ α)) ∧
      Tendsto (fun t ↦ A (t * 2) / A t) atTop
        (𝓝 ((h (2 * y) / (2 * y) ^ α - h 2 / (2 : ℝ) ^ α) / (h y / y ^ α))) ∧
      Tendsto (fun t ↦ A (t * 2) / A t) atTop (𝓝 ((2 : ℝ) ^ ρ)) := by
  have hratio {x : ℝ} (hx : 0 < x) : Tendsto (fun t ↦ F (t * x) / F t) atTop (𝓝 (x ^ α)) :=
    tendsto_ratio_of_tendsto hA (hlim x hx)
  have hLpos : ∀ᶠ t in atTop, 0 < slowPart α F t := eventually_pos_slowPart hpos
  have hLratio {x : ℝ} (hx : 0 < x) :
      Tendsto (fun t ↦ slowPart α F (t * x) / slowPart α F t) atTop (𝓝 1) :=
    tendsto_slowPart_div_of_ratio hpos hx (hratio hx)
  let q : ℝ → ℝ := fun x ↦ h x / x ^ α
  have hSq {x : ℝ} (hx : 0 < x) :
      Tendsto (fun t ↦ remainder α F A t x) atTop (𝓝 (q x)) :=
    tendsto_remainder_of_tendsto hpos hx (hlim x hx)
  have hqy : q y ≠ 0 := div_ne_zero hhy (Real.rpow_pos_of_pos hy α).ne'
  have haux {x : ℝ} (hx : 0 < x) :
      Tendsto (fun t ↦ A (t * x) / A t) atTop (𝓝 ((q (x * y) - q x) / q y)) :=
    tendsto_aux_div_of_remainder hx hLpos hA.eventually_ne_zero (hSq hx)
      (hSq (mul_pos hx hy)) (hLratio hx)
      ((hSq hy).comp (tendsto_id.atTop_mul_const hx)) hqy
  have habs {x : ℝ} (hx : 0 < x) :
      Tendsto (fun t ↦ |A (t * x)| / |A t|) atTop (𝓝 |(q (x * y) - q x) / q y|) :=
    (haux hx).abs.congr' (hA.eventually_ne_zero.mono fun _ _ ↦ abs_div _ _)
  obtain ⟨ρ, hρ⟩ := exists_rpow_of_tendsto_div (U := fun t ↦ |A t|)
    (h := fun x ↦ |(q (x * y) - q x) / q y|)
    (continuous_abs.measurable.comp hA.measurable) hA.eventually_pos_abs fun x hx ↦ habs hx
  have hRV : IsRegularlyVarying ρ fun t ↦ |A t| :=
    ⟨hA.eventually_pos_abs, fun x hx ↦ by simpa [hρ x hx] using habs hx⟩
  have hauxρ {x : ℝ} (hx : 0 < x) :
      Tendsto (fun t ↦ A (t * x) / A t) atTop (𝓝 (x ^ ρ)) :=
    tendsto_aux_div_of_abs hA hRV hx
  have hq1 : q 1 = 0 :=
    tendsto_nhds_unique (hSq one_pos) (tendsto_remainder_one hpos)
  exact ⟨ρ, hA.index_nonpos hRV, fun x hx ↦ hSq hx, hqy, hq1,
    fun x hx z hz ↦ remainder_limit_mul hpos hA (fun x hx ↦ hSq hx) (fun x hx ↦ hLratio hx)
      (fun x hx ↦ hauxρ hx) hx hz,
    haux two_pos, hauxρ two_pos⟩

/-- Let `F` be measurable and eventually positive, and let `A` be a signed null auxiliary.
Suppose `(F (t * x) / F t - x ^ α) / A t` tends to `h x` for every `x > 0`, and `h y ≠ 0` for
some `y > 0`. Then there are `ρ ≤ 0` and `c ≠ 0` such that `h x = c * x ^ α * K_ρ(x)` for every
`x > 0`, and `F` is second-order regularly varying with indices `α`, `ρ` and auxiliary `c * A`. -/
theorem exists_secondOrderRate_of_tendsto {α : ℝ} {F A h : ℝ → ℝ} (hF : Measurable F)
    (hpos : ∀ᶠ t in atTop, 0 < F t) (hA : IsSignedNull A) (hne : ∃ y > 0, h y ≠ 0)
    (hlim : ∀ x > 0, Tendsto (fun t ↦ (F (t * x) / F t - x ^ α) / A t) atTop (𝓝 (h x))) :
    ∃ ρ c : ℝ, ρ ≤ 0 ∧ c ≠ 0 ∧
      (∀ x > 0, h x = c * x ^ α * secondOrderRate ρ x) ∧
      IsSecondOrderRegularlyVarying α ρ F fun t ↦ c * A t := by
  obtain ⟨y, hy, hhy⟩ := hne
  obtain ⟨ρ, hρ0, hSq, hqy, hq1, hqmul, haux2, hauxρ2⟩ :=
    exists_remainder_increment hpos hA hy hhy hlim
  let q : ℝ → ℝ := fun x ↦ h x / x ^ α
  obtain ⟨c, hc⟩ | ⟨r, a, ha⟩ :=
    exists_eq_mul_log_or_rpow_of_map_mul_Ioi (ψ := q) (A := fun k ↦ k ^ ρ)
      (measurable_domRestrict_remainder_limit hF hSq) hq1
      fun k hk t ht ↦ by
        simp only [q]
        rw [hqmul k hk t ht, add_comm]
  · have hc0 : c ≠ 0 := by
      intro hc0
      apply hqy
      have hq : q y = 0 := by rw [hc y hy, hc0, zero_mul]
      simpa only [q] using hq
    have hh : ∀ x > 0, h x = c * x ^ α * secondOrderRate 0 x := fun x hx ↦ by
      have hxα : h x = q x * x ^ α := by simp only [q]; field_simp
      rw [hxα, hc x hx, secondOrderRate_zero_left]
      ring
    exact ⟨0, c, le_rfl, hc0, hh,
      isSecondOrderRegularlyVarying_const_mul hF hpos hA hc0 hlim hh⟩
  · have ha0 : a ≠ 0 := fun ha0 ↦ hqy (by simp [q, ha y hy, ha0])
    have hr0 : r ≠ 0 := fun hr0 ↦ hqy (by simp [q, ha y hy, hr0])
    have hr : r = ρ := by
      have hratio2 : (q (2 * y) - q 2) / q y = (2 : ℝ) ^ ρ :=
        tendsto_nhds_unique haux2 hauxρ2
      have hyr : y ^ r - 1 ≠ 0 := fun h0 ↦ hqy (by simp [q, ha y hy, h0])
      have : (2 : ℝ) ^ ρ = (2 : ℝ) ^ r := by
        rw [← hratio2, ha _ (mul_pos two_pos hy), ha 2 two_pos, ha y hy,
          Real.mul_rpow two_pos.le hy.le]
        field_simp [ha0, hyr]
        ring
      exact ((Real.rpow_right_inj two_pos (by norm_num)).1 this).symm
    set c := a * r
    have hc0 : c ≠ 0 := mul_ne_zero ha0 hr0
    have hρne : ρ ≠ 0 := hr ▸ hr0
    have hh : ∀ x > 0, h x = c * x ^ α * secondOrderRate ρ x := fun x hx ↦ by
      have hxα : h x = q x * x ^ α := by simp only [q]; field_simp
      rw [hxα, ha x hx, hr, secondOrderRate_of_ne hρne]
      field_simp [hρne]
      simp [c, hr]
      ring
    exact ⟨ρ, c, hρ0, hc0, hh, isSecondOrderRegularlyVarying_const_mul hF hpos hA hc0 hlim hh⟩

end TauCeti
