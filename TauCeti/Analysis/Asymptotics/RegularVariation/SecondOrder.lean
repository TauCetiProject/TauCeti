/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
public import TauCeti.Analysis.SpecialFunctions.Integrals.RpowPrimitive
import TauCeti.MeasureTheory.Function.MeasurableLogarithm

/-!
# Second-order regular variation

A measurable, eventually positive function `F` is *second-order regularly varying* with first index
`α`, second index `ρ` and auxiliary `A` when `(F (t * x) / F t - x ^ α) / A t → x ^ α * K_ρ(x)` as
`t → ∞` for every `x > 0`. The comparison function is `K_ρ(x) = (x ^ ρ - 1) / ρ` for `ρ ≠ 0` and
`K_0(x) = log x`. The auxiliary is measurable, tends to zero, and is eventually of one strict sign.

The first-order laws follow: `F` is regularly varying with index `α`, `|A|` is regularly varying
with index `ρ`, and `ρ ≤ 0`. Conversely, every pointwise limit of the quotients
`(F (t * x) / F t - x ^ α) / A t` that is not identically zero is of this form after a nonzero
rescaling of the auxiliary.

## Main definitions

* `TauCeti.secondOrderRate`: the comparison function `K_ρ`, defined as
  `TauCeti.resonantPowerPrimitive (ρ - 1)` (`secondOrderRate_def`).
* `TauCeti.IsSignedNull`: a measurable auxiliary that tends to zero and is eventually of one strict
  sign.
* `TauCeti.IsSecondOrderRegularlyVarying`: the second-order expansion above.
* `TauCeti.slowlyVaryingFactor` and `TauCeti.secondOrderRemainder`: the slowly varying factor
  `F(t) t^{-α}` and its normalized remainder.

## Main results

* `secondOrderRate_mul`, `continuousOn_secondOrderRate`, `secondOrderRate_pos_of_one_lt` and
  `secondOrderRate_two_pos`: the multiplicative law, continuity and positivity of `K_ρ`.
* `IsSignedNull.index_nonpos`: nonpositivity of the index of a signed null auxiliary.
* `IsRegularlyVarying.slowlyVaryingFactor`, `slowlyVaryingFactor_div`,
  `measurable_slowlyVaryingFactor` and `measurable_secondOrderRemainder`: the slowly varying
  factor and its normalized remainder.
* `secondOrderRemainder_mul`, `tendsto_div_of_tendsto_secondOrderRemainder` and
  `eq_add_mul_of_tendsto_secondOrderRemainder`: the multiplicative identity for normalized
  remainders and its limiting forms.
* `IsSecondOrderRegularlyVarying.isRegularlyVarying`,
  `IsSecondOrderRegularlyVarying.isRegularlyVarying_abs`,
  `IsSecondOrderRegularlyVarying.secondIndex_nonpos` and `IsSecondOrderRegularlyVarying.indices`:
  the first-order laws and nonpositivity of the second index.
* `IsSecondOrderRegularlyVarying.tendsto_secondOrderRemainder`: the normalized remainders of a
  second-order regularly varying function tend to `K_ρ`.
* `exists_secondOrderRate_of_tendsto`: classification of the nontrivial pointwise limits of the
  quotients `(F (t * x) / F t - x ^ α) / A t`.

## References

* L. de Haan and U. Stadtmüller, *Generalized regular variation of second order*, J. Austral. Math.
  Soc. 61 (1996), 381–395.
* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Cambridge University Press,
  1987, §3.12.
* U. Horst and W. Xu, *Second-Order Regular Variation and Second-Order Approximation of Hawkes
  Processes*, arXiv:2311.02655, Definition 2.2.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- For second index `ρ` and multiplier `x`, this is `(x ^ ρ - 1) / ρ` if `ρ ≠ 0`,
and `Real.log x` if `ρ = 0`. It is the normalized primitive `resonantPowerPrimitive (ρ - 1)`. -/
noncomputable def secondOrderRate (ρ x : ℝ) : ℝ :=
  resonantPowerPrimitive (ρ - 1) x

/-- The comparison function `K_ρ` is the normalized primitive `resonantPowerPrimitive (ρ - 1)`. -/
theorem secondOrderRate_def (ρ x : ℝ) :
    secondOrderRate ρ x = resonantPowerPrimitive (ρ - 1) x := (rfl)

/-- For second index zero, `K_0(x) = log x`. -/
@[simp] theorem secondOrderRate_zero_left (x : ℝ) : secondOrderRate 0 x = Real.log x := by
  simp [secondOrderRate]

/-- For a nonzero second index `ρ`, `K_ρ(x) = (x ^ ρ - 1) / ρ`. -/
theorem secondOrderRate_of_ne {ρ : ℝ} (hρ : ρ ≠ 0) (x : ℝ) :
    secondOrderRate ρ x = (x ^ ρ - 1) / ρ := by
  rw [secondOrderRate, resonantPowerPrimitive_of_ne (fun h ↦ hρ (by linarith)), sub_add_cancel]

/-- `K_ρ` is continuous on the positive half-line. -/
theorem continuousOn_secondOrderRate (ρ : ℝ) : ContinuousOn (secondOrderRate ρ) (Ioi 0) := by
  unfold secondOrderRate
  exact fun x hx ↦ (hasDerivAt_resonantPowerPrimitive (ρ - 1) (y := x)
    (ne_of_gt hx)).continuousAt.continuousWithinAt

/-- For `x > 0` and `y > 0`, `K_ρ(x y) = K_ρ(x) + x ^ ρ * K_ρ(y)`. -/
theorem secondOrderRate_mul {ρ x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    secondOrderRate ρ (x * y) = secondOrderRate ρ x + x ^ ρ * secondOrderRate ρ y := by
  by_cases hρ : ρ = 0
  · subst hρ; simp [Real.log_mul hx.ne' hy.ne']
  · rw [secondOrderRate_of_ne hρ, secondOrderRate_of_ne hρ, secondOrderRate_of_ne hρ,
      Real.mul_rpow hx.le hy.le]
    field_simp; ring

/-- The comparison function vanishes at `1`. -/
@[simp] theorem secondOrderRate_one (ρ : ℝ) : secondOrderRate ρ 1 = 0 := by
  rw [secondOrderRate, resonantPowerPrimitive_one]

/-- `K_ρ(x)` is positive for every `x > 1`. -/
theorem secondOrderRate_pos_of_one_lt {ρ x : ℝ} (hx : 1 < x) : 0 < secondOrderRate ρ x := by
  by_cases hρ : ρ = 0
  · subst hρ
    rw [secondOrderRate_zero_left]; exact Real.log_pos hx
  · rw [secondOrderRate_of_ne hρ]
    rcases lt_or_gt_of_ne hρ with hneg | hpos
    · exact div_pos_of_neg_of_neg (sub_neg.2 (Real.rpow_lt_one_of_one_lt_of_neg hx hneg)) hneg
    · exact div_pos (sub_pos.2 (Real.one_lt_rpow hx hpos)) hpos

/-- `K_ρ(2)` is positive. -/
theorem secondOrderRate_two_pos (ρ : ℝ) : 0 < secondOrderRate ρ 2 :=
  secondOrderRate_pos_of_one_lt one_lt_two

/-- The correction function `A` is a *signed null auxiliary*: it is Borel measurable,
tends to zero as its argument tends to infinity, and is eventually of one strict sign. -/
structure IsSignedNull (A : ℝ → ℝ) : Prop where
  /-- The auxiliary is Borel measurable. -/
  measurable : Measurable A
  /-- The auxiliary tends to zero. -/
  tendsto : Tendsto A atTop (𝓝 0)
  /-- The auxiliary is eventually strictly positive, or eventually strictly negative. -/
  eventually_signed : (∀ᶠ t in atTop, 0 < A t) ∨ ∀ᶠ t in atTop, A t < 0

/-- `A` is a signed null auxiliary exactly when it is measurable, tends to zero and is
eventually of one strict sign. -/
theorem isSignedNull_iff {A : ℝ → ℝ} :
    IsSignedNull A ↔ Measurable A ∧ Tendsto A atTop (𝓝 0) ∧
      ((∀ᶠ t in atTop, 0 < A t) ∨ ∀ᶠ t in atTop, A t < 0) :=
  ⟨fun h ↦ ⟨h.measurable, h.tendsto, h.eventually_signed⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- A signed null auxiliary is eventually nonzero. -/
theorem IsSignedNull.eventually_ne_zero {A : ℝ → ℝ} (h : IsSignedNull A) :
    ∀ᶠ t in atTop, A t ≠ 0 :=
  h.eventually_signed.elim (fun hp ↦ hp.mono fun _ ht ↦ ht.ne')
    (fun hn ↦ hn.mono fun _ ht ↦ ht.ne)

/-- The absolute value of a signed null auxiliary is eventually positive. -/
theorem IsSignedNull.eventually_abs_pos {A : ℝ → ℝ} (h : IsSignedNull A) :
    ∀ᶠ t in atTop, 0 < |A t| :=
  h.eventually_ne_zero.mono fun _ ht ↦ abs_pos.2 ht

/-- If `A` is a signed null auxiliary and `x > 0`, then eventually `A t` and `A (t * x)` have the
same strict sign, so their ratio is nonnegative. -/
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
  tendsto := by simpa only [mul_zero] using h.tendsto.const_mul c
  eventually_signed := by
    rcases h.eventually_signed with hp | hn
    · rcases lt_or_gt_of_ne hc with hc | hc
      · exact Or.inr (hp.mono fun _ ht ↦ mul_neg_of_neg_of_pos hc ht)
      · exact Or.inl (hp.mono fun _ ht ↦ mul_pos hc ht)
    · rcases lt_or_gt_of_ne hc with hc | hc
      · exact Or.inl (hn.mono fun _ ht ↦ mul_pos_of_neg_of_neg hc ht)
      · exact Or.inr (hn.mono fun _ ht ↦ mul_neg_of_pos_of_neg hc ht)

/-- `F` is *second-order regularly varying* with first index `α`, second index `ρ` and
auxiliary `A`: `F` is measurable and eventually positive, `A` is signed null, and for every
multiplier `x > 0`, `(F (t * x) / F t - x ^ α) / A t` converges at infinity to
`x ^ α * K_ρ(x)`. -/
structure IsSecondOrderRegularlyVarying (α ρ : ℝ) (F A : ℝ → ℝ) : Prop where
  /-- The function is Borel measurable. -/
  measurable : Measurable F
  /-- The function is eventually positive. -/
  eventually_pos : ∀ᶠ t in atTop, 0 < F t
  /-- The auxiliary is a signed null function. -/
  isSignedNull : IsSignedNull A
  /-- The quotients `(F (t * x) / F t - x ^ α) / A t` converge to `x ^ α * K_ρ(x)`. They are not
  the normalized remainders `secondOrderRemainder α F A t x` of the slowly varying factor, which
  converge to `K_ρ(x)` by `IsSecondOrderRegularlyVarying.tendsto_secondOrderRemainder`. -/
  tendsto_div_sub_div : ∀ x > 0,
    Tendsto (fun t ↦ (F (t * x) / F t - x ^ α) / A t) atTop (𝓝 (x ^ α * secondOrderRate ρ x))

/-- `F` is second-order regularly varying with indices `α`, `ρ` and auxiliary `A` exactly when
`F` is measurable and eventually positive, `A` is signed null, and the quotients
`(F (t * x) / F t - x ^ α) / A t` converge to `x ^ α * K_ρ(x)` for every `x > 0`. -/
theorem isSecondOrderRegularlyVarying_iff {α ρ : ℝ} {F A : ℝ → ℝ} :
    IsSecondOrderRegularlyVarying α ρ F A ↔
      Measurable F ∧ (∀ᶠ t in atTop, 0 < F t) ∧ IsSignedNull A ∧
        ∀ x > 0, Tendsto (fun t ↦ (F (t * x) / F t - x ^ α) / A t) atTop
          (𝓝 (x ^ α * secondOrderRate ρ x)) :=
  ⟨fun h ↦ ⟨h.measurable, h.eventually_pos, h.isSignedNull, h.tendsto_div_sub_div⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- If `A` is a signed null auxiliary and `|A|` is regularly varying of index `ρ`, then `ρ ≤ 0`. -/
theorem IsSignedNull.index_nonpos {ρ : ℝ} {A : ℝ → ℝ} (hA : IsSignedNull A)
    (hRV : IsRegularlyVarying ρ fun t ↦ |A t|) : ρ ≤ 0 :=
  hRV.index_nonpos_of_tendsto_zero (by simpa only [abs_zero] using hA.tendsto.abs)

/-- The slowly varying factor `F(t) t^{-α}` of a function `F` with first index `α`. -/
noncomputable def slowlyVaryingFactor (α : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ := F t * t ^ (-α)

/-- The slowly varying factor is `F(t) t^{-α}`. -/
theorem slowlyVaryingFactor_def (α : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    slowlyVaryingFactor α F t = F t * t ^ (-α) := (rfl)

/-- The slowly varying factor of a measurable function is measurable. -/
theorem measurable_slowlyVaryingFactor (α : ℝ) {F : ℝ → ℝ} (hF : Measurable F) :
    Measurable (slowlyVaryingFactor α F) := by
  unfold slowlyVaryingFactor
  exact hF.mul (measurable_id.pow_const _)

/-- If `F` is regularly varying with index `α`, then its slowly varying factor `F(t) t^{-α}` is
regularly varying with index `0`. -/
theorem IsRegularlyVarying.slowlyVaryingFactor {α : ℝ} {F : ℝ → ℝ}
    (hF : IsRegularlyVarying α F) : IsRegularlyVarying 0 (slowlyVaryingFactor α F) := by
  have h := hF.mul (isRegularlyVarying_rpow (-α))
  rw [show α + -α = 0 by ring] at h
  exact h.congr (.of_forall fun t ↦ (slowlyVaryingFactor_def α F t).symm)

/-- For `t > 0` and `x > 0`, the ratio of slowly varying factors is
`F (t * x) / F t / x ^ α`. -/
theorem slowlyVaryingFactor_div {α : ℝ} {F : ℝ → ℝ} {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    slowlyVaryingFactor α F (t * x) / slowlyVaryingFactor α F t = F (t * x) / F t / x ^ α := by
  rcases eq_or_ne (F t) 0 with hFt | hFt
  · simp [slowlyVaryingFactor, hFt]
  -- Expand the two normalized values and cancel the nonzero powers.
  simp only [slowlyVaryingFactor]
  rw [Real.mul_rpow ht.le hx.le, Real.rpow_neg hx.le]
  have := (Real.rpow_pos_of_pos ht (-α)).ne'
  have := (Real.rpow_pos_of_pos hx α).ne'
  field_simp

/-- The normalized second-order remainder `S_t(x) = (L(t x) / L(t) - 1) / A(t)` of the
slowly varying factor `L(t) = F(t) t^{-α}`. -/
noncomputable def secondOrderRemainder (α : ℝ) (F A : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (slowlyVaryingFactor α F (t * x) / slowlyVaryingFactor α F t - 1) / A t

/-- The normalized second-order remainder in terms of the slowly varying factor. -/
theorem secondOrderRemainder_def (α : ℝ) (F A : ℝ → ℝ) (t x : ℝ) :
    secondOrderRemainder α F A t x =
      (slowlyVaryingFactor α F (t * x) / slowlyVaryingFactor α F t - 1) / A t := (rfl)

/-- For fixed `t`, the normalized remainder of a measurable function is measurable in the
multiplier. -/
theorem measurable_secondOrderRemainder (α : ℝ) {F : ℝ → ℝ} (hF : Measurable F) (A : ℝ → ℝ)
    (t : ℝ) : Measurable (secondOrderRemainder α F A t) := by
  have hL := measurable_slowlyVaryingFactor α hF
  unfold secondOrderRemainder
  fun_prop

/-- For `t > 0` and `x > 0`, the normalized second-order remainder is
`((F(t x) / F(t) - x ^ α) / A(t)) / x ^ α`. -/
theorem secondOrderRemainder_eq {α : ℝ} {F A : ℝ → ℝ} {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    secondOrderRemainder α F A t x = (F (t * x) / F t - x ^ α) / A t / x ^ α := by
  simp only [secondOrderRemainder]
  rw [slowlyVaryingFactor_div ht hx]
  have := (Real.rpow_pos_of_pos hx α).ne'
  field_simp

/-- The remainder identity `S_t(x y) = S_t(x) + (L(t x) A(t x) / (L(t) A(t))) S_{t x}(y)`. -/
theorem secondOrderRemainder_mul {α : ℝ} {F A : ℝ → ℝ} {t x y : ℝ}
    (hLx : slowlyVaryingFactor α F (t * x) ≠ 0) (hAx : A (t * x) ≠ 0) :
    secondOrderRemainder α F A t (x * y) = secondOrderRemainder α F A t x +
        (slowlyVaryingFactor α F (t * x) / slowlyVaryingFactor α F t) * (A (t * x) / A t) *
          secondOrderRemainder α F A (t * x) y := by
  by_cases hL : slowlyVaryingFactor α F t = 0
  · simp [secondOrderRemainder, hL]
  by_cases hA : A t = 0
  · simp [secondOrderRemainder, hA]
  simp only [secondOrderRemainder, ← mul_assoc]
  field_simp; ring

/-- If `A` tends to zero and is eventually nonzero, and `(F (t * x) / F t - x ^ α) / A t`
converges, then `F (t * x) / F t` tends to `x ^ α`. -/
theorem tendsto_div_of_tendsto_div_sub_div {α x ℓ : ℝ} {F A : ℝ → ℝ}
    (hA : Tendsto A atTop (𝓝 0)) (hA0 : ∀ᶠ t in atTop, A t ≠ 0)
    (hlim : Tendsto (fun t ↦ (F (t * x) / F t - x ^ α) / A t) atTop (𝓝 ℓ)) :
    Tendsto (fun t ↦ F (t * x) / F t) atTop (𝓝 (x ^ α)) := by
  have := (hlim.mul hA).add_const (x ^ α)
  simp only [mul_zero, zero_add] at this
  refine this.congr' ?_
  filter_upwards [hA0] with t hAt
  field_simp; ring

/-- If `(F (t * x) / F t - x ^ α) / A t` tends to `ℓ` and `x > 0`, then the normalized
remainder `secondOrderRemainder α F A t x` tends to `ℓ / x ^ α`. -/
theorem tendsto_secondOrderRemainder_of_tendsto {α x ℓ : ℝ} {F A : ℝ → ℝ} (hx : 0 < x)
    (hlim : Tendsto (fun t ↦ (F (t * x) / F t - x ^ α) / A t) atTop (𝓝 ℓ)) :
    Tendsto (fun t ↦ secondOrderRemainder α F A t x) atTop (𝓝 (ℓ / x ^ α)) := by
  refine (hlim.div_const (x ^ α)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (secondOrderRemainder_eq ht hx).symm

/-- Let the slowly varying factor of `F` be regularly varying with index `0`, and let the
normalized remainders converge at `x > 0`, at `x * y` and at `y`, with a nonzero limit at `y`.
Then `A (t * x) / A t` tends to the quotient given by the remainder identity. -/
theorem tendsto_div_of_tendsto_secondOrderRemainder {α x y ℓx ℓxy ℓy : ℝ} {F A : ℝ → ℝ}
    (hx : 0 < x) (hL : IsRegularlyVarying 0 (slowlyVaryingFactor α F))
    (hSx : Tendsto (fun t ↦ secondOrderRemainder α F A t x) atTop (𝓝 ℓx))
    (hSxy : Tendsto (fun t ↦ secondOrderRemainder α F A t (x * y)) atTop (𝓝 ℓxy))
    (hSy : Tendsto (fun t ↦ secondOrderRemainder α F A t y) atTop (𝓝 ℓy)) (hℓy : ℓy ≠ 0) :
    Tendsto (fun t ↦ A (t * x) / A t) atTop (𝓝 ((ℓxy - ℓx) / ℓy)) := by
  have hSy' := hSy.comp (tendsto_id.atTop_mul_const hx)
  -- A zero auxiliary makes the remainder zero, so the nonzero limit keeps `A` nonzero.
  have hA0 : ∀ᶠ t in atTop, A t ≠ 0 :=
    (hSy.eventually_ne hℓy).mono fun t ht hAt ↦ ht (by simp [secondOrderRemainder, hAt])
  have hLx : Tendsto (fun t ↦ slowlyVaryingFactor α F (t * x) / slowlyVaryingFactor α F t)
      atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using hL.tendsto_div x hx
  have hden : Tendsto (fun t ↦ slowlyVaryingFactor α F (t * x) / slowlyVaryingFactor α F t *
      secondOrderRemainder α F A (t * x) y) atTop (𝓝 ℓy) := by
    simpa using hLx.mul hSy'
  refine ((hSxy.sub hSx).div hden hℓy).congr' ?_
  filter_upwards [hL.eventually_pos,
    (tendsto_id.atTop_mul_const hx).eventually hL.eventually_pos,
    (tendsto_id.atTop_mul_const hx).eventually hA0, hSy'.eventually_ne hℓy]
    with t hLt hLtx hAtx hSne
  have hid := secondOrderRemainder_mul (α := α) (F := F) (A := A) (t := t) hLtx.ne' hAtx (y := y)
  have hden0 : slowlyVaryingFactor α F (t * x) / slowlyVaryingFactor α F t *
      secondOrderRemainder α F A (t * x) y ≠ 0 :=
    mul_ne_zero (div_ne_zero hLtx.ne' hLt.ne') hSne
  apply (div_eq_iff hden0).2; linarith [hid]

/-- Let the slowly varying factor of `F` be regularly varying with index `0`, let the normalized
remainders converge to `qx`, `qz` and `qxz` at `x > 0`, `z` and `x * z`, and let
`A (t * x) / A t` tend to `a`. Then `qxz = qx + a * qz`. -/
theorem eq_add_mul_of_tendsto_secondOrderRemainder {α x z a qx qz qxz : ℝ} {F A : ℝ → ℝ}
    (hx : 0 < x) (hL : IsRegularlyVarying 0 (slowlyVaryingFactor α F))
    (hSx : Tendsto (fun t ↦ secondOrderRemainder α F A t x) atTop (𝓝 qx))
    (hSz : Tendsto (fun t ↦ secondOrderRemainder α F A t z) atTop (𝓝 qz))
    (hSxz : Tendsto (fun t ↦ secondOrderRemainder α F A t (x * z)) atTop (𝓝 qxz))
    (ha : Tendsto (fun t ↦ A (t * x) / A t) atTop (𝓝 a)) : qxz = qx + a * qz := by
  by_cases hA : ∀ᶠ t in atTop, A t ≠ 0
  · refine tendsto_nhds_unique hSxz ?_
    have hprod := ((hL.tendsto_div x hx).mul ha).mul
      (hSz.comp (tendsto_id.atTop_mul_const hx))
    rw [Real.rpow_zero, one_mul] at hprod
    refine (hSx.add hprod).congr' ?_
    filter_upwards [hL.eventually_pos,
      (tendsto_id.atTop_mul_const hx).eventually hL.eventually_pos, hA,
      (tendsto_id.atTop_mul_const hx).eventually hA] with t _ hLtx _ hAtx
    exact (secondOrderRemainder_mul hLtx.ne' hAtx).symm
  -- If `A` vanishes frequently, so do all remainders, and every limit is zero.
  rw [not_eventually] at hA
  have h0 : ∀ {w q : ℝ}, Tendsto (fun t ↦ secondOrderRemainder α F A t w) atTop (𝓝 q) →
      q = 0 := by
    intro w q hS
    have hfr : ∃ᶠ t in atTop, secondOrderRemainder α F A t w = 0 :=
      hA.mono fun t ht ↦ by simp [secondOrderRemainder, not_not.1 ht]
    by_contra hq
    exact (hfr.and_eventually (hS.eventually_ne hq)).exists.elim fun t ht ↦ ht.2 ht.1
  rw [h0 hSxz, h0 hSx, h0 hSz, mul_zero, add_zero]

/-- The signed auxiliary ratios tend to `x ^ ρ` once their absolute values do. -/
theorem IsSignedNull.tendsto_div_of_isRegularlyVarying_abs {ρ : ℝ} {A : ℝ → ℝ} (hA : IsSignedNull A)
    (hRV : IsRegularlyVarying ρ fun t ↦ |A t|) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t ↦ A (t * x) / A t) atTop (𝓝 (x ^ ρ)) := by
  have habsρ : Tendsto (fun t ↦ |A (t * x) / A t|) atTop (𝓝 (x ^ ρ)) :=
    (hRV.tendsto_div x hx).congr fun t ↦ (abs_div _ _).symm
  exact habsρ.congr' ((hA.eventually_div_nonneg hx).mono fun t ht ↦ abs_of_nonneg ht)

namespace IsSecondOrderRegularlyVarying

variable {α ρ : ℝ} {F A : ℝ → ℝ}

/-- If `F` is second-order regularly varying with first index `α`, then for every multiplier
`x > 0`, the ratio of `F (t * x)` to `F t` tends to `x ^ α`. -/
theorem tendsto_div (h : IsSecondOrderRegularlyVarying α ρ F A) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t ↦ F (t * x) / F t) atTop (𝓝 (x ^ α)) :=
  tendsto_div_of_tendsto_div_sub_div h.isSignedNull.tendsto h.isSignedNull.eventually_ne_zero
    (h.tendsto_div_sub_div x hx)

/-- A second-order regularly varying function is regularly varying with its first index. -/
theorem isRegularlyVarying (h : IsSecondOrderRegularlyVarying α ρ F A) :
    IsRegularlyVarying α F :=
  ⟨h.eventually_pos, fun _ hx ↦ h.tendsto_div hx⟩

/-- If `F` is second-order regularly varying with second index `ρ` and auxiliary `A`, then for
every `x > 0` the normalized remainders `secondOrderRemainder α F A t x` of its slowly varying
factor tend to `K_ρ(x)`. -/
theorem tendsto_secondOrderRemainder (h : IsSecondOrderRegularlyVarying α ρ F A) {x : ℝ}
    (hx : 0 < x) :
    Tendsto (fun t ↦ secondOrderRemainder α F A t x) atTop (𝓝 (secondOrderRate ρ x)) := by
  have := tendsto_secondOrderRemainder_of_tendsto hx (h.tendsto_div_sub_div x hx)
  rwa [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hx α).ne'] at this

/-- If `F` is second-order regularly varying with second index `ρ` and auxiliary `A`, and `x > 0`,
then `A (t * x) / A t` tends to `x ^ ρ`. -/
theorem tendsto_aux_div (h : IsSecondOrderRegularlyVarying α ρ F A) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t ↦ A (t * x) / A t) atTop (𝓝 (x ^ ρ)) := by
  have hquot := tendsto_div_of_tendsto_secondOrderRemainder (y := 2) hx
    h.isRegularlyVarying.slowlyVaryingFactor (h.tendsto_secondOrderRemainder hx)
    (h.tendsto_secondOrderRemainder (mul_pos hx two_pos)) (h.tendsto_secondOrderRemainder two_pos)
    (secondOrderRate_two_pos ρ).ne'
  rwa [secondOrderRate_mul hx two_pos, add_sub_cancel_left,
    mul_div_cancel_right₀ _ (secondOrderRate_two_pos ρ).ne'] at hquot

/-- If `F` is second-order regularly varying with second index `ρ` and auxiliary `A`, then `|A|` is
regularly varying with index `ρ`. -/
theorem isRegularlyVarying_abs (h : IsSecondOrderRegularlyVarying α ρ F A) :
    IsRegularlyVarying ρ fun t ↦ |A t| := by
  refine ⟨h.isSignedNull.eventually_abs_pos, fun x hx ↦ ?_⟩
  have habs := (h.tendsto_aux_div hx).abs
  rw [abs_of_nonneg (Real.rpow_nonneg hx.le _)] at habs
  exact habs.congr fun t ↦ abs_div _ _

/-- The second index of a second-order regularly varying function is nonpositive. -/
theorem secondIndex_nonpos (h : IsSecondOrderRegularlyVarying α ρ F A) : ρ ≤ 0 :=
  h.isSignedNull.index_nonpos h.isRegularlyVarying_abs

end IsSecondOrderRegularlyVarying

/-- If `F` is second-order regularly varying with indices `α`, `ρ` and auxiliary `A`, then `F` is
regularly varying with index `α`, `|A|` is regularly varying with index `ρ`, and `ρ ≤ 0`. -/
theorem IsSecondOrderRegularlyVarying.indices {α ρ : ℝ} {F A : ℝ → ℝ}
    (h : IsSecondOrderRegularlyVarying α ρ F A) :
    IsRegularlyVarying α F ∧ IsRegularlyVarying ρ (fun t ↦ |A t|) ∧ ρ ≤ 0 :=
  ⟨h.isRegularlyVarying, h.isRegularlyVarying_abs, h.secondIndex_nonpos⟩

/-- If `F` is measurable and the normalized remainders converge to `q x` for every `x > 0`, then
`q` is measurable on the positive half-line. -/
theorem measurable_domRestrict_of_tendsto_secondOrderRemainder {α : ℝ} {F A q : ℝ → ℝ}
    (hF : Measurable F)
    (hSq : ∀ x > 0, Tendsto (fun t ↦ secondOrderRemainder α F A t x) atTop (𝓝 (q x))) :
    Measurable ((Ioi (0 : ℝ)).domRestrict q) := by
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (x : Ioi (0 : ℝ)) ↦ secondOrderRemainder α F A n x) (fun n ↦ ?_)
    (tendsto_pi_nhds.2 fun x ↦ (hSq x x.property).comp tendsto_natCast_atTop_atTop)
  exact (measurable_secondOrderRemainder α hF A n).comp measurable_subtypeVal

/-- If `(F (t * x) / F t - x ^ α) / A t` tends to `c * x ^ α * K_ρ(x)` for every `x > 0`, with
`c ≠ 0`, then `F` is second-order regularly varying with auxiliary `c * A`. -/
theorem isSecondOrderRegularlyVarying_const_mul {α ρ c : ℝ} {F A : ℝ → ℝ}
    (hF : Measurable F) (hpos : ∀ᶠ t in atTop, 0 < F t) (hA : IsSignedNull A) (hc : c ≠ 0)
    (hlim : ∀ x > 0, Tendsto (fun t ↦ (F (t * x) / F t - x ^ α) / A t) atTop
      (𝓝 (c * x ^ α * secondOrderRate ρ x))) :
    IsSecondOrderRegularlyVarying α ρ F fun t ↦ c * A t := by
  refine ⟨hF, hpos, hA.const_mul hc, fun x hx ↦ ?_⟩
  have hval : c * x ^ α * secondOrderRate ρ x / c = x ^ α * secondOrderRate ρ x := by
    rw [mul_assoc, mul_div_cancel_left₀ _ hc]
  rw [← hval]
  refine ((hlim x hx).div_const c).congr' ?_
  filter_upwards [hA.eventually_ne_zero] with t hAt
  field_simp [hc, hAt]

/-- Let `F` be measurable and eventually positive, and let `A` be a signed null auxiliary. Suppose
`(F (t * x) / F t - x ^ α) / A t` tends to `h x` for every `x > 0`, and `h y ≠ 0` for some `y > 0`.
Then there are `ρ ≤ 0` and `c ≠ 0` such that `h x = c * x ^ α * K_ρ(x)` for every `x > 0`, and `F`
is second-order regularly varying with indices `α`, `ρ` and auxiliary `c * A`. -/
theorem exists_secondOrderRate_of_tendsto {α : ℝ} {F A h : ℝ → ℝ} (hF : Measurable F)
    (hpos : ∀ᶠ t in atTop, 0 < F t) (hA : IsSignedNull A) (hne : ∃ y > 0, h y ≠ 0)
    (hlim : ∀ x > 0, Tendsto (fun t ↦ (F (t * x) / F t - x ^ α) / A t) atTop (𝓝 (h x))) :
    ∃ ρ c : ℝ, ρ ≤ 0 ∧ c ≠ 0 ∧ (∀ x > 0, h x = c * x ^ α * secondOrderRate ρ x) ∧
      IsSecondOrderRegularlyVarying α ρ F fun t ↦ c * A t := by
  obtain ⟨y, hy, hhy⟩ := hne
  let q : ℝ → ℝ := fun x ↦ h x / x ^ α
  have hRV : IsRegularlyVarying α F :=
    ⟨hpos, fun x hx ↦ tendsto_div_of_tendsto_div_sub_div hA.tendsto hA.eventually_ne_zero
      (hlim x hx)⟩
  have hL := hRV.slowlyVaryingFactor
  have hSq {x : ℝ} (hx : 0 < x) :
      Tendsto (fun t ↦ secondOrderRemainder α F A t x) atTop (𝓝 (q x)) :=
    tendsto_secondOrderRemainder_of_tendsto hx (hlim x hx)
  have hqy : q y ≠ 0 := div_ne_zero hhy (Real.rpow_pos_of_pos hy α).ne'
  -- The auxiliary ratios converge to `a x = (q (x * y) - q x) / q y`, and `q` satisfies the
  -- increment equation with this factor.
  have hqmul {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
      q (x * z) = q x + (q (x * y) - q x) / q y * q z :=
    eq_add_mul_of_tendsto_secondOrderRemainder hx hL (hSq hx) (hSq hz) (hSq (mul_pos hx hz))
      (tendsto_div_of_tendsto_secondOrderRemainder hx hL (hSq hx) (hSq (mul_pos hx hy)) (hSq hy)
        hqy)
  have hq1 : q 1 = 0 := by
    refine tendsto_nhds_unique (hSq one_pos) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hL.eventually_pos] with t hLt
    simp [secondOrderRemainder, div_self hLt.ne']
  obtain ⟨c, hc⟩ | ⟨r, a₀, ha⟩ :=
    exists_eq_mul_log_or_rpow_of_map_mul_Ioi (ψ := q) (A := fun k ↦ (q (k * y) - q k) / q y)
      (measurable_domRestrict_of_tendsto_secondOrderRemainder hF fun x hx ↦ hSq hx) hq1
      fun k hk t ht ↦ by
        show q (k * t) = (q (k * y) - q k) / q y * q t + q k
        rw [hqmul hk ht, add_comm]
  · have hc0 : c ≠ 0 := by
      intro hc0
      exact hqy ((hc y hy).trans (by rw [hc0, zero_mul]))
    have hh : ∀ x > 0, h x = c * x ^ α * secondOrderRate 0 x := fun x hx ↦ by
      have hxα : h x = q x * x ^ α := by simp only [q]; field_simp
      rw [hxα, hc x hx, secondOrderRate_zero_left]
      ring
    exact ⟨0, c, le_rfl, hc0, hh, isSecondOrderRegularlyVarying_const_mul (ρ := 0) hF hpos hA hc0
      fun x hx ↦ by rw [← hh x hx]; exact hlim x hx⟩
  · have ha0 : a₀ ≠ 0 := fun ha0 ↦ hqy (by simp [q, ha y hy, ha0])
    have hr0 : r ≠ 0 := fun hr0 ↦ hqy (by simp [q, ha y hy, hr0])
    have hh : ∀ x > 0, h x = a₀ * r * x ^ α * secondOrderRate r x := fun x hx ↦ by
      have hxα : h x = q x * x ^ α := by simp only [q]; field_simp
      rw [hxα, ha x hx, secondOrderRate_of_ne hr0]
      field_simp
    -- The second index is the exponent `r`; its sign comes from the first-order laws.
    have hlaw := isSecondOrderRegularlyVarying_const_mul (ρ := r) hF hpos hA (mul_ne_zero ha0 hr0)
      fun x hx ↦ by rw [← hh x hx]; exact hlim x hx
    exact ⟨r, a₀ * r, hlaw.secondIndex_nonpos, mul_ne_zero ha0 hr0, hh, hlaw⟩

end TauCeti
