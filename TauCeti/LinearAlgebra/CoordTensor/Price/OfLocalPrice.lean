/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.Price.SpectralPoint
public import TauCeti.LinearAlgebra.CoordTensor.Price.System
public import TauCeti.LinearAlgebra.CoordTensor.WidthFunction

/-!
# Local prices for the trivial absolute value as price systems

Let `F` be a local price at a width function `W` on a set `X` of sites (`TauCeti.IsLocalPrice`).
It takes values in `ℝ ∪ {-∞}`, with `-∞` exactly at zero tensors. Reading it with the value `0` at
zero tensors instead, `H_S T = (F S T).unbotD 0`, turns it into real functions on the tensors on
each finite set `S` of sites.

* *The sum constant.* On a nonempty `S`, `W S` is a sum constant of `H_S`
  (`TauCeti.IsLocalPrice.hasSumConst_unbotD`): by the sum bound for local prices,
  `F (T + U) ≤ max (F T) (F U) + W S · log₂ 2`. This holds for every absolute value.
* *Prices.* For the trivial absolute value, `F` is monotone under all restrictions, so `H_S` is a
  price on `S` (`TauCeti.IsLocalPrice.isPrice_unbotD_of_trivial`). For nonempty `S` it has the sum
  constant `W S`, and the label with one index of dimension `2` at every site has the value
  `W S · log₂ 2 = W S` (`TauCeti.IsLocalPrice.apply_diagonal_one_two`).
* *The price system.* For any pseudometric on `X` with `dist a b = W {a, b}`, for instance the wire
  pseudometric `TauCeti.IsLocalPrice.pseudoMetricSpace`, the functions `H_S` form a price system
  on `X` (`TauCeti.IsLocalPrice.priceSystem`) whose shared-bit price is `W` on nonempty sets
  (`TauCeti.IsLocalPrice.sharedBitPrice_priceSystem`). On single sites `H_S` vanishes, because `F`
  is `0` on nonzero tensors with all legs at one site, and padding and the value of wires are those
  of `F`.

* *Spectral points.* For nonempty `S` with `W S > 0`, `S` has at least two sites, since `W`
  vanishes on single sites, and the normalisation lemma for prices
  (`TauCeti.IsPrice.exists_mem_asymptoticSpectrum`) makes `F` equal to `W S · log₂ Φ` on nonzero
  tensors, for a point `Φ` of the asymptotic spectrum of restriction of tensors on `S`
  (`TauCeti.IsLocalPrice.exists_mem_asymptoticSpectrum`). For `W S = 0` it vanishes on nonzero
  tensors (`TauCeti.IsLocalPrice.apply_eq_zero_of_trivial_of_width_eq_zero`).

## Main definitions

* `TauCeti.IsLocalPrice.priceSystem`: the price system of a local price for the trivial absolute
  value.

## Main results

* `TauCeti.IsLocalPrice.hasSumConst_unbotD`: on a nonempty set of sites, the width is a sum
  constant.
* `TauCeti.IsLocalPrice.isPrice_unbotD_of_trivial`: a local price for the trivial absolute value
  is a price on every finite set of sites.
* `TauCeti.IsLocalPrice.sharedBitPrice_priceSystem`: on nonempty sets, the shared-bit price of
  its price system is the width function.
* `TauCeti.IsLocalPrice.exists_mem_asymptoticSpectrum`: on a nonempty set of positive width, a
  local price for the trivial absolute value is the width times `log₂` of a spectral point.

## References

* OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, preprint dated November 24,
  2026, in the repository [openai/math](https://github.com/openai/math); not peer reviewed. Prices
  as logarithms of spectral points are in Section 2.1, p. 7, and price systems are the spectral
  spaces of Section 2.2, p. 8.
* OpenAI, *Adelic comparison for tensors and Hodge filtrations*, December 11, 2026 edition, in the
  same repository; not peer reviewed. The rules of the geometric functional, of which the laws of a
  local price used here are the general form, are in Theorem A.1 (1), p. 6. The general width
  function and the price system are not treated there.
-/

public section

namespace TauCeti

open CoordTensor

variable {K X : Type*} [Field K] [DecidableEq X] {W : Finset X → ℝ}
  {F : (S : Finset X) → CoordTensor K S → WithBot ℝ}

namespace IsLocalPrice

/-- **The width is a sum constant.** On a nonempty finite set `S` of sites, a local price read with
the value `0` at zero tensors has the sum constant `W S`: for nonzero tensors `T` and `U` of one
format with nonzero ordinary sum, `F (T + U) ≤ max (F T) (F U) + W S`. -/
theorem hasSumConst_unbotD {v : AbsoluteValue K ℝ} (hF : IsLocalPrice v W F) {S : Finset X}
    (hS : S.Nonempty) : HasSumConst (fun T : CoordTensor K S => (F S T).unbotD 0) (W S) := by
  refine hasSumConst_iff.2 fun d f g hf hg hfg => ?_
  lift F S ⟨d, f⟩ to ℝ using (hF.eq_bot_iff S _).not.2 hf with x hx
  lift F S ⟨d, g⟩ to ℝ using (hF.eq_bot_iff S _).not.2 hg with y hy
  have h := hF.apply_sum_le_sup_add_mul_logb_card hS d ![f, g]
  have hsum : (∑ i : Fin 2, ![f, g] i) = f + g := by simp [Fin.sum_univ_two]
  have hsup : (Finset.univ.sup fun i : Fin 2 => F S ⟨d, ![f, g] i⟩) = max (x : WithBot ℝ) y := by
    rw [Finset.univ_fin2]
    simp only [Finset.sup_insert, Finset.sup_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hx, hy]
  have hlogb : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  rw [hsum, hsup, hlogb, Real.logb_self_eq_one one_lt_two, mul_one, ← WithBot.coe_max,
    ← WithBot.coe_add] at h
  rw [WithBot.unbotD_coe, WithBot.unbotD_coe,
    WithBot.unbotD_le_iff fun hbot => absurd ((hF.eq_bot_iff S _).1 hbot) hfg]
  exact h

variable [DecidableEq K] (hF : IsLocalPrice (AbsoluteValue.trivial : AbsoluteValue K ℝ) W F)
include hF

/-- **A local price for the trivial absolute value is a price.** On every finite set `S` of sites,
a local price for the trivial absolute value, read with the value `0` at zero tensors, is a price
on `S`. Its sum constant is `W S` when `S` is nonempty (`hasSumConst_unbotD`); with no sites it is
`0` on nonzero tensors. -/
theorem isPrice_unbotD_of_trivial (S : Finset X) :
    IsPrice fun T : CoordTensor K S => (F S T).unbotD 0 where
  mono {U T} hU _ h := WithBot.unbotD_mono ((hF.eq_bot_iff S U).not.2 hU) (hF.mono_of_trivial h)
  map_mul {T U} hT hU := by
    lift F S T to ℝ using (hF.eq_bot_iff S T).not.2 hT with x hx
    lift F S U to ℝ using (hF.eq_bot_iff S U).not.2 hU with y hy
    rw [hF.map_mul, ← hx, ← hy, ← WithBot.coe_add]
    simp only [WithBot.unbotD_coe]
  exists_hasSumConst := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · refine ⟨0, le_rfl, hasSumConst_iff.2 fun d f g hf hg hfg => ?_⟩
      rw [hF.apply_eq_zero_of_trivial_of_subsingleton (T := ⟨d, f + g⟩) hfg,
        hF.apply_eq_zero_of_trivial_of_subsingleton (T := ⟨d, f⟩) hf,
        hF.apply_eq_zero_of_trivial_of_subsingleton (T := ⟨d, g⟩) hg]
      simp
    · exact ⟨W S, hF.width_nonneg S hS, hF.hasSumConst_unbotD hS⟩

/-- **The price system of a local price.** For a pseudometric on the sites with
`dist a b = W {a, b}`, a local price for the trivial absolute value at the width `W`, read with
the value `0` at zero tensors, is a price system. -/
def priceSystem [PseudoMetricSpace X] (hdist : ∀ a b : X, dist a b = W {a, b}) :
    PriceSystem K X where
  price S T := (F S T).unbotD 0
  isPrice_of_two_le_card S _ := hF.isPrice_unbotD_of_trivial S
  price_eq_zero_of_card_le_one S hS T := by
    have : Subsingleton S := Finset.card_le_one_iff_subsingleton_coe.1 hS
    by_cases hT : T.coeff = 0
    · rw [(hF.eq_bot_iff S T).2 hT, WithBot.unbotD_bot]
    · rw [hF.apply_eq_zero_of_trivial_of_subsingleton hT, WithBot.unbotD_zero]
  price_eq_zero_of_coeff_eq_zero S T hT := by
    rw [(hF.eq_bot_iff S T).2 hT, WithBot.unbotD_bot]
  price_pad_of_coeff_ne_zero h T _ := by rw [hF.map_pad]
  price_wire a b _ := by
    rw [hF.apply_diagonal_one_two (Finset.insert_nonempty a {b}), WithBot.unbotD_coe, hdist]

/-- The price of a tensor in the price system of a local price is its value under the local price,
read with the value `0` at zero tensors. -/
@[simp]
theorem price_priceSystem [PseudoMetricSpace X] (hdist : ∀ a b : X, dist a b = W {a, b})
    (S : Finset X) (T : CoordTensor K S) :
    (hF.priceSystem hdist).price S T = (F S T).unbotD 0 :=
  (rfl)

/-- **The shared-bit price is the width.** The shared-bit price of the price system of a local
price at the width `W` is `W S` on every nonempty finite set `S` of sites. -/
theorem sharedBitPrice_priceSystem [PseudoMetricSpace X] (hdist : ∀ a b : X, dist a b = W {a, b})
    {S : Finset X} (hS : S.Nonempty) : (hF.priceSystem hdist).sharedBitPrice S = W S := by
  rw [PriceSystem.sharedBitPrice_def, price_priceSystem, hF.apply_diagonal_one_two hS,
    WithBot.unbotD_coe]

/-- **A local price is the width times the logarithm of a spectral point.** On a nonempty finite set
`S` of sites with `W S > 0`, a local price for the trivial absolute value is `W S · log₂ Φ` on
nonzero tensors, for a point `Φ` of the asymptotic spectrum of restriction of tensors on `S`. -/
theorem exists_mem_asymptoticSpectrum {S : Finset X} (hS : S.Nonempty) (hW : 0 < W S) :
    ∃ Φ ∈ asymptoticSpectrum (restrictLE : CoordTensor K S → CoordTensor K S → Prop),
      ∀ T : CoordTensor K S, T.coeff ≠ 0 → F S T = ((W S * Real.logb 2 (Φ T) : ℝ) : WithBot ℝ) := by
  -- `W` vanishes on single sites, so `S` has at least two.
  have : Nontrivial S := by
    rcases hS.exists_eq_singleton_or_nontrivial with ⟨a, rfl⟩ | h
    · exact absurd (hF.width_singleton a) hW.ne'
    · exact Set.nontrivial_coe_sort.2 h
  have hδ : (F S (diagonal (fun _ => 2) (1 : Fin 2 → K))).unbotD 0 = W S := by
    rw [hF.apply_diagonal_one_two hS, WithBot.unbotD_coe]
  obtain ⟨Φ, hΦ, h⟩ :=
    (hF.isPrice_unbotD_of_trivial S).exists_mem_asymptoticSpectrum (hδ.symm ▸ hW)
  refine ⟨Φ, hΦ, fun T hT => ?_⟩
  have hT' := h T hT
  rw [hδ] at hT'
  lift F S T to ℝ using (hF.eq_bot_iff S T).not.2 hT with x hx
  rw [WithBot.unbotD_coe] at hT'
  rw [hT']

end IsLocalPrice

end TauCeti
