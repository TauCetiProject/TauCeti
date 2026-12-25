/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SecondMoment.Filling

/-!
# The tail scale of filling data

Fix filling data `S` over a CM field `E`, with size parameter `b`, index set `κ` of `k = #κ`
elements and `f` the number of infinite places of `E`. The **tail scale** is the real power
`τ = b ^ (k f / 4)`. It is the single large factor that separates the two kinds of second moment
used in the term-by-term estimates: the second moment measuring a term below the top cell rank is
`τ⁻¹⁶ = b ^ (-4 k f)` times the second moment measuring a term at the top rank, so each extra gain
of a power of `τ` closes the gap between a near orbit and the identity contribution.

Only the fourth power and the monotonicity in the exponent are needed downstream. The size
conditions of the filling data (`1000 ≤ b` and `1000 (2ϱ + 2)⁹ ≤ k`) make `τ` at least `2`, so it
really is a growing scale.

## Main definitions

* `TauCeti.SecondMoment.Filling.tailScale`: the tail scale `τ = b ^ (k f / 4)`.

## Main results

* `TauCeti.SecondMoment.Filling.tailScale_pow_four`: `τ⁴ = b ^ (k f)`.
* `TauCeti.SecondMoment.Filling.pow_le_tailScale`: `b ^ e ≤ τ` whenever `4 e ≤ k f`.
* `TauCeti.SecondMoment.Filling.two_le_tailScale`, `one_le_tailScale`, `tailScale_pos`: `τ` is at
  least `2`, hence at least `1`, and positive.

## References

Adapted from `New.Filling.tailScale` and its basic bounds (`New.Filling.tailScale_pow_four`,
`New.Filling.pow_le_tailScale`, `New.Filling.two_le_tailScale`, `New.Filling.one_le_tailScale`) in
`grh-lean` (`grh/src/New/Spanning/Unfolding/Setup.lean` and `Terms.lean`, Apache 2.0, Copyright
2026 Anthropic PBC). There the exponent is `𝔰.k * numInfPlaces E / 4`; here it is the same number
spelled with the cardinalities of `κ` and of the infinite places of `E`.
-/

public section

open NumberField Matrix

namespace TauCeti.SecondMoment

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : MeasureTheory.Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)

namespace Filling

/-- The **tail scale** `τ = b ^ (k f / 4)` of filling data, where `k = #κ` and `f` is the number
of infinite places of `E`. -/
noncomputable def tailScale : ℝ :=
  S.b ^ (Fintype.card κ * Fintype.card (InfinitePlace E) / 4 : ℝ)

/-- The defining formula of `TauCeti.SecondMoment.Filling.tailScale`. -/
theorem tailScale_def :
    S.tailScale = S.b ^ (Fintype.card κ * Fintype.card (InfinitePlace E) / 4 : ℝ) :=
  (rfl)

/-- The tail scale is positive. -/
theorem tailScale_pos : 0 < S.tailScale :=
  Real.rpow_pos_of_pos (by linarith [S.thousand_le_b]) _

/-- The fourth power of the tail scale is `b ^ (k f)`. -/
theorem tailScale_pow_four :
    S.tailScale ^ 4 = S.b ^ (Fintype.card κ * Fintype.card (InfinitePlace E)) := by
  have hb : (0 : ℝ) ≤ S.b := by linarith [S.thousand_le_b]
  rw [tailScale,
    ← Real.rpow_natCast (S.b ^ (Fintype.card κ * Fintype.card (InfinitePlace E) / 4 : ℝ)) 4,
    ← Real.rpow_mul hb,
    ← Real.rpow_natCast S.b (Fintype.card κ * Fintype.card (InfinitePlace E))]
  congr 1
  push_cast
  ring

/-- `b ^ e ≤ τ` whenever `4 e ≤ k f`. -/
theorem pow_le_tailScale {e : ℕ}
    (he : 4 * e ≤ Fintype.card κ * Fintype.card (InfinitePlace E)) :
    S.b ^ e ≤ S.tailScale := by
  have hb : (1 : ℝ) ≤ S.b := by linarith [S.thousand_le_b]
  rw [tailScale, ← Real.rpow_natCast S.b e]
  refine Real.rpow_le_rpow_of_exponent_le hb ?_
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  have : (4 * e : ℝ) ≤ (Fintype.card κ * Fintype.card (InfinitePlace E) : ℝ) := by exact_mod_cast he
  linarith

/-- The tail scale is at least `2`. -/
theorem two_le_tailScale : 2 ≤ S.tailScale := by
  have hk : 1000 ≤ Fintype.card κ :=
    (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ (by omega))).trans S.pow_le_card
  have hf : 0 < Fintype.card (InfinitePlace E) := Fintype.card_pos
  have h4 : 4 * 1 ≤ Fintype.card κ * Fintype.card (InfinitePlace E) :=
    (by norm_num : 4 * 1 ≤ 1000).trans (hk.trans (Nat.le_mul_of_pos_right _ hf))
  calc (2 : ℝ) ≤ 1000 := by norm_num
    _ ≤ S.b := S.thousand_le_b
    _ = S.b ^ 1 := (pow_one _).symm
    _ ≤ S.tailScale := S.pow_le_tailScale h4

/-- The tail scale is at least `1`. -/
theorem one_le_tailScale : 1 ≤ S.tailScale := one_le_two.trans S.two_le_tailScale

end Filling

end TauCeti.SecondMoment
