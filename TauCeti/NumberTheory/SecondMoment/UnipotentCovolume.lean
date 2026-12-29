/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SecondMoment.Filling
public import TauCeti.NumberTheory.NumberField.Global.Adeles.StandardFiniteAdeleHaar
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.NumberTheory.NumberField.Discriminant.Basic

/-!
# The unipotent covolume of filling data

Fix filling data `S` over a CM field `E`, with `ϱ` hyperbolic planes, index set `κ` of
`k = #κ` elements and `f` the number of infinite places of `E`. The **unipotent covolume** is the
positive real number
`ν = (M ^ (ϱ (2 (ϱ + k) + 1)) / N ^ k) ^ f · vol(Ô) ^ (-ϱ (ϱ + k)) · ⁴√|d_E| ^ ϱ / Λ`,
where `M = p₀ p₁` is the level, `N` the prime of the data, `vol(Ô) = volIntegralAdeles E` the
volume of the integral finite adeles, `d_E = discr E` the discriminant and `Λ = frameScaleProd`
the weighted product of the frame scale squares. The exponent `ϱ (ϱ + k)` is written as the sum
`∑_{a < ϱ} (a + (k + 1) + a)` of the ranks of the frame blocks, as it arises in the measure
computation.

In the source (`grh-lean`, `New.Filling.unipotentCovolume`), when `E` contains a primitive
`5040`-th root of unity and `S` is admissible, `ν` arises as the common covolume (independent of
the class `c`) of the level-restricted unipotent lattice `U_c(M)` in the real unipotent group
`U_∞` (for the chosen product Haar measure on `U_∞` and counting measure on `U_c(M)`), and serves
as the normalising constant dividing the amplitude blocks of the scaled Poincaré map; that
identification is not formalised here.

## Main definitions

* `TauCeti.SecondMoment.Filling.unipotentCovolume`: the unipotent covolume `ν`.

## Main results

* `TauCeti.SecondMoment.Filling.unipotentCovolume_eq`: the closed form of `ν`, with exponent
  `ϱ (ϱ + k)`.
* `TauCeti.SecondMoment.Filling.unipotentCovolume_pos`: `0 < ν`.

## References

Adapted from `New.Filling.unipotentCovolume` and `New.Filling.unipotentCovolume_pos` in `grh-lean`
(revision `72fead1`, `grh/src/New/Spanning/Unfolding/Setup.lean`, Apache 2.0, Copyright 2026
Anthropic PBC). There `vol(Ô) = New.volÔ E`; here it is `GlobalNumberFields.volIntegralAdeles E`,
the same number, and `k`, `f` are spelled with the cardinalities of `κ` and of the infinite places
of `E`.
-/

public section

open NumberField Matrix Real

namespace TauCeti.SecondMoment

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : MeasureTheory.Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)

namespace Filling

/-- The **unipotent covolume** `ν` of filling data: the positive real number
`(M ^ (2 d + ϱ) / N ^ k) ^ f · vol(Ô) ^ (-d) · ⁴√|d_E| ^ ϱ / Λ`, where `M = p₀ p₁` is the level,
`N` the prime, `vol(Ô) = volIntegralAdeles E`, `d_E = discr E`, `Λ = frameScaleProd`, `k = #κ`,
`f` the number of infinite places of `E`, and `d = ∑_{a < ϱ} (a + (k + 1) + a) = ϱ (ϱ + k)`. -/
noncomputable def unipotentCovolume : ℝ :=
  let d : ℕ := ∑ a ∈ Finset.range ϱ, (a + (Fintype.card κ + 1) + a)
  ((S.M : ℝ) ^ (2 * d + ϱ) / (S.N : ℝ) ^ Fintype.card κ) ^ Fintype.card (InfinitePlace E) /
      (GlobalNumberFields.volIntegralAdeles E : ℝ) ^ d *
    √√|(NumberField.discr E : ℝ)| ^ ϱ / S.frameScaleProd

/-- The defining formula of `TauCeti.SecondMoment.Filling.unipotentCovolume`. -/
theorem unipotentCovolume_def :
    S.unipotentCovolume =
      let d : ℕ := ∑ a ∈ Finset.range ϱ, (a + (Fintype.card κ + 1) + a)
      ((S.M : ℝ) ^ (2 * d + ϱ) / (S.N : ℝ) ^ Fintype.card κ) ^ Fintype.card (InfinitePlace E) /
          (GlobalNumberFields.volIntegralAdeles E : ℝ) ^ d *
        √√|(NumberField.discr E : ℝ)| ^ ϱ / S.frameScaleProd :=
  (rfl)

/-- The closed form of `TauCeti.SecondMoment.Filling.unipotentCovolume`: the sum of the ranks of
the frame blocks is evaluated as `∑_{a < ϱ} (a + (k + 1) + a) = ϱ (ϱ + k)`, where `k = #κ`. -/
theorem unipotentCovolume_eq :
    S.unipotentCovolume =
      ((S.M : ℝ) ^ (2 * (ϱ * (ϱ + Fintype.card κ)) + ϱ) / (S.N : ℝ) ^ Fintype.card κ) ^
            Fintype.card (InfinitePlace E) /
          (GlobalNumberFields.volIntegralAdeles E : ℝ) ^ (ϱ * (ϱ + Fintype.card κ)) *
        √√|(NumberField.discr E : ℝ)| ^ ϱ / S.frameScaleProd := by
  have hd : ∑ a ∈ Finset.range ϱ, (a + (Fintype.card κ + 1) + a) = ϱ * (ϱ + Fintype.card κ) := by
    simpa only [two_mul, add_assoc, add_left_comm, add_comm] using
      Finset.sum_range_add_two_mul (Fintype.card κ) ϱ
  rw [unipotentCovolume_def, hd]

/-- The unipotent covolume is positive. -/
theorem unipotentCovolume_pos : 0 < S.unipotentCovolume := by
  have hM : (0 : ℝ) < (S.M : ℝ) := by
    exact_mod_cast Nat.mul_pos (S.prime_p 0).pos (S.prime_p 1).pos
  have hN : (0 : ℝ) < (S.N : ℝ) := by exact_mod_cast S.prime_N.pos
  have hvol : (0 : ℝ) < (GlobalNumberFields.volIntegralAdeles E : ℝ) := by
    have : 0 < GlobalNumberFields.volIntegralAdeles E :=
      pos_iff_ne_zero.mpr (GlobalNumberFields.volIntegralAdeles_ne_zero E)
    exact_mod_cast this
  have hdiscr : (0 : ℝ) < |(NumberField.discr E : ℝ)| :=
    NumberField.abs_cast_discr_pos E
  have hΛ : 0 < S.frameScaleProd := S.frameScaleProd_pos
  rw [unipotentCovolume_def]
  positivity

end Filling

end TauCeti.SecondMoment
